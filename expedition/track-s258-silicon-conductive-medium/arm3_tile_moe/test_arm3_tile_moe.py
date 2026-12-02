#!/usr/bin/env python3
"""Comprehensive verification suite for EXP-Q126 (Track S258) Arm 3.

Pure Python standard library ONLY. Zero bare asserts (strict unittest assertions).
Run 3x -I parity:
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_arm3_tile_moe.py
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_arm3_tile_moe.py
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_arm3_tile_moe.py
"""
from __future__ import annotations

import ast
import copy
import ctypes
from fractions import Fraction
import json
import math
import os
import struct
import subprocess
import sys
import unittest

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
TRACK_DIR = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exact_q_tile_oracle  # noqa: E402
import run_arm3_tile_moe as arm3  # noqa: E402


def _reject_dup_keys(pairs: list[tuple[str, object]]) -> dict:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k}")
        out[k] = v
    return out


def _parse_finite_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite float in JSON: {token}")
    return val


def _reject_json_constant(token: str) -> None:
    raise ValueError(f"Invalid JSON constant: {token}")


def _strict_load_json(path: str) -> dict:
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    obj = json.loads(
        raw,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_finite_float,
        parse_constant=_reject_json_constant,
    )
    if not isinstance(obj, dict):
        raise ValueError("Top-level JSON must be an object")
    return obj


def _strict_json_eq(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        return a == b and math.copysign(1.0, a) == math.copysign(1.0, b)
    return a == b


def _total_loss_for_fd(
    model: arm3.TileMicroMoE,
    bx: list[list[float]],
    by: list[int],
    aux_alpha: float,
) -> float:
    """Scalar batch objective matching compute_batch_gradients (CE + optional B1 aux)."""
    bsz = len(bx)
    routed, counts = model.route_microbatch(bx)
    ce = 0.0
    probs_sum = [0.0] * model.n_experts
    for x, y, (e0, e1, w0, w1, aux_v) in zip(bx, by, routed):
        if model.router_kind == "softmax_aux":
            for e in range(model.n_experts):
                probs_sum[e] += aux_v[e]
        _, _, y0 = model.forward_expert(e0, x)
        _, _, y1 = model.forward_expert(e1, x)
        logits = [w0 * y0[c] + w1 * y1[c] for c in range(model.n_classes)]
        probs = arm3._softmax(logits)
        ce -= math.log(probs[y] if probs[y] > 1e-15 else 1e-15)
    loss = ce / bsz
    if model.router_kind == "softmax_aux":
        tot_assign = arm3.TOP_K * bsz
        aux = sum((counts[e] / tot_assign) * (probs_sum[e] / bsz) for e in range(model.n_experts))
        loss += aux_alpha * model.n_experts * aux
    return loss


class TestArm3TileMoE(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        arm3.pin_to_core(arm3.CORE_PIN_ID)
        cls.lib = arm3.load_tile_moe_lib()

    def test_01_exact_q_tile_oracle_zero_float_and_ast(self) -> None:
        rep = exact_q_tile_oracle.run_exact_q_tile_oracle()
        self.assertTrue(rep["all_passed"])
        self.assertEqual(rep["arithmetic"], "exact_fractions_Fraction_and_int_zero_float")
        self.assertTrue(rep["q1_tile_wave_packing_bounds"]["passed"])
        self.assertTrue(rep["q2_straggler_redirection_descent"]["passed"])
        self.assertTrue(rep["q3_instantaneous_conductance_law"]["passed"])
        self.assertTrue(rep["q4_discrete_microbatch_stream"]["passed"])

        # Independent exact-Q spot verification of constructive minimizer and Delta Phi_3 identity
        for s_tot, e_cnt, bt in ((64, 8, 8), (128, 8, 16), (108, 8, 8), (256, 16, 16)):
            c_star = exact_q_tile_oracle.constructive_balanced_tile_minimizer(s_tot, e_cnt, bt)
            self.assertEqual(sum(c_star), s_tot)
            self.assertLessEqual(max(c_star) - min(c_star), bt)
            self.assertEqual(exact_q_tile_oracle.tile_waves(c_star, bt), exact_q_tile_oracle.ceil_div(s_tot, bt))

        c_a, c_b, s_tot = 17, 15, 128
        lhs = exact_q_tile_oracle.phi3_dissipation([16, 16, 16, 16, 16, 16, 16, 16]) - exact_q_tile_oracle.phi3_dissipation([17, 15, 16, 16, 16, 16, 16, 16])
        rhs = Fraction(-3 * (c_a + c_b) * (c_a - c_b - 1), s_tot ** 3)
        self.assertEqual(lhs, rhs)
        self.assertLess(lhs, 0)

        # AST audit of exact_q_tile_oracle.py: zero float literals, zero math import, zero bare asserts
        oracle_src = os.path.join(SCRIPT_DIR, "exact_q_tile_oracle.py")
        with open(oracle_src, "r", encoding="utf-8") as fh:
            tree = ast.parse(fh.read(), filename=oracle_src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "Bare assert in exact_q_tile_oracle.py")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, f"Float literal {node.value} in exact_q_tile_oracle.py")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotEqual(alias.name, "math")
            if isinstance(node, ast.ImportFrom):
                self.assertNotEqual(node.module, "math")
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float")

    def test_02_asan_ubsan_rc0_stderr_empty(self) -> None:
        san_bin = arm3.san_path()
        self.assertTrue(os.path.isfile(san_bin), f"Missing sanitizer binary: {arm3.sanitize_home_path(san_bin)}")
        env = dict(os.environ)
        env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
        env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
        proc = subprocess.run(
            [san_bin],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=f"tile_moe_san rc != 0: {proc.stderr}")
        self.assertEqual(proc.stderr, "", msg=f"tile_moe_san stderr non-empty: {proc.stderr}")
        self.assertIn("TILE_MOE_SAN_PASS", proc.stdout)

    def test_03_c11_isa_sentinels_and_fp32_int8_parity(self) -> None:
        info = arm3.TmCpuInfo()
        self.assertEqual(self.lib.tm_get_cpu_info(ctypes.byref(info)), arm3.TM_OK)
        self.assertTrue(bool(info.has_avx2))
        self.assertTrue(bool(info.has_fma))

        # Runtime -1 ISA sentinel checks
        self.lib.tm_set_force_disable_isa(1)
        try:
            fx = (ctypes.c_float * 8)(*([0.1] * 8))
            fw = (ctypes.c_float * 128)(*([0.1] * 128))
            fy = (ctypes.c_float * 8)()
            gw = (ctypes.c_float * 1)(0.5)
            t0 = (ctypes.c_int32 * 1)(0)
            t1 = (ctypes.c_int32 * 1)(1)
            gq = (ctypes.c_int32 * 1)(64)
            xi = (ctypes.c_int8 * 8)(*([1] * 8))
            wi = (ctypes.c_int8 * 128)(*([1] * 128))
            yi = (ctypes.c_int64 * 8)()
            st, br = arm3.TmWaveStats(), arm3.TmBenchResult()
            self.assertEqual(self.lib.tm_moe_forward_avx2_f32(fx, fw, fw, t0, t1, gw, gw, fy, 1, 2, 8, 8, ctypes.byref(st)), arm3.TM_ERR_NO_ISA)
            self.assertEqual(self.lib.tm_bench_moe_avx2_f32(fx, fw, fw, t0, t1, gw, gw, fy, 1, 2, 8, 8, 1, 0, ctypes.byref(br)), arm3.TM_ERR_NO_ISA)
            self.assertEqual(self.lib.tm_bench_moe_sequence_avx2_f32(fx, fw, fw, t0, t1, gw, gw, fy, 1, 1, 2, 8, 8, 1, 0, ctypes.byref(br)), arm3.TM_ERR_NO_ISA)
            self.assertEqual(self.lib.tm_moe_forward_avx2_i8(xi, wi, wi, t0, t1, gq, gq, yi, 1, 2, 8, 8, 4, ctypes.byref(st)), arm3.TM_ERR_NO_ISA)
        finally:
            self.lib.tm_set_force_disable_isa(0)

        # FP32 scalar <-> AVX2 parity (<1e-5) + R5-A 1-bit flip
        for b_tok, e_cnt, d_mod, bt in ((29, 8, 64, 8), (37, 16, 64, 16)):
            xc, wuc, wdc, ya = arm3._make_silicon_buffers_f32(b_tok, e_cnt, d_mod, seed=8800 + b_tok)
            ys = (ctypes.c_float * (b_tok * d_mod))()
            t0c = (ctypes.c_int32 * b_tok)(*[(t * 3) % e_cnt for t in range(b_tok)])
            t1c = (ctypes.c_int32 * b_tok)(*[((t * 3) + 1) % e_cnt for t in range(b_tok)])
            w0c = (ctypes.c_float * b_tok)(*([0.6] * b_tok))
            w1c = (ctypes.c_float * b_tok)(*([0.4] * b_tok))
            sts, sta, stp = arm3.TmWaveStats(), arm3.TmWaveStats(), arm3.TmWaveStats()
            self.assertEqual(self.lib.tm_moe_forward_scalar_f32(xc, wuc, wdc, t0c, t1c, w0c, w1c, ys, b_tok, e_cnt, d_mod, bt, ctypes.byref(sts)), arm3.TM_OK)
            self.assertEqual(self.lib.tm_moe_forward_avx2_f32(xc, wuc, wdc, t0c, t1c, w0c, w1c, ya, b_tok, e_cnt, d_mod, bt, ctypes.byref(sta)), arm3.TM_OK)
            self.assertEqual(sts.total_waves, sta.total_waves)
            self.assertEqual(sts.wasted_slots, sta.wasted_slots)
            max_err = max(abs(ys[i] - ya[i]) for i in range(b_tok * d_mod))
            self.assertLess(max_err, 1e-5)
            bits = struct.unpack("<I", struct.pack("<f", xc[0]))[0] ^ (1 << 12)
            xc[0] = struct.unpack("<f", struct.pack("<I", bits))[0]
            self.assertEqual(self.lib.tm_moe_forward_avx2_f32(xc, wuc, wdc, t0c, t1c, w0c, w1c, ya, b_tok, e_cnt, d_mod, bt, ctypes.byref(stp)), arm3.TM_OK)
            self.assertNotEqual(stp.checksum, sta.checksum)

        # INT8 scalar <-> AVX2 exact bit parity (diff == 0) + R5-A 1-bit flip
        for b_tok, e_cnt, d_mod, bt in ((29, 8, 37, 8), (35, 16, 48, 16)):
            xsz = b_tok * d_mod
            wsz = e_cnt * d_mod * d_mod
            xi = (ctypes.c_int8 * xsz)(*[((i * 19 + 7) % 121) - 60 for i in range(xsz)])
            wui = (ctypes.c_int8 * wsz)(*[((i * 31 + 11) % 101) - 50 for i in range(wsz)])
            wdi = (ctypes.c_int8 * wsz)(*[((i * 43 + 5) % 101) - 50 for i in range(wsz)])
            ysi = (ctypes.c_int64 * xsz)()
            yai = (ctypes.c_int64 * xsz)()
            t0c = (ctypes.c_int32 * b_tok)(*[(t * 3) % e_cnt for t in range(b_tok)])
            t1c = (ctypes.c_int32 * b_tok)(*[((t * 3) + 1) % e_cnt for t in range(b_tok)])
            g0c = (ctypes.c_int32 * b_tok)(*([80] * b_tok))
            g1c = (ctypes.c_int32 * b_tok)(*([48] * b_tok))
            sts, sta, stp = arm3.TmWaveStats(), arm3.TmWaveStats(), arm3.TmWaveStats()
            self.assertEqual(self.lib.tm_moe_forward_scalar_i8(xi, wui, wdi, t0c, t1c, g0c, g1c, ysi, b_tok, e_cnt, d_mod, bt, 7, ctypes.byref(sts)), arm3.TM_OK)
            self.assertEqual(self.lib.tm_moe_forward_avx2_i8(xi, wui, wdi, t0c, t1c, g0c, g1c, yai, b_tok, e_cnt, d_mod, bt, 7, ctypes.byref(sta)), arm3.TM_OK)
            self.assertEqual(sts.checksum, sta.checksum)
            self.assertEqual(max(abs(int(ysi[i]) - int(yai[i])) for i in range(xsz)), 0)
            xi[0] = ctypes.c_int8((int(xi[0]) & 0xFF) ^ (1 << 3))
            self.assertEqual(self.lib.tm_moe_forward_avx2_i8(xi, wui, wdi, t0c, t1c, g0c, g1c, yai, b_tok, e_cnt, d_mod, bt, 7, ctypes.byref(stp)), arm3.TM_OK)
            self.assertNotEqual(stp.checksum, sta.checksum)

    def test_04_exact_gradients_fd_param_parity_and_determinism(self) -> None:
        ds = arm3.build_zipf_to_uniform_dataset(dataset_seed=777)
        bx = ds["splits"]["train"][0][:6]
        by = ds["splits"]["train"][1][:6]
        eps = 1e-6
        kinds = ("softmax_naive", "softmax_aux", "router_bias", "frozen_p3", "inst_tile_p3", "r5_inverted_tile")

        param_counts = {
            arm3.TileMicroMoE(ds["d_in"], ds["n_classes"], seed=42, router_kind=k).param_count()
            for k in kinds
        }
        self.assertEqual(len(param_counts), 1)

        for kind in kinds:
            model = arm3.TileMicroMoE(ds["d_in"], ds["n_classes"], seed=137, router_kind=kind)
            model.router_bias = [0.04 * (e - 3.5) for e in range(model.n_experts)]
            model.wall_resistance = [0.75 + 0.08 * e for e in range(model.n_experts)]
            _, grads, counts = arm3.compute_batch_gradients(model, bx, by, aux_alpha=arm3.B1_AUX_ALPHA)
            gw_r, gb_r, gw1, gb1, gw2, gb2 = grads
            active_e = [e for e, c in enumerate(counts) if c > 0]
            self.assertGreater(len(active_e), 0)
            e0 = active_e[0]
            checks = [
                (model.b_r, e0, gb_r[e0]),
                (model.w_r[e0], 0, gw_r[e0][0]),
                (model.b1[e0], 0, gb1[e0][0]),
                (model.w1[e0][0], 0, gw1[e0][0][0]),
                (model.b2[e0], 0, gb2[e0][0]),
                (model.w2[e0][0], 0, gw2[e0][0][0]),
            ]
            for container, idx, ana in checks:
                orig = container[idx]
                container[idx] = orig + eps
                lp = _total_loss_for_fd(model, bx, by, arm3.B1_AUX_ALPHA)
                container[idx] = orig - eps
                lm = _total_loss_for_fd(model, bx, by, arm3.B1_AUX_ALPHA)
                container[idx] = orig
                num = (lp - lm) / (2.0 * eps)
                scale = max(1.0, abs(ana), abs(num))
                self.assertLess(abs(ana - num) / scale, 1e-4, f"FD mismatch {kind} idx={idx}: ana={ana} num={num}")

        # Bit-identical determinism of routing & F1
        bufs = arm3._make_silicon_buffers_f32(ds["split_sizes"]["test"], arm3.N_EXPERTS, arm3.SILICON_D_MODEL, seed=25899)
        _, r1 = arm3.train_and_benchmark_router(ds, 42, "inst_tile_p3", epochs=3, shuffle_labels=False, lib=self.lib, silicon_bufs=bufs, bench_trials=3)
        _, r2 = arm3.train_and_benchmark_router(ds, 42, "inst_tile_p3", epochs=3, shuffle_labels=False, lib=self.lib, silicon_bufs=bufs, bench_trials=3)
        for k in ("test_macro_f1", "test_load_cv", "bt8_total_waves", "bt8_wasted_slots", "bt8_c11_checksum_hex"):
            self.assertEqual(r1[k], r2[k])

    def test_05_datasets_integrity_and_zero_leakage(self) -> None:
        m6 = arm3.load_m6_natural_shift_dataset()
        self.assertEqual(m6["corpus_sha256"], arm3.M6_EXPECTED_SHA256)
        self.assertTrue(m6["group_disjoint_verified"])
        self.assertEqual(m6["d_in"], 48)
        self.assertEqual(m6["n_classes"], 5)
        self.assertEqual(m6["split_sizes"], {"train": 593, "val": 137, "test": 182})
        for sp in ("train", "val", "test"):
            xs, ys = m6["splits"][sp]
            self.assertEqual(len(xs), len(ys))
            for vec in xs:
                self.assertEqual(len(vec), 48)
                for val in vec:
                    self.assertTrue(math.isfinite(val))

        zp = arm3.build_zipf_to_uniform_dataset()
        ub = arm3.build_uniform_to_burst_dataset()
        self.assertEqual(zp["split_sizes"], {"train": 960, "val": 320, "test": 480})
        self.assertEqual(ub["split_sizes"], {"train": 960, "val": 320, "test": 480})
        self.assertGreater(max(zp["train_regime_counts"]), 5 * min(zp["train_regime_counts"]))
        self.assertEqual(min(zp["test_regime_counts"]), max(zp["test_regime_counts"]))
        self.assertEqual(min(ub["train_regime_counts"]), max(ub["train_regime_counts"]))
        self.assertGreater(max(ub["test_regime_counts"]), 5 * min(ub["test_regime_counts"]))

    def test_06_live_r5_falsification_controls(self) -> None:
        ds = arm3.build_zipf_to_uniform_dataset(dataset_seed=202601)
        bufs = arm3._make_silicon_buffers_f32(ds["split_sizes"]["test"], arm3.N_EXPERTS, arm3.SILICON_D_MODEL, seed=25888)
        _, r_inst = arm3.train_and_benchmark_router(ds, 42, "inst_tile_p3", epochs=8, shuffle_labels=False, lib=self.lib, silicon_bufs=bufs, bench_trials=9)
        _, r_inv = arm3.train_and_benchmark_router(ds, 42, "r5_inverted_tile", epochs=8, shuffle_labels=False, lib=self.lib, silicon_bufs=bufs, bench_trials=9)
        _, r_shuf = arm3.train_and_benchmark_router(ds, 42, "inst_tile_p3", epochs=8, shuffle_labels=True, lib=self.lib, silicon_bufs=bufs, bench_trials=9)

        self.assertGreater(r_inv["bt8_total_waves"], r_inst["bt8_total_waves"])
        self.assertGreater(r_inv["bt8_c11_ns_per_token"], r_inst["bt8_c11_ns_per_token"])
        self.assertGreater(r_inv["test_load_cv"], r_inst["test_load_cv"])
        self.assertLess(r_inv["test_effective_experts"], r_inst["test_effective_experts"] - 0.5)
        self.assertLessEqual(r_shuf["test_macro_f1"], 0.35)
        self.assertGreater(r_inst["test_macro_f1"], 0.65)

    def test_07_on_disk_artifacts_verdict_zero_hardcoding_and_report_parity(self) -> None:
        res_path = os.path.join(SCRIPT_DIR, "ARM3_RESULTS.json")
        ver_path = os.path.join(SCRIPT_DIR, "ARM3_VERDICT.json")
        rep_path = os.path.join(SCRIPT_DIR, "ARM3_REPORT.md")
        interp_path = os.path.join(TRACK_DIR, "INTERPOSE_Q126.json")

        for p in (res_path, ver_path, rep_path, interp_path):
            self.assertTrue(os.path.isfile(p), f"Missing required artifact: {os.path.basename(p)}")

        saved_res = _strict_load_json(res_path)
        saved_ver = _strict_load_json(ver_path)

        self.assertEqual(saved_res["schema"], arm3.SCHEMA_RESULTS)
        self.assertEqual(saved_ver["schema"], arm3.SCHEMA_VERDICT)
        self.assertEqual(saved_res["mode"], "full")
        self.assertEqual(saved_res["runtime"]["pinning"]["requested_core"], arm3.CORE_PIN_ID)
        self.assertTrue(saved_res["runtime"]["pinning"]["pinned"])
        for rname in ("m6_natural_shift", "zipf_to_uniform", "uniform_to_burst"):
            self.assertEqual(saved_res["shift_regimes"][rname]["config"]["seeds"], [42, 137, 2026])

        # Exact provenance SHA-256 verification
        disk_res_sha = arm3.sha256_file(res_path)
        disk_interp_sha = arm3.sha256_file(interp_path)
        self.assertEqual(saved_ver["provenance"]["results_sha256"], disk_res_sha)
        self.assertEqual(saved_ver["provenance"]["interpose_sha256"], disk_interp_sha)
        self.assertEqual(saved_ver["provenance"]["libtile_moe_sha256"], arm3.sha256_file(arm3.lib_path()))
        self.assertEqual(saved_ver["provenance"]["tile_moe_san_sha256"], arm3.sha256_file(arm3.san_path()))

        # Re-derive verdict strictly from disk ARM3_RESULTS.json
        rederived = arm3.derive_verdict(saved_res, disk_res_sha, disk_interp_sha)
        self.assertTrue(_strict_json_eq(rederived, saved_ver))

        # Re-render report and assert bit-for-bit parity with ARM3_REPORT.md
        with open(rep_path, "r", encoding="utf-8") as fh:
            disk_report = fh.read()
        self.assertEqual(arm3.render_report(saved_res, saved_ver), disk_report)

        # Five adversarial mutation checks proving ZERO hardcoded booleans in derive_verdict
        mut0 = copy.deepcopy(saved_res)
        mut0["exact_q_oracle"]["all_passed"] = False
        v0 = arm3.derive_verdict(mut0, disk_res_sha, disk_interp_sha)
        self.assertFalse(v0["kill_gates"]["KG_0_exact_q_tile_oracle"]["passed"])
        self.assertEqual(v0["overall_verdict"], "FALSIFIED")

        mut1 = copy.deepcopy(saved_res)
        mut1["silicon_hardware_calibration"]["asan_ubsan"]["passed"] = False
        v1 = arm3.derive_verdict(mut1, disk_res_sha, disk_interp_sha)
        self.assertFalse(v1["kill_gates"]["KG_1_silicon_c11_avx2_kernel"]["passed"])
        self.assertEqual(v1["overall_verdict"], "FALSIFIED")

        mut2 = copy.deepcopy(saved_res)
        mut2["shift_regimes"]["zipf_to_uniform"]["routers_summary"]["M_inst_tile_p3"]["bt8_c11_ns_per_token_mean"] = 999999.0
        v2 = arm3.derive_verdict(mut2, disk_res_sha, disk_interp_sha)
        self.assertFalse(v2["kill_gates"]["KG_2_shift_balance_and_silicon_speedup"]["passed"])
        self.assertEqual(v2["overall_verdict"], "FALSIFIED")

        mut3 = copy.deepcopy(saved_res)
        for rn in ("m6_natural_shift", "zipf_to_uniform", "uniform_to_burst"):
            mut3["shift_regimes"][rn]["routers_summary"]["M_inst_tile_p3"]["test_macro_f1_mean"] = 0.05
        v3 = arm3.derive_verdict(mut3, disk_res_sha, disk_interp_sha)
        self.assertEqual(v3["kill_gates"]["KG_3_heldout_f1_preservation"]["status"], "FALSIFIED")
        self.assertEqual(v3["overall_verdict"], "FALSIFIED")

        mut4 = copy.deepcopy(saved_res)
        mut4["shift_regimes"]["m6_natural_shift"]["routers_summary"]["R5_inverted_tile_pressure"]["bt8_total_waves_mean"] = 1.0
        v4 = arm3.derive_verdict(mut4, disk_res_sha, disk_interp_sha)
        self.assertFalse(v4["kill_gates"]["KG_4_r5_falsification_controls"]["passed"])
        self.assertEqual(v4["overall_verdict"], "FALSIFIED")

    def test_08_hygiene_zero_elf_pyc_home_leaks_and_sha256sums(self) -> None:
        banned_exts = {".pyc", ".pyo", ".npy", ".npz", ".pt", ".pth", ".bin", ".so", ".pkl", ".safetensors"}
        home_str = os.path.expanduser("~")
        for root, dirs, files in os.walk(SCRIPT_DIR):
            self.assertNotIn("__pycache__", dirs, f"Unexpected __pycache__ in {root}")
            for fname in files:
                fpath = os.path.join(root, fname)
                _, ext = os.path.splitext(fname)
                self.assertNotIn(ext.lower(), banned_exts, f"Banned extension in arm3 dir: {fname}")
                with open(fpath, "rb") as fh:
                    raw = fh.read()
                self.assertFalse(raw.startswith(b"\x7fELF"), f"ELF binary inside expedition/: {fname}")
                if ext.lower() in {".c", ".h", ".py", ".md", ".json"}:
                    self.assertNotIn(b"\r", raw, f"CRLF line ending in {fname}")
                    self.assertNotIn(home_str.encode("utf-8"), raw, f"Raw home path leak in {fname}")
                if ext.lower() == ".py":
                    tree = ast.parse(raw.decode("utf-8"), filename=fname)
                    for node in ast.walk(tree):
                        self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {fname}")

        sums_path = os.path.join(arm3.release_dir(), "SHA256SUMS")
        self.assertTrue(os.path.isfile(sums_path), "Missing SHA256SUMS in release dir")
        proc = subprocess.run(
            ["sha256sum", "-c", "SHA256SUMS"],
            cwd=arm3.release_dir(),
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=f"sha256sum -c failed: {proc.stdout}{proc.stderr}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
