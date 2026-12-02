#!/usr/bin/env python3
"""
test_silicon_impedance.py — Track S255 / EXP-Q124 Verification Suite.

Strict unittest (zero bare asserts, zero raw home paths, 3x -I parity compliant).
Verifies:
  - ASan + UBSan standalone binary (rc == 0, stderr == "")
  - Runtime -1 ISA sentinel behavior
  - Exact P1..P5 parity against independent Python references
  - Live R5-A (1-bit perturbation), R5-B (cold vs warm cache), R5-C (eta_hw >= 0.85 & >= 1.0)
  - Strict finite STAGE1_VERDICT.json schema & zero home-path / CRLF / pycache / ELF leaks
  - sha256sum -c $HOME/hf-releases/s255-silicon-impedance/SHA256SUMS
"""

import ctypes
import fractions
import hashlib
import json
import math
import os
import statistics
import struct
import subprocess
import sys
import unittest

TRACK_DIR = os.path.dirname(os.path.abspath(__file__))
if TRACK_DIR not in sys.path:
    sys.path.insert(0, TRACK_DIR)

import silicon_impedance_bench as bench


def walk_check_finite(obj, path="root"):
    bad = []
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return bad
    if isinstance(obj, float):
        if not math.isfinite(obj):
            bad.append(path + "=" + repr(obj))
        return bad
    if isinstance(obj, dict):
        for k, v in obj.items():
            bad.extend(walk_check_finite(v, path + "." + str(k)))
        return bad
    if isinstance(obj, list):
        for idx, v in enumerate(obj):
            bad.extend(walk_check_finite(v, path + "[" + str(idx) + "]"))
        return bad
    bad.append(path + ":unexpected_type:" + type(obj).__name__)
    return bad


class TestSiliconImpedance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = bench.load_lib()
        with open(bench.VERDICT_PATH, "r", encoding="utf-8") as f:
            cls.verdict = json.load(f)

    def test_01_asan_ubsan_stderr_empty(self):
        self.assertTrue(os.path.isfile(bench.SAN_PATH))
        env = dict(os.environ)
        env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
        env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
        proc = subprocess.run(
            [bench.SAN_PATH],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg="sanitizer rc != 0: " + proc.stderr)
        self.assertEqual(proc.stderr, "", msg="sanitizer stderr non-empty: " + proc.stderr)
        self.assertIn("STANDALONE_SAN_PASS", proc.stdout)

    def test_02_isa_minus_one_sentinels(self):
        feat = bench.SiCpuFeatures()
        self.assertEqual(self.lib.si_get_cpu_features(ctypes.byref(feat)), bench.SI_OK)
        self.assertTrue(bool(feat.has_avx2))
        self.assertTrue(bool(feat.has_fma))

        self.lib.si_set_force_disable_isa(1)
        try:
            bw = ctypes.c_double(0.0)
            ens = ctypes.c_double(0.0)
            chk = ctypes.c_uint64(0)
            pk = bench.SiComputePeaks()
            W = (ctypes.c_int8 * 16)(*([1] * 16))
            x = (ctypes.c_int8 * 4)(*([1] * 4))
            y = (ctypes.c_int32 * 4)()
            vb = (ctypes.c_uint64 * 16)(*([1] * 16))
            vi = (ctypes.c_int32 * 1)(0)
            ng = (ctypes.c_uint64 * 1)(0)
            osat = (ctypes.c_uint64 * 1)(0)
            sc = ctypes.c_uint64(0)
            fx = (ctypes.c_float * 4)(*([0.1] * 4))
            fw = (ctypes.c_float * 128)(*([0.1] * 128))
            fh = (ctypes.c_float * 32)()
            fy = (ctypes.c_float * 4)()
            du = (ctypes.c_double * 4)(0.1, 0.2, 0.3, 0.4)
            dg = (ctypes.c_double * 4)(1.0, 1.0, 1.0, 1.0)
            dil = (ctypes.c_double * 4)(1.0, 1.0, 1.0, 1.0)
            dii = (ctypes.c_double * 4)(0.1, 0.1, 0.1, 0.1)

            self.assertEqual(
                self.lib.si_calib_stream_read_bw(16384, 1, 0, ctypes.byref(bw), ctypes.byref(ens), ctypes.byref(chk)),
                bench.SI_ERR_NO_ISA,
            )
            self.assertEqual(self.lib.si_calib_compute_peaks(100, ctypes.byref(pk)), bench.SI_ERR_NO_ISA)
            self.assertEqual(self.lib.si_p1_matvec_avx2(W, x, y, 4, 4, ctypes.byref(chk)), bench.SI_ERR_NO_ISA)
            self.assertEqual(
                self.lib.si_p2_3sat_avx2(vb, 1, 1, vi, vi, vi, ng, ng, ng, 1, osat, ctypes.byref(sc), ctypes.byref(chk)),
                bench.SI_ERR_NO_ISA,
            )
            self.assertEqual(self.lib.si_p4_dense_ffn_avx2(fx, fw, fw, fh, fy, 4, ctypes.byref(chk)), bench.SI_ERR_NO_ISA)
            self.assertEqual(
                self.lib.si_p4_sparse_moe_avx2(fx, fw, fw, fw, fh, fy, 4, None, None, ctypes.byref(chk)),
                bench.SI_ERR_NO_ISA,
            )
            self.assertEqual(
                self.lib.si_p5_solg_rk4_avx2(du, dg, dil, dii, 4, 1, 0.01, 0.4, 0.25, 0.5, ctypes.byref(ens), ctypes.byref(chk)),
                bench.SI_ERR_NO_ISA,
            )
        finally:
            self.lib.si_set_force_disable_isa(0)

    def test_03_p1_exact_integer_parity(self):
        for M, K in [(256, 336), (512, 696), (768, 860), (19, 37)]:
            W_py, x_py = bench.make_p1_inputs(M, K, seed=9901 + M)
            py_y = bench.py_p1_matvec(W_py, x_py, M, K)
            W_c = (ctypes.c_int8 * (M * K))(*W_py)
            x_c = (ctypes.c_int8 * K)(*x_py)
            ys = (ctypes.c_int32 * M)()
            ya = (ctypes.c_int32 * M)()
            cs = ctypes.c_uint64(0)
            ca = ctypes.c_uint64(0)
            self.assertEqual(self.lib.si_p1_matvec_scalar(W_c, x_c, ys, M, K, ctypes.byref(cs)), bench.SI_OK)
            self.assertEqual(self.lib.si_p1_matvec_avx2(W_c, x_c, ya, M, K, ctypes.byref(ca)), bench.SI_OK)
            self.assertEqual(cs.value, ca.value)
            max_diff_s = max(abs(py_y[i] - ys[i]) for i in range(M))
            max_diff_a = max(abs(py_y[i] - ya[i]) for i in range(M))
            self.assertEqual(max_diff_s, 0)
            self.assertEqual(max_diff_a, 0)

    def test_04_p2_exact_3sat_parity(self):
        n_vars, n_words, n_clauses = 16, 1024, 128
        vb, v0, v1, v2, n0, n1, n2 = bench.make_p2_inputs(n_vars, n_words, n_clauses, 0x5A3C)
        py_cnt, py_words = bench.py_p2_3sat_scalar(n_words * 64, v0, v1, v2, n0, n1, n2)
        vb_c = (ctypes.c_uint64 * (n_vars * n_words))(*vb)
        v0_c = (ctypes.c_int32 * n_clauses)(*v0)
        v1_c = (ctypes.c_int32 * n_clauses)(*v1)
        v2_c = (ctypes.c_int32 * n_clauses)(*v2)
        n0_c = (ctypes.c_uint64 * n_clauses)(*n0)
        n1_c = (ctypes.c_uint64 * n_clauses)(*n1)
        n2_c = (ctypes.c_uint64 * n_clauses)(*n2)
        os_u = (ctypes.c_uint64 * n_words)()
        os_a = (ctypes.c_uint64 * n_words)()
        cu, ca, hu, ha = ctypes.c_uint64(0), ctypes.c_uint64(0), ctypes.c_uint64(0), ctypes.c_uint64(0)
        self.assertEqual(
            self.lib.si_p2_3sat_u64(vb_c, n_vars, n_words, v0_c, v1_c, v2_c, n0_c, n1_c, n2_c, n_clauses,
                                    os_u, ctypes.byref(cu), ctypes.byref(hu)),
            bench.SI_OK,
        )
        self.assertEqual(
            self.lib.si_p2_3sat_avx2(vb_c, n_vars, n_words, v0_c, v1_c, v2_c, n0_c, n1_c, n2_c, n_clauses,
                                     os_a, ctypes.byref(ca), ctypes.byref(ha)),
            bench.SI_OK,
        )
        self.assertGreaterEqual(py_cnt, 1)
        self.assertEqual(py_cnt, cu.value)
        self.assertEqual(py_cnt, ca.value)
        self.assertEqual(hu.value, ha.value)
        word_diffs = sum(1 for w in range(n_words) if not (py_words[w] == os_u[w] == os_a[w]))
        self.assertEqual(word_diffs, 0)

    def test_05_p3_exact_q_parity_and_overflow_guard(self):
        batch_size, n = 16, 32
        an, ad, bn, bd = bench.make_p3_inputs(batch_size, n, seed=7703)
        for b in range(batch_size):
            off = b * n
            py_acc = fractions.Fraction(0, 1)
            for i in range(n):
                py_acc += fractions.Fraction(an[off + i], ad[off + i]) * fractions.Fraction(bn[off + i], bd[off + i])
            an_c = (ctypes.c_int64 * n)(*an[off: off + n])
            ad_c = (ctypes.c_int64 * n)(*ad[off: off + n])
            bn_c = (ctypes.c_int64 * n)(*bn[off: off + n])
            bd_c = (ctypes.c_int64 * n)(*bd[off: off + n])
            nhi, dhi = ctypes.c_int64(0), ctypes.c_int64(0)
            nlo, dlo = ctypes.c_uint64(0), ctypes.c_uint64(0)
            ops, chk = ctypes.c_uint64(0), ctypes.c_uint64(0)
            rc = self.lib.si_p3_qdot_one(
                an_c, ad_c, bn_c, bd_c, n,
                ctypes.byref(nhi), ctypes.byref(nlo), ctypes.byref(dhi), ctypes.byref(dlo),
                ctypes.byref(ops), ctypes.byref(chk),
            )
            self.assertEqual(rc, bench.SI_OK)
            c_num = bench.i128_from_parts(nhi.value, nlo.value)
            c_den = bench.i128_from_parts(dhi.value, dlo.value)
            self.assertEqual(c_num, py_acc.numerator)
            self.assertEqual(c_den, py_acc.denominator)
            self.assertGreater(ops.value, 0)

        # Overflow guard sentinel (-4)
        o_an = (ctypes.c_int64 * 2)(1, 1)
        o_ad = (ctypes.c_int64 * 2)(4611686018427387847, 4611686018427387817)
        o_bn = (ctypes.c_int64 * 2)(1, 1)
        o_bd = (ctypes.c_int64 * 2)(4611686018427387791, 4611686018427387757)
        nhi, dhi = ctypes.c_int64(0), ctypes.c_int64(0)
        nlo, dlo = ctypes.c_uint64(0), ctypes.c_uint64(0)
        rc_ov = self.lib.si_p3_qdot_one(o_an, o_ad, o_bn, o_bd, 2,
                                        ctypes.byref(nhi), ctypes.byref(nlo),
                                        ctypes.byref(dhi), ctypes.byref(dlo), None, None)
        self.assertEqual(rc_ov, -4)

    def test_06_p4_sparse_moe_and_dense_parity(self):
        for d in (32, 64):
            x, wg, wu, wd, hs, yd, ys = bench.make_p4_buffers(d, seed=25504)
            cd, cs = ctypes.c_uint64(0), ctypes.c_uint64(0)
            e0, e1 = ctypes.c_int32(-1), ctypes.c_int32(-1)
            self.assertEqual(self.lib.si_p4_dense_ffn_avx2(x, wu, wd, hs, yd, d, ctypes.byref(cd)), bench.SI_OK)
            self.assertEqual(
                self.lib.si_p4_sparse_moe_avx2(x, wg, wu, wd, hs, ys, d, ctypes.byref(e0), ctypes.byref(e1), ctypes.byref(cs)),
                bench.SI_OK,
            )
            y_dp, y_sp, pe0, pe1 = bench.py_p4_reference(x, wg, wu, wd, d)
            self.assertEqual(pe0, e0.value)
            self.assertEqual(pe1, e1.value)
            self.assertNotEqual(e0.value, e1.value)
            err_d = max(abs(y_dp[i] - yd[i]) for i in range(d))
            err_s = max(abs(y_sp[i] - ys[i]) for i in range(d))
            self.assertLessEqual(err_d, 1e-4)
            self.assertLessEqual(err_s, 1e-4)

    def test_07_p5_solg_rk4_parity_le_1e12(self):
        dt, alpha, beta, gamma = 0.01, 0.4, 0.25, 0.5
        for N in (64, 256, 1024):
            u0, g0, invL, I_in = bench.make_p5_inputs(N)
            py_u, py_g = bench.py_p5_solg_rk4(u0, g0, invL, I_in, 100, dt, alpha, beta, gamma)
            us = (ctypes.c_double * N)(*u0)
            gs = (ctypes.c_double * N)(*g0)
            ua = (ctypes.c_double * N)(*u0)
            ga = (ctypes.c_double * N)(*g0)
            il = (ctypes.c_double * N)(*invL)
            ii = (ctypes.c_double * N)(*I_in)
            es, ea = ctypes.c_double(0.0), ctypes.c_double(0.0)
            cs, ca = ctypes.c_uint64(0), ctypes.c_uint64(0)
            self.assertEqual(
                self.lib.si_p5_solg_rk4_scalar(us, gs, il, ii, N, 100, dt, alpha, beta, gamma, ctypes.byref(es), ctypes.byref(cs)),
                bench.SI_OK,
            )
            self.assertEqual(
                self.lib.si_p5_solg_rk4_avx2(ua, ga, il, ii, N, 100, dt, alpha, beta, gamma, ctypes.byref(ea), ctypes.byref(ca)),
                bench.SI_OK,
            )
            err_py = max(max(abs(py_u[i] - ua[i]), abs(py_g[i] - ga[i])) for i in range(N))
            err_sc = max(max(abs(us[i] - ua[i]), abs(gs[i] - ga[i])) for i in range(N))
            self.assertLessEqual(err_py, 1e-12)
            self.assertLessEqual(err_sc, 1e-12)

    def test_08_r5_controls_live_and_verdict(self):
        # Verdict R5-A/B/C checks
        r5_verdict = self.verdict["r5_controls"]
        self.assertTrue(r5_verdict["R5_A_1bit_perturbation"]["passed"])
        self.assertTrue(r5_verdict["R5_B_cold_vs_warm_cache"]["passed"])
        self.assertTrue(r5_verdict["R5_C_roofline_sanity"]["passed_r5c_ge_0_85"])
        self.assertTrue(r5_verdict["R5_C_roofline_sanity"]["passed_kg4_ge_1_0"])
        self.assertGreaterEqual(r5_verdict["R5_C_roofline_sanity"]["rows_checked"], 30)
        self.assertGreaterEqual(r5_verdict["R5_C_roofline_sanity"]["min_eta_hw"], 1.0)

        # Live R5-A: 1-bit input perturbation on all 5 real C11 primitives
        c0, c1 = ctypes.c_uint64(0), ctypes.c_uint64(0)
        # P1
        W1, x1 = bench.make_p1_inputs(256, 336)
        W1_c = (ctypes.c_int8 * (256 * 336))(*W1)
        x1_c = (ctypes.c_int8 * 336)(*x1)
        y1_c = (ctypes.c_int32 * 256)()
        self.assertEqual(self.lib.si_p1_matvec_avx2(W1_c, x1_c, y1_c, 256, 336, ctypes.byref(c0)), bench.SI_OK)
        x1_c[0] = ctypes.c_int8((x1_c[0] & 0xFF) ^ 1)
        self.assertEqual(self.lib.si_p1_matvec_avx2(W1_c, x1_c, y1_c, 256, 336, ctypes.byref(c1)), bench.SI_OK)
        self.assertNotEqual(c0.value, c1.value)
        # P2
        vb, v0, v1, v2, n0, n1, n2 = bench.make_p2_inputs(16, 1024, 128, 0x5A3C)
        vb_c = (ctypes.c_uint64 * (16 * 1024))(*vb)
        v0_c, v1_c, v2_c = (ctypes.c_int32 * 128)(*v0), (ctypes.c_int32 * 128)(*v1), (ctypes.c_int32 * 128)(*v2)
        n0_c, n1_c, n2_c = (ctypes.c_uint64 * 128)(*n0), (ctypes.c_uint64 * 128)(*n1), (ctypes.c_uint64 * 128)(*n2)
        os_c = (ctypes.c_uint64 * 1024)()
        sc = ctypes.c_uint64(0)
        self.assertEqual(self.lib.si_p2_3sat_avx2(vb_c, 16, 1024, v0_c, v1_c, v2_c, n0_c, n1_c, n2_c, 128, os_c, ctypes.byref(sc), ctypes.byref(c0)), bench.SI_OK)
        idx_f = v0[0] * 1024 + (0x5A3C // 64)
        vb_c[idx_f] = ctypes.c_uint64(vb_c[idx_f] ^ (1 << (0x5A3C % 64)))
        self.assertEqual(self.lib.si_p2_3sat_avx2(vb_c, 16, 1024, v0_c, v1_c, v2_c, n0_c, n1_c, n2_c, 128, os_c, ctypes.byref(sc), ctypes.byref(c1)), bench.SI_OK)
        self.assertNotEqual(c0.value, c1.value)
        # P3
        an, ad, bn, bd = bench.make_p3_inputs(1, 32)
        an_c, ad_c, bn_c, bd_c = (ctypes.c_int64 * 32)(*an), (ctypes.c_int64 * 32)(*ad), (ctypes.c_int64 * 32)(*bn), (ctypes.c_int64 * 32)(*bd)
        nhi, dhi, nlo, dlo = ctypes.c_int64(0), ctypes.c_int64(0), ctypes.c_uint64(0), ctypes.c_uint64(0)
        self.assertEqual(self.lib.si_p3_qdot_one(an_c, ad_c, bn_c, bd_c, 32, ctypes.byref(nhi), ctypes.byref(nlo), ctypes.byref(dhi), ctypes.byref(dlo), None, ctypes.byref(c0)), bench.SI_OK)
        nz_i = next(i for i in range(32) if bn[i] != 0)
        an_c[nz_i] = ctypes.c_int64(an_c[nz_i] ^ 1)
        self.assertEqual(self.lib.si_p3_qdot_one(an_c, ad_c, bn_c, bd_c, 32, ctypes.byref(nhi), ctypes.byref(nlo), ctypes.byref(dhi), ctypes.byref(dlo), None, ctypes.byref(c1)), bench.SI_OK)
        self.assertNotEqual(c0.value, c1.value)
        # P4
        x4, wg4, wu4, wd4, hs4, yd4, ys4 = bench.make_p4_buffers(32)
        e0, e1 = ctypes.c_int32(-1), ctypes.c_int32(-1)
        self.assertEqual(self.lib.si_p4_sparse_moe_avx2(x4, wg4, wu4, wd4, hs4, ys4, 32, ctypes.byref(e0), ctypes.byref(e1), ctypes.byref(c0)), bench.SI_OK)
        fbits = struct.unpack("<I", struct.pack("<f", x4[0]))[0] ^ 1
        x4[0] = struct.unpack("<f", struct.pack("<I", fbits))[0]
        self.assertEqual(self.lib.si_p4_sparse_moe_avx2(x4, wg4, wu4, wd4, hs4, ys4, 32, ctypes.byref(e0), ctypes.byref(e1), ctypes.byref(c1)), bench.SI_OK)
        self.assertNotEqual(c0.value, c1.value)
        # P5
        u5, g5, il5, ii5 = bench.make_p5_inputs(64)
        u5a, g5a = (ctypes.c_double * 64)(*u5), (ctypes.c_double * 64)(*g5)
        u5b, g5b = (ctypes.c_double * 64)(*u5), (ctypes.c_double * 64)(*g5)
        il5_c, ii5_c = (ctypes.c_double * 64)(*il5), (ctypes.c_double * 64)(*ii5)
        ens = ctypes.c_double(0.0)
        self.assertEqual(self.lib.si_p5_solg_rk4_avx2(u5a, g5a, il5_c, ii5_c, 64, 20, 0.01, 0.4, 0.25, 0.5, ctypes.byref(ens), ctypes.byref(c0)), bench.SI_OK)
        dbits = struct.unpack("<Q", struct.pack("<d", u5b[1]))[0] ^ (1 << 4)
        u5b[1] = struct.unpack("<d", struct.pack("<Q", dbits))[0]
        self.assertEqual(self.lib.si_p5_solg_rk4_avx2(u5b, g5b, il5_c, ii5_c, 64, 20, 0.01, 0.4, 0.25, 0.5, ctypes.byref(ens), ctypes.byref(c1)), bench.SI_OK)
        self.assertNotEqual(c0.value, c1.value)

        # Live R5-B spot check (9 trials)
        M_c, K_c = 768, 860
        W_py, x_py = bench.make_p1_inputs(M_c, K_c, seed=25599)
        W_b = (ctypes.c_int8 * (M_c * K_c))(*W_py)
        x_b = (ctypes.c_int8 * K_c)(*x_py)
        y_b = (ctypes.c_int32 * M_c)()
        ens = ctypes.c_double(0.0)
        c0 = ctypes.c_uint64(0)
        warm, cold = [], []
        for _ in range(9):
            self.assertEqual(self.lib.si_p1_bench(W_b, x_b, y_b, M_c, K_c, 1, 2, ctypes.byref(ens), ctypes.byref(c0)), bench.SI_OK)
            self.assertEqual(self.lib.si_p1_bench(W_b, x_b, y_b, M_c, K_c, 1, 1, ctypes.byref(ens), ctypes.byref(c0)), bench.SI_OK)
            warm.append(ens.value)
            self.assertEqual(self.lib.si_flush_cache_bytes(64 * 1024 * 1024, ctypes.byref(c0)), bench.SI_OK)
            self.assertEqual(self.lib.si_p1_bench(W_b, x_b, y_b, M_c, K_c, 1, 1, ctypes.byref(ens), ctypes.byref(c0)), bench.SI_OK)
            cold.append(ens.value)
        self.assertGreater(statistics.median(cold), statistics.median(warm))

    def test_09_verdict_schema_finite_and_honest_rapl(self):
        v = self.verdict
        self.assertEqual(v["schema"], "aletheia.s255_q124_stage1.v1")
        self.assertEqual(v["track"], "S255")
        self.assertEqual(v["experiment"], "EXP-Q124")
        self.assertEqual(v["novelty_tag"], "N0")
        self.assertEqual(v["verdict"], "STAGE1_PASS")
        bad_floats = walk_check_finite(v)
        self.assertEqual(bad_floats, [], msg="non-finite values in verdict: " + str(bad_floats))
        kg = v["kill_gates"]
        self.assertGreater(len(kg), 0)
        self.assertTrue(all(val is True for val in kg.values()))
        rapl = v["host_telemetry"]["rapl"]
        if rapl["status"] == "RAPL_UNAVAILABLE":
            self.assertEqual(rapl["energy_j_per_op_policy"], "NULL_RAPL")
            for s in v["primitives"]["P1_int8_matvec"]["fleet_shapes"]:
                for row in s["implementations"].values():
                    self.assertEqual(row["j_per_op"], "NULL_RAPL")

    def test_10_hygiene_zero_elf_zero_pyc_zero_home_leak(self):
        home_dir = os.path.expanduser("~")
        elf_files = []
        pyc_files = []
        crlf_files = []
        home_leaks = []
        for root, dirs, files in os.walk(TRACK_DIR):
            for dname in dirs:
                if dname == "__pycache__":
                    pyc_files.append(os.path.join(root, dname))
            for fname in files:
                fpath = os.path.join(root, fname)
                low = fname.lower()
                if low.endswith(".pyc") or low.endswith(".pyo"):
                    pyc_files.append(fpath)
                with open(fpath, "rb") as f:
                    raw = f.read()
                if raw.startswith(b"\x7fELF"):
                    elf_files.append(fpath)
                if low.endswith((".c", ".h", ".py", ".json", ".md")):
                    if b"\r" in raw:
                        crlf_files.append(fpath)
                    if home_dir.encode("utf-8") in raw:
                        home_leaks.append(fname)
        self.assertEqual(elf_files, [], msg="ELF files found in expedition track")
        self.assertEqual(pyc_files, [], msg="pyc/pycache found in expedition track")
        self.assertEqual(crlf_files, [], msg="CRLF line endings found")
        self.assertEqual(home_leaks, [], msg="raw home path leak found in: " + str(home_leaks))

    def test_11_sha256sums_verified(self):
        self.assertTrue(os.path.isfile(bench.SHA256SUMS_PATH))
        proc = subprocess.run(
            ["sha256sum", "-c", "SHA256SUMS"],
            cwd=bench.RELEASE_DIR,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg="sha256sum -c failed: " + proc.stdout + proc.stderr)
        verdict_hashes = self.verdict["release_artifacts"]["sha256"]
        self.assertEqual(set(verdict_hashes.keys()), {"libsilicon_impedance.so", "silicon_impedance_san"})
        for fname, expected in verdict_hashes.items():
            fpath = os.path.join(bench.RELEASE_DIR, fname)
            h = hashlib.sha256()
            with open(fpath, "rb") as f:
                h.update(f.read())
            self.assertEqual(h.hexdigest(), expected)


if __name__ == "__main__":
    unittest.main(verbosity=2)
