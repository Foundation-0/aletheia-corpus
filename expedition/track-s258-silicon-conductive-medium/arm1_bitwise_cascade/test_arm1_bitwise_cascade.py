#!/usr/bin/env python3
"""
test_arm1_bitwise_cascade.py — Track S258 / EXP-Q126 Arm 1 Verification Suite.

Strict unittest (zero bare asserts, zero raw home-path literals, zero torch/numpy
dependency, 3x -I parity compliant under -I -B, -I -O -B, -I -B -W error).
"""

from __future__ import annotations

import ast
import copy
import ctypes
import hashlib
import json
import math
import os
import statistics
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import exact_q_cascade_oracle as eq
import run_arm1_bitwise_cascade as runner


def _reject_dup_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("Duplicate JSON key detected: " + str(k))
        out[k] = v
    return out


def _strict_json_load(path: Path) -> dict[str, object]:
    raw = path.read_bytes()
    if b"\r" in raw:
        raise ValueError("CRLF line ending in " + path.name)
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=_reject_dup_keys)
    if not isinstance(obj, dict):
        raise TypeError("Expected top-level JSON object in " + path.name)
    return obj


def _strict_json_eq(a: object, b: object, path: str = "root") -> tuple[bool, str]:
    if type(a) is not type(b):
        return False, f"{path}: type mismatch {type(a).__name__} vs {type(b).__name__}"
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False, f"{path}: key mismatch {sorted(a.keys())} vs {sorted(b.keys())}"
        for k in sorted(a.keys()):
            ok, msg = _strict_json_eq(a[k], b[k], path + "." + str(k))
            if not ok:
                return False, msg
        return True, ""
    if isinstance(a, list):
        if len(a) != len(b):
            return False, f"{path}: len mismatch {len(a)} vs {len(b)}"
        for idx, (x, y) in enumerate(zip(a, b)):
            ok, msg = _strict_json_eq(x, y, f"{path}[{idx}]")
            if not ok:
                return False, msg
        return True, ""
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False, f"{path}: non-finite float"
        if a != b:
            return False, f"{path}: float mismatch {a!r} vs {b!r}"
        return True, ""
    if a != b:
        return False, f"{path}: value mismatch {a!r} vs {b!r}"
    return True, ""


def _splitmix64(x: int) -> int:
    mask = (1 << 64) - 1
    x = (x + 0x9E3779B97F4A7C15) & mask
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & mask
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & mask
    return (x ^ (x >> 31)) & mask


class TestArm1BitwiseCascade(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lib = runner.load_lib()
        cls.results = _strict_json_load(runner.RESULTS_PATH)
        cls.verdict = _strict_json_load(runner.VERDICT_PATH)

    def test_01_exact_q_oracle_and_zero_float_zero_bare_assert_ast(self) -> None:
        res = eq.run_all_exact_q_checks()
        self.assertIs(res["all_passed"], True)
        self.assertIs(res["zero_floats_exact_q"], True)
        self.assertIs(res["series_parallel_variance_dilution"]["passed"], True)
        self.assertIs(res["silicon_impedance_ladder"]["passed"], True)
        self.assertIs(res["bitpacking_and_lut_equivalence"]["passed"], True)

        # AST audit on exact_q_cascade_oracle.py: ZERO floats, ZERO '/', ZERO banned imports
        oracle_src = (TRACK_DIR / "exact_q_cascade_oracle.py").read_text(encoding="utf-8")
        oracle_tree = ast.parse(oracle_src)
        banned_imports = {"math", "json", "numpy", "torch", "scipy", "random", "ctypes", "subprocess"}
        for node in ast.walk(oracle_tree):
            self.assertNotIsInstance(node, ast.Assert, msg="Bare assert in exact_q_cascade_oracle.py")
            self.assertNotIsInstance(node, ast.Div, msg="Float division '/' in exact_q_cascade_oracle.py")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, msg="Float constant in exact_q_cascade_oracle.py")
                self.assertNotIsInstance(node.value, complex, msg="Complex constant in exact_q_cascade_oracle.py")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn(alias.name.split(".")[0], banned_imports)
            if isinstance(node, ast.ImportFrom) and node.module is not None:
                self.assertNotIn(node.module.split(".")[0], banned_imports)
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", msg="float builtin referenced in exact_q_cascade_oracle.py")

        # Zero bare asserts across ALL python files in Arm 1 directory
        for py_path in sorted(TRACK_DIR.glob("*.py")):
            tree = ast.parse(py_path.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg="Bare assert found in " + py_path.name)

    def test_02_asan_ubsan_rc0_stderr_empty(self) -> None:
        self.assertTrue(runner.SAN_PATH.is_file(), msg="Sanitizer binary missing")
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1:abort_on_error=1"
        env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
        proc = subprocess.run(
            [str(runner.SAN_PATH)],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg="ASan/UBSan rc != 0: " + proc.stderr)
        self.assertEqual(proc.stderr, "", msg="ASan/UBSan stderr non-empty: " + proc.stderr)
        self.assertIn("BC_STANDALONE_SAN_PASS", proc.stdout)

    def test_03_avx2_scalar_python_bit_exact_parity_and_isa_sentinels(self) -> None:
        feat = runner.BcCpuFeatures()
        self.assertEqual(self.lib.bc_get_cpu_features(ctypes.byref(feat)), runner.BC_OK)
        self.assertTrue(bool(feat.has_avx2))
        self.assertTrue(bool(feat.has_fma))

        # 1. 1-bit XNOR bit-exact parity + lossless round-trip + 1-bit sensitivity
        rng = 0x258000A1
        for m_rows, k_cols in ((64, 64), (37, 192), (3, 256), (64, 384)):
            w_signs = []
            for _ in range(m_rows * k_cols):
                rng = _splitmix64(rng)
                w_signs.append(1 if (rng & 1) else -1)
            x_signs = []
            for _ in range(k_cols):
                rng = _splitmix64(rng)
                x_signs.append(1 if (rng & 1) else -1)
            py_y = [sum(w_signs[r * k_cols + c] * x_signs[c] for c in range(k_cols)) for r in range(m_rows)]

            c_ws = (ctypes.c_int8 * (m_rows * k_cols))(*w_signs)
            c_rt = (ctypes.c_int8 * (m_rows * k_cols))()
            c_xs = (ctypes.c_int8 * k_cols)(*x_signs)
            c_wp = (ctypes.c_uint64 * (m_rows * (k_cols // 64)))()
            c_xp = (ctypes.c_uint64 * (k_cols // 64))()
            ys = (ctypes.c_int32 * m_rows)()
            ya = (ctypes.c_int32 * m_rows)()
            cs, ca, ca_flip = ctypes.c_uint64(0), ctypes.c_uint64(0), ctypes.c_uint64(0)

            self.assertEqual(self.lib.bc_pack_1bit(c_ws, m_rows, k_cols, c_wp), runner.BC_OK)
            self.assertEqual(self.lib.bc_unpack_1bit(c_wp, m_rows, k_cols, c_rt), runner.BC_OK)
            self.assertEqual([c_rt[i] for i in range(m_rows * k_cols)], w_signs)
            self.assertEqual(self.lib.bc_pack_1bit(c_xs, 1, k_cols, c_xp), runner.BC_OK)

            self.assertEqual(self.lib.bc_xnor_matvec_scalar(c_wp, c_xp, ys, m_rows, k_cols, ctypes.byref(cs)), runner.BC_OK)
            self.assertEqual(self.lib.bc_xnor_matvec_avx2(c_wp, c_xp, ya, m_rows, k_cols, ctypes.byref(ca)), runner.BC_OK)
            self.assertEqual(cs.value, ca.value)
            self.assertEqual(max(abs(ys[i] - ya[i]) for i in range(m_rows)), 0)
            self.assertEqual(max(abs(py_y[i] - ya[i]) for i in range(m_rows)), 0)

            # 1-bit input perturbation sensitivity
            c_xp[0] = ctypes.c_uint64(c_xp[0] ^ 1)
            self.assertEqual(self.lib.bc_xnor_matvec_avx2(c_wp, c_xp, ya, m_rows, k_cols, ctypes.byref(ca_flip)), runner.BC_OK)
            self.assertNotEqual(ca.value, ca_flip.value)

        # 2. 2-bit vpshufb LUT bit-exact parity across BOTH codebooks (symmetric 2-bit & ternary)
        for cb_list in ([-3, -1, 1, 3], [-1, 0, 1, 0]):
            c_cb = (ctypes.c_int8 * 4)(*cb_list)
            for m_rows, k_cols in ((32, 64), (67, 132), (3, 384)):
                codes = []
                for _ in range(m_rows * k_cols):
                    rng = _splitmix64(rng)
                    codes.append(rng & 3)
                xv = []
                for _ in range(k_cols):
                    rng = _splitmix64(rng)
                    xv.append((rng % 255) - 127)
                py_y = [sum(cb_list[codes[r * k_cols + c]] * xv[c] for c in range(k_cols)) for r in range(m_rows)]

                c_codes = (ctypes.c_uint8 * (m_rows * k_cols))(*codes)
                c_rt = (ctypes.c_uint8 * (m_rows * k_cols))()
                c_pack = (ctypes.c_uint8 * (m_rows * (k_cols // 4)))()
                c_x = (ctypes.c_int8 * k_cols)(*xv)
                ys = (ctypes.c_int32 * m_rows)()
                ya = (ctypes.c_int32 * m_rows)()
                cs, ca, ca_flip = ctypes.c_uint64(0), ctypes.c_uint64(0), ctypes.c_uint64(0)

                self.assertEqual(self.lib.bc_pack_2bit_tiles(c_codes, m_rows, k_cols, c_pack), runner.BC_OK)
                self.assertEqual(self.lib.bc_unpack_2bit_tiles(c_pack, m_rows, k_cols, c_rt), runner.BC_OK)
                self.assertEqual([c_rt[i] for i in range(m_rows * k_cols)], codes)

                self.assertEqual(self.lib.bc_lut2_matvec_scalar(c_pack, c_x, c_cb, ys, m_rows, k_cols, ctypes.byref(cs)), runner.BC_OK)
                self.assertEqual(self.lib.bc_lut2_matvec_avx2(c_pack, c_x, c_cb, ya, m_rows, k_cols, ctypes.byref(ca)), runner.BC_OK)
                self.assertEqual(cs.value, ca.value)
                self.assertEqual(max(abs(ys[i] - ya[i]) for i in range(m_rows)), 0)
                self.assertEqual(max(abs(py_y[i] - ya[i]) for i in range(m_rows)), 0)

                c_x[0] = ctypes.c_int8((c_x[0] & 0xFF) ^ 1)
                self.assertEqual(self.lib.bc_lut2_matvec_avx2(c_pack, c_x, c_cb, ya, m_rows, k_cols, ctypes.byref(ca_flip)), runner.BC_OK)
                self.assertNotEqual(ca.value, ca_flip.value)

        # 3. INT8 baseline bit-exact parity
        for m_rows, k_cols in ((37, 131), (64, 256), (3, 384)):
            wv = []
            for _ in range(m_rows * k_cols):
                rng = _splitmix64(rng)
                wv.append((rng % 255) - 127)
            xv = []
            for _ in range(k_cols):
                rng = _splitmix64(rng)
                xv.append((rng % 255) - 127)
            py_y = [sum(wv[r * k_cols + c] * xv[c] for c in range(k_cols)) for r in range(m_rows)]
            c_w = (ctypes.c_int8 * (m_rows * k_cols))(*wv)
            c_x = (ctypes.c_int8 * k_cols)(*xv)
            ys = (ctypes.c_int32 * m_rows)()
            ya = (ctypes.c_int32 * m_rows)()
            cs, ca = ctypes.c_uint64(0), ctypes.c_uint64(0)
            self.assertEqual(self.lib.bc_int8_matvec_scalar(c_w, c_x, ys, m_rows, k_cols, ctypes.byref(cs)), runner.BC_OK)
            self.assertEqual(self.lib.bc_int8_matvec_avx2(c_w, c_x, ya, m_rows, k_cols, ctypes.byref(ca)), runner.BC_OK)
            self.assertEqual(cs.value, ca.value)
            self.assertEqual(max(abs(ys[i] - ya[i]) for i in range(m_rows)), 0)
            self.assertEqual(max(abs(py_y[i] - ya[i]) for i in range(m_rows)), 0)

        # 4. Runtime -1 ISA sentinel verification
        self.lib.bc_set_force_disable_isa(1)
        try:
            w1 = (ctypes.c_uint64 * 1)(0xAAAAAAAAAAAAAAAA)
            x1 = (ctypes.c_uint64 * 1)(0x5555555555555555)
            w2 = (ctypes.c_uint8 * 1)(0x1B)
            x8 = (ctypes.c_int8 * 4)(1, -1, 2, -2)
            cb = (ctypes.c_int8 * 4)(-3, -1, 1, 3)
            w8 = (ctypes.c_int8 * 4)(1, 2, 3, 4)
            y1 = (ctypes.c_int32 * 1)()
            chk = ctypes.c_uint64(0)
            self.assertEqual(self.lib.bc_xnor_matvec_avx2(w1, x1, y1, 1, 64, ctypes.byref(chk)), runner.BC_ERR_NO_ISA)
            self.assertEqual(self.lib.bc_lut2_matvec_avx2(w2, x8, cb, y1, 1, 4, ctypes.byref(chk)), runner.BC_ERR_NO_ISA)
            self.assertEqual(self.lib.bc_int8_matvec_avx2(w8, x8, y1, 1, 4, ctypes.byref(chk)), runner.BC_ERR_NO_ISA)
        finally:
            self.lib.bc_set_force_disable_isa(0)

    def test_04_verdict_rederivation_r5_controls_and_schema(self) -> None:
        self.assertEqual(runner.check_finite_tree(self.results), [])
        self.assertEqual(runner.check_finite_tree(self.verdict), [])
        self.assertEqual(self.results["schema"], "aletheia.s258_arm1_results.v1")
        self.assertEqual(self.verdict["schema"], "aletheia.s258_arm1_verdict.v1")
        self.assertEqual(len(self.results["per_seed"]), 3)
        self.assertEqual([s["seed"] for s in self.results["per_seed"]], [42, 137, 2026])

        # Strictly re-derive ARM1_VERDICT.json from ARM1_RESULTS.json (zero hardcoded booleans!)
        rederived = runner.derive_arm1_verdict(self.results)
        ok, msg = _strict_json_eq(rederived, self.verdict)
        self.assertTrue(ok, msg="Rederived verdict mismatch: " + msg)

        # Verify all 9 kill gates & honest 3-state KG_6 semantics (PASS / PARTIAL / FAIL)
        kg = self.verdict["kill_gates"]
        kgs = self.verdict["kill_gate_statuses"]
        self.assertEqual(len(kg), 9)
        self.assertEqual(set(kg.keys()), set(kgs.keys()))
        for gname, gval in kg.items():
            self.assertIs(type(gval), bool, msg="Non-bool gate: " + gname)
            if gname != "KG_6_active_cascade_beats_b0_speed_and_r5_random":
                self.assertIs(gval, True, msg="Non-KG6 kill gate failed: " + gname)
                self.assertEqual(kgs[gname], "PASS")
        kg6_st = kgs["KG_6_active_cascade_beats_b0_speed_and_r5_random"]
        self.assertIn(kg6_st, ("PASS", "PARTIAL", "FAIL"))
        if kg6_st == "PASS":
            self.assertEqual(self.verdict["verdict"], "ARM1_PASS")
            self.assertIs(self.verdict["overall_pass"], True)
            self.assertIs(kg["KG_6_active_cascade_beats_b0_speed_and_r5_random"], True)
        elif kg6_st == "PARTIAL":
            self.assertEqual(self.verdict["verdict"], "ARM1_PARTIAL")
            self.assertIs(self.verdict["overall_pass"], False)
            self.assertIs(kg["KG_6_active_cascade_beats_b0_speed_and_r5_random"], False)
        else:
            self.assertEqual(self.verdict["verdict"], "ARM1_FAIL")
            self.assertIs(self.verdict["overall_pass"], False)
            self.assertIs(kg["KG_6_active_cascade_beats_b0_speed_and_r5_random"], False)

        # Verify strictly train_cal/val routing selection (zero test leakage) matches deployed C11 metric
        vsel = self.results["val_routing_selection"]
        self.assertEqual(vsel["val_test_index_overlap"], 0)
        self.assertIs(vsel["val_disjoint_from_test"], True)
        self.assertEqual(vsel["selected_metric"], vsel["deployed_c11_metric"])

        # Verify computed dataset calibration disjointness (zero hardcoded booleans)
        data = self.results["dataset_hygiene"]
        self.assertIs(data["train_only_calibration"], True)
        self.assertEqual(data["cal_test_index_overlap"], 0)
        self.assertEqual(data["cal_val_index_overlap"], 0)
        self.assertEqual(data["cal_fit_index_overlap"], 0)
        self.assertGreater(data["n_train_cal"], 0)

        # Verify all 3 kernel round-trip errors are explicitly 0
        for kname in ("int8", "lut2_2bit", "xnor_1bit"):
            kd = self.results["kernel_verification"]["kernels"][kname]
            self.assertEqual(kd["max_roundtrip_err"], 0, msg="Non-zero roundtrip err for " + kname)
            self.assertIs(kd["roundtrip_exact"], True)

        # Verify full net-level PyTorch/QSim <-> C11 parity across INT8, LUT2, and XNOR1
        pt_par = self.results["pytorch_c11_parity"]
        for pkey in ("B0_uniform_int8_int8", "M_sp_bitwise_lut2", "Tier0_L1d_xnor1"):
            self.assertIn(pkey, pt_par)
            self.assertLess(float(pt_par[pkey]["max_abs_logit_diff_vs_qsim"]), 1e-3, msg="QSim diff too high: " + pkey)
            self.assertGreaterEqual(float(pt_par[pkey]["label_agreement_vs_qsim"]), 0.99, msg="QSim label agree low: " + pkey)

        # Verify all 3 mandatory R5 falsification controls in recorded data (including M=32 random perms/seed)
        r5 = self.results["r5_controls"]
        agg = self.results["aggregate_3seed"]
        self.assertGreaterEqual(
            agg["M_sp_bitwise"]["test_macro_f1_mean"] - r5["R5_spine_1bit_collapse"]["test_macro_f1_mean"],
            0.10,
        )
        self.assertEqual(r5["R5_random_cascade_exit"]["n_perms_per_seed"], runner.R5_RANDOM_PERMS)
        self.assertEqual(runner.R5_RANDOM_PERMS, 32)
        for sd in self.results["per_seed"]:
            sr = sd["R5_random_cascade_exit"]
            self.assertEqual(sr["n_perms"], 32)
            self.assertIn("delta_f1_cas_minus_rand_mean", sr)
            self.assertIn("delta_acc_cas_minus_rand_mean", sr)
            self.assertIn("delta_nll_cas_minus_rand_mean", sr)
            self.assertIn("f1_win_rate", sr)
            self.assertIn("acc_win_rate", sr)
            self.assertIn("nll_win_rate", sr)
        self.assertGreater(r5["R5_cold_cache_flush"]["Tier0_L1d_core"]["cold_over_warm_ratio"], 1.50)
        self.assertGreater(r5["R5_cold_cache_flush"]["M_sp_bitwise"]["cold_over_warm_ratio"], 1.50)

        # Live R5 cold-vs-warm micro-spot-check (7 trials on a 2048x384 INT8 matrix) + invalid flush size sentinel
        m_c, k_c = 2048, 384
        w_c = (ctypes.c_int8 * (m_c * k_c))(*([7] * (m_c * k_c)))
        x_c = (ctypes.c_int8 * k_c)(*([3] * k_c))
        y_c = (ctypes.c_int32 * m_c)()
        ens = ctypes.c_double(0.0)
        chk = ctypes.c_uint64(0)
        self.assertEqual(self.lib.bc_flush_cache_bytes(16, ctypes.byref(chk)), runner.BC_ERR_INVALID)
        warm, cold = [], []
        for _ in range(7):
            self.assertEqual(self.lib.bc_int8_bench(w_c, x_c, y_c, m_c, k_c, 1, 2, ctypes.byref(ens), ctypes.byref(chk)), runner.BC_OK)
            self.assertEqual(self.lib.bc_int8_bench(w_c, x_c, y_c, m_c, k_c, 1, 1, ctypes.byref(ens), ctypes.byref(chk)), runner.BC_OK)
            warm.append(ens.value)
            self.assertEqual(self.lib.bc_flush_cache_bytes(64 * 1024 * 1024, ctypes.byref(chk)), runner.BC_OK)
            self.assertEqual(self.lib.bc_int8_bench(w_c, x_c, y_c, m_c, k_c, 1, 1, ctypes.byref(ens), ctypes.byref(chk)), runner.BC_OK)
            cold.append(ens.value)
        self.assertGreater(statistics.median(cold), statistics.median(warm))

    def test_05_report_exact_programmatic_parity(self) -> None:
        self.assertTrue(runner.REPORT_PATH.is_file())
        disk_md = runner.REPORT_PATH.read_text(encoding="utf-8")
        expected_md = runner.render_arm1_report(self.results, self.verdict)
        self.assertEqual(disk_md, expected_md, msg="ARM1_REPORT.md drifted from programmatic render")

    def test_06_hygiene_and_sha256sums_verified(self) -> None:
        home_bytes = os.path.expanduser("~").encode("utf-8")
        bad_exts = (".pyc", ".pyo", ".so", ".npy", ".npz", ".pt", ".pth", ".bin", ".safetensors")
        elf_files: list[str] = []
        bad_files: list[str] = []
        crlf_files: list[str] = []
        home_leaks: list[str] = []

        for root, dirs, files in os.walk(str(TRACK_DIR), followlinks=False):
            for dname in dirs:
                if dname == "__pycache__":
                    bad_files.append(os.path.join(root, dname))
            for fname in files:
                fpath = os.path.join(root, fname)
                low = fname.lower()
                if low.endswith(bad_exts):
                    bad_files.append(fpath)
                raw = Path(fpath).read_bytes()
                if raw.startswith(b"\x7fELF"):
                    elf_files.append(fpath)
                if low.endswith((".c", ".h", ".py", ".json", ".md")):
                    if b"\r" in raw:
                        crlf_files.append(fname)
                    if home_bytes in raw:
                        home_leaks.append(fname)

        self.assertEqual(elf_files, [], msg="ELF found in expedition track: " + str(elf_files))
        self.assertEqual(bad_files, [], msg="Forbidden cache/weight/binary in track: " + str(bad_files))
        self.assertEqual(crlf_files, [], msg="CRLF found: " + str(crlf_files))
        self.assertEqual(home_leaks, [], msg="Raw home path leak found: " + str(home_leaks))

        # Verify release SHA256SUMS & verdict digest binding
        self.assertTrue(runner.SHA256SUMS_PATH.is_file())
        proc = subprocess.run(
            ["sha256sum", "-c", "SHA256SUMS"],
            cwd=str(runner.RELEASE_DIR),
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg="sha256sum -c failed: " + proc.stdout + proc.stderr)
        v_shas = self.verdict["release_sha256"]
        self.assertEqual(set(v_shas.keys()), {"bitwise_cascade_san", "libbitwise_cascade.so"})
        for fname, expected_hex in v_shas.items():
            self.assertEqual(len(expected_hex), 64)
            actual_hex = runner.sha256_file(runner.RELEASE_DIR / fname)
            self.assertEqual(actual_hex, expected_hex)

    def test_07_oracle_runtime_branch_scale_exact_parity(self) -> None:
        # Shared exact integer constants match identically between oracle and runtime
        self.assertEqual(eq.BRANCH_GAIN_NUM, runner.BRANCH_GAIN_NUM)
        self.assertEqual(eq.BRANCH_GAIN_DEN, runner.BRANCH_GAIN_DEN)
        self.assertEqual(eq.TIER0_BRANCH_SCALE_NUM, runner.TIER0_BRANCH_SCALE_NUM)
        self.assertEqual(eq.TIER0_BRANCH_SCALE_DEN, runner.TIER0_BRANCH_SCALE_DEN)
        self.assertEqual(eq.FULL_BRANCH_SCALE_NUM, runner.FULL_BRANCH_SCALE_NUM)
        self.assertEqual(eq.FULL_BRANCH_SCALE_DEN, runner.FULL_BRANCH_SCALE_DEN)

        # Exact rational parity for BOTH Tier 0 (B=4) and Full (B=8), including IEEE-754 float32 C struct field
        gain_q = Fraction(eq.BRANCH_GAIN_NUM, eq.BRANCH_GAIN_DEN)
        for spec in (runner.TIER0_SPEC, runner.FULL_SPEC):
            nb = spec["n_branches"]
            ora_q = eq.branch_scale_q(nb)
            run_q = runner.runtime_branch_scale_q(nb)
            self.assertEqual(ora_q, run_q)
            self.assertEqual(ora_q, gain_q * Fraction(1, nb))
            self.assertEqual(Fraction(float(run_q)), ora_q)
            self.assertEqual(Fraction(ctypes.c_float(float(run_q)).value), ora_q)
            r2 = eq.quant_noise_resistance(2)
            self.assertEqual(
                eq.scaled_parallel_variance(r2, nb, ora_q),
                gain_q * gain_q * eq.parallel_resistance([r2] * nb),
            )

        # Recorded experiment artifacts match oracle exact branch_scale across all 3 seeds
        bs_par = self.results["architectures"]["branch_scale_parity"]
        self.assertIs(bs_par["oracle_runtime_exact_parity"], True)
        self.assertIs(bs_par["tier0_c_float_exact_parity"], True)
        self.assertIs(bs_par["full_c_float_exact_parity"], True)
        self.assertIs(bs_par["all_seeds_deployed_match_oracle"], True)
        ora_hyb = self.results["exact_q_oracle"]["series_parallel_variance_dilution"]["hybrid_circuit_variance_q"]
        self.assertEqual(bs_par["full_runtime_branch_scale_q"], ora_hyb["branch_scale_q"])
        self.assertEqual(bs_par["tier0_runtime_branch_scale_q"], ora_hyb["tier0_branch_scale_q"])

    def test_08_kg6_three_state_verdict_never_masks_per_seed_reversal(self) -> None:
        # 1. Synthetic all-3-seed PASS case -> KG_6 == PASS, verdict == ARM1_PASS
        res_pass = copy.deepcopy(self.results)
        res_pass["aggregate_3seed"]["M_active_cascade"]["test_macro_f1_mean"] = 0.4500
        res_pass["r5_controls"]["R5_random_cascade_exit"]["test_macro_f1_mean"] = 0.4300
        res_pass["aggregate_3seed"]["M_active_cascade"]["test_accuracy_mean"] = 0.6000
        res_pass["r5_controls"]["R5_random_cascade_exit"]["test_accuracy_mean"] = 0.5800
        for sd in res_pass["per_seed"]:
            sd["R5_random_cascade_exit"]["delta_f1_cas_minus_rand_mean"] = 0.0200
            sd["R5_random_cascade_exit"]["delta_acc_cas_minus_rand_mean"] = 0.0200
        v_pass = runner.derive_arm1_verdict(res_pass)
        self.assertEqual(v_pass["kill_gate_statuses"]["KG_6_active_cascade_beats_b0_speed_and_r5_random"], "PASS")
        self.assertEqual(v_pass["verdict"], "ARM1_PASS")
        self.assertIs(v_pass["overall_pass"], True)

        # 2. Synthetic per-seed F1 reversal (positive 3-seed mean F1, 3/3 Acc wins, but 1 seed F1 < 0) -> PARTIAL!
        res_part = copy.deepcopy(res_pass)
        res_part["per_seed"][1]["R5_random_cascade_exit"]["delta_f1_cas_minus_rand_mean"] = -0.0020
        v_part = runner.derive_arm1_verdict(res_part)
        self.assertEqual(v_part["kill_gate_statuses"]["KG_6_active_cascade_beats_b0_speed_and_r5_random"], "PARTIAL")
        self.assertIs(v_part["kill_gates"]["KG_6_active_cascade_beats_b0_speed_and_r5_random"], False)
        self.assertEqual(v_part["verdict"], "ARM1_PARTIAL")
        self.assertIs(v_part["overall_pass"], False)

        # 3. Synthetic Acc reversal -> FAIL!
        res_fail = copy.deepcopy(res_pass)
        res_fail["per_seed"][0]["R5_random_cascade_exit"]["delta_acc_cas_minus_rand_mean"] = -0.0050
        v_fail = runner.derive_arm1_verdict(res_fail)
        self.assertEqual(v_fail["kill_gate_statuses"]["KG_6_active_cascade_beats_b0_speed_and_r5_random"], "FAIL")
        self.assertEqual(v_fail["verdict"], "ARM1_FAIL")
        self.assertIs(v_fail["overall_pass"], False)


if __name__ == "__main__":
    unittest.main(verbosity=2)
