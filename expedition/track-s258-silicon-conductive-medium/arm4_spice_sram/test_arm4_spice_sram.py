"""Verification Suite for EXP-Q126 Arm 4 (SkyWater-130 CMOS SOLG + RTX 3080 SRAM Kirchhoff).

Runs cleanly across all 3 isolated Python modes (0 bare asserts):
  python3 -I -B test_arm4_spice_sram.py
  python3 -I -O -B test_arm4_spice_sram.py
  python3 -I -B -W error test_arm4_spice_sram.py
"""
import hashlib
import json
import os
import subprocess
import sys
import unittest

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exact_q_circuit_oracle as q_oracle  # noqa: E402
import run_arm4_spice_sram as runner  # noqa: E402


def _home_dir():
    return os.path.expanduser("~")


def _release_dir():
    return os.path.join(_home_dir(), "hf-releases", "s258-silicon-conductive-medium", "arm4")


def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


class TestArm4SpiceSram(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with open(os.path.join(SCRIPT_DIR, "ARM4_RESULTS.json"), "r", encoding="utf-8") as fh:
            cls.results = json.load(fh)
        with open(os.path.join(SCRIPT_DIR, "ARM4_VERDICT.json"), "r", encoding="utf-8") as fh:
            cls.verdict = json.load(fh)
        with open(os.path.join(SCRIPT_DIR, "ARM4_REPORT.md"), "r", encoding="utf-8") as fh:
            cls.report_md = fh.read()

    def test_01_exact_q_oracle_live_and_zero_float(self):
        live = q_oracle.run_oracle()
        self.assertTrue(live["all_passed"])
        self.assertTrue(live["zero_float_arithmetic"])
        self.assertEqual(len(live["resistor_networks"]), 4)
        for net in live["resistor_networks"]:
            self.assertTrue(net["passed"])
            self.assertTrue(net["kcl_all_zero"])
            self.assertEqual(net["source_sink_residual_q"], "0/1")
            self.assertEqual(net["tellegen_residual_q"], "0/1")
            self.assertTrue(net["r5_thomson_strictly_increases"])
            self.assertNotEqual(net["r5_perturbed_kcl_node1_q"], "0/1")

        rc = live["rc_dissipation"]
        self.assertTrue(rc["passed"])
        self.assertEqual(rc["continuous_identity_residual_q"], "0/1")
        self.assertTrue(rc["be_monotone"])
        self.assertTrue(rc["be_lyapunov_identity_exact_zero"])
        self.assertTrue(rc["fe_cfl_monotone"])
        self.assertTrue(rc["r5_sign_flipped_strictly_positive"])

        mos = live["mosfet_kcl"]
        self.assertTrue(mos["passed"])
        self.assertEqual(mos["inverter_mid_kcl_residual_q"], "0/1")
        self.assertEqual(mos["r5_vdd0_current_q"], "0/1")
        self.assertEqual(mos["r5_vdd0_power_q"], "0/1")

        tr = live["sram_vs_hbm_traffic"]
        self.assertTrue(tr["passed"])
        self.assertEqual(tr["n_cliff_48k_static"], 877)
        self.assertEqual(tr["n_cliff_99k_optin"], 1810)
        self.assertTrue(tr["crosses_48k_cliff"])
        self.assertTrue(tr["crosses_optin_cliff"])
        for row in tr["rows"]:
            self.assertEqual(row["traffic_reduction_vs_fused_q"], "%d/1" % row["T"])

        # Exact parity with stored results JSON
        self.assertEqual(live, self.results["exact_q_oracle"])

    def test_02_spice_netlist_syntax_and_mode_honesty(self):
        sp_path = os.path.join(SCRIPT_DIR, "solg_physarum_sky130.sp")
        live_val = runner.validate_spice_netlist(sp_path)
        self.assertTrue(live_val["syntax_valid"])
        self.assertTrue(live_val["subckt_balanced"])
        self.assertEqual(live_val["unresolved_subckts"], [])
        self.assertEqual(live_val["missing_models"], [])
        self.assertEqual(live_val["invalid_line_count"], 0)
        self.assertEqual(live_val["brace_errors"], 0)
        self.assertEqual(live_val, self.results["part4a_cmos_solg"]["spice_netlist_validation"])

        probe = self.results["part4a_cmos_solg"]["simulator_probe"]
        if not probe["spice_binary_available"]:
            self.assertEqual(
                probe["spice_execution_mode"],
                "SPICE_BINARY_UNAVAILABLE_PHYSICAL_MOSFET_DAE_SIMULATED",
            )

    def test_03_c11_asan_ubsan_clean_live(self):
        san_bin = os.path.join(_release_dir(), "cmos_solg_physics_san")
        self.assertTrue(os.path.isfile(san_bin))
        proc = subprocess.run(
            [san_bin, "--self-test"],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(proc.stderr, "")
        self.assertIn("CMOS_SOLG_SAN_PASS", proc.stdout)
        self.assertTrue(self.results["part4a_cmos_solg"]["sanitizer_verification"]["passed"])

    def test_04_part4a_cmos_physics_and_r5_controls(self):
        dae = self.results["part4a_cmos_solg"]["dae_results"]
        p5 = self.results["part4a_cmos_solg"]["p5_digital_cpu_comparison"]

        self.assertEqual(dae["summary"]["total_planted_runs"], 1200)
        self.assertLess(dae["summary"]["max_kcl_residual_a"], 1.0e-15)

        grid = dae["mismatch_noise_grid"]
        self.assertEqual(len(grid), 20)
        self.assertGreaterEqual(grid["dvth_0.00_ktc_0.0"]["all"]["solve_rate"], 0.95)
        self.assertGreaterEqual(grid["dvth_0.05_ktc_1.0"]["all"]["solve_rate"], 0.95)
        self.assertGreaterEqual(min(c["all"]["solve_rate"] for c in grid.values()), 0.90)

        # R5 controls
        r5 = dae["r5_controls"]
        self.assertEqual(r5["R5_unsat_zero_false_sat"]["dpll_confirmed_unsat"], 10)
        self.assertEqual(r5["R5_unsat_zero_false_sat"]["runs"], 200)
        self.assertEqual(r5["R5_unsat_zero_false_sat"]["false_sat"], 0)
        self.assertEqual(r5["R5_vdd_zero_no_solve"]["runs"], 60)
        self.assertEqual(r5["R5_vdd_zero_no_solve"]["solved_after_t0"], 0)
        self.assertEqual(r5["R5_vdd_zero_no_solve"]["max_energy_pj"], 0.0)
        self.assertEqual(r5["R5_vdd_zero_no_solve"]["max_dv_v"], 0.0)
        self.assertEqual(r5["R5_sign_flipped_anti_dissipative"]["runs"], 60)
        self.assertEqual(r5["R5_sign_flipped_anti_dissipative"]["solved_after_t0"], 0)

        # Physical CMOS vs P5 CPU sanity
        self.assertGreater(p5["cmos_n30_sky130_5pct_1xktc_ns"], 0.0)
        self.assertGreater(p5["cmos_n30_sky130_5pct_1xktc_pj"], 0.0)
        self.assertGreater(p5["speedup_cmos_5pct_vs_cpu_avx2_l1d"], 1000.0)
        self.assertGreater(p5["energy_ratio_cpu_5w_floor_over_cmos_5pct"], 1.0e5)
        self.assertEqual(p5["rapl_policy"], "NULL_RAPL")

    def test_05_part4b_rtx3080_parity_cliff_r5_and_hygiene(self):
        p4b = self.results["part4b_rtx3080_sram"]
        cuda = p4b["cuda_results"]
        cliff = p4b["cliff_analysis"]
        hyg = p4b["post_exit_hygiene"]

        self.assertEqual(p4b["guard_rc"], 0)
        self.assertLess(cuda["gpu_telemetry"]["device_alloc_mib"], 50.0)
        self.assertTrue(hyg["clean"])
        self.assertLess(hyg["post_exit_vram_mib"], 50.0)
        self.assertEqual(hyg["residual_compute_apps"], 0)

        # Exact numerical parity (< 1e-5) + 1-bit perturbation sensitivity
        par = cuda["parity_summary"]
        self.assertTrue(par["parity_lt_1e5"])
        self.assertLess(par["global_max_abs_err_gpu_vs_hbm"], 1.0e-5)
        self.assertLess(par["global_max_abs_err_gpu_vs_cpu"], 1.0e-5)
        self.assertTrue(cuda["r5_1bit_sensitivity"]["changed"])

        # SRAM speedup, R5 flush causality, NVML energy reduction, and 48K/99K hardware cliffs
        self.assertEqual(len(cuda["sweep"]), 12)
        self.assertGreaterEqual(cliff["min_sram48_speedup_over_b0_hbm_below_48k"], 4.0)
        self.assertGreaterEqual(cliff["min_sram48_speedup_over_r5_flush_below_48k"], 4.0)
        self.assertGreaterEqual(cliff["peak_nvml_energy_reduction_below_48k"], 4.0)
        self.assertTrue(cliff["nvml_all_modes_sampled"])
        self.assertTrue(cliff["physarum_all_adapted"])
        self.assertGreaterEqual(cliff["cliff_48k_speedup_drop_factor_t256"], 2.0)
        self.assertGreaterEqual(cliff["optin_99k_recovery_speedup_at_n1024_t256"], 2.0)
        self.assertGreaterEqual(cliff["cliff_99k_speedup_drop_factor_t256"], 2.0)

    def test_06_verdict_and_report_programmatic_parity(self):
        recomputed_verdict = runner.build_verdict(self.results)
        self.assertEqual(recomputed_verdict, self.verdict)
        self.assertEqual(self.verdict["overall_status"], "ARM4_PASS")
        self.assertTrue(self.verdict["all_gates_pass"])
        self.assertTrue(all(self.verdict["gates"].values()))

        recomputed_report = runner.render_report(self.results, self.verdict)
        self.assertEqual(recomputed_report, self.report_md)

    def test_07_workspace_hygiene_zero_binaries_pyc_or_home_leaks(self):
        home_literal = _home_dir()
        forbidden_exts = (".so", ".pyc", ".pyo", ".o", ".a", ".npy", ".npz", ".pt", ".bin", ".exe")
        for root, dirs, files in os.walk(SCRIPT_DIR):
            self.assertNotIn("__pycache__", dirs)
            for fn in files:
                fp = os.path.join(root, fn)
                for ext in forbidden_exts:
                    self.assertFalse(fn.endswith(ext), "Forbidden file in expedition: %s" % fn)
                with open(fp, "rb") as fh:
                    head = fh.read(4)
                self.assertNotEqual(head, b"\x7fELF", "ELF binary found in expedition: %s" % fn)
                with open(fp, "r", encoding="utf-8") as fh:
                    txt = fh.read()
                self.assertNotIn(home_literal, txt, "Hardcoded home path leaked in %s" % fn)

    def test_08_release_sha256sums_verified(self):
        rel = _release_dir()
        sha_file = os.path.join(rel, "SHA256SUMS")
        self.assertTrue(os.path.isfile(sha_file))
        with open(sha_file, "r", encoding="utf-8") as fh:
            lines = [ln.strip() for ln in fh if ln.strip()]
        self.assertGreaterEqual(len(lines), 10)
        for ln in lines:
            expected_hex, rel_name = ln.split("  ", 1)
            if rel_name.startswith("arm4_spice_sram/"):
                target = os.path.join(SCRIPT_DIR, rel_name[len("arm4_spice_sram/"):])
            else:
                target = os.path.join(rel, rel_name)
            self.assertTrue(os.path.isfile(target), "Missing hashed artifact: %s" % rel_name)
            self.assertEqual(_sha256_file(target), expected_hex, "SHA mismatch for %s" % rel_name)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestArm4SpiceSram)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
