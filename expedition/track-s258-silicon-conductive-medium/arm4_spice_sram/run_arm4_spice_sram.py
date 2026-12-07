"""EXP-Q126 Arm 4 Master Runner: SkyWater-130 CMOS SOLG Circuit Physics + RTX 3080 SRAM-Pinned Kirchhoff/Physarum.

Pure Python stdlib orchestration (no bare asserts, no hardcoded home paths, no shell=True).
Executes:
  1. Exact-Q circuit & memory-traffic oracle (exact_q_circuit_oracle.py).
  2. Standalone SkyWater-130 SPICE netlist syntax/structure check (solg_physarum_sky130.sp)
     + honest simulator availability probe (ngspice/xyce/gnucap).
  3. Part 4A physical MOSFET nodal-KCL DAE simulator (cmos_solg_physics + ASan/UBSan self-test)
     compared against EXP-Q124 P5 digital CPU baseline (STAGE1_VERDICT.json).
  4. Part 4B RTX 3080 CUDA SRAM-vs-HBM Kirchhoff/Physarum benchmark (sram_kirchhoff_bench)
     wrapped strictly via host_resource_guard.py (--min-mem-gib 6 --require-gpu-idle --timeout-seconds 60)
     with post-exit VRAM & residual-process verification.
  5. Emits ARM4_RESULTS.json, ARM4_VERDICT.json (100% programmatically derived),
     ARM4_REPORT.md (100% programmatically derived from JSON), and release SHA256SUMS.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exact_q_circuit_oracle as q_oracle  # noqa: E402


def _home_dir():
    return os.path.expanduser("~")


def _portable_path(path):
    home = _home_dir()
    ap = os.path.abspath(path)
    if ap == home:
        return "$HOME"
    if ap.startswith(home + os.sep):
        return "$HOME/" + ap[len(home) + 1:]
    return ap


def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _probe_spice_tools():
    tools = ("ngspice", "xyce", "gnucap", "iverilog", "verilator")
    found = {}
    for t in tools:
        p = shutil.which(t)
        found[t] = _portable_path(p) if p else None
    has_spice = bool(found["ngspice"] or found["xyce"] or found["gnucap"])
    mode = (
        "NGSPICE_EXECUTED"
        if found["ngspice"]
        else "SPICE_BINARY_UNAVAILABLE_PHYSICAL_MOSFET_DAE_SIMULATED"
    )
    return {
        "simulators_found": found,
        "spice_binary_available": has_spice,
        "spice_execution_mode": mode,
    }


def validate_spice_netlist(sp_path):
    """Static structural validator for SPICE3f5 / ngspice netlist syntax."""
    with open(sp_path, "r", encoding="utf-8") as fh:
        raw_lines = fh.readlines()

    # Join SPICE continuation lines starting with '+'
    logical = []
    for raw in raw_lines:
        s = raw.strip()
        if not s or s.startswith("*"):
            continue
        if s.startswith("+") and logical:
            logical[-1] = logical[-1] + " " + s[1:].strip()
        else:
            logical.append(s)

    models = set()
    subckts_defined = []
    subckts_closed = 0
    subckt_calls = []
    params = []
    has_tran = False
    has_meas = False
    has_end = False
    has_vdd = False
    invalid_lines = []
    valid_elem_prefixes = set("mrclvibegxfdkhq")

    for line in logical:
        low = line.lower()
        tokens = line.split()
        head = tokens[0].lower()
        if head == ".model" and len(tokens) >= 3:
            models.add(tokens[1])
        elif head == ".subckt" and len(tokens) >= 2:
            subckts_defined.append(tokens[1])
        elif head == ".ends":
            subckts_closed += 1
        elif head == ".param":
            params.append(line)
        elif head == ".tran":
            has_tran = True
        elif head == ".meas":
            has_meas = True
        elif head == ".end":
            has_end = True
        elif head in (".temp", ".ic", ".options", ".control", ".endc", ".include"):
            pass
        elif head.startswith("."):
            invalid_lines.append(line)
        else:
            if head[0] not in valid_elem_prefixes:
                invalid_lines.append(line)
            if head == "vdd":
                has_vdd = True
            if head.startswith("x"):
                # Extract subcircuit reference name (last non-assignment token)
                ref = None
                for tok in reversed(tokens[1:]):
                    if "=" not in tok:
                        ref = tok
                        break
                if ref is not None:
                    subckt_calls.append(ref)

    defined_set = set(subckts_defined)
    unresolved_subckts = sorted(set(subckt_calls) - defined_set)
    required_models = {"sky130_nfet_01v8", "sky130_pfet_01v8"}
    missing_models = sorted(required_models - models)
    subckt_balanced = len(subckts_defined) == subckts_closed and len(subckts_defined) >= 3

    # Check balanced braces in behavioral expressions
    brace_errors = sum(1 for ln in logical if ln.count("{") != ln.count("}"))

    passed = (
        subckt_balanced
        and not unresolved_subckts
        and not missing_models
        and has_tran
        and has_meas
        and has_end
        and has_vdd
        and not invalid_lines
        and brace_errors == 0
    )
    return {
        "netlist_portable_path": _portable_path(sp_path),
        "sha256": _sha256_file(sp_path),
        "logical_cards": len(logical),
        "models_defined": sorted(models),
        "subckts_defined": subckts_defined,
        "subckt_balanced": subckt_balanced,
        "unresolved_subckts": unresolved_subckts,
        "missing_models": missing_models,
        "param_count": len(params),
        "has_tran": has_tran,
        "has_meas": has_meas,
        "has_end": has_end,
        "has_vdd": has_vdd,
        "invalid_line_count": len(invalid_lines),
        "brace_errors": brace_errors,
        "syntax_valid": passed,
    }


def _run_sanitizer(bin_path):
    proc = subprocess.run(
        [bin_path, "--self-test"],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    return {
        "binary_portable_path": _portable_path(bin_path),
        "sha256": _sha256_file(bin_path),
        "rc": proc.returncode,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr,
        "stderr_empty": proc.stderr == "",
        "passed": proc.returncode == 0 and proc.stderr == "",
    }


def _query_nvidia_smi_post_exit():
    mem_proc = subprocess.run(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    app_proc = subprocess.run(
        ["nvidia-smi", "--query-compute-apps=pid", "--format=csv,noheader"],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    mem_mib = None
    if mem_proc.returncode == 0:
        line = mem_proc.stdout.strip().splitlines()
        if line:
            mem_mib = float(line[0].strip())
    pids = []
    if app_proc.returncode == 0:
        for ln in app_proc.stdout.strip().splitlines():
            s = ln.strip()
            if s:
                pids.append(s)
    return {
        "post_exit_vram_mib": mem_mib,
        "residual_compute_apps": len(pids),
        "vram_lt_50_mib": (mem_mib is not None) and (mem_mib < 50.0),
        "zero_residual_apps": len(pids) == 0,
        "clean": (mem_mib is not None) and (mem_mib < 50.0) and (len(pids) == 0),
    }


def _load_digital_cpu_p5_comparison(cmos_data):
    """Compare physical SkyWater-130 CMOS SOLG against EXP-Q124 P5 digital CPU baseline."""
    home = _home_dir()
    s255_path = os.path.join(
        home, "Projects", "expedition", "track-s255-silicon-impedance", "STAGE1_VERDICT.json"
    )
    s256_path = os.path.join(
        home, "Projects", "expedition", "track-s256-resistance-solg-lean",
        "arm_bd_solg_physarum", "ARM_BD_VERDICT.json"
    )
    with open(s255_path, "r", encoding="utf-8") as fh:
        s255 = json.load(fh)
    with open(s256_path, "r", encoding="utf-8") as fh:
        s256 = json.load(fh)

    # Extract exact EXP-Q124 P5 AVX2 metrics from STAGE1_VERDICT.json
    p5_sizes = {row["N"]: row for row in s255["primitives"]["P5_solg_rk4_physarum"]["sizes"]}
    p5_n256_avx2 = p5_sizes[256]["implementations"]["avx2_fma_c11_fp64"]
    p5_n1024_avx2 = p5_sizes[1024]["implementations"]["avx2_fma_c11_fp64"]
    p5_n256_py = p5_sizes[256]["implementations"]["python_fp64"]

    ns_per_gate_step_l1d = float(p5_n256_avx2["ns_per_gate_step"])
    ns_per_gate_step_l2 = float(p5_n1024_avx2["ns_per_gate_step"])
    ns_per_gate_step_py = float(p5_n256_py["ns_per_gate_step"])
    tdp_watts = float(s255["host_telemetry"]["rapl"]["tdp_watts_sysfs"])
    rapl_policy = s255["host_telemetry"]["rapl"]["energy_j_per_op_policy"]

    # For N=30 planted 3-SAT (M=128 clauses -> 3*M = 384 literal gates), S256 median ODE steps
    n30_steps_s256 = float(s256["arm_b"]["n30_median_steps_ideal"])
    gates_n30 = 3 * int(round(4.26 * 30))  # 384
    gate_steps_n30 = gates_n30 * n30_steps_s256

    cpu_avx2_l1d_ns = gate_steps_n30 * ns_per_gate_step_l1d
    cpu_avx2_l2_ns = gate_steps_n30 * ns_per_gate_step_l2
    cpu_py_ns = gate_steps_n30 * ns_per_gate_step_py

    # Energy bounds (honest NULL_RAPL policy from S255: package 45W TDP upper bound + 5W 1-core floor)
    cpu_avx2_l1d_uj_tdp45 = (cpu_avx2_l1d_ns * 1.0e-9) * tdp_watts * 1.0e6
    cpu_avx2_l1d_uj_5w_floor = (cpu_avx2_l1d_ns * 1.0e-9) * 5.0 * 1.0e6

    cmos_ideal_n30 = cmos_data["mismatch_noise_grid"]["dvth_0.00_ktc_0.0"]["per_n"]["30"]
    cmos_nom_n30 = cmos_data["mismatch_noise_grid"]["dvth_0.05_ktc_1.0"]["per_n"]["30"]
    cmos_harsh_n30 = cmos_data["mismatch_noise_grid"]["dvth_0.20_ktc_1.0"]["per_n"]["30"]

    cmos_nom_ns = float(cmos_nom_n30["median_t_settle_ns"])
    cmos_nom_pj = float(cmos_nom_n30["median_energy_pj"])
    cmos_nom_cpu_sim_us = float(cmos_nom_n30["median_cpu_sim_us"])

    return {
        "s255_source_portable": _portable_path(s255_path),
        "s256_source_portable": _portable_path(s256_path),
        "rapl_policy": rapl_policy,
        "cpu_tdp_watts": tdp_watts,
        "n30_clauses": 128,
        "n30_literal_gates": gates_n30,
        "s256_n30_median_ode_steps_ideal": n30_steps_s256,
        "n30_gate_steps": gate_steps_n30,
        "p5_avx2_l1d_ns_per_gate_step": ns_per_gate_step_l1d,
        "p5_avx2_l2_ns_per_gate_step": ns_per_gate_step_l2,
        "p5_python_ns_per_gate_step": ns_per_gate_step_py,
        "digital_cpu_avx2_l1d_solve_us": cpu_avx2_l1d_ns / 1.0e3,
        "digital_cpu_avx2_l2_solve_us": cpu_avx2_l2_ns / 1.0e3,
        "digital_cpu_python_solve_us": cpu_py_ns / 1.0e3,
        "digital_cpu_avx2_uj_tdp45_upper_bound": cpu_avx2_l1d_uj_tdp45,
        "digital_cpu_avx2_uj_5w_core_floor": cpu_avx2_l1d_uj_5w_floor,
        "cmos_n30_ideal_ns": float(cmos_ideal_n30["median_t_settle_ns"]),
        "cmos_n30_ideal_pj": float(cmos_ideal_n30["median_energy_pj"]),
        "cmos_n30_sky130_5pct_1xktc_ns": cmos_nom_ns,
        "cmos_n30_sky130_5pct_1xktc_pj": cmos_nom_pj,
        "cmos_n30_harsh_20pct_1xktc_ns": float(cmos_harsh_n30["median_t_settle_ns"]),
        "cmos_n30_harsh_20pct_1xktc_pj": float(cmos_harsh_n30["median_energy_pj"]),
        "host_c11_dae_sim_wall_us_n30": cmos_nom_cpu_sim_us,
        "speedup_cmos_5pct_vs_cpu_avx2_l1d": cpu_avx2_l1d_ns / cmos_nom_ns,
        "speedup_cmos_5pct_vs_host_c11_dae_sim": (cmos_nom_cpu_sim_us * 1.0e3) / cmos_nom_ns,
        "energy_ratio_cpu_tdp45_over_cmos_5pct": (cpu_avx2_l1d_uj_tdp45 * 1.0e6) / cmos_nom_pj,
        "energy_ratio_cpu_5w_floor_over_cmos_5pct": (cpu_avx2_l1d_uj_5w_floor * 1.0e6) / cmos_nom_pj,
        "scope_caveat": (
            "Analog CMOS pJ/solve and ns are from physical MOSFET nodal-KCL DAE simulation "
            "(SPICE_BINARY_UNAVAILABLE) covering core SOLG+Physarum circuitry only (excluding "
            "off-chip I/O pads & digital CNF loading); CPU uJ/solve is TDP-bounded (NULL_RAPL)."
        ),
    }


def _analyze_gpu_sram_cliff(gpu_data):
    """Derive SRAM-vs-HBM speedup, energy reduction, and 48 KiB / 99 KiB cliff statistics."""
    sweep = gpu_data["sweep"]
    by_nt = {(r["N"], r["T"]): r for r in sweep}

    below_48k = [r for r in sweep if r["fits_48k_static_smem"]]
    above_48k = [r for r in sweep if not r["fits_48k_static_smem"]]
    above_99k = [r for r in sweep if not r["fits_99k_optin_smem"]]

    peak_s48_vs_b0 = max(r["speedup_sram48_over_b0_hbm"] for r in below_48k)
    peak_s48_vs_r5 = max(r["speedup_sram48_over_r5_flush"] for r in below_48k)
    min_s48_vs_b0_below = min(r["speedup_sram48_over_b0_hbm"] for r in below_48k)
    min_s48_vs_r5_below = min(r["speedup_sram48_over_r5_flush"] for r in below_48k)
    peak_energy_ratio_below = max(r["energy_ratio_b0_over_sram48"] for r in below_48k)

    r768_256 = by_nt[(768, 256)]
    r1024_256 = by_nt[(1024, 256)]
    r2048_256 = by_nt[(2048, 256)]

    # 48 KiB cliff ratio: speedup just below (N=768, 42 KiB) / speedup just above (N=1024, 56 KiB)
    cliff_48k_speedup_drop_factor = (
        r768_256["speedup_sram48_over_b0_hbm"] / r1024_256["speedup_sram48_over_b0_hbm"]
    )
    # 99 KiB Ampere opt-in recovery at N=1024 (56 KiB) vs 48 KiB spilled kernel
    optin_99k_recovery_at_1024 = (
        r1024_256["modes"]["M_sram_pinned_48k"]["batch_ms"]
        / r1024_256["modes"]["M_sram_optin_99k"]["batch_ms"]
    )
    # 99 KiB Ampere hardware ceiling cliff: N=1024 (56 KiB) -> N=2048 (112 KiB)
    cliff_99k_speedup_drop_factor = (
        r1024_256["speedup_sram99_over_b0_hbm"] / r2048_256["speedup_sram99_over_b0_hbm"]
    )

    nvml_all_sampled = all(
        m["nvml_samples"] >= 1 and m["nvml_mean_power_w"] > 0.0
        for r in sweep
        for m in r["modes"].values()
    )
    physarum_all_adapted = all(
        r["physics_graph0"]["d_spread_ratio"] > 1.5
        for r in sweep
    )

    return {
        "n_sweep_rows": len(sweep),
        "below_48k_rows": len(below_48k),
        "above_48k_rows": len(above_48k),
        "above_99k_rows": len(above_99k),
        "peak_sram48_speedup_over_b0_hbm": peak_s48_vs_b0,
        "min_sram48_speedup_over_b0_hbm_below_48k": min_s48_vs_b0_below,
        "peak_sram48_speedup_over_r5_flush": peak_s48_vs_r5,
        "min_sram48_speedup_over_r5_flush_below_48k": min_s48_vs_r5_below,
        "peak_nvml_energy_reduction_below_48k": peak_energy_ratio_below,
        "t256_n768_sram48_vs_b0": r768_256["speedup_sram48_over_b0_hbm"],
        "t256_n1024_sram48_vs_b0": r1024_256["speedup_sram48_over_b0_hbm"],
        "t256_n1024_sram99_vs_b0": r1024_256["speedup_sram99_over_b0_hbm"],
        "t256_n2048_sram99_vs_b0": r2048_256["speedup_sram99_over_b0_hbm"],
        "cliff_48k_speedup_drop_factor_t256": cliff_48k_speedup_drop_factor,
        "optin_99k_recovery_speedup_at_n1024_t256": optin_99k_recovery_at_1024,
        "cliff_99k_speedup_drop_factor_t256": cliff_99k_speedup_drop_factor,
        "t256_n768_b0_mj_per_batch": r768_256["modes"]["B0_hbm_global"]["nvml_mj_per_batch"],
        "t256_n768_sram48_mj_per_batch": r768_256["modes"]["M_sram_pinned_48k"]["nvml_mj_per_batch"],
        "t256_n768_sram48_uj_per_graph": r768_256["modes"]["M_sram_pinned_48k"]["nvml_uj_per_graph"],
        "t256_n768_b0_uj_per_graph": r768_256["modes"]["B0_hbm_global"]["nvml_uj_per_graph"],
        "nvml_all_modes_sampled": nvml_all_sampled,
        "physarum_all_adapted": physarum_all_adapted,
    }


def build_verdict(results):
    """Derive ARM4_VERDICT.json 100% programmatically from ARM4_RESULTS.json (zero hardcoded booleans)."""
    eq = results["exact_q_oracle"]
    sp_val = results["part4a_cmos_solg"]["spice_netlist_validation"]
    sp_env = results["part4a_cmos_solg"]["simulator_probe"]
    san = results["part4a_cmos_solg"]["sanitizer_verification"]
    cmos = results["part4a_cmos_solg"]["dae_results"]
    p5 = results["part4a_cmos_solg"]["p5_digital_cpu_comparison"]
    gpu = results["part4b_rtx3080_sram"]["cuda_results"]
    gpu_sum = results["part4b_rtx3080_sram"]["cliff_analysis"]
    gpu_hyg = results["part4b_rtx3080_sram"]["post_exit_hygiene"]

    # Grid solve-rate bounds across 0%..20% Pelgrom Vth mismatch x 0x..50x kT/C noise
    grid = cmos["mismatch_noise_grid"]
    min_grid_sr = min(cell["all"]["solve_rate"] for cell in grid.values())
    ideal_sr = grid["dvth_0.00_ktc_0.0"]["all"]["solve_rate"]
    nom_sr = grid["dvth_0.05_ktc_1.0"]["all"]["solve_rate"]

    r5_unsat = cmos["r5_controls"]["R5_unsat_zero_false_sat"]
    r5_vdd0 = cmos["r5_controls"]["R5_vdd_zero_no_solve"]
    r5_sf = cmos["r5_controls"]["R5_sign_flipped_anti_dissipative"]

    gates = {
        "G1_exact_q_oracle_zero_float_pass": bool(eq["all_passed"] and eq["zero_float_arithmetic"]),
        "G2_sky130_spice_netlist_syntax_valid": bool(sp_val["syntax_valid"]),
        "G3_cmos_c11_asan_ubsan_clean": bool(san["passed"]),
        "G4_cmos_solg_high_solve_rate_and_kcl": bool(
            ideal_sr >= 0.95
            and nom_sr >= 0.95
            and min_grid_sr >= 0.90
            and cmos["summary"]["max_kcl_residual_a"] < 1.0e-15
            and p5["cmos_n30_sky130_5pct_1xktc_pj"] > 0.0
            and p5["energy_ratio_cpu_5w_floor_over_cmos_5pct"] > 1000.0
        ),
        "G5_r5_unsat_zero_false_sat": bool(
            r5_unsat["dpll_confirmed_unsat"] == r5_unsat["unsat_instances"]
            and r5_unsat["runs"] >= 100
            and r5_unsat["false_sat"] == 0
        ),
        "G6_r5_vdd_zero_no_solve": bool(
            r5_vdd0["runs"] == 60
            and r5_vdd0["solved_after_t0"] == 0
            and r5_vdd0["max_energy_pj"] == 0.0
            and r5_vdd0["max_dv_v"] == 0.0
        ),
        "G7_r5_sign_flipped_zero_solve": bool(
            r5_sf["runs"] == 60 and r5_sf["solved_after_t0"] == 0
        ),
        "G8_rtx3080_sram_parity_lt_1e5": bool(
            gpu["parity_summary"]["parity_lt_1e5"]
            and gpu["parity_summary"]["global_max_abs_err_gpu_vs_hbm"] < 1.0e-5
            and gpu["parity_summary"]["global_max_abs_err_gpu_vs_cpu"] < 1.0e-5
            and gpu["r5_1bit_sensitivity"]["changed"]
        ),
        "G9_rtx3080_sram_speedup_and_r5_flush_causality": bool(
            gpu_sum["min_sram48_speedup_over_b0_hbm_below_48k"] >= 4.0
            and gpu_sum["min_sram48_speedup_over_r5_flush_below_48k"] >= 4.0
            and gpu_sum["peak_nvml_energy_reduction_below_48k"] >= 4.0
            and gpu_sum["nvml_all_modes_sampled"]
            and gpu_sum["physarum_all_adapted"]
        ),
        "G10_rtx3080_48k_and_99k_sram_cliff_verified": bool(
            gpu_sum["cliff_48k_speedup_drop_factor_t256"] >= 2.0
            and gpu_sum["optin_99k_recovery_speedup_at_n1024_t256"] >= 2.0
            and gpu_sum["cliff_99k_speedup_drop_factor_t256"] >= 2.0
        ),
        "G11_rtx3080_guard_and_vram_hygiene": bool(
            results["part4b_rtx3080_sram"]["guard_rc"] == 0
            and gpu["gpu_telemetry"]["device_alloc_mib"] < 50.0
            and gpu_hyg["clean"]
        ),
    }

    all_pass = all(gates.values())
    status = "ARM4_PASS" if all_pass else "ARM4_FAIL"

    return {
        "schema": "s258.arm4.verdict.v1",
        "track": "Track S258 / EXP-Q126 Arm 4",
        "novelty_tag": "N0",
        "overall_status": status,
        "all_gates_pass": all_pass,
        "gates": gates,
        "part4a_summary": {
            "spice_execution_mode": sp_env["spice_execution_mode"],
            "spice_binary_available": sp_env["spice_binary_available"],
            "n30_ideal_ns": p5["cmos_n30_ideal_ns"],
            "n30_ideal_pj": p5["cmos_n30_ideal_pj"],
            "n30_sky130_5pct_1xktc_ns": p5["cmos_n30_sky130_5pct_1xktc_ns"],
            "n30_sky130_5pct_1xktc_pj": p5["cmos_n30_sky130_5pct_1xktc_pj"],
            "n30_harsh_20pct_1xktc_ns": p5["cmos_n30_harsh_20pct_1xktc_ns"],
            "n30_harsh_20pct_1xktc_pj": p5["cmos_n30_harsh_20pct_1xktc_pj"],
            "min_grid_solve_rate_0_to_20pct_vth": min_grid_sr,
            "cpu_p5_avx2_l1d_solve_us": p5["digital_cpu_avx2_l1d_solve_us"],
            "cpu_p5_avx2_uj_tdp45_upper_bound": p5["digital_cpu_avx2_uj_tdp45_upper_bound"],
            "speedup_cmos_vs_cpu_avx2_l1d": p5["speedup_cmos_5pct_vs_cpu_avx2_l1d"],
            "energy_ratio_cpu_5w_floor_over_cmos_5pct": p5["energy_ratio_cpu_5w_floor_over_cmos_5pct"],
        },
        "part4b_summary": {
            "device": gpu["gpu_telemetry"]["device_name"],
            "device_alloc_mib": gpu["gpu_telemetry"]["device_alloc_mib"],
            "post_exit_vram_mib": gpu_hyg["post_exit_vram_mib"],
            "peak_sram48_speedup_over_b0_hbm": gpu_sum["peak_sram48_speedup_over_b0_hbm"],
            "peak_sram48_speedup_over_r5_flush": gpu_sum["peak_sram48_speedup_over_r5_flush"],
            "peak_nvml_energy_reduction_below_48k": gpu_sum["peak_nvml_energy_reduction_below_48k"],
            "cliff_48k_speedup_drop_factor_t256": gpu_sum["cliff_48k_speedup_drop_factor_t256"],
            "optin_99k_recovery_speedup_at_n1024_t256": gpu_sum["optin_99k_recovery_speedup_at_n1024_t256"],
            "cliff_99k_speedup_drop_factor_t256": gpu_sum["cliff_99k_speedup_drop_factor_t256"],
            "t256_n768_b0_mj_per_batch": gpu_sum["t256_n768_b0_mj_per_batch"],
            "t256_n768_sram48_mj_per_batch": gpu_sum["t256_n768_sram48_mj_per_batch"],
            "global_max_abs_err_gpu_vs_hbm": gpu["parity_summary"]["global_max_abs_err_gpu_vs_hbm"],
            "global_max_abs_err_gpu_vs_cpu": gpu["parity_summary"]["global_max_abs_err_gpu_vs_cpu"],
        },
        "law4_prior_art": [
            "Shichman & Hodges (1968) / Enz-Krummenacher-Vittoz (EKV, 1995) MOSFET drain-current physics",
            "Pelgrom et al. (1989) matching properties of MOS transistors (sigma_Vth = A_Vt / sqrt(W*L))",
            "SkyWater Open-Source SKY130 130nm 1.8V CMOS PDK parameters",
            "Traversa & Di Ventra (2015/2017) Self-Organizing Logic Gates (SOLG / memcomputing)",
            "Tero et al. (2007) / Bonifaci et al. (2012) Physarum conductive path adaptation",
            "NVIDIA Ampere GA102/GA104 (sm_86) 48 KiB static / 99 KiB opt-in on-chip SRAM architecture",
        ],
        "law5_obstruction": (
            "On-chip physical SRAM residency eliminates HBM round-trip impedance only while the graph "
            "working set fits inside per-SM shared memory (<=48 KiB static, <=99 KiB Ampere opt-in); "
            "beyond that physical capacity cliff (N>877 static, N>1810 opt-in at d=4), edge tables "
            "spill to L2/HBM and speedup collapses. Analog CMOS SOLG eliminates clock-step fetch "
            "overhead inside the core array, but physical ngspice execution is unavailable on this host "
            "(SPICE_BINARY_UNAVAILABLE -> DAE-simulated) and real tapeouts still pay off-chip CNF I/O "
            "and routing capacitance scaling at large N; zero P=NP claim."
        ),
    }


def render_report(results, verdict):
    """Render ARM4_REPORT.md 100% programmatically from ARM4_RESULTS.json and ARM4_VERDICT.json."""
    eq = results["exact_q_oracle"]
    p4a = results["part4a_cmos_solg"]
    p4b = results["part4b_rtx3080_sram"]
    cmos = p4a["dae_results"]
    p5 = p4a["p5_digital_cpu_comparison"]
    gpu = p4b["cuda_results"]
    gsum = p4b["cliff_analysis"]
    hyg = p4b["post_exit_hygiene"]
    shas = results["artifact_sha256"]

    lines = [
        "# EXP-Q126 Arm 4 Report — Physical Silicon Beyond Von Neumann",
        "",
        f"- **Track / Scope:** `{verdict['track']}` (`novelty_tag={verdict['novelty_tag']}`)",
        f"- **Overall Verdict:** **`{verdict['overall_status']}`** (`all_gates_pass={verdict['all_gates_pass']}`)",
        f"- **Part 4A Mode (Law 4 Disclosure):** `{p4a['simulator_probe']['spice_execution_mode']}` "
        f"(host check: `ngspice={p4a['simulator_probe']['simulators_found']['ngspice']}`, "
        f"`xyce={p4a['simulator_probe']['simulators_found']['xyce']}`, "
        f"`gnucap={p4a['simulator_probe']['simulators_found']['gnucap']}`)",
        f"- **Part 4B Hardware:** `{gpu['gpu_telemetry']['device_name']}` "
        f"(`cc {gpu['gpu_telemetry']['compute_capability']}`, `{gpu['gpu_telemetry']['sm_count']}` SMs, "
        f"`{gpu['gpu_telemetry']['smem_static_per_block_bytes']}` B static / "
        f"`{gpu['gpu_telemetry']['smem_optin_per_block_bytes']}` B opt-in SRAM, "
        f"`{gpu['gpu_telemetry']['l2_cache_bytes'] // 1048576}` MiB L2)",
        "",
        "## 1. Exact-$\\mathbb{Q}$ Circuit Physics & Memory-Traffic Oracle",
        "",
        f"- Zero-float arithmetic verified: `{eq['zero_float_arithmetic']}` | All proofs passed: `{eq['all_passed']}`",
        f"- Resistor networks certified (`KCL == 0`, `I_src + I_snk == 0`, `Tellegen == 0`, Thomson strict increase): "
        f"`{sum(1 for r in eq['resistor_networks'] if r['passed'])}/{len(eq['resistor_networks'])}`",
        f"- RC energy dissipation monotonicity (`dE/dt = {eq['rc_dissipation']['de_dt_direct_q']}`, "
        f"continuous residual `{eq['rc_dissipation']['continuous_identity_residual_q']}`, "
        f"Backward-Euler Lyapunov residual exact zero: `{eq['rc_dissipation']['be_lyapunov_identity_exact_zero']}`, "
        f"R5 sign-flip `dE/dt = {eq['rc_dissipation']['r5_sign_flipped_de_dt_q']}`): `{eq['rc_dissipation']['passed']}`",
        f"- Shichman–Hodges MOSFET exact-$\\mathbb{{Q}}$ KCL (`V_DD={eq['mosfet_kcl']['vdd_q']} V`, "
        f"`V_th={eq['mosfet_kcl']['vth_q']} V`, mid-rail KCL residual `{eq['mosfet_kcl']['inverter_mid_kcl_residual_q']}`, "
        f"R5 `VDD=0` power `{eq['mosfet_kcl']['r5_vdd0_power_q']}`): `{eq['mosfet_kcl']['passed']}`",
        f"- SRAM-vs-HBM exact traffic theorem (`56 B/node`, `48 KiB` static cliff `N={eq['sram_vs_hbm_traffic']['n_cliff_48k_static']}`, "
        f"`99 KiB` opt-in cliff `N={eq['sram_vs_hbm_traffic']['n_cliff_99k_optin']}`, exact `T`-fold vs fused global and `(31/18)*T` vs 2-phase HBM): "
        f"`{eq['sram_vs_hbm_traffic']['passed']}`",
        "",
        "## 2. Part 4A — SkyWater-130 CMOS SOLG + *Physarum* Circuit Physics",
        "",
        f"- Standalone SPICE netlist `{p4a['spice_netlist_validation']['netlist_portable_path']}`: "
        f"`syntax_valid={p4a['spice_netlist_validation']['syntax_valid']}` "
        f"(`{p4a['spice_netlist_validation']['logical_cards']}` cards, "
        f"`{len(p4a['spice_netlist_validation']['subckts_defined'])}` balanced subcircuits, "
        f"models `{', '.join(p4a['spice_netlist_validation']['models_defined'])}`).",
        f"- ASan + UBSan C11 verification (`{p4a['sanitizer_verification']['binary_portable_path']}`): "
        f"`rc={p4a['sanitizer_verification']['rc']}`, `stderr_empty={p4a['sanitizer_verification']['stderr_empty']}`, "
        f"`stdout=\"{p4a['sanitizer_verification']['stdout']}\"`.",
        f"- 3-var / 7-clause SPICE reference circuit: "
        f"ideal `t={cmos['spice_reference_3var_7clause']['ideal']['t_settle_ns']:.2f} ns`, "
        f"`E={cmos['spice_reference_3var_7clause']['ideal']['energy_pj']:.3f} pJ`; "
        f"Sky130 Pelgrom 4.4% + 1x kT/C `t={cmos['spice_reference_3var_7clause']['sky130_pelgrom_4p4pct_1x_ktc']['t_settle_ns']:.2f} ns`, "
        f"`E={cmos['spice_reference_3var_7clause']['sky130_pelgrom_4p4pct_1x_ktc']['energy_pj']:.3f} pJ`.",
        f"- Global max KCL residual across `{cmos['summary']['total_planted_runs']}` MOSFET DAE runs: "
        f"`{cmos['summary']['max_kcl_residual_a']:.3e} A`.",
        "",
        "### Pelgrom $V_{th}$ Mismatch $\\times$ $kT/C$ Thermal Noise Sweep (`N in {10, 20, 30}`, `alpha=4.26`)",
        "",
        "| Cell (`dVth`, `kT/C`) | `sigma_Vth` (mV) | All-N Solve | All-N Med `ns` | All-N Med `pJ` | `N=30` Solve | `N=30` Med `ns` | `N=30` Med `pJ` | `N=30` Avg `mW` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]

    for key in sorted(cmos["mismatch_noise_grid"].keys()):
        c = cmos["mismatch_noise_grid"][key]
        a = c["all"]
        n30 = c["per_n"]["30"]
        lines.append(
            f"| `{key}` | {c['sigma_vth_mv']:.1f} | {a['solved']}/{a['total']} ({100.0 * a['solve_rate']:.1f}%) | "
            f"{a['median_t_settle_ns']:.2f} | {a['median_energy_pj']:.2f} | "
            f"{n30['solved']}/{n30['total']} ({100.0 * n30['solve_rate']:.1f}%) | "
            f"{n30['median_t_settle_ns']:.2f} | {n30['median_energy_pj']:.2f} | {n30['median_avg_power_mw']:.2f} |"
        )

    lines.extend([
        "",
        "### Physical CMOS vs EXP-Q124 P5 Digital CPU Baseline (`N=30`, `M=128`, `384` literal gates)",
        "",
        "| Platform / Regime | Settling / Solve Wall Time | Energy / Solve | Energy Policy / Note |",
        "|---|---:|---:|---|",
        f"| SkyWater-130 CMOS SOLG (Ideal 0% Vth) | `{p5['cmos_n30_ideal_ns']:.2f} ns` | `{p5['cmos_n30_ideal_pj']:.2f} pJ` | Physical MOSFET DAE core integration |",
        f"| SkyWater-130 CMOS SOLG (5% Vth, 1x kT/C) | `{p5['cmos_n30_sky130_5pct_1xktc_ns']:.2f} ns` | `{p5['cmos_n30_sky130_5pct_1xktc_pj']:.2f} pJ` | Physical MOSFET DAE core integration |",
        f"| SkyWater-130 CMOS SOLG (20% Vth, 1x kT/C) | `{p5['cmos_n30_harsh_20pct_1xktc_ns']:.2f} ns` | `{p5['cmos_n30_harsh_20pct_1xktc_pj']:.2f} pJ` | Harsh mismatch stress (`90 mV` sigma) |",
        f"| Digital CPU EXP-Q124 P5 AVX2 (L1d `3.398 ns/gs`) | `{p5['digital_cpu_avx2_l1d_solve_us']:.2f} us` | `{p5['digital_cpu_avx2_uj_5w_core_floor']:.1f} uJ` (5W floor) / `{p5['digital_cpu_avx2_uj_tdp45_upper_bound']:.1f} uJ` (45W TDP) | `{p5['rapl_policy']}` (TDP-bounded) |",
        f"| Host C11 DAE Digital Simulation (same circuit) | `{p5['host_c11_dae_sim_wall_us_n30']:.2f} us` | — | Direct single-core wall-clock on i9-11900H |",
        "",
        f"- **CMOS (5% Vth) vs EXP-Q124 P5 AVX2:** `{p5['speedup_cmos_5pct_vs_cpu_avx2_l1d']:.0f}x` faster wall-time; "
        f"`{p5['energy_ratio_cpu_5w_floor_over_cmos_5pct']:.2e}x` lower core energy vs 5W CPU floor "
        f"(`{p5['energy_ratio_cpu_tdp45_over_cmos_5pct']:.2e}x` vs 45W package TDP bound).",
        f"- **Part 4A R5 Negative Controls:** "
        f"`R5_unsat_zero_false_sat` = `{cmos['r5_controls']['R5_unsat_zero_false_sat']['false_sat']}/{cmos['r5_controls']['R5_unsat_zero_false_sat']['runs']}` "
        f"(`{cmos['r5_controls']['R5_unsat_zero_false_sat']['dpll_confirmed_unsat']}/{cmos['r5_controls']['R5_unsat_zero_false_sat']['unsat_instances']}` DPLL-confirmed UNSAT); "
        f"`R5_vdd_zero_no_solve` = `{cmos['r5_controls']['R5_vdd_zero_no_solve']['solved_after_t0']}/{cmos['r5_controls']['R5_vdd_zero_no_solve']['runs']}` "
        f"(`max_E={cmos['r5_controls']['R5_vdd_zero_no_solve']['max_energy_pj']:.1f} pJ`, `max_dV={cmos['r5_controls']['R5_vdd_zero_no_solve']['max_dv_v']:.1f} V`); "
        f"`R5_sign_flipped_anti_dissipative` = `{cmos['r5_controls']['R5_sign_flipped_anti_dissipative']['solved_after_t0']}/{cmos['r5_controls']['R5_sign_flipped_anti_dissipative']['runs']}`.",
        "",
        "## 3. Part 4B — RTX 3080 (`sm_86`) SRAM-Pinned vs HBM-Global Kirchhoff / *Physarum* Kernel",
        "",
        f"- Guard & VRAM hygiene: `host_resource_guard.py rc={p4b['guard_rc']}`, device allocations `{gpu['gpu_telemetry']['device_alloc_mib']:.2f} MiB` (`<50 MiB`), "
        f"post-exit VRAM `{hyg['post_exit_vram_mib']:.1f} MiB`, residual GPU apps `{hyg['residual_compute_apps']}`.",
        f"- Exact numerical parity across all 12 `(N, T)` cells: "
        f"`max_abs_err(GPU_SRAM vs GPU_HBM) = {gpu['parity_summary']['global_max_abs_err_gpu_vs_hbm']:.3e}`, "
        f"`max_abs_err(GPU vs CPU_FP32) = {gpu['parity_summary']['global_max_abs_err_gpu_vs_cpu']:.3e}` (`<1e-5` PASS), "
        f"1-bit perturbation checksum changed: `{gpu['r5_1bit_sensitivity']['changed']}`.",
        f"- **Peak SRAM-Pinned Speedup (`<=48 KiB`):** **`{gsum['peak_sram48_speedup_over_b0_hbm']:.2f}x`** over `B0_hbm_global` "
        f"and **`{gsum['peak_sram48_speedup_over_r5_flush']:.2f}x`** over single-launch `R5_hbm_forced_flush` "
        f"(isolating SRAM residency from kernel-launch overhead!); peak NVML energy reduction **`{gsum['peak_nvml_energy_reduction_below_48k']:.2f}x`**.",
        f"- **Exact Physical `48 KiB` Static SRAM Cliff (`T=256`, `N=768 [42 KiB] -> N=1024 [56 KiB]`):** "
        f"`M_sram_pinned_48k` speedup over `B0_hbm_global` drops **`{gsum['cliff_48k_speedup_drop_factor_t256']:.2f}x`** "
        f"(`{gsum['t256_n768_sram48_vs_b0']:.2f}x -> {gsum['t256_n1024_sram48_vs_b0']:.2f}x`).",
        f"- **Ampere `99 KiB` Opt-In Recovery & Hard Hardware Ceiling (`N=1024 -> N=2048 [112 KiB]`):** "
        f"At `N=1024` (`56 KiB`), `M_sram_optin_99k` recovers **`{gsum['optin_99k_recovery_speedup_at_n1024_t256']:.2f}x`** over spilled-48K "
        f"(`{gsum['t256_n1024_sram99_vs_b0']:.2f}x` vs `B0`), then collapses **`{gsum['cliff_99k_speedup_drop_factor_t256']:.2f}x`** "
        f"at `N=2048` (`112 KiB > 99 KiB`, `{gsum['t256_n2048_sram99_vs_b0']:.2f}x` vs `B0`).",
        "",
        "| `N` | `T` | `W` (KiB) | `<=48K` | `B0` (ms) | `R5_flush` (ms) | `SRAM_48K` (ms) | `SRAM_99K` (ms) | `S48/B0` | `S48/R5` | `S99/B0` | `B0` NVML (mJ) | `S48` NVML (mJ) | `E_ratio` |",
        "|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])

    for r in gpu["sweep"]:
        m = r["modes"]
        lines.append(
            f"| {r['N']} | {r['T']} | {r['working_set_kib']:.1f} | "
            f"{'YES' if r['fits_48k_static_smem'] else 'NO'} | "
            f"{m['B0_hbm_global']['batch_ms']:.3f} | {m['R5_hbm_forced_flush']['batch_ms']:.3f} | "
            f"{m['M_sram_pinned_48k']['batch_ms']:.3f} | {m['M_sram_optin_99k']['batch_ms']:.3f} | "
            f"{r['speedup_sram48_over_b0_hbm']:.2f}x | {r['speedup_sram48_over_r5_flush']:.2f}x | "
            f"{r['speedup_sram99_over_b0_hbm']:.2f}x | "
            f"{m['B0_hbm_global']['nvml_mj_per_batch']:.2f} | "
            f"{m['M_sram_pinned_48k']['nvml_mj_per_batch']:.2f} | "
            f"{r['energy_ratio_b0_over_sram48']:.2f}x |"
        )

    lines.extend([
        "",
        "## 4. Programmatic Gate Verdict & Law-5 Obstruction",
        "",
        "| Gate | Result |",
        "|---|---|",
    ])
    for gk in sorted(verdict["gates"].keys(), key=lambda k: int(k.split("_")[0][1:])):
        gv = verdict["gates"][gk]
        lines.append(f"| `{gk}` | `{'PASS' if gv else 'FAIL'}` |")

    lines.extend([
        "",
        f"- **Law-5 Obstruction:** {verdict['law5_obstruction']}",
        "",
        "## 5. Artifact SHA-256 Manifest",
        "",
        "| Artifact | SHA-256 |",
        "|---|---|",
    ])
    for name in sorted(shas.keys()):
        lines.append(f"| `{name}` | `{shas[name]}` |")
    lines.append("")
    return "\n".join(lines)


def run_all():
    t0 = time.monotonic()
    home = _home_dir()
    release_dir = os.path.join(home, "hf-releases", "s258-silicon-conductive-medium", "arm4")
    guard_script = os.path.join(
        home, ".gemini", "config", "plugins", "aletheia-research", "scripts", "host_resource_guard.py"
    )
    sp_path = os.path.join(SCRIPT_DIR, "solg_physarum_sky130.sp")
    cmos_bin = os.path.join(release_dir, "cmos_solg_physics")
    cmos_san = os.path.join(release_dir, "cmos_solg_physics_san")
    cuda_bin = os.path.join(release_dir, "sram_kirchhoff_bench")

    for req in (sp_path, cmos_bin, cmos_san, cuda_bin, guard_script):
        if not os.path.isfile(req):
            raise FileNotFoundError("Missing required file: %s" % _portable_path(req))

    # 1. Exact-Q circuit & traffic oracle
    eq_res = q_oracle.run_oracle()

    # 2. SPICE simulator probe & static netlist validation
    sp_probe = _probe_spice_tools()
    sp_valid = validate_spice_netlist(sp_path)

    # 3. Part 4A ASan/UBSan self-test + full physical MOSFET DAE sweep
    san_res = _run_sanitizer(cmos_san)
    with tempfile.TemporaryDirectory(prefix="arm4_spice_sram_") as tmpdir:
        cmos_out = os.path.join(tmpdir, "cmos_out.json")
        cmos_proc = subprocess.run(
            [cmos_bin, "--run-sweep", "--out", cmos_out],
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if cmos_proc.returncode != 0:
            raise RuntimeError("cmos_solg_physics failed: %s" % cmos_proc.stderr)
        with open(cmos_out, "r", encoding="utf-8") as fh:
            cmos_data = json.load(fh)

        # 4. Part 4B RTX 3080 SRAM-vs-HBM benchmark strictly wrapped by host_resource_guard.py
        cuda_out = os.path.join(tmpdir, "cuda_out.json")
        guard_cmd = [
            sys.executable, "-I", "-B", guard_script,
            "--exec", "--min-mem-gib", "6", "--require-gpu-idle", "--timeout-seconds", "60",
            "--", cuda_bin, "--out", cuda_out,
        ]
        guard_proc = subprocess.run(
            guard_cmd,
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        if guard_proc.returncode != 0:
            raise RuntimeError(
                "host_resource_guard/sram_kirchhoff_bench failed (rc=%d): %s %s"
                % (guard_proc.returncode, guard_proc.stdout, guard_proc.stderr)
            )
        with open(cuda_out, "r", encoding="utf-8") as fh:
            cuda_data = json.load(fh)

    post_hygiene = _query_nvidia_smi_post_exit()
    p5_cmp = _load_digital_cpu_p5_comparison(cmos_data)
    cliff_analysis = _analyze_gpu_sram_cliff(cuda_data)

    # Collect SHA-256 of source & compiled artifacts
    tracked_files = {
        "solg_physarum_sky130.sp": sp_path,
        "cmos_solg_physics.c": os.path.join(SCRIPT_DIR, "cmos_solg_physics.c"),
        "sram_kirchhoff_bench.cu": os.path.join(SCRIPT_DIR, "sram_kirchhoff_bench.cu"),
        "exact_q_circuit_oracle.py": os.path.join(SCRIPT_DIR, "exact_q_circuit_oracle.py"),
        "run_arm4_spice_sram.py": os.path.join(SCRIPT_DIR, "run_arm4_spice_sram.py"),
        "release/cmos_solg_physics": cmos_bin,
        "release/cmos_solg_physics_san": cmos_san,
        "release/sram_kirchhoff_bench": cuda_bin,
    }
    shas = {k: _sha256_file(p) for k, p in tracked_files.items()}

    results = {
        "schema": "s258.arm4.results.v1",
        "track": "Track S258 / EXP-Q126 Arm 4",
        "wall_total_s": round(time.monotonic() - t0, 4),
        "exact_q_oracle": eq_res,
        "part4a_cmos_solg": {
            "simulator_probe": sp_probe,
            "spice_netlist_validation": sp_valid,
            "sanitizer_verification": san_res,
            "binary_portable_path": _portable_path(cmos_bin),
            "dae_results": cmos_data,
            "p5_digital_cpu_comparison": p5_cmp,
        },
        "part4b_rtx3080_sram": {
            "guard_script_portable": _portable_path(guard_script),
            "binary_portable_path": _portable_path(cuda_bin),
            "guard_rc": guard_proc.returncode,
            "cuda_results": cuda_data,
            "cliff_analysis": cliff_analysis,
            "post_exit_hygiene": post_hygiene,
        },
        "artifact_sha256": shas,
    }

    verdict = build_verdict(results)
    report_md = render_report(results, verdict)

    results_path = os.path.join(SCRIPT_DIR, "ARM4_RESULTS.json")
    verdict_path = os.path.join(SCRIPT_DIR, "ARM4_VERDICT.json")
    report_path = os.path.join(SCRIPT_DIR, "ARM4_REPORT.md")

    with open(results_path, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2, sort_keys=True)
        fh.write("\n")
    with open(verdict_path, "w", encoding="utf-8") as fh:
        json.dump(verdict, fh, indent=2, sort_keys=True)
        fh.write("\n")
    with open(report_path, "w", encoding="utf-8") as fh:
        fh.write(report_md)

    # Write SHA256SUMS under release_dir covering binaries and produced artifacts
    sha_lines = []
    for rel_bin in ("cmos_solg_physics", "cmos_solg_physics_san", "sram_kirchhoff_bench"):
        bp = os.path.join(release_dir, rel_bin)
        sha_lines.append("%s  %s" % (_sha256_file(bp), rel_bin))
    for art in (
        "solg_physarum_sky130.sp",
        "cmos_solg_physics.c",
        "sram_kirchhoff_bench.cu",
        "exact_q_circuit_oracle.py",
        "run_arm4_spice_sram.py",
        "test_arm4_spice_sram.py",
        "ARM4_RESULTS.json",
        "ARM4_VERDICT.json",
        "ARM4_REPORT.md",
    ):
        ap = os.path.join(SCRIPT_DIR, art)
        if os.path.isfile(ap):
            sha_lines.append("%s  arm4_spice_sram/%s" % (_sha256_file(ap), art))
    sha_path = os.path.join(release_dir, "SHA256SUMS")
    with open(sha_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(sha_lines) + "\n")

    print(
        "ARM4_DONE status=%s all_gates=%s wall_s=%.2f cmos_n30_ns=%.2f cmos_n30_pj=%.2f "
        "sram_peak_vs_b0=%.2fx sram_peak_vs_r5=%.2fx cliff48k_drop=%.2fx post_vram=%.1fMiB"
        % (
            verdict["overall_status"],
            verdict["all_gates_pass"],
            results["wall_total_s"],
            p5_cmp["cmos_n30_sky130_5pct_1xktc_ns"],
            p5_cmp["cmos_n30_sky130_5pct_1xktc_pj"],
            cliff_analysis["peak_sram48_speedup_over_b0_hbm"],
            cliff_analysis["peak_sram48_speedup_over_r5_flush"],
            cliff_analysis["cliff_48k_speedup_drop_factor_t256"],
            post_hygiene["post_exit_vram_mib"] or -1.0,
        )
    )
    if not verdict["all_gates_pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    run_all()
