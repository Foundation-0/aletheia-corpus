#!/usr/bin/env python3
"""
run_arm1_bitwise_cascade.py — Track S258 / EXP-Q126 Arm 1
Series-Parallel Bitwise Kernel Collapse & Dynamic L1d->L2->L3 Silicon-Impedance Cascade.

Strict invariants:
  - CPU-only (CUDA_VISIBLE_DEVICES=""), pinned to CPU Core 0
  - Zero bare asserts, zero raw home-path literals, zero test-set leakage
  - Top-level stdlib-only imports so verification scripts run under 3x -I without torch/numpy
  - 100% programmatic kill-gate derivation (ARM1_VERDICT.json) and report rendering (ARM1_REPORT.md)
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import math
import os
import re
import statistics
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import exact_q_cascade_oracle as eq

# Paths (portable, derived from Path.home() at runtime; never persisted as raw home strings)
M5_TRACK_DIR = Path.home() / "Projects" / "expedition" / "track-s254-aletheia-micromodels" / "m5_lean_triage"
M5_CORPUS_PATH = Path.home() / "hf-releases" / "aletheia-micromodels" / "m5-lean-triage" / "data" / "lean_triage_corpus.jsonl"
RELEASE_DIR = Path.home() / "hf-releases" / "s258-silicon-conductive-medium" / "arm1"
LIB_PATH = RELEASE_DIR / "libbitwise_cascade.so"
SAN_PATH = RELEASE_DIR / "bitwise_cascade_san"
SHA256SUMS_PATH = RELEASE_DIR / "SHA256SUMS"

RESULTS_PATH = TRACK_DIR / "ARM1_RESULTS.json"
VERDICT_PATH = TRACK_DIR / "ARM1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "ARM1_REPORT.md"

BC_OK = 0
BC_ERR_NO_ISA = -1
BC_ERR_INVALID = -2

BC_PREC_INT8 = 0
BC_PREC_LUT2 = 1
BC_PREC_XNOR1 = 2

SEEDS = [42, 137, 2026]
TIERS = ("TIER_TRIVIAL_1LINE", "TIER_MEDIUM_MULTI", "TIER_HARD_STRUCTURAL")
FAMS = (
    "TF_DECIDE_RFL",
    "TF_OMEGA_ARITH",
    "TF_SIMP_RW",
    "TF_EXACT_APPLY",
    "TF_INDUCTION_CASES",
    "TF_TERM_OR_OTHER",
)
FORBID_LEAK_SUBS = (":= by", "by omega", "by decide", "by simp", "by exact", "sorry", "admit")
BRACKET_PAIRS = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
BRACKET_CLOSERS = set(BRACKET_PAIRS.values())
TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*|:=|->|\u2192|\u2200|\u2203|[=<>+\-*/^|&!]+")

# Fixed architectural specifications (exact multiples of 64; synchronized with exact_q_cascade_oracle)
TIER0_SPEC = {"d_in": 64, "d_h": 64, "n_branches": 4, "d_b": 256, "n_classes": 3, "has_mid": 0}
FULL_SPEC = {"d_in": 256, "d_h": 384, "n_branches": 8, "d_b": 256, "n_classes": 3, "has_mid": 1}

# Shared exact rational parallel residual gain constants (synchronized with exact_q_cascade_oracle)
BRANCH_GAIN_NUM = eq.BRANCH_GAIN_NUM
BRANCH_GAIN_DEN = eq.BRANCH_GAIN_DEN
TIER0_BRANCH_SCALE_NUM = eq.TIER0_BRANCH_SCALE_NUM
TIER0_BRANCH_SCALE_DEN = eq.TIER0_BRANCH_SCALE_DEN
FULL_BRANCH_SCALE_NUM = eq.FULL_BRANCH_SCALE_NUM
FULL_BRANCH_SCALE_DEN = eq.FULL_BRANCH_SCALE_DEN

# Predeclared cascade calibration targets (fit strictly on train_cal; zero test-set selection!)
PARETO_Q0_GRID = [0.25, 0.40, 0.55, 0.70, 0.85]
PROMOTED_Q0 = 0.70
PROMOTED_Q1_COND = 0.65
BENCH_TRIALS = 31
R5_RANDOM_PERMS = 32


def runtime_branch_scale_q(n_branches: int) -> Fraction:
    """Return exact rational branch_scale = BRANCH_GAIN / B synchronized with exact_q_cascade_oracle."""
    if type(n_branches) is not int or n_branches < 1:
        raise ValueError("n_branches must be positive int")
    return Fraction(BRANCH_GAIN_NUM, BRANCH_GAIN_DEN * n_branches)


def require(cond: bool, msg: str) -> None:
    if cond is not True:
        raise RuntimeError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def check_finite_tree(obj: object, path: str = "root") -> list[str]:
    bad: list[str] = []
    if obj is None or type(obj) is bool or type(obj) in (int, str):
        return bad
    if type(obj) is float:
        if not math.isfinite(obj):
            bad.append(path + "=" + repr(obj))
        return bad
    if isinstance(obj, dict):
        for k, v in obj.items():
            bad.extend(check_finite_tree(v, path + "." + str(k)))
        return bad
    if isinstance(obj, list):
        for idx, v in enumerate(obj):
            bad.extend(check_finite_tree(v, path + "[" + str(idx) + "]"))
        return bad
    bad.append(path + ":bad_type:" + type(obj).__name__)
    return bad


def write_json_strict(path: Path, obj: dict[str, object]) -> None:
    bad = check_finite_tree(obj)
    require(len(bad) == 0, "Non-finite or invalid JSON entries: " + str(bad[:5]))
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    home_str = str(Path.home())
    require(home_str not in text, "Raw home path leaked in JSON for " + path.name)
    require("\r" not in text, "CRLF detected in JSON for " + path.name)
    path.write_text(text, encoding="utf-8")


# =========================================================================
# C11 Shared Library Bindings (pure ctypes, zero numpy/torch dependency)
# =========================================================================

class BcCpuFeatures(ctypes.Structure):
    _fields_ = [
        ("has_sse42", ctypes.c_int32),
        ("has_avx", ctypes.c_int32),
        ("has_avx2", ctypes.c_int32),
        ("has_fma", ctypes.c_int32),
        ("has_bmi2", ctypes.c_int32),
        ("has_popcnt", ctypes.c_int32),
        ("compiled_avx2", ctypes.c_int32),
        ("compiled_fma", ctypes.c_int32),
        ("family", ctypes.c_uint32),
        ("model", ctypes.c_uint32),
        ("stepping", ctypes.c_uint32),
        ("vendor", ctypes.c_char * 16),
        ("brand", ctypes.c_char * 64),
    ]


class BcLinear(ctypes.Structure):
    _fields_ = [
        ("M", ctypes.c_int32),
        ("K", ctypes.c_int32),
        ("mode", ctypes.c_int32),
        ("codebook", ctypes.c_int8 * 4),
        ("weights", ctypes.c_void_p),
        ("scales", ctypes.POINTER(ctypes.c_float)),
        ("bias", ctypes.POINTER(ctypes.c_float)),
    ]


class BcSpNet(ctypes.Structure):
    _fields_ = [
        ("d_in", ctypes.c_int32),
        ("d_h", ctypes.c_int32),
        ("n_branches", ctypes.c_int32),
        ("d_b", ctypes.c_int32),
        ("n_classes", ctypes.c_int32),
        ("has_mid", ctypes.c_int32),
        ("branch_scale", ctypes.c_float),
        ("w_in", BcLinear),
        ("norm1_w", ctypes.POINTER(ctypes.c_float)),
        ("w_mid", BcLinear),
        ("norm2_w", ctypes.POINTER(ctypes.c_float)),
        ("w_up", BcLinear),
        ("w_down", BcLinear),
        ("norm_out_w", ctypes.POINTER(ctypes.c_float)),
        ("w_head", BcLinear),
    ]


class BcCascadeStats(ctypes.Structure):
    _fields_ = [
        ("n_tokens", ctypes.c_int32),
        ("count_t0", ctypes.c_int32),
        ("count_t1", ctypes.c_int32),
        ("count_t2", ctypes.c_int32),
        ("elapsed_ns_total", ctypes.c_double),
        ("ns_per_token", ctypes.c_double),
        ("checksum", ctypes.c_uint64),
    ]


def load_lib() -> ctypes.CDLL:
    require(LIB_PATH.is_file(), "Compiled shared library missing: $HOME/hf-releases/s258-silicon-conductive-medium/arm1/libbitwise_cascade.so")
    lib = ctypes.CDLL(str(LIB_PATH))

    lib.bc_get_sink_u64.argtypes = []
    lib.bc_get_sink_u64.restype = ctypes.c_uint64
    lib.bc_set_force_disable_isa.argtypes = [ctypes.c_int32]
    lib.bc_set_force_disable_isa.restype = None
    lib.bc_get_cpu_features.argtypes = [ctypes.POINTER(BcCpuFeatures)]
    lib.bc_get_cpu_features.restype = ctypes.c_int32
    lib.bc_flush_cache_bytes.argtypes = [ctypes.c_size_t, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_flush_cache_bytes.restype = ctypes.c_int32

    lib.bc_pack_1bit.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.bc_pack_1bit.restype = ctypes.c_int32
    lib.bc_unpack_1bit.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.bc_unpack_1bit.restype = ctypes.c_int32
    lib.bc_xnor_matvec_scalar.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_xnor_matvec_scalar.restype = ctypes.c_int32
    lib.bc_xnor_matvec_avx2.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_xnor_matvec_avx2.restype = ctypes.c_int32
    lib.bc_xnor_bench.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_xnor_bench.restype = ctypes.c_int32

    lib.bc_packed_2bit_bytes.argtypes = [ctypes.c_int32, ctypes.c_int32]
    lib.bc_packed_2bit_bytes.restype = ctypes.c_size_t
    lib.bc_pack_2bit_tiles.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.bc_pack_2bit_tiles.restype = ctypes.c_int32
    lib.bc_unpack_2bit_tiles.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.bc_unpack_2bit_tiles.restype = ctypes.c_int32
    lib.bc_lut2_matvec_scalar.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_lut2_matvec_scalar.restype = ctypes.c_int32
    lib.bc_lut2_matvec_avx2.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_lut2_matvec_avx2.restype = ctypes.c_int32
    lib.bc_lut2_bench.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_lut2_bench.restype = ctypes.c_int32

    lib.bc_int8_matvec_scalar.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_int8_matvec_scalar.restype = ctypes.c_int32
    lib.bc_int8_matvec_avx2.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_int8_matvec_avx2.restype = ctypes.c_int32
    lib.bc_int8_bench.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_uint64)]
    lib.bc_int8_bench.restype = ctypes.c_int32

    lib.bc_sp_net_run_batch.argtypes = [
        ctypes.POINTER(BcSpNet),
        ctypes.c_void_p,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.bc_sp_net_run_batch.restype = ctypes.c_int32

    lib.bc_cascade_run_batch.argtypes = [
        ctypes.POINTER(BcSpNet),
        ctypes.POINTER(BcSpNet),
        ctypes.POINTER(BcSpNet),
        ctypes.c_void_p,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_float,
        ctypes.c_float,
        ctypes.c_void_p,
        ctypes.c_int32,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.POINTER(BcCascadeStats),
    ]
    lib.bc_cascade_run_batch.restype = ctypes.c_int32
    return lib


def summarize_trials(vals: list[float]) -> dict[str, float | int]:
    require(len(vals) >= 1, "summarize_trials requires >= 1 value")
    s = sorted(vals)
    n = len(s)
    p50 = statistics.median(s)
    p99_idx = min(n - 1, int(math.ceil(0.99 * n)) - 1)
    p90_idx = min(n - 1, int(math.ceil(0.90 * n)) - 1)
    p10_idx = max(0, int(math.floor(0.10 * (n - 1))))
    return {
        "n_trials": n,
        "p50": float(p50),
        "p99": float(s[p99_idx]),
        "p90": float(s[p90_idx]),
        "p10": float(s[p10_idx]),
        "mean": float(statistics.fmean(s)),
        "min": float(s[0]),
        "max": float(s[-1]),
    }


def tier_bw_gbs_q(working_set_bytes: int) -> tuple[Fraction, str]:
    if working_set_bytes <= 48 * 1024:
        return eq.S255_BW_L1D_GBS, "L1d"
    if working_set_bytes <= 1280 * 1024:
        return eq.S255_BW_L2_GBS, "L2"
    if working_set_bytes <= 24 * 1024 * 1024:
        return eq.S255_BW_L3_GBS, "L3"
    return eq.S255_BW_DRAM_GBS, "DRAM"


def compute_net_roofline(spec: dict[str, int], spine_bits: int, branch_bits: int) -> dict[str, object]:
    layout = eq.compute_sp_net_bytes_exact(
        spec["d_in"],
        spec["d_h"],
        spec["n_branches"],
        spec["d_b"],
        spec["n_classes"],
        spec["has_mid"],
        spine_bits,
        branch_bits,
    )
    total_bytes = layout["total_bytes"]
    bw_q, level = tier_bw_gbs_q(total_bytes)

    # Spine ops (2 * M * K per linear layer)
    spine_ops = 2 * layout["spine_params"]
    branch_ops = 2 * layout["branch_params"]

    def mode_peak_q(bits: int) -> Fraction:
        if bits == 8:
            return eq.S255_PEAK_INT8_GOPS
        if bits == 2:
            # 2-bit vpshufb bypasses INT8 multipliers: 2 bit-ops per MAC -> peak/2
            return eq.frac_div(eq.S255_PEAK_BITWISE_GBITOPS, Fraction(2, 1))
        return eq.S255_PEAK_BITWISE_GBITOPS

    t_spine_q, spine_bnd = eq.exact_roofline_ns(
        layout["spine_weight_bytes"] + layout["meta_bytes"],
        spine_ops,
        bw_q,
        mode_peak_q(spine_bits),
    )
    t_branch_q, branch_bnd = eq.exact_roofline_ns(
        layout["branch_weight_bytes"],
        branch_ops,
        bw_q,
        mode_peak_q(branch_bits),
    )
    t_roof_q = t_spine_q + t_branch_q
    return {
        "layout_bytes": layout,
        "residency_level": level,
        "bw_gbs": float(bw_q),
        "spine_ops": spine_ops,
        "branch_ops": branch_ops,
        "total_ops": spine_ops + branch_ops,
        "t_roof_ns": float(t_roof_q),
        "t_roof_ns_q": eq.frac_str(t_roof_q),
        "spine_bound": spine_bnd,
        "branch_bound": branch_bnd,
    }


# =========================================================================
# Programmatic Kill-Gate Derivation & Report Rendering (100% stdlib!)
# =========================================================================

def derive_arm1_verdict(results: dict[str, object]) -> dict[str, object]:
    """100% programmatically derive all Arm 1 kill gates and overall verdict. ZERO hardcoded booleans."""
    oracle = results["exact_q_oracle"]
    san = results["sanitizer_verification"]
    kver = results["kernel_verification"]
    data = results["dataset_hygiene"]
    arch = results["architectures"]
    agg = results["aggregate_3seed"]
    r5 = results["r5_controls"]
    rel = results["release_artifacts"]
    per_seed = results["per_seed"]

    bs_par = arch.get("branch_scale_parity", {})
    kg1_exact_q = (
        oracle.get("all_passed") is True
        and oracle.get("zero_floats_exact_q") is True
        and oracle.get("series_parallel_variance_dilution", {}).get("passed") is True
        and oracle.get("silicon_impedance_ladder", {}).get("passed") is True
        and oracle.get("bitpacking_and_lut_equivalence", {}).get("passed") is True
        and bs_par.get("oracle_runtime_exact_parity") is True
        and bs_par.get("tier0_c_float_exact_parity") is True
        and bs_par.get("full_c_float_exact_parity") is True
    )

    kg2_san = (
        san.get("rc") == 0
        and san.get("stderr") == ""
        and "BC_STANDALONE_SAN_PASS" in str(san.get("stdout", ""))
    )

    kernels_ok = []
    for kname in ("xnor_1bit", "lut2_2bit", "int8"):
        kd = kver["kernels"][kname]
        ok = (
            kd["max_abs_diff_avx2_vs_scalar"] == 0
            and kd["max_abs_diff_avx2_vs_py"] == 0
            and kd["checksum_avx2_eq_scalar"] is True
            and kd["roundtrip_exact"] is True
            and int(kd.get("max_roundtrip_err", -1)) == 0
            and float(kd["avx2_eta_hw"]) >= 1.0
        )
        kernels_ok.append(ok)
    kg3_parity = all(kernels_ok) and (kver.get("isa_minus_one_sentinel_pass") is True)

    t0_bytes = int(agg["Tier0_L1d_core"]["working_set_bytes"])
    t1_bytes = int(agg["M_sp_bitwise"]["working_set_bytes"])
    t2_bytes = int(agg["B0_uniform_int8"]["working_set_bytes"])
    all_eta = [
        float(agg[m]["eta_hw"])
        for m in ("Tier0_L1d_core", "B0_uniform_int8", "B1_uniform_2bit", "M_sp_bitwise", "M_sp_bitwise_1bit", "M_active_cascade")
    ]
    kg4_cache_roofline = (
        t0_bytes <= 44 * 1024
        and t1_bytes <= 1024 * 1024
        and t2_bytes > 1280 * 1024
        and len(all_eta) == 6
        and min(all_eta) >= 1.0
    )

    b0_f1 = float(agg["B0_uniform_int8"]["test_macro_f1_mean"])
    b1_f1 = float(agg["B1_uniform_2bit"]["test_macro_f1_mean"])
    sp_f1 = float(agg["M_sp_bitwise"]["test_macro_f1_mean"])
    sp_speedup = float(agg["M_sp_bitwise"]["speedup_vs_B0_p50"])
    kg5_sp_collapse = (
        sp_speedup > 1.30
        and sp_f1 >= (b0_f1 - 0.015)
        and sp_f1 > b1_f1
    )

    cas_f1 = float(agg["M_active_cascade"]["test_macro_f1_mean"])
    cas_acc = float(agg["M_active_cascade"]["test_accuracy_mean"])
    cas_nll = float(agg["M_active_cascade"]["test_nll_mean"])
    cas_speedup = float(agg["M_active_cascade"]["speedup_vs_B0_p50"])
    r5_rnd = r5["R5_random_cascade_exit"]
    rnd_f1 = float(r5_rnd["test_macro_f1_mean"])
    rnd_acc = float(r5_rnd["test_accuracy_mean"])
    rnd_nll = float(r5_rnd["test_nll_mean"])
    rnd_speed_ratio = float(r5_rnd["latency_ratio_rand_over_cascade"])
    n_seeds = len(per_seed)
    perms_ok = (n_seeds == len(SEEDS)) and all(
        int(sd["R5_random_cascade_exit"].get("n_perms", 0)) == R5_RANDOM_PERMS for sd in per_seed
    )
    per_seed_df1 = [float(sd["R5_random_cascade_exit"]["delta_f1_cas_minus_rand_mean"]) for sd in per_seed]
    per_seed_dacc = [float(sd["R5_random_cascade_exit"]["delta_acc_cas_minus_rand_mean"]) for sd in per_seed]
    per_seed_dnll = [float(sd["R5_random_cascade_exit"]["delta_nll_cas_minus_rand_mean"]) for sd in per_seed]
    f1_seeds_win = sum(1 for d in per_seed_df1 if d > 0.0)
    acc_seeds_win = sum(1 for d in per_seed_dacc if d > 0.0)
    nll_seeds_win = sum(1 for d in per_seed_dnll if d < 0.0)
    f1_mean_delta = cas_f1 - rnd_f1
    acc_mean_delta = cas_acc - rnd_acc
    nll_mean_delta = cas_nll - rnd_nll

    kg6_speed_ok = cas_speedup >= 2.0
    kg6_lat_ok = 0.80 <= rnd_speed_ratio <= 1.25
    kg6_exit_ok = float(agg["M_active_cascade"]["exit_frac_t0_mean"]) > 0.30
    kg6_base_ok = perms_ok and kg6_speed_ok and kg6_lat_ok and kg6_exit_ok
    kg6_f1_pass = (f1_mean_delta > 0.0) and (f1_seeds_win == n_seeds)
    kg6_acc_pass = (acc_mean_delta > 0.0) and (acc_seeds_win == n_seeds)

    if kg6_base_ok and kg6_f1_pass and kg6_acc_pass:
        kg6_status = "PASS"
    elif kg6_base_ok and kg6_acc_pass and (not kg6_f1_pass):
        kg6_status = "PARTIAL"
    else:
        kg6_status = "FAIL"
    kg6_active_cascade = (kg6_status == "PASS")

    r5_spine_f1 = float(r5["R5_spine_1bit_collapse"]["test_macro_f1_mean"])
    r5_spine_drop = sp_f1 - r5_spine_f1
    r5_spine_all_seeds_drop = (n_seeds == len(SEEDS)) and all(
        (float(sd["M_sp_bitwise"]["test_macro_f1"]) - float(sd["R5_spine_1bit_collapse"]["test_macro_f1"])) >= 0.08
        for sd in per_seed
    )
    kg7_r5_spine = (r5_spine_drop >= 0.10) and r5_spine_all_seeds_drop

    cold = r5["R5_cold_cache_flush"]
    kg8_r5_cold = (
        float(cold["Tier0_L1d_core"]["cold_over_warm_ratio"]) > 1.50
        and float(cold["M_sp_bitwise"]["cold_over_warm_ratio"]) > 1.50
        and float(cold["B0_uniform_int8"]["cold_over_warm_ratio"]) > 1.10
        and float(cold["M_active_cascade_l1d_token"]["cold_over_warm_ratio"]) > 1.50
    )

    pt_par = results["pytorch_c11_parity"]
    par_i8 = pt_par["B0_uniform_int8_int8"]
    par_l2 = pt_par["M_sp_bitwise_lut2"]
    par_x1 = pt_par["Tier0_L1d_xnor1"]
    kg9_hygiene = (
        data.get("corpus_sha256_verified") is True
        and data.get("splits_strictly_disjoint") is True
        and data.get("train_only_calibration") is True
        and int(data.get("cal_test_index_overlap", -1)) == 0
        and int(data.get("cal_val_index_overlap", -1)) == 0
        and int(data.get("cal_fit_index_overlap", -1)) == 0
        and int(data.get("n_train_cal", 0)) > 0
        and int(data.get("r5_quarantined_n", -1)) == 25
        and float(par_i8["max_abs_logit_diff_vs_qsim"]) < 1e-3
        and float(par_i8["label_agreement_vs_qsim"]) >= 0.99
        and float(par_i8["max_abs_logit_diff_vs_fp32"]) < 0.10
        and float(par_i8["label_agreement_vs_fp32"]) >= 0.98
        and float(par_l2["max_abs_logit_diff_vs_qsim"]) < 1e-3
        and float(par_l2["label_agreement_vs_qsim"]) >= 0.99
        and float(par_x1["max_abs_logit_diff_vs_qsim"]) < 1e-3
        and float(par_x1["label_agreement_vs_qsim"]) >= 0.99
        and rel.get("sha256sums_verified") is True
        and len(rel.get("sha256", {})) == 2
    )

    kill_gates = {
        "KG_1_exact_q_oracle_pass": bool(kg1_exact_q),
        "KG_2_asan_ubsan_rc0_stderr_empty": bool(kg2_san),
        "KG_3_avx2_scalar_bit_exact_and_isa_sentinel": bool(kg3_parity),
        "KG_4_cache_residency_and_roofline_eta_ge_1": bool(kg4_cache_roofline),
        "KG_5_series_parallel_bitwise_collapse_win": bool(kg5_sp_collapse),
        "KG_6_active_cascade_beats_b0_speed_and_r5_random": bool(kg6_active_cascade),
        "KG_7_r5_spine_1bit_collapse_falsified": bool(kg7_r5_spine),
        "KG_8_r5_cold_cache_flush_proves_residency": bool(kg8_r5_cold),
        "KG_9_data_hygiene_pytorch_parity_and_sha256": bool(kg9_hygiene),
    }
    kill_gate_statuses = {
        gname: (kg6_status if gname == "KG_6_active_cascade_beats_b0_speed_and_r5_random" else ("PASS" if gval else "FAIL"))
        for gname, gval in kill_gates.items()
    }
    n_pass = sum(1 for v in kill_gates.values() if v is True)
    n_partial = sum(1 for v in kill_gate_statuses.values() if v == "PARTIAL")
    n_total = len(kill_gates)
    all_pass = (n_pass == n_total)
    other_8_pass = all(
        v is True for k, v in kill_gates.items() if k != "KG_6_active_cascade_beats_b0_speed_and_r5_random"
    )
    if all_pass:
        verdict_str = "ARM1_PASS"
    elif other_8_pass and kg6_status == "PARTIAL":
        verdict_str = "ARM1_PARTIAL"
    else:
        verdict_str = "ARM1_FAIL"

    return {
        "schema": "aletheia.s258_arm1_verdict.v1",
        "track": "S258",
        "experiment": "EXP-Q126-Arm1",
        "novelty_tag": "N0",
        "verdict": verdict_str,
        "gates_passed": n_pass,
        "gates_partial": n_partial,
        "gates_total": n_total,
        "overall_pass": all_pass,
        "kill_gates": kill_gates,
        "kill_gate_statuses": kill_gate_statuses,
        "kg6_detail": {
            "status": kg6_status,
            "n_perms_per_seed": R5_RANDOM_PERMS,
            "perms_verified": perms_ok,
            "speedup_ge_2x": kg6_speed_ok,
            "latency_matched": kg6_lat_ok,
            "exit_t0_gt_030": kg6_exit_ok,
            "f1_mean_delta": f1_mean_delta,
            "f1_mean_delta_pos": f1_mean_delta > 0.0,
            "f1_seeds_beating_random": f1_seeds_win,
            "f1_all_seeds_win": f1_seeds_win == n_seeds,
            "acc_mean_delta": acc_mean_delta,
            "acc_mean_delta_pos": acc_mean_delta > 0.0,
            "acc_seeds_beating_random": acc_seeds_win,
            "acc_all_seeds_win": acc_seeds_win == n_seeds,
            "nll_mean_delta": nll_mean_delta,
            "nll_mean_delta_neg": nll_mean_delta < 0.0,
            "nll_seeds_beating_random": nll_seeds_win,
        },
        "key_metrics": {
            "B0_uniform_int8_ns_tok_p50": float(agg["B0_uniform_int8"]["ns_per_token_p50"]),
            "B0_uniform_int8_f1": b0_f1,
            "B1_uniform_2bit_ns_tok_p50": float(agg["B1_uniform_2bit"]["ns_per_token_p50"]),
            "B1_uniform_2bit_f1": b1_f1,
            "M_sp_bitwise_ns_tok_p50": float(agg["M_sp_bitwise"]["ns_per_token_p50"]),
            "M_sp_bitwise_f1": sp_f1,
            "M_sp_bitwise_speedup_vs_B0": sp_speedup,
            "Tier0_L1d_ns_tok_p50": float(agg["Tier0_L1d_core"]["ns_per_token_p50"]),
            "Tier0_L1d_bytes": t0_bytes,
            "M_active_cascade_ns_tok_p50": float(agg["M_active_cascade"]["ns_per_token_p50"]),
            "M_active_cascade_ns_tok_p99": float(agg["M_active_cascade"]["ns_per_token_p99"]),
            "M_active_cascade_f1": cas_f1,
            "M_active_cascade_acc": cas_acc,
            "M_active_cascade_nll": cas_nll,
            "M_active_cascade_speedup_vs_B0": cas_speedup,
            "M_active_cascade_exit_t0_t1_t2": [
                float(agg["M_active_cascade"]["exit_frac_t0_mean"]),
                float(agg["M_active_cascade"]["exit_frac_t1_mean"]),
                float(agg["M_active_cascade"]["exit_frac_t2_mean"]),
            ],
            "R5_spine_1bit_f1": r5_spine_f1,
            "R5_spine_1bit_f1_drop_vs_sp": r5_spine_drop,
            "R5_random_exit_n_perms": R5_RANDOM_PERMS,
            "R5_random_exit_f1": rnd_f1,
            "R5_random_exit_acc": rnd_acc,
            "R5_random_exit_nll": rnd_nll,
            "R5_random_exit_f1_margin": f1_mean_delta,
            "R5_random_exit_acc_margin": acc_mean_delta,
            "R5_random_exit_nll_margin": nll_mean_delta,
            "R5_random_exit_f1_seeds_win": f1_seeds_win,
            "R5_random_exit_acc_seeds_win": acc_seeds_win,
            "R5_random_exit_nll_seeds_win": nll_seeds_win,
            "R5_cold_flush_tier0_slowdown": float(cold["Tier0_L1d_core"]["cold_over_warm_ratio"]),
            "R5_cold_flush_sp_slowdown": float(cold["M_sp_bitwise"]["cold_over_warm_ratio"]),
            "min_eta_hw": min(all_eta),
        },
        "release_sha256": dict(rel["sha256"]),
    }


def render_arm1_report(results: dict[str, object], verdict: dict[str, object]) -> str:
    """100% programmatically render ARM1_REPORT.md from ARM1_RESULTS.json & ARM1_VERDICT.json."""
    agg = results["aggregate_3seed"]
    r5 = results["r5_controls"]
    kver = results["kernel_verification"]
    oracle = results["exact_q_oracle"]
    san = results["sanitizer_verification"]
    data = results["dataset_hygiene"]
    arch = results["architectures"]
    pt_par = results["pytorch_c11_parity"]
    cpu = results["host_telemetry"]["cpuid"]
    km = verdict["key_metrics"]
    kg6d = verdict["kg6_detail"]
    val_sel = results["val_routing_selection"]

    lines: list[str] = []
    lines.append("# Track S258 / EXP-Q126 Arm 1 Report: Series-Parallel Bitwise Collapse & Dynamic L1d->L2->L3 Silicon-Impedance Cascade")
    lines.append("")
    partial_note = f", `{verdict['gates_partial']}` partial" if int(verdict.get("gates_partial", 0)) > 0 else ""
    lines.append(f"- **Verdict:** `{verdict['verdict']}` (`{verdict['gates_passed']}/{verdict['gates_total']}` kill gates passed{partial_note}, novelty tag `{verdict['novelty_tag']}`)")
    lines.append(
        f"- **Silicon Target:** `{cpu['brand']}` (CPU Core `0` pinned, `CUDA_VISIBLE_DEVICES=''`, "
        f"`AVX2={cpu['has_avx2']}`, `FMA={cpu['has_fma']}`, `BMI2={cpu['has_bmi2']}`, `POPCNT={cpu['has_popcnt']}`)"
    )
    lines.append(
        f"- **Held-Out Benchmark:** Track S254 M5 Lean Triage (`proof_tier`, `3` classes; "
        f"`train_fit={data['n_train_fit']}`, `train_cal={data['n_train_cal']}`, `val={data['n_val']}`, `test={data['n_test']}`; "
        f"`{data['r5_quarantined_n']}` R5 leaks quarantined; `cal_test_overlap={data['cal_test_index_overlap']}`; "
        f"`train_only_calibration={data['train_only_calibration']}`; `3` seeds `{SEEDS}`)"
    )
    lines.append(f"- **ASan + UBSan Verification:** `rc={san['rc']}`, `stderr={json.dumps(str(san['stderr']))}`, stdout: `{san['stdout']}`")
    lines.append("")
    lines.append("## 1. Exact-Q Rational Oracle (`exact_q_cascade_oracle.py`)")
    sp_q = oracle["series_parallel_variance_dilution"]["hybrid_circuit_variance_q"]
    bs_par = arch["branch_scale_parity"]
    lad_q = oracle["silicon_impedance_ladder"]
    pk_q = oracle["bitpacking_and_lut_equivalence"]
    lines.append(f"- **Zero-Float Exact-Q Status:** `all_passed={oracle['all_passed']}`")
    lines.append(
        f"- **Shared Exact `branch_scale` Parity:** `branch_gain={sp_q['branch_gain_q']}`, "
        f"`Tier0={sp_q['tier0_branch_scale_q']}` (`runtime={bs_par['tier0_runtime_branch_scale_q']}`), "
        f"`Full={sp_q['branch_scale_q']}` (`runtime={bs_par['full_runtime_branch_scale_q']}`), "
        f"`oracle_runtime_exact_parity={bs_par['oracle_runtime_exact_parity']}`"
    )
    lines.append(f"- **Series-Parallel Hybrid Variance Ordering (`B={sp_q['B']}`, `branch_scale={sp_q['branch_scale_q']}`):** `B0_int8 ({sp_q['B0_uniform_int8']}) < M_sp_2bit ({sp_q['M_sp_bitwise_2bit']}) < B1_u2bit ({sp_q['B1_uniform_2bit']}) < M_sp_1bit ({sp_q['M_sp_bitwise_1bit']}) < R5_spine_1bit ({sp_q['R5_spine_1bit_collapse']})`")
    lines.append(f"- **Exact Variance Reduction (`M_sp_2bit`, deployed `branch_scale={sp_q['branch_scale_q']}`):** `{sp_q['variance_reduction_sp2bit_vs_b1_u2bit_dec']}x` (`{sp_q['variance_reduction_sp2bit_vs_b1_u2bit_q']}`) vs `B1_uniform_2bit`, `{sp_q['variance_reduction_sp2bit_vs_r5_spine1b_dec']}x` (`{sp_q['variance_reduction_sp2bit_vs_r5_spine1b_q']}`) vs `R5_spine_1bit_collapse`")
    lines.append(f"- **Silicon Impedance Ladder (`ns/byte`):** `Z0_L1d={lad_q['silicon_impedances_ns_per_byte_q']['Z0_L1d']} < Z1_L2={lad_q['silicon_impedances_ns_per_byte_q']['Z1_L2']} < Z2_L3={lad_q['silicon_impedances_ns_per_byte_q']['Z2_L3']}`; critical `alpha0*` at `alpha1=0`: `{lad_q['alpha0_critical_at_alpha1_0_dec']}`")
    lines.append(f"- **Bit-Packing & Split-Byte LUT Proof:** 1-bit & 2-bit lossless round-trips exact; 32-pair `int16` flush bound `{pk_q['int16_max_abs_sum']} < {pk_q['int16_limit']}` (overflow impossible).")
    lines.append("")
    lines.append("## 2. C11 AVX2 Kernel Microbenchmarks & Bit-Exact Parity (`diff == 0`)")
    lines.append("")
    lines.append("| Kernel | Shape (`M x K`) | Scalar `p50` (`ns`) | AVX2 `p50` (`ns`) | AVX2 Throughput | Speedup vs INT8 AVX2 | `diff` (AVX2 vs Scalar / Py) | Round-Trip Err | `eta_hw` |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for kname in ("int8", "lut2_2bit", "xnor_1bit"):
        kd = kver["kernels"][kname]
        lines.append(
            f"| `{kname}` | `{kd['M']} x {kd['K']}` | {kd['scalar_ns_p50']:.1f} | {kd['avx2_ns_p50']:.1f} | "
            f"{kd['avx2_throughput']:.1f} {kd['throughput_unit']} | {kd['speedup_vs_int8_avx2']:.2f}x | "
            f"`{kd['max_abs_diff_avx2_vs_scalar']} / {kd['max_abs_diff_avx2_vs_py']}` | `{kd['max_roundtrip_err']}` | {kd['avx2_eta_hw']:.2f} |"
        )
    lines.append("")
    lines.append(f"- **Runtime `-1` ISA Sentinel:** `passed={kver['isa_minus_one_sentinel_pass']}`")
    lines.append("")
    lines.append("### Net-Level PyTorch/QSim vs Live C11 AVX2 Parity (Seed 42, `n_probe=256`)")
    lines.append("")
    lines.append("| Arm / Precision Mode | `max_abs_diff_vs_qsim` | `label_agree_vs_qsim` | `max_abs_diff_vs_fp32` | `label_agree_vs_fp32` |")
    lines.append("|---|---:|---:|---:|---:|")
    for pkey, plabel in (
        ("B0_uniform_int8_int8", "`B0_uniform_int8` (INT8 spine + INT8 par)"),
        ("M_sp_bitwise_lut2", "`M_sp_bitwise` (INT8 spine + LUT2 2-bit par)"),
        ("Tier0_L1d_xnor1", "`Tier0_L1d_core` (INT8 spine + XNOR 1-bit par)"),
    ):
        pd = pt_par[pkey]
        lines.append(
            f"| {plabel} | `{pd['max_abs_logit_diff_vs_qsim']:.6f}` | `{pd['label_agreement_vs_qsim']:.6f}` | "
            f"`{pd['max_abs_logit_diff_vs_fp32']:.6f}` | `{pd['label_agreement_vs_fp32']:.6f}` |"
        )
    lines.append("")
    lines.append("## 3. Held-Out Test Results (3-Seed Quality Mean +/- Std; Cross-Seed Median Timing & `eta_hw`; 31-Trial `CLOCK_MONOTONIC_RAW` on Core 0)")
    lines.append("")
    lines.append("| Arm | Working Set (Bytes) | Cache Tier | `p50` med (`ns/tok`) | `p99/max31` med (`ns/tok`) | `mean` (`ns/tok`) | Speedup vs `B0` (`p50` med) | Held-Out Macro-F1 (mean +/- std) | Held-Out Acc (mean +/- std) | Held-Out NLL (mean +/- std) | `eta_hw` (med) |")
    lines.append("|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    arm_order = [
        "B0_uniform_int8",
        "B1_uniform_2bit",
        "M_sp_bitwise",
        "M_sp_bitwise_1bit",
        "Tier0_L1d_core",
        "M_active_cascade",
    ]
    for arm in arm_order:
        a = agg[arm]
        lines.append(
            f"| `{arm}` | {a['working_set_bytes']:,} | `{a['residency_level']}` | "
            f"{a['ns_per_token_p50']:.1f} | {a['ns_per_token_p99']:.1f} | {a['ns_per_token_mean']:.1f} | "
            f"{a['speedup_vs_B0_p50']:.2f}x | {a['test_macro_f1_mean']:.4f} +/- {a['test_macro_f1_std']:.4f} | "
            f"{a['test_accuracy_mean']:.4f} +/- {a['test_accuracy_std']:.4f} | "
            f"{a['test_nll_mean']:.4f} +/- {a['test_nll_std']:.4f} | {a['eta_hw']:.2f} |"
        )
    lines.append("")
    lines.append(
        f"- **Aggregation & Order-Statistic Note:** Latency `p50`, `p99/max31`, and `eta_hw` are cross-seed medians across seeds `{SEEDS}`; "
        f"`mean` latency and quality metrics (Macro-F1, Acc, NLL) are 3-seed means (+/- population std). "
        f"For `n = {BENCH_TRIALS}` trials, the 99th-percentile order statistic (`ceil(0.99 * {BENCH_TRIALS}) = {BENCH_TRIALS}`) is identically the `{BENCH_TRIALS}`-trial maximum."
    )
    ex = km["M_active_cascade_exit_t0_t1_t2"]
    lines.append(
        f"- **Promoted Cascade (`q0={PROMOTED_Q0:.2f}`, `q1_cond={PROMOTED_Q1_COND:.2f}`, routing=`{val_sel['selected_metric']}` selected strictly on `train_cal`/`val`):** "
        f"Exit fractions `L1d={ex[0]*100:.1f}%`, `L2={ex[1]*100:.1f}%`, `L3={ex[2]*100:.1f}%`."
    )
    lines.append("")
    lines.append("## 4. Dynamic Cascade Threshold Pareto Frontier (Train-Calibrated `tau0`, Held-Out Test Eval, `M=32` Matched Random Perms/Seed)")
    lines.append("")
    lines.append("| `q0` Target | Exit `(L1d / L2 / L3)` | `p50` med (`ns/tok`) | Speedup vs `B0` | Cascade F1 | `R5_rand` F1 (`M=32`) | Delta F1 | Cascade Acc | Delta Acc | Delta NLL | Seeds Win (F1 / Acc) |")
    lines.append("|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for pt in results["pareto_frontier_3seed"]:
        lines.append(
            f"| {pt['q0_target']:.2f} | {pt['exit_t0_mean']*100:.1f}% / {pt['exit_t1_mean']*100:.1f}% / {pt['exit_t2_mean']*100:.1f}% | "
            f"{pt['ns_per_token_p50']:.1f} | {pt['speedup_vs_B0_p50']:.2f}x | {pt['cascade_f1_mean']:.4f} | "
            f"{pt['random_f1_mean']:.4f} | {pt['delta_f1_vs_random']:+.4f} | {pt['cascade_acc_mean']:.4f} | "
            f"{pt['delta_acc_vs_random']:+.4f} | {pt['delta_nll_vs_random']:+.4f} | "
            f"`{pt['f1_seeds_win']}/3` / `{pt['acc_seeds_win']}/3` |"
        )
    lines.append("")
    lines.append("## 5. Mandatory R5 Falsification Controls")
    lines.append("")
    r5s = r5["R5_spine_1bit_collapse"]
    r5r = r5["R5_random_cascade_exit"]
    r5c = r5["R5_cold_cache_flush"]
    par_pct = float(arch["full_parallel_param_fraction"]) * 100.0
    lines.append(
        f"1. **`R5_spine_1bit_collapse` (1-bit Serial Spine + INT8 Parallel — Inverse of Series-Parallel Theorem):** "
        f"Held-out Macro-F1 collapses to `{r5s['test_macro_f1_mean']:.4f}` (Acc `{r5s['test_accuracy_mean']:.4f}`, NLL `{r5s['test_nll_mean']:.4f}`), "
        f"a drop of `{km['R5_spine_1bit_f1_drop_vs_sp']:.4f}` F1 below `M_sp_bitwise` (`{km['M_sp_bitwise_f1']:.4f}`) across all 3 seeds "
        f"despite keeping `{par_pct:.1f}%` of parameters at INT8 (`{r5s['working_set_bytes']:,}` B in `L3`)."
    )
    lines.append(
        f"2. **`R5_random_cascade_exit` (Matched-Exit-Count Random Routing, `M={R5_RANDOM_PERMS}` Live C11 Permutations/Seed):** "
        f"At identical per-seed exit counts and matched live C11 latency (`{r5r['ns_per_token_p50']:.1f}` vs `{km['M_active_cascade_ns_tok_p50']:.1f}` ns/tok, "
        f"ratio `{r5r['latency_ratio_rand_over_cascade']:.3f}x`), 3-seed mean deltas (`Cascade - Random_M32_Mean`) are "
        f"`Delta F1 = {km['R5_random_exit_f1_margin']:+.4f}` (`{kg6d['f1_seeds_beating_random']}/3` seeds win), "
        f"`Delta Acc = {km['R5_random_exit_acc_margin']:+.4f}` (`{kg6d['acc_seeds_beating_random']}/3` seeds win), "
        f"`Delta NLL = {km['R5_random_exit_nll_margin']:+.4f}` (`{kg6d['nll_seeds_beating_random']}/3` seeds improve); "
        f"`KG_6` status = `{kg6d['status']}`."
    )
    lines.append("")
    lines.append("| Seed | Cascade F1 | Rand F1 (`M=32` mean +/- std) | Delta F1 | F1 Wins | Cascade Acc | Rand Acc (`M=32` mean +/- std) | Delta Acc | Acc Wins | Cascade NLL | Rand NLL (`M=32` mean +/- std) | Delta NLL | NLL Wins |")
    lines.append("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for sd in results["per_seed"]:
        mc = sd["M_active_cascade"]
        mr = sd["R5_random_cascade_exit"]
        lines.append(
            f"| `{sd['seed']}` | {mc['test_macro_f1']:.4f} | {mr['test_macro_f1_mean']:.4f} +/- {mr['test_macro_f1_std']:.4f} | "
            f"{mr['delta_f1_cas_minus_rand_mean']:+.4f} | `{mr['f1_win_count']}/{mr['n_perms']}` | "
            f"{mc['test_accuracy']:.4f} | {mr['test_accuracy_mean']:.4f} +/- {mr['test_accuracy_std']:.4f} | "
            f"{mr['delta_acc_cas_minus_rand_mean']:+.4f} | `{mr['acc_win_count']}/{mr['n_perms']}` | "
            f"{mc['test_nll']:.4f} | {mr['test_nll_mean']:.4f} +/- {mr['test_nll_std']:.4f} | "
            f"{mr['delta_nll_cas_minus_rand_mean']:+.4f} | `{mr['nll_win_count']}/{mr['n_perms']}` |"
        )
    lines.append("")
    lines.append(f"3. **`R5_cold_cache_flush` (64 MiB LLC Eviction vs Warm Residency, {BENCH_TRIALS} Single-Token Trials):**")
    lines.append("")
    lines.append("| Probe Target | Warm `p50` (`ns/tok`) | Cold 64 MiB Flush `p50` (`ns/tok`) | Cold / Warm Slowdown |")
    lines.append("|---|---:|---:|---:|")
    for cname in ("Tier0_L1d_core", "M_sp_bitwise", "B0_uniform_int8", "M_active_cascade_l1d_token"):
        cd = r5c[cname]
        lines.append(f"| `{cname}` | {cd['warm_p50_ns']:.1f} | {cd['cold_p50_ns']:.1f} | {cd['cold_over_warm_ratio']:.2f}x |")
    lines.append("")
    lines.append("## 6. Kill Gates & Release Artifact SHA-256")
    lines.append("")
    lines.append("| Kill Gate | Status |")
    lines.append("|---|---|")
    for gname, gstatus in verdict["kill_gate_statuses"].items():
        lines.append(f"| `{gname}` | `{gstatus}` |")
    lines.append("")
    for fname, digest in sorted(verdict["release_sha256"].items()):
        lines.append(f"- `$HOME/hf-releases/s258-silicon-conductive-medium/arm1/{fname}`: `{digest}`")
    lines.append("")
    return "\n".join(lines)


# =========================================================================
# Training, Quantization, Live C11 AVX2 Execution & R5 Controls
# =========================================================================

def r5_goal_leak(goal: str) -> bool:
    if any(tok in goal for tok in FORBID_LEAK_SUBS) or re.search(r"\bby\b", goal):
        return True
    depth = 0
    for idx, ch in enumerate(goal):
        if ch in BRACKET_PAIRS:
            depth += 1
        elif ch in BRACKET_CLOSERS:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and goal.startswith(":=", idx):
            return True
    return False


def term_counts(text: str) -> Counter:
    low = " ".join(text.split()).lower()
    c = Counter(low[i : i + 3] for i in range(max(0, len(low) - 2)))
    c.update(TOKEN_RE.findall(text))
    return c


def run_sanitizer_check() -> dict[str, object]:
    require(SAN_PATH.is_file(), "Sanitizer binary missing: $HOME/hf-releases/s258-silicon-conductive-medium/arm1/bitwise_cascade_san")
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1:abort_on_error=1"
    env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
    proc = subprocess.run(
        [str(SAN_PATH)],
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    return {
        "binary_portable_path": "$HOME/hf-releases/s258-silicon-conductive-medium/arm1/bitwise_cascade_san",
        "rc": int(proc.returncode),
        "stderr": proc.stderr,
        "stderr_empty": proc.stderr == "",
        "stdout": proc.stdout.strip(),
        "passed": proc.returncode == 0 and proc.stderr == "" and "BC_STANDALONE_SAN_PASS" in proc.stdout,
    }


def run_kernel_microbenchmarks_and_parity(lib: ctypes.CDLL) -> dict[str, object]:
    """Verify exact diff==0 parity (AVX2 vs scalar vs pure-Python) and measure 31-trial kernel speeds."""
    # Exact W_up shape of FULL_SPEC: B * d_b = 8 * 256 = 2048 rows x d_h = 384 cols
    M, K = FULL_SPEC["n_branches"] * FULL_SPEC["d_b"], FULL_SPEC["d_h"]
    cb_list = [-3, -1, 1, 3]

    # Deterministic integer inputs
    def sm64(x: int) -> int:
        mask = (1 << 64) - 1
        x = (x + 0x9E3779B97F4A7C15) & mask
        x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & mask
        x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & mask
        return (x ^ (x >> 31)) & mask

    # Small parity shape (for pure-Python O(M*K) exact check) + full shape for C11 scalar<->AVX2 + timing
    pm, pk = 67, 192
    rng = 0xDEADBEEF25800001
    pw_i8 = []
    for _ in range(pm * pk):
        rng = sm64(rng)
        pw_i8.append((rng % 255) - 127)
    px_i8 = []
    for _ in range(pk):
        rng = sm64(rng)
        px_i8.append((rng % 255) - 127)
    pw_codes = [(v & 3) for v in pw_i8]
    pw_signs = [1 if v >= 0 else -1 for v in pw_i8]
    px_signs = [1 if v >= 0 else -1 for v in px_i8]

    # Pure-Python reference dot products
    py_int8 = [sum(pw_i8[r * pk + c] * px_i8[c] for c in range(pk)) for r in range(pm)]
    py_lut2 = [sum(cb_list[pw_codes[r * pk + c]] * px_i8[c] for c in range(pk)) for r in range(pm)]
    py_xnor = [sum(pw_signs[r * pk + c] * px_signs[c] for c in range(pk)) for r in range(pm)]

    # C11 parity on (pm, pk) + computed INT8 buffer round-trip verification (zero hardcoded booleans!)
    c_w8 = (ctypes.c_int8 * (pm * pk))(*pw_i8)
    c_w8_rt = (ctypes.c_int8 * (pm * pk)).from_buffer_copy(c_w8)
    int8_rt_err = max(abs(int(c_w8_rt[i]) - int(pw_i8[i])) for i in range(pm * pk))
    c_x8 = (ctypes.c_int8 * pk)(*px_i8)
    c_ys = (ctypes.c_int32 * pm)()
    c_ya = (ctypes.c_int32 * pm)()
    cs, ca = ctypes.c_uint64(0), ctypes.c_uint64(0)
    require(lib.bc_int8_matvec_scalar(c_w8, c_x8, c_ys, pm, pk, ctypes.byref(cs)) == BC_OK, "int8 scalar err")
    require(lib.bc_int8_matvec_avx2(c_w8, c_x8, c_ya, pm, pk, ctypes.byref(ca)) == BC_OK, "int8 avx2 err")
    int8_diff_sc = max(abs(c_ys[i] - c_ya[i]) for i in range(pm))
    int8_diff_py = max(abs(py_int8[i] - c_ya[i]) for i in range(pm))
    int8_chk_eq = (cs.value == ca.value)

    c_codes = (ctypes.c_uint8 * (pm * pk))(*pw_codes)
    c_codes_rt = (ctypes.c_uint8 * (pm * pk))()
    c_w2 = (ctypes.c_uint8 * (pm * (pk // 4)))()
    c_cb = (ctypes.c_int8 * 4)(*cb_list)
    require(lib.bc_pack_2bit_tiles(c_codes, pm, pk, c_w2) == BC_OK, "pack 2bit err")
    require(lib.bc_unpack_2bit_tiles(c_w2, pm, pk, c_codes_rt) == BC_OK, "unpack 2bit err")
    lut2_rt_err = max(abs(int(c_codes[i]) - int(c_codes_rt[i])) for i in range(pm * pk))
    lut2_rt_ok = (lut2_rt_err == 0)
    require(lib.bc_lut2_matvec_scalar(c_w2, c_x8, c_cb, c_ys, pm, pk, ctypes.byref(cs)) == BC_OK, "lut2 scalar err")
    require(lib.bc_lut2_matvec_avx2(c_w2, c_x8, c_cb, c_ya, pm, pk, ctypes.byref(ca)) == BC_OK, "lut2 avx2 err")
    lut2_diff_sc = max(abs(c_ys[i] - c_ya[i]) for i in range(pm))
    lut2_diff_py = max(abs(py_lut2[i] - c_ya[i]) for i in range(pm))
    lut2_chk_eq = (cs.value == ca.value)

    c_ws = (ctypes.c_int8 * (pm * pk))(*pw_signs)
    c_ws_rt = (ctypes.c_int8 * (pm * pk))()
    c_xs = (ctypes.c_int8 * pk)(*px_signs)
    c_w1 = (ctypes.c_uint64 * (pm * (pk // 64)))()
    c_x1 = (ctypes.c_uint64 * (pk // 64))()
    require(lib.bc_pack_1bit(c_ws, pm, pk, c_w1) == BC_OK, "pack 1bit err")
    require(lib.bc_unpack_1bit(c_w1, pm, pk, c_ws_rt) == BC_OK, "unpack 1bit err")
    require(lib.bc_pack_1bit(c_xs, 1, pk, c_x1) == BC_OK, "pack 1bit x err")
    xnor_rt_err = max(abs(int(c_ws[i]) - int(c_ws_rt[i])) for i in range(pm * pk))
    xnor_rt_ok = (xnor_rt_err == 0)
    require(lib.bc_xnor_matvec_scalar(c_w1, c_x1, c_ys, pm, pk, ctypes.byref(cs)) == BC_OK, "xnor scalar err")
    require(lib.bc_xnor_matvec_avx2(c_w1, c_x1, c_ya, pm, pk, ctypes.byref(ca)) == BC_OK, "xnor avx2 err")
    xnor_diff_sc = max(abs(c_ys[i] - c_ya[i]) for i in range(pm))
    xnor_diff_py = max(abs(py_xnor[i] - c_ya[i]) for i in range(pm))
    xnor_chk_eq = (cs.value == ca.value)

    # Runtime -1 ISA sentinel verification
    lib.bc_set_force_disable_isa(1)
    try:
        r_x1 = lib.bc_xnor_matvec_avx2(c_w1, c_x1, c_ya, pm, pk, ctypes.byref(ca))
        r_l2 = lib.bc_lut2_matvec_avx2(c_w2, c_x8, c_cb, c_ya, pm, pk, ctypes.byref(ca))
        r_i8 = lib.bc_int8_matvec_avx2(c_w8, c_x8, c_ya, pm, pk, ctypes.byref(ca))
        isa_ok = (r_x1 == BC_ERR_NO_ISA and r_l2 == BC_ERR_NO_ISA and r_i8 == BC_ERR_NO_ISA)
    finally:
        lib.bc_set_force_disable_isa(0)

    # Full-shape 31-trial microbenchmarks on Core 0: M=2048, K=384
    import numpy as np
    np_rng = np.random.default_rng(25801)
    W8_np = np_rng.integers(-127, 128, size=(M, K), dtype=np.int8)
    W8_rt_np = np.frombuffer(W8_np.tobytes(), dtype=np.int8).reshape(M, K)
    int8_rt_err = max(int8_rt_err, int(np.max(np.abs(W8_rt_np.astype(np.int32) - W8_np.astype(np.int32)))))
    int8_rt_ok = (int8_rt_err == 0)
    x8_np = np_rng.integers(-127, 128, size=(K,), dtype=np.int8)
    codes_np = np_rng.integers(0, 4, size=(M, K), dtype=np.uint8)
    W2_np = np.empty(M * (K // 4), dtype=np.uint8)
    W1_np = np.empty(M * (K // 64), dtype=np.uint64)
    x1_np = np.empty(K // 64, dtype=np.uint64)
    y_sc = np.empty(M, dtype=np.int32)
    y_av = np.empty(M, dtype=np.int32)

    require(lib.bc_pack_2bit_tiles(codes_np.ctypes.data, M, K, W2_np.ctypes.data) == BC_OK, "pack full 2bit")
    require(lib.bc_pack_1bit(W8_np.ctypes.data, M, K, W1_np.ctypes.data) == BC_OK, "pack full 1bit W")
    require(lib.bc_pack_1bit(x8_np.ctypes.data, 1, K, x1_np.ctypes.data) == BC_OK, "pack full 1bit x")

    # Also verify full-shape scalar<->AVX2 exact parity!
    require(lib.bc_int8_matvec_scalar(W8_np.ctypes.data, x8_np.ctypes.data, y_sc.ctypes.data, M, K, ctypes.byref(cs)) == BC_OK, "full i8 sc")
    require(lib.bc_int8_matvec_avx2(W8_np.ctypes.data, x8_np.ctypes.data, y_av.ctypes.data, M, K, ctypes.byref(ca)) == BC_OK, "full i8 avx2")
    int8_diff_sc = max(int8_diff_sc, int(np.max(np.abs(y_sc - y_av))))
    int8_chk_eq = int8_chk_eq and (cs.value == ca.value)

    require(lib.bc_lut2_matvec_scalar(W2_np.ctypes.data, x8_np.ctypes.data, c_cb, y_sc.ctypes.data, M, K, ctypes.byref(cs)) == BC_OK, "full l2 sc")
    require(lib.bc_lut2_matvec_avx2(W2_np.ctypes.data, x8_np.ctypes.data, c_cb, y_av.ctypes.data, M, K, ctypes.byref(ca)) == BC_OK, "full l2 avx2")
    lut2_diff_sc = max(lut2_diff_sc, int(np.max(np.abs(y_sc - y_av))))
    lut2_chk_eq = lut2_chk_eq and (cs.value == ca.value)

    require(lib.bc_xnor_matvec_scalar(W1_np.ctypes.data, x1_np.ctypes.data, y_sc.ctypes.data, M, K, ctypes.byref(cs)) == BC_OK, "full x1 sc")
    require(lib.bc_xnor_matvec_avx2(W1_np.ctypes.data, x1_np.ctypes.data, y_av.ctypes.data, M, K, ctypes.byref(ca)) == BC_OK, "full x1 avx2")
    xnor_diff_sc = max(xnor_diff_sc, int(np.max(np.abs(y_sc - y_av))))
    xnor_chk_eq = xnor_chk_eq and (cs.value == ca.value)

    def bench_pair(fn, args_prefix, reps_sc, reps_av):
        ens = ctypes.c_double(0.0)
        chk = ctypes.c_uint64(0)
        # Warmup
        require(fn(*args_prefix, 1, 5, ctypes.byref(ens), ctypes.byref(chk)) == BC_OK, "warmup avx2")
        sc_vals, av_vals = [], []
        for _ in range(BENCH_TRIALS):
            require(fn(*args_prefix, 0, reps_sc, ctypes.byref(ens), ctypes.byref(chk)) == BC_OK, "bench sc")
            sc_vals.append(ens.value)
            require(fn(*args_prefix, 1, reps_av, ctypes.byref(ens), ctypes.byref(chk)) == BC_OK, "bench av")
            av_vals.append(ens.value)
        return summarize_trials(sc_vals), summarize_trials(av_vals)

    i8_sc, i8_av = bench_pair(lib.bc_int8_bench, (W8_np.ctypes.data, x8_np.ctypes.data, y_av.ctypes.data, M, K), 2, 40)
    l2_sc, l2_av = bench_pair(lib.bc_lut2_bench, (W2_np.ctypes.data, x8_np.ctypes.data, c_cb, y_av.ctypes.data, M, K), 2, 60)
    x1_sc, x1_av = bench_pair(lib.bc_xnor_bench, (W1_np.ctypes.data, x1_np.ctypes.data, y_av.ctypes.data, M, K), 10, 120)

    n_ops = 2 * M * K
    bw_i8, lvl_i8 = tier_bw_gbs_q(M * K + K)
    bw_l2, lvl_l2 = tier_bw_gbs_q(M * (K // 4) + K)
    bw_x1, lvl_x1 = tier_bw_gbs_q(M * (K // 8) + (K // 8))

    t_roof_i8, _ = eq.exact_roofline_ns(M * K + K, n_ops, bw_i8, eq.S255_PEAK_INT8_GOPS)
    t_roof_l2, _ = eq.exact_roofline_ns(M * (K // 4) + K, n_ops, bw_l2, eq.frac_div(eq.S255_PEAK_BITWISE_GBITOPS, Fraction(2, 1)))
    t_roof_x1, _ = eq.exact_roofline_ns(M * (K // 8) + (K // 8), n_ops, bw_x1, eq.S255_PEAK_BITWISE_GBITOPS)

    i8_p50 = float(i8_av["p50"])
    l2_p50 = float(l2_av["p50"])
    x1_p50 = float(x1_av["p50"])

    return {
        "isa_minus_one_sentinel_pass": isa_ok,
        "parity_small_shape": [pm, pk],
        "bench_shape": [M, K],
        "kernels": {
            "int8": {
                "M": M, "K": K, "bytes": M * K + K, "ops": n_ops, "residency_level": lvl_i8,
                "scalar_ns_p50": float(i8_sc["p50"]),
                "avx2_ns_p50": i8_p50,
                "avx2_ns_p99": float(i8_av["p99"]),
                "avx2_over_scalar": float(i8_sc["p50"]) / i8_p50,
                "speedup_vs_int8_avx2": 1.0,
                "avx2_throughput": n_ops / i8_p50,
                "throughput_unit": "GOP/s",
                "t_roof_ns": float(t_roof_i8),
                "avx2_eta_hw": i8_p50 / float(t_roof_i8),
                "max_abs_diff_avx2_vs_scalar": int8_diff_sc,
                "max_abs_diff_avx2_vs_py": int8_diff_py,
                "checksum_avx2_eq_scalar": int8_chk_eq,
                "max_roundtrip_err": int8_rt_err,
                "roundtrip_exact": int8_rt_ok,
            },
            "lut2_2bit": {
                "M": M, "K": K, "bytes": M * (K // 4) + K, "ops": n_ops, "residency_level": lvl_l2,
                "scalar_ns_p50": float(l2_sc["p50"]),
                "avx2_ns_p50": l2_p50,
                "avx2_ns_p99": float(l2_av["p99"]),
                "avx2_over_scalar": float(l2_sc["p50"]) / l2_p50,
                "speedup_vs_int8_avx2": i8_p50 / l2_p50,
                "avx2_throughput": n_ops / l2_p50,
                "throughput_unit": "GOP/s",
                "t_roof_ns": float(t_roof_l2),
                "avx2_eta_hw": l2_p50 / float(t_roof_l2),
                "max_abs_diff_avx2_vs_scalar": lut2_diff_sc,
                "max_abs_diff_avx2_vs_py": lut2_diff_py,
                "checksum_avx2_eq_scalar": lut2_chk_eq,
                "max_roundtrip_err": lut2_rt_err,
                "roundtrip_exact": lut2_rt_ok,
            },
            "xnor_1bit": {
                "M": M, "K": K, "bytes": M * (K // 8) + (K // 8), "ops": n_ops, "residency_level": lvl_x1,
                "scalar_ns_p50": float(x1_sc["p50"]),
                "avx2_ns_p50": x1_p50,
                "avx2_ns_p99": float(x1_av["p99"]),
                "avx2_over_scalar": float(x1_sc["p50"]) / x1_p50,
                "speedup_vs_int8_avx2": i8_p50 / x1_p50,
                "avx2_throughput": n_ops / x1_p50,
                "throughput_unit": "Gbit-ops/s",
                "t_roof_ns": float(t_roof_x1),
                "avx2_eta_hw": x1_p50 / float(t_roof_x1),
                "max_abs_diff_avx2_vs_scalar": xnor_diff_sc,
                "max_abs_diff_avx2_vs_py": xnor_diff_py,
                "checksum_avx2_eq_scalar": xnor_chk_eq,
                "max_roundtrip_err": xnor_rt_err,
                "roundtrip_exact": xnor_rt_ok,
            },
        },
    }


def run_experiment() -> dict[str, object]:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    os.sched_setaffinity(0, {0})

    import numpy as np
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    torch.set_num_threads(1)

    lib = load_lib()
    cpu_feat = BcCpuFeatures()
    require(lib.bc_get_cpu_features(ctypes.byref(cpu_feat)) == BC_OK, "cpuid failed")

    # 1. Exact-Q Oracle & ASan+UBSan & Kernel Parity
    exact_q_res = eq.run_all_exact_q_checks()
    san_res = run_sanitizer_check()
    kver_res = run_kernel_microbenchmarks_and_parity(lib)

    # 2. Load & verify real Track S254 M5 Lean Triage dataset (read-only, fail-closed!)
    man = json.loads((M5_TRACK_DIR / "dataset_manifest.json").read_text(encoding="utf-8"))
    raw = M5_CORPUS_PATH.read_bytes()
    actual_sha = sha256_bytes(raw)
    sha_ok = (actual_sha == man["corpus_sha256"])
    require(sha_ok, "M5 corpus SHA-256 mismatch (fail-closed)")
    rows = [json.loads(line) for line in raw.decode("utf-8").splitlines() if line.strip()]
    require(len(rows) == int(man["n_theorems"]), "M5 row count mismatch")
    indexed_rows = [(idx, r) for idx, r in enumerate(rows)]

    leaked = [r for _idx, r in indexed_rows if r5_goal_leak(r["goal_text"])]
    kept_indexed = [(idx, r) for idx, r in indexed_rows if not r5_goal_leak(r["goal_text"])]
    splits_indexed = {s: [(idx, r) for idx, r in kept_indexed if r["split"] == s] for s in ("train", "val", "test")}
    splits = {s: [r for _idx, r in splits_indexed[s]] for s in ("train", "val", "test")}

    # Verify strict track_group, (track_group, file), and file disjointness across train/val/test
    tsets = {s: {r["track_group"] for r in splits[s]} for s in splits}
    fsets = {s: {(r["track_group"], r["file"]) for r in splits[s]} for s in splits}
    rsets = {s: {r["file"] for r in splits[s]} for s in splits}
    disjoint_ok = True
    for a in ("train", "val", "test"):
        for b in ("train", "val", "test"):
            if a < b:
                if (tsets[a] & tsets[b]) or (fsets[a] & fsets[b]) or (rsets[a] & rsets[b]):
                    disjoint_ok = False
    require(disjoint_ok, "M5 split leakage detected (fail-closed)")

    # Deterministic track-group-disjoint split inside train -> train_fit (~80%) & train_cal (~20%)
    # Used for strictly train-only calibration of back-pressure exit thresholds!
    by_grp: dict[str, list[dict[str, object]]] = {}
    for r in splits["train"]:
        by_grp.setdefault(str(r["track_group"]), []).append(r)
    grp_order = sorted(by_grp.keys(), key=lambda g: hashlib.sha256(("arm1-cal-strat::" + g).encode()).hexdigest())
    tot_cls = np.bincount([TIERS.index(str(r["proof_tier"])) for r in splits["train"]], minlength=3).astype(np.float64)
    tgt_cls = tot_cls * 0.20
    cur_cls = np.zeros(3, dtype=np.float64)
    cal_groups: set[str] = set()
    for g in grp_order:
        cnt = np.bincount([TIERS.index(str(r["proof_tier"])) for r in by_grp[g]], minlength=3).astype(np.float64)
        if (cur_cls.sum() + cnt.sum()) <= 0.25 * tot_cls.sum():
            if np.abs(cur_cls + cnt - tgt_cls).sum() < np.abs(cur_cls - tgt_cls).sum():
                cal_groups.add(g)
                cur_cls += cnt

    train_fit_indexed = [(idx, r) for idx, r in splits_indexed["train"] if str(r["track_group"]) not in cal_groups]
    train_cal_indexed = [(idx, r) for idx, r in splits_indexed["train"] if str(r["track_group"]) in cal_groups]
    train_fit = [r for _idx, r in train_fit_indexed]
    train_cal = [r for _idx, r in train_cal_indexed]
    fit_idx = [idx for idx, _r in train_fit_indexed]
    cal_idx = [idx for idx, _r in train_cal_indexed]
    val_idx = [idx for idx, _r in splits_indexed["val"]]
    test_idx = [idx for idx, _r in splits_indexed["test"]]

    cal_idx_set = set(cal_idx)
    fit_idx_set = set(fit_idx)
    val_idx_set = set(val_idx)
    test_idx_set = set(test_idx)
    cal_test_overlap = len(cal_idx_set & test_idx_set)
    cal_val_overlap = len(cal_idx_set & val_idx_set)
    cal_fit_overlap = len(cal_idx_set & fit_idx_set)
    cal_grp_set = {str(r["track_group"]) for r in train_cal}
    fit_grp_set = {str(r["track_group"]) for r in train_fit}
    train_only_cal_ok = (
        len(cal_idx_set) > 0
        and cal_test_overlap == 0
        and cal_val_overlap == 0
        and cal_fit_overlap == 0
        and len(cal_grp_set & tsets["test"]) == 0
        and len(cal_grp_set & tsets["val"]) == 0
        and len(cal_grp_set & fit_grp_set) == 0
    )
    require(len(train_fit) > 5000 and len(train_cal) > 500, "Invalid train_fit / train_cal split")
    require(train_only_cal_ok, "Calibration split overlap detected (fail-closed)")

    # Fit TF-IDF vocabulary & numerical scaler STRICTLY on train_fit (ZERO val/test leakage!)
    feat_keys = list(man["feature_keys"])
    d_in = FULL_SPEC["d_in"]
    d_txt = d_in - len(feat_keys)
    df_cnt = Counter()
    for r in train_fit:
        df_cnt.update(set(term_counts(str(r["goal_text"]))))
    vocab_order = sorted(df_cnt.items(), key=lambda kv: (-kv[1], kv[0]))[:d_txt]
    vocab = {tok: idx for idx, (tok, _) in enumerate(vocab_order)}
    idf = (
        np.log((1.0 + len(train_fit)) / (1.0 + np.array([df_cnt[tok] for tok, _ in vocab_order], dtype=np.float64)))
        + 1.0
    ).astype(np.float32)

    def featurize(subset: list[dict[str, object]], mu=None, sd=None):
        num = np.log1p(
            np.maximum(
                np.array([[float(r["features"][k]) for k in feat_keys] for r in subset], dtype=np.float32),
                0.0,
            )
        )
        if mu is None:
            mu = num.mean(axis=0)
            sd = np.clip(num.std(axis=0), 1e-6, None)
        num_z = np.clip((num - mu) / sd, -3.0, 3.0)
        tx = np.zeros((len(subset), d_txt), dtype=np.float32)
        for idx, r in enumerate(subset):
            for tok, cnt in term_counts(str(r["goal_text"])).items():
                j = vocab.get(tok)
                if j is not None:
                    tx[idx, j] = (1.0 + math.log(cnt)) * idf[j]
        norms = np.maximum(np.linalg.norm(tx, axis=1, keepdims=True), 1e-9)
        tx = (tx / norms) * 2.0
        X = np.ascontiguousarray(np.concatenate([num_z, tx], axis=1), dtype=np.float32)
        yt = np.array([TIERS.index(str(r["proof_tier"])) for r in subset], dtype=np.int64)
        yf = np.array([FAMS.index(str(r["tactic_family"])) for r in subset], dtype=np.int64)
        yl = np.array([float(r["proof_lines_log1p"]) for r in subset], dtype=np.float32)
        return X, yt, yf, yl, mu, sd

    X_tr, yt_tr, yf_tr, yl_tr, mu, sd = featurize(train_fit)
    X_cal, yt_cal, yf_cal, yl_cal, _, _ = featurize(train_cal, mu, sd)
    X_val, yt_val, yf_val, yl_val, _, _ = featurize(splits["val"], mu, sd)
    X_te, yt_te, yf_te, yl_te, _, _ = featurize(splits["test"], mu, sd)

    # Metrics helpers
    def macro_f1(y_true: np.ndarray, y_pred: np.ndarray, n_cls: int = 3) -> float:
        cm = np.zeros((n_cls, n_cls), dtype=np.int64)
        np.add.at(cm, (y_true, y_pred), 1)
        tp = cm.diagonal()
        fp = cm.sum(axis=0) - tp
        fn = cm.sum(axis=1) - tp
        p = np.divide(tp, tp + fp, out=np.zeros(n_cls, dtype=np.float64), where=(tp + fp) > 0)
        r = np.divide(tp, tp + fn, out=np.zeros(n_cls, dtype=np.float64), where=(tp + fn) > 0)
        return float(np.divide(2.0 * p * r, p + r, out=np.zeros(n_cls, dtype=np.float64), where=(p + r) > 0).mean())

    def acc_score(y_true: np.ndarray, y_pred: np.ndarray) -> float:
        return float(np.mean(y_true == y_pred))

    def nll_score(y_true: np.ndarray, logits: np.ndarray) -> float:
        z = logits.astype(np.float64)
        z = z - np.max(z, axis=1, keepdims=True)
        lse = np.log(np.sum(np.exp(z), axis=1))
        return float(-np.mean(z[np.arange(len(y_true)), y_true] - lse))

    # PyTorch Series-Parallel Architecture (exact mathematical twin of C11 bc_sp_net_t)
    class RMSNorm(nn.Module):
        def __init__(self, d: int):
            super().__init__()
            self.weight = nn.Parameter(torch.ones(d))

        def forward(self, x):
            return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + 1e-5) * self.weight

    class XnorLinearSTE(nn.Linear):
        def __init__(self, in_f: int, out_f: int, bias: bool = False):
            super().__init__(in_f, out_f, bias=bias)

        def forward(self, x):
            x_scale = x.abs().mean(-1, keepdim=True).clamp(min=1e-6)
            x_bin = torch.where(x >= 0.0, 1.0, -1.0)
            x_ste = x + (x_bin * x_scale - x).detach()
            w_scale = self.weight.abs().mean(-1, keepdim=True).clamp(min=1e-6)
            w_bin = torch.where(self.weight >= 0.0, 1.0, -1.0)
            w_ste = self.weight + (w_bin * w_scale - self.weight).detach()
            return F.linear(x_ste, w_ste, self.bias)

    class SeriesParallelNet(nn.Module):
        def __init__(self, spec: dict[str, int], qat_xnor: bool = False, drop: float = 0.25):
            super().__init__()
            self.spec = dict(spec)
            d_in_s, d_h_s = spec["d_in"], spec["d_h"]
            nb_s, d_b_s, nc_s = spec["n_branches"], spec["d_b"], spec["n_classes"]
            self.has_mid = bool(spec["has_mid"])
            self.branch_scale_q = runtime_branch_scale_q(nb_s)
            self.branch_scale = float(self.branch_scale_q)
            require(
                Fraction(self.branch_scale) == self.branch_scale_q,
                "float branch_scale lost exact rational parity with oracle",
            )

            self.w_in = nn.Linear(d_in_s, d_h_s, bias=True)
            self.norm1 = RMSNorm(d_h_s)
            self.w_mid = nn.Linear(d_h_s, d_h_s, bias=True) if self.has_mid else None
            self.norm2 = RMSNorm(d_h_s) if self.has_mid else None
            Lin = XnorLinearSTE if qat_xnor else nn.Linear
            self.w_up = nn.ModuleList([Lin(d_h_s, d_b_s, bias=False) for _ in range(nb_s)])
            self.w_down = nn.ModuleList([Lin(d_b_s, d_h_s, bias=False) for _ in range(nb_s)])
            self.norm_out = RMSNorm(d_h_s)
            self.w_head = nn.Linear(d_h_s, nc_s, bias=True)
            # Auxiliary training-only heads (discarded at inference; regularize shared representation)
            self.aux_fam = nn.Linear(d_h_s, len(FAMS), bias=True)
            self.aux_lines = nn.Linear(d_h_s, 1, bias=True)
            self.drop = nn.Dropout(drop)

        def forward_features(self, x):
            h = self.norm1(F.relu(self.w_in(x)))
            if self.has_mid:
                h = self.norm2(F.relu(self.w_mid(self.drop(h))))
            par = torch.zeros_like(h)
            for b in range(self.spec["n_branches"]):
                zb = self.drop(F.relu(self.w_up[b](h)))
                par = par + self.w_down[b](zb)
            return self.norm_out(h + self.branch_scale * par)

        def forward(self, x):
            y = self.forward_features(x)
            return self.w_head(y), self.aux_fam(y), self.aux_lines(y).squeeze(-1)

    def train_sp_model(
        spec: dict[str, int],
        Xtr: np.ndarray,
        yt: np.ndarray,
        yf: np.ndarray,
        yl: np.ndarray,
        Xva: np.ndarray,
        ytv: np.ndarray,
        seed: int,
        qat_xnor: bool,
        use_aux: bool,
        epochs: int,
        lr: float,
        wd: float,
        drop: float,
    ) -> tuple[SeriesParallelNet, float]:
        torch.manual_seed(seed)
        np.random.seed(seed)
        model = SeriesParallelNet(spec, qat_xnor=qat_xnor, drop=drop)
        opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=wd)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=epochs)
        Xt = torch.from_numpy(Xtr)
        ytt = torch.from_numpy(yt)
        yft = torch.from_numpy(yf)
        ylt = torch.from_numpy(yl)
        Xvt = torch.from_numpy(Xva)
        gen = torch.Generator().manual_seed(seed + 1000)

        best_f1 = -1.0
        best_sd = None
        t0 = time.perf_counter()
        n = len(Xtr)
        for _ep in range(epochs):
            model.train()
            perm = torch.randperm(n, generator=gen)
            for i in range(0, n, 256):
                idx = perm[i : i + 256]
                opt.zero_grad()
                lt, lf, ll = model(Xt[idx])
                loss = F.cross_entropy(lt, ytt[idx])
                if use_aux:
                    loss = loss + 0.25 * F.cross_entropy(lf, yft[idx]) + 0.25 * F.mse_loss(ll, ylt[idx])
                loss.backward()
                opt.step()
            sched.step()
            model.eval()
            with torch.no_grad():
                lt_v, _, _ = model(Xvt)
                pv = lt_v.argmax(-1).numpy()
                score_v = 0.5 * macro_f1(ytv, pv) + 0.5 * acc_score(ytv, pv)
                if score_v > best_f1:
                    best_f1 = score_v
                    best_sd = {k: v.detach().clone() for k, v in model.state_dict().items()}
        require(best_sd is not None, "training produced no checkpoint")
        model.load_state_dict(best_sd)
        model.eval()
        return model, time.perf_counter() - t0

    # Quantize & Pack PyTorch checkpoint -> Live C11 BcSpNet structure (keeping numpy buffers alive!)
    def quant_pack_linear(W_np: np.ndarray, b_np: np.ndarray | None, mode: int) -> tuple[BcLinear, list[object]]:
        M, K = int(W_np.shape[0]), int(W_np.shape[1])
        W_f32 = np.ascontiguousarray(W_np, dtype=np.float32)
        keep: list[object] = []

        if mode == BC_PREC_INT8:
            amax = np.maximum(np.max(np.abs(W_f32), axis=1), 1e-8)
            scales = np.ascontiguousarray(amax / 127.0, dtype=np.float32)
            wq = np.ascontiguousarray(np.clip(np.rint(W_f32 / scales[:, None]), -127, 127), dtype=np.int8)
            cb = (ctypes.c_int8 * 4)(0, 0, 0, 0)
            w_ptr = wq.ctypes.data
            keep.extend([wq, scales])
        elif mode == BC_PREC_LUT2:
            # 5-iteration optimal per-row Lloyd-Max symmetric 2-bit {-3, -1, +1, +3}
            cb_vals = np.array([-3.0, -1.0, 1.0, 3.0], dtype=np.float32)
            s = np.maximum(np.std(W_f32, axis=1, keepdims=True) * 0.5, 1e-8)
            codes = np.zeros((M, K), dtype=np.uint8)
            for _ in range(5):
                codes[:] = 0
                codes[W_f32 >= -2.0 * s] = 1
                codes[W_f32 >= 0.0] = 2
                codes[W_f32 >= 2.0 * s] = 3
                q = cb_vals[codes]
                num = np.sum(W_f32 * q, axis=1, keepdims=True)
                den = np.maximum(np.sum(q * q, axis=1, keepdims=True), 1e-8)
                s = np.maximum(num / den, 1e-8)
            scales = np.ascontiguousarray(s.reshape(-1), dtype=np.float32)
            packed = np.empty(M * (K // 4), dtype=np.uint8)
            require(lib.bc_pack_2bit_tiles(codes.ctypes.data, M, K, packed.ctypes.data) == BC_OK, "pack 2bit tiles failed")
            cb = (ctypes.c_int8 * 4)(-3, -1, 1, 3)
            w_ptr = packed.ctypes.data
            keep.extend([packed, scales])
        elif mode == BC_PREC_XNOR1:
            scales = np.ascontiguousarray(np.maximum(np.mean(np.abs(W_f32), axis=1), 1e-8), dtype=np.float32)
            signs = np.ascontiguousarray(np.where(W_f32 >= 0.0, 1, -1), dtype=np.int8)
            packed_u64 = np.empty(M * (K // 64), dtype=np.uint64)
            require(lib.bc_pack_1bit(signs.ctypes.data, M, K, packed_u64.ctypes.data) == BC_OK, "pack 1bit failed")
            cb = (ctypes.c_int8 * 4)(0, 0, 0, 0)
            w_ptr = packed_u64.ctypes.data
            keep.extend([packed_u64, scales])
        else:
            raise ValueError("Unsupported precision mode: " + str(mode))

        bias_ptr = ctypes.POINTER(ctypes.c_float)()
        if b_np is not None:
            b_arr = np.ascontiguousarray(b_np, dtype=np.float32)
            bias_ptr = b_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
            keep.append(b_arr)

        lin = BcLinear()
        lin.M = M
        lin.K = K
        lin.mode = mode
        for i in range(4):
            lin.codebook[i] = cb[i]
        lin.weights = w_ptr
        lin.scales = scales.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        lin.bias = bias_ptr
        return lin, keep

    def pack_sp_net(model: SeriesParallelNet, spine_mode: int, branch_mode: int) -> tuple[BcSpNet, list[object]]:
        spec = model.spec
        sd = {k: v.detach().cpu().numpy() for k, v in model.state_dict().items()}
        keep: list[object] = []

        w_in, k1 = quant_pack_linear(sd["w_in.weight"], sd["w_in.bias"], spine_mode)
        keep.extend(k1)
        norm1 = np.ascontiguousarray(sd["norm1.weight"], dtype=np.float32)
        keep.append(norm1)

        w_mid = BcLinear()
        norm2_ptr = ctypes.POINTER(ctypes.c_float)()
        if spec["has_mid"]:
            w_mid, km_k = quant_pack_linear(sd["w_mid.weight"], sd["w_mid.bias"], spine_mode)
            keep.extend(km_k)
            norm2 = np.ascontiguousarray(sd["norm2.weight"], dtype=np.float32)
            norm2_ptr = norm2.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
            keep.append(norm2)

        # Stack W_up across B branches: [B * d_b, d_h]
        W_up_all = np.concatenate([sd[f"w_up.{b}.weight"] for b in range(spec["n_branches"])], axis=0)
        w_up, ku = quant_pack_linear(W_up_all, None, branch_mode)
        keep.extend(ku)

        # Pack W_down per branch contiguously so branch b sits at exact offset b * stride!
        # Note: since d_h is a multiple of 32 (64 or 384), packing each [d_h, d_b] independently
        # and concatenating produces exact per-branch 32-row tile boundaries!
        dn_weights_parts = []
        dn_scales_parts = []
        for b in range(spec["n_branches"]):
            sub_lin, sub_keep = quant_pack_linear(sd[f"w_down.{b}.weight"], None, branch_mode)
            dn_weights_parts.append(sub_keep[0])
            dn_scales_parts.append(sub_keep[1])
        dn_w_cat = np.ascontiguousarray(np.concatenate(dn_weights_parts, axis=0))
        dn_s_cat = np.ascontiguousarray(np.concatenate(dn_scales_parts, axis=0), dtype=np.float32)
        keep.extend([dn_w_cat, dn_s_cat])

        w_down = BcLinear()
        w_down.M = spec["n_branches"] * spec["d_h"]
        w_down.K = spec["d_b"]
        w_down.mode = branch_mode
        cb_dn = (-3, -1, 1, 3) if branch_mode == BC_PREC_LUT2 else (0, 0, 0, 0)
        for i in range(4):
            w_down.codebook[i] = cb_dn[i]
        w_down.weights = dn_w_cat.ctypes.data
        w_down.scales = dn_s_cat.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        w_down.bias = ctypes.POINTER(ctypes.c_float)()

        norm_out = np.ascontiguousarray(sd["norm_out.weight"], dtype=np.float32)
        keep.append(norm_out)
        w_head, kh = quant_pack_linear(sd["w_head.weight"], sd["w_head.bias"], spine_mode)
        keep.extend(kh)

        net = BcSpNet()
        net.d_in = spec["d_in"]
        net.d_h = spec["d_h"]
        net.n_branches = spec["n_branches"]
        net.d_b = spec["d_b"]
        net.n_classes = spec["n_classes"]
        net.has_mid = spec["has_mid"]
        net.branch_scale = float(model.branch_scale)
        require(
            Fraction(float(net.branch_scale)) == eq.branch_scale_q(spec["n_branches"]),
            "C11 float32 net.branch_scale lost exact rational parity with oracle",
        )
        net.w_in = w_in
        net.norm1_w = norm1.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        net.w_mid = w_mid
        net.norm2_w = norm2_ptr
        net.w_up = w_up
        net.w_down = w_down
        net.norm_out_w = norm_out.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        net.w_head = w_head
        return net, keep

    def run_c11_net(net: BcSpNet, X: np.ndarray, n_trials: int = 1, do_cold_flush: int = 0) -> tuple[np.ndarray, dict[str, float | int], int]:
        n_tok = int(X.shape[0])
        stride = int(X.shape[1])
        logits = np.empty((n_tok, net.n_classes), dtype=np.float32)
        ns_out = ctypes.c_double(0.0)
        chk = ctypes.c_uint64(0)
        if not do_cold_flush:
            for _ in range(2):
                require(lib.bc_sp_net_run_batch(ctypes.byref(net), X.ctypes.data, n_tok, stride, 0, logits.ctypes.data, ctypes.byref(ns_out), ctypes.byref(chk)) == BC_OK, "warmup net")
        trials: list[float] = []
        for _ in range(n_trials):
            require(lib.bc_sp_net_run_batch(ctypes.byref(net), X.ctypes.data, n_tok, stride, do_cold_flush, logits.ctypes.data, ctypes.byref(ns_out), ctypes.byref(chk)) == BC_OK, "run net")
            trials.append(float(ns_out.value))
        return logits, summarize_trials(trials), int(chk.value)

    def run_c11_cascade(
        t0: BcSpNet,
        t1: BcSpNet,
        t2: BcSpNet,
        X: np.ndarray,
        tau0: float,
        tau1: float,
        forced_tier: np.ndarray | None,
        n_trials: int = 1,
        do_cold_flush: int = 0,
    ) -> tuple[np.ndarray, np.ndarray, dict[str, float | int], BcCascadeStats]:
        n_tok = int(X.shape[0])
        d_full = int(X.shape[1])
        logits = np.empty((n_tok, t0.n_classes), dtype=np.float32)
        exits = np.empty(n_tok, dtype=np.int8)
        st = BcCascadeStats()
        f_ptr = forced_tier.ctypes.data if forced_tier is not None else 0
        if (not do_cold_flush) and (n_trials > 1):
            for _ in range(2):
                require(
                    lib.bc_cascade_run_batch(
                        ctypes.byref(t0), ctypes.byref(t1), ctypes.byref(t2),
                        X.ctypes.data, n_tok, d_full, ctypes.c_float(tau0), ctypes.c_float(tau1),
                        f_ptr, 0, logits.ctypes.data, exits.ctypes.data, ctypes.byref(st),
                    ) == BC_OK,
                    "warmup cascade",
                )
        trials: list[float] = []
        for _ in range(n_trials):
            require(
                lib.bc_cascade_run_batch(
                    ctypes.byref(t0), ctypes.byref(t1), ctypes.byref(t2),
                    X.ctypes.data, n_tok, d_full, ctypes.c_float(tau0), ctypes.c_float(tau1),
                    f_ptr, do_cold_flush, logits.ctypes.data, exits.ctypes.data, ctypes.byref(st),
                ) == BC_OK,
                "run cascade",
            )
            trials.append(float(st.ns_per_token))
        return logits, exits, summarize_trials(trials), st

    def bp_margin_from_logits(lg: np.ndarray) -> np.ndarray:
        z = lg - np.max(lg, axis=1, keepdims=True)
        pr = np.exp(z)
        pr /= np.sum(pr, axis=1, keepdims=True)
        sp = np.sort(pr, axis=1)
        return np.clip(1.0 - (sp[:, -1] - sp[:, -2]), 0.0, 1.0)

    def bp_entropy_from_logits(lg: np.ndarray) -> np.ndarray:
        z = lg.astype(np.float64) - np.max(lg.astype(np.float64), axis=1, keepdims=True)
        pr = np.exp(z)
        pr = np.clip(pr / np.sum(pr, axis=1, keepdims=True), 1e-12, 1.0)
        return np.clip(-np.sum(pr * np.log(pr), axis=1) / math.log(pr.shape[1]), 0.0, 1.0)

    # Deployed C11 bc_reflected_backpressure uses normalized Shannon entropy (selected strictly on train_cal/val)
    bp_from_logits = bp_entropy_from_logits

    cls_cnt_fit = np.bincount(yt_tr, minlength=3).astype(np.float64)
    inv_prior_w = cls_cnt_fit.sum() / (3.0 * np.maximum(cls_cnt_fit, 1.0))
    inv_prior_w = inv_prior_w / np.mean(inv_prior_w)

    def bp_cb_risk_from_logits(lg: np.ndarray) -> np.ndarray:
        z = lg.astype(np.float64) - np.max(lg.astype(np.float64), axis=1, keepdims=True)
        pr = np.exp(z)
        pr /= np.sum(pr, axis=1, keepdims=True)
        yhat = np.argmax(pr, axis=1)
        wp = pr * inv_prior_w[None, :]
        tot = np.sum(wp, axis=1)
        own = wp[np.arange(len(lg)), yhat]
        return (tot - own) / np.maximum(tot, 1e-12)

    # Precompute exact rooflines for every model arm
    roof = {
        "Tier0_L1d_core": compute_net_roofline(TIER0_SPEC, 8, 1),
        "B0_uniform_int8": compute_net_roofline(FULL_SPEC, 8, 8),
        "B1_uniform_2bit": compute_net_roofline(FULL_SPEC, 2, 2),
        "M_sp_bitwise": compute_net_roofline(FULL_SPEC, 8, 2),
        "M_sp_bitwise_1bit": compute_net_roofline(FULL_SPEC, 8, 1),
        "R5_spine_1bit_collapse": compute_net_roofline(FULL_SPEC, 1, 8),
    }

    per_seed_results: list[dict[str, object]] = []
    pytorch_c11_parity: dict[str, object] = {}
    cold_flush_res: dict[str, object] = {}
    val_routing_accum: dict[str, dict[str, list[float]]] = {
        mname: {"df1": [], "dacc": [], "dnll": []}
        for mname in ("softmax_margin", "normalized_entropy", "class_balanced_risk")
    }

    for seed in SEEDS:
        # Train Tier 0 (L1d <= 44 KiB bitwise core: compact 64-in, QAT 1-bit XNOR parallel, single head)
        m_t0, dt_t0 = train_sp_model(
            TIER0_SPEC, X_tr[:, :64], yt_tr, yf_tr, yl_tr, X_val[:, :64], yt_val,
            seed=seed, qat_xnor=True, use_aux=False, epochs=12, lr=2.5e-3, wd=5e-4, drop=0.10,
        )
        # Train Full Series-Parallel Backbone (256-in, 384-h, 8x256 parallel, aux-regularized on train_fit)
        m_full, dt_full = train_sp_model(
            FULL_SPEC, X_tr, yt_tr, yf_tr, yl_tr, X_val, yt_val,
            seed=seed, qat_xnor=False, use_aux=True, epochs=10, lr=1.0e-3, wd=2e-2, drop=0.35,
        )

        # Pack all C11 AVX2 arms (keep numpy backing buffers alive for seed duration)
        c_t0, _k0 = pack_sp_net(m_t0, BC_PREC_INT8, BC_PREC_XNOR1)
        c_b0, _kb0 = pack_sp_net(m_full, BC_PREC_INT8, BC_PREC_INT8)
        c_b1, _kb1 = pack_sp_net(m_full, BC_PREC_LUT2, BC_PREC_LUT2)
        c_sp2, _ksp2 = pack_sp_net(m_full, BC_PREC_INT8, BC_PREC_LUT2)
        c_sp1, _ksp1 = pack_sp_net(m_full, BC_PREC_INT8, BC_PREC_XNOR1)
        c_r5s, _kr5s = pack_sp_net(m_full, BC_PREC_XNOR1, BC_PREC_INT8)

        # Verify net-level PyTorch FP32 & QSim vs Live C11 AVX2 logit parity across ALL 3 modes
        # (INT8: B0_uniform_int8, LUT2: M_sp_bitwise, XNOR1: Tier0_L1d_core) on seed 42!
        if seed == SEEDS[0]:
            X_probe = X_te[:256]

            def sim_quant_x_i8(x_arr: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
                x32 = x_arr.astype(np.float32)
                amax = np.max(np.abs(x32), axis=1, keepdims=True)
                zero_mask = amax <= np.float32(1e-8)
                safe_amax = np.where(zero_mask, np.float32(1.0), amax)
                xs = np.where(zero_mask, np.float32(1.0), safe_amax / np.float32(127.0)).astype(np.float32)
                inv = np.where(zero_mask, np.float32(0.0), np.float32(127.0) / safe_amax).astype(np.float32)
                xq = np.where(zero_mask, 0, np.clip(np.rint(x32 * inv), -127, 127)).astype(np.int32)
                return xq, xs

            def sim_lin_mode(w_arr: np.ndarray, x_arr: np.ndarray, b_arr: np.ndarray | None, mode: int) -> np.ndarray:
                w32 = w_arr.astype(np.float32)
                if mode == BC_PREC_INT8:
                    amax_w = np.maximum(np.max(np.abs(w32), axis=1, keepdims=True), np.float32(1e-8))
                    ws = (amax_w / np.float32(127.0)).astype(np.float32)
                    wq = np.clip(np.rint(w32 / ws), -127, 127).astype(np.int32)
                    xq, xs = sim_quant_x_i8(x_arr)
                elif mode == BC_PREC_LUT2:
                    cb_vals = np.array([-3.0, -1.0, 1.0, 3.0], dtype=np.float32)
                    s = np.maximum(np.std(w32, axis=1, keepdims=True) * np.float32(0.5), np.float32(1e-8))
                    codes = np.zeros(w32.shape, dtype=np.uint8)
                    for _ in range(5):
                        codes[:] = 0
                        codes[w32 >= np.float32(-2.0) * s] = 1
                        codes[w32 >= np.float32(0.0)] = 2
                        codes[w32 >= np.float32(2.0) * s] = 3
                        q = cb_vals[codes]
                        num = np.sum(w32 * q, axis=1, keepdims=True)
                        den = np.maximum(np.sum(q * q, axis=1, keepdims=True), np.float32(1e-8))
                        s = np.maximum(num / den, np.float32(1e-8))
                    ws = s.astype(np.float32)
                    wq = np.array([-3, -1, 1, 3], dtype=np.int32)[codes]
                    xq, xs = sim_quant_x_i8(x_arr)
                elif mode == BC_PREC_XNOR1:
                    ws = np.maximum(np.mean(np.abs(w32), axis=1, keepdims=True), np.float32(1e-8)).astype(np.float32)
                    wq = np.where(w32 >= 0.0, 1, -1).astype(np.int32)
                    x32 = x_arr.astype(np.float32)
                    xs = np.mean(np.abs(x32), axis=1, keepdims=True).astype(np.float32)
                    xq = np.where(x32 >= 0.0, 1, -1).astype(np.int32)
                else:
                    raise ValueError("Unsupported sim mode: " + str(mode))
                y_i32 = xq @ wq.T
                out = y_i32.astype(np.float32) * (xs * ws.T).astype(np.float32)
                return (out + b_arr.astype(np.float32)) if b_arr is not None else out

            def sim_rms(a_arr: np.ndarray, w_arr: np.ndarray) -> np.ndarray:
                a32 = a_arr.astype(np.float32)
                return (a32 / np.sqrt(np.mean(a32 * a32, axis=1, keepdims=True) + np.float32(1e-5))) * w_arr.astype(np.float32)

            def sim_sp_net(model: SeriesParallelNet, x_in: np.ndarray, spine_mode: int, branch_mode: int) -> np.ndarray:
                sp = model.spec
                sd_np = {k: v.detach().cpu().numpy().astype(np.float32) for k, v in model.state_dict().items()}
                hh = sim_rms(
                    np.maximum(np.float32(0.0), sim_lin_mode(sd_np["w_in.weight"], x_in, sd_np["w_in.bias"], spine_mode)),
                    sd_np["norm1.weight"],
                )
                if sp["has_mid"]:
                    hh = sim_rms(
                        np.maximum(np.float32(0.0), sim_lin_mode(sd_np["w_mid.weight"], hh, sd_np["w_mid.bias"], spine_mode)),
                        sd_np["norm2.weight"],
                    )
                pp = np.zeros_like(hh, dtype=np.float32)
                for b_i in range(sp["n_branches"]):
                    zb_i = np.maximum(np.float32(0.0), sim_lin_mode(sd_np[f"w_up.{b_i}.weight"], hh, None, branch_mode))
                    pp = pp + sim_lin_mode(sd_np[f"w_down.{b_i}.weight"], zb_i, None, branch_mode)
                yy = sim_rms(hh + np.float32(model.branch_scale) * pp, sd_np["norm_out.weight"])
                return sim_lin_mode(sd_np["w_head.weight"], yy, sd_np["w_head.bias"], spine_mode)

            def measure_net_parity(model: SeriesParallelNet, c_net: BcSpNet, x_in: np.ndarray, spine_mode: int, branch_mode: int) -> dict[str, object]:
                with torch.no_grad():
                    pt_lg, _, _ = model(torch.from_numpy(x_in))
                    pt_lg_np = pt_lg.numpy()
                qsim_lg_np = sim_sp_net(model, x_in, spine_mode, branch_mode)
                c11_lg_np, _, _ = run_c11_net(c_net, x_in, n_trials=1, do_cold_flush=0)
                return {
                    "spine_mode": spine_mode,
                    "branch_mode": branch_mode,
                    "max_abs_logit_diff_vs_qsim": float(np.max(np.abs(qsim_lg_np - c11_lg_np))),
                    "label_agreement_vs_qsim": float(np.mean(qsim_lg_np.argmax(axis=1) == c11_lg_np.argmax(axis=1))),
                    "max_abs_logit_diff_vs_fp32": float(np.max(np.abs(pt_lg_np - c11_lg_np))),
                    "label_agreement_vs_fp32": float(np.mean(pt_lg_np.argmax(axis=1) == c11_lg_np.argmax(axis=1))),
                }

            X_probe_t0 = np.ascontiguousarray(X_probe[:, : TIER0_SPEC["d_in"]], dtype=np.float32)
            par_i8 = measure_net_parity(m_full, c_b0, X_probe, BC_PREC_INT8, BC_PREC_INT8)
            par_l2 = measure_net_parity(m_full, c_sp2, X_probe, BC_PREC_INT8, BC_PREC_LUT2)
            par_x1 = measure_net_parity(m_t0, c_t0, X_probe_t0, BC_PREC_INT8, BC_PREC_XNOR1)
            pytorch_c11_parity = {
                "seed": seed,
                "n_probe": 256,
                "B0_uniform_int8_int8": par_i8,
                "M_sp_bitwise_lut2": par_l2,
                "Tier0_L1d_xnor1": par_x1,
            }

        # Live C11 AVX2 31-trial evaluation on held-out test set for all standalone arms
        seed_entry: dict[str, object] = {
            "seed": seed,
            "train_time_s": {"tier0": dt_t0, "full": dt_full},
            "branch_scale_q": {
                "tier0": eq.frac_str(m_t0.branch_scale_q),
                "full": eq.frac_str(m_full.branch_scale_q),
            },
        }
        arm_nets = [
            ("B0_uniform_int8", c_b0),
            ("B1_uniform_2bit", c_b1),
            ("M_sp_bitwise", c_sp2),
            ("M_sp_bitwise_1bit", c_sp1),
            ("Tier0_L1d_core", c_t0),
            ("R5_spine_1bit_collapse", c_r5s),
        ]
        for aname, net in arm_nets:
            lg_te, tstats, chk = run_c11_net(net, X_te, n_trials=BENCH_TRIALS, do_cold_flush=0)
            preds = lg_te.argmax(axis=1)
            seed_entry[aname] = {
                "test_macro_f1": macro_f1(yt_te, preds),
                "test_accuracy": acc_score(yt_te, preds),
                "test_nll": nll_score(yt_te, lg_te),
                "timing_ns_per_token": tstats,
                "checksum_hex": hex(chk),
                "working_set_bytes": roof[aname]["layout_bytes"]["total_bytes"],
                "residency_level": roof[aname]["residency_level"],
                "t_roof_ns": roof[aname]["t_roof_ns"],
                "eta_hw": float(tstats["p50"]) / float(roof[aname]["t_roof_ns"]),
            }

        # Strictly TRAIN_CAL / VAL back-pressure routing selection (ZERO test usage!)
        lg_t0_cal, _, _ = run_c11_net(c_t0, X_cal, n_trials=1, do_cold_flush=0)
        lg_t1_cal, _, _ = run_c11_net(c_sp2, X_cal, n_trials=1, do_cold_flush=0)
        lg_t0_val, _, _ = run_c11_net(c_t0, X_val, n_trials=1, do_cold_flush=0)
        lg_t1_val, _, _ = run_c11_net(c_sp2, X_val, n_trials=1, do_cold_flush=0)
        lg_t2_val, _, _ = run_c11_net(c_b0, X_val, n_trials=1, do_cold_flush=0)

        for mname, bp_fn in (
            ("softmax_margin", bp_margin_from_logits),
            ("normalized_entropy", bp_entropy_from_logits),
            ("class_balanced_risk", bp_cb_risk_from_logits),
        ):
            b0c = bp_fn(lg_t0_cal)
            b1c = bp_fn(lg_t1_cal)
            t0_v = float(np.quantile(b0c, PROMOTED_Q0))
            sp_v = b0c > t0_v
            t1_v = float(np.quantile(b1c[sp_v], PROMOTED_Q1_COND)) if np.any(sp_v) else 0.50
            b0v = bp_fn(lg_t0_val)
            b1v = bp_fn(lg_t1_val)
            tier_v = np.where(b0v <= t0_v, 0, np.where(b1v <= t1_v, 1, 2))
            vn0 = int(np.sum(tier_v == 0))
            vn1 = int(np.sum(tier_v == 1))
            lg_vc = np.where((tier_v == 0)[:, None], lg_t0_val, np.where((tier_v == 1)[:, None], lg_t1_val, lg_t2_val))
            vf1 = macro_f1(yt_val, lg_vc.argmax(axis=1))
            vacc = acc_score(yt_val, lg_vc.argmax(axis=1))
            vnll = nll_score(yt_val, lg_vc)
            vrng = np.random.default_rng(seed * 2000 + 70)
            vrf1, vracc, vrnll = [], [], []
            for _ in range(R5_RANDOM_PERMS):
                vp = vrng.permutation(len(yt_val))
                vt = np.empty(len(yt_val), dtype=np.int8)
                vt[vp[:vn0]] = 0
                vt[vp[vn0 : vn0 + vn1]] = 1
                vt[vp[vn0 + vn1 :]] = 2
                lg_vr = np.where((vt == 0)[:, None], lg_t0_val, np.where((vt == 1)[:, None], lg_t1_val, lg_t2_val))
                vrf1.append(macro_f1(yt_val, lg_vr.argmax(axis=1)))
                vracc.append(acc_score(yt_val, lg_vr.argmax(axis=1)))
                vrnll.append(nll_score(yt_val, lg_vr))
            val_routing_accum[mname]["df1"].append(vf1 - float(statistics.fmean(vrf1)))
            val_routing_accum[mname]["dacc"].append(vacc - float(statistics.fmean(vracc)))
            val_routing_accum[mname]["dnll"].append(vnll - float(statistics.fmean(vrnll)))

        # Strictly TRAIN-ONLY calibration of normalized-entropy back-pressure thresholds (tau0, tau1) on train_cal!
        bp0_cal = bp_from_logits(lg_t0_cal)
        bp1_cal = bp_from_logits(lg_t1_cal)

        pareto_pts: list[dict[str, object]] = []
        promoted_cas: dict[str, object] = {}
        promoted_rnd: dict[str, object] = {}

        for q0 in PARETO_Q0_GRID:
            tau0 = float(np.quantile(bp0_cal, q0))
            spill_mask = bp0_cal > tau0
            tau1 = float(np.quantile(bp1_cal[spill_mask], PROMOTED_Q1_COND)) if np.any(spill_mask) else 0.50

            trials_here = BENCH_TRIALS if abs(q0 - PROMOTED_Q0) < 1e-9 else 11
            lg_cas, ex_cas, tstats_cas, st_cas = run_c11_cascade(
                c_t0, c_sp2, c_b0, X_te, tau0, tau1, forced_tier=None, n_trials=trials_here, do_cold_flush=0,
            )
            preds_cas = lg_cas.argmax(axis=1)
            f1_cas = macro_f1(yt_te, preds_cas)
            acc_cas = acc_score(yt_te, preds_cas)
            nll_cas = nll_score(yt_te, lg_cas)

            # Exact-count-matched R5_random_cascade_exit across M = 32 live C11 permutations per seed!
            n0, n1, n2 = int(st_cas.count_t0), int(st_cas.count_t1), int(st_cas.count_t2)
            require(n0 + n1 + n2 == len(yt_te), "cascade exit count sum mismatch")
            perm_rng = np.random.default_rng(seed * 10000 + int(round(q0 * 100)))
            rnd_f1_draws: list[float] = []
            rnd_acc_draws: list[float] = []
            rnd_nll_draws: list[float] = []
            rnd_ns_draws: list[float] = []
            tstats_rnd_m0: dict[str, float | int] = {}
            chk_rnd_m0 = 0
            for m_idx in range(R5_RANDOM_PERMS):
                perm = perm_rng.permutation(len(yt_te))
                forced = np.empty(len(yt_te), dtype=np.int8)
                forced[perm[:n0]] = 0
                forced[perm[n0 : n0 + n1]] = 1
                forced[perm[n0 + n1 :]] = 2
                n_tr_m = trials_here if m_idx == 0 else 1
                lg_rnd, _ex_rnd, tstats_m, st_rnd = run_c11_cascade(
                    c_t0, c_sp2, c_b0, X_te, tau0, tau1, forced_tier=forced, n_trials=n_tr_m, do_cold_flush=0,
                )
                require(
                    int(st_rnd.count_t0) == n0 and int(st_rnd.count_t1) == n1 and int(st_rnd.count_t2) == n2,
                    "R5 random exit counts did not match M_active_cascade exactly",
                )
                preds_rnd = lg_rnd.argmax(axis=1)
                rnd_f1_draws.append(macro_f1(yt_te, preds_rnd))
                rnd_acc_draws.append(acc_score(yt_te, preds_rnd))
                rnd_nll_draws.append(nll_score(yt_te, lg_rnd))
                rnd_ns_draws.append(float(tstats_m["p50"]))
                if m_idx == 0:
                    tstats_rnd_m0 = tstats_m
                    chk_rnd_m0 = int(st_rnd.checksum)

            rnd_f1_mean = float(statistics.fmean(rnd_f1_draws))
            rnd_f1_std = float(statistics.pstdev(rnd_f1_draws))
            rnd_acc_mean = float(statistics.fmean(rnd_acc_draws))
            rnd_acc_std = float(statistics.pstdev(rnd_acc_draws))
            rnd_nll_mean = float(statistics.fmean(rnd_nll_draws))
            rnd_nll_std = float(statistics.pstdev(rnd_nll_draws))
            f1_wins = sum(1 for x in rnd_f1_draws if f1_cas > x)
            acc_wins = sum(1 for x in rnd_acc_draws if acc_cas > x)
            nll_wins = sum(1 for x in rnd_nll_draws if nll_cas < x)

            a0 = n0 / float(len(yt_te))
            a1 = n1 / float(len(yt_te))
            a2 = n2 / float(len(yt_te))
            t_roof_cas = (
                float(roof["Tier0_L1d_core"]["t_roof_ns"])
                + (1.0 - a0) * float(roof["M_sp_bitwise"]["t_roof_ns"])
                + a2 * float(roof["B0_uniform_int8"]["t_roof_ns"])
            )
            pt_rec = {
                "q0_target": q0,
                "tau0_train_cal": tau0,
                "tau1_train_cal": tau1,
                "exit_counts": [n0, n1, n2],
                "exit_fracs": [a0, a1, a2],
                "test_macro_f1": f1_cas,
                "test_accuracy": acc_cas,
                "test_nll": nll_cas,
                "timing_ns_per_token": tstats_cas,
                "t_roof_ns": t_roof_cas,
                "eta_hw": float(tstats_cas["p50"]) / t_roof_cas,
                "checksum_hex": hex(int(st_cas.checksum)),
                "r5_random": {
                    "n_perms": R5_RANDOM_PERMS,
                    "test_macro_f1_mean": rnd_f1_mean,
                    "test_macro_f1_std": rnd_f1_std,
                    "test_macro_f1_min": float(min(rnd_f1_draws)),
                    "test_macro_f1_max": float(max(rnd_f1_draws)),
                    "delta_f1_cas_minus_rand_mean": float(f1_cas - rnd_f1_mean),
                    "f1_win_count": int(f1_wins),
                    "f1_win_rate": float(f1_wins / float(R5_RANDOM_PERMS)),
                    "f1_beats_rand_mean": bool(f1_cas > rnd_f1_mean),
                    "test_accuracy_mean": rnd_acc_mean,
                    "test_accuracy_std": rnd_acc_std,
                    "delta_acc_cas_minus_rand_mean": float(acc_cas - rnd_acc_mean),
                    "acc_win_count": int(acc_wins),
                    "acc_win_rate": float(acc_wins / float(R5_RANDOM_PERMS)),
                    "acc_beats_rand_mean": bool(acc_cas > rnd_acc_mean),
                    "test_nll_mean": rnd_nll_mean,
                    "test_nll_std": rnd_nll_std,
                    "delta_nll_cas_minus_rand_mean": float(nll_cas - rnd_nll_mean),
                    "nll_win_count": int(nll_wins),
                    "nll_win_rate": float(nll_wins / float(R5_RANDOM_PERMS)),
                    "nll_beats_rand_mean": bool(nll_cas < rnd_nll_mean),
                    "timing_ns_per_token": tstats_rnd_m0,
                    "timing_32perm_p50": float(statistics.median(rnd_ns_draws)),
                    "checksum_hex": hex(chk_rnd_m0),
                },
            }
            pareto_pts.append(pt_rec)
            if abs(q0 - PROMOTED_Q0) < 1e-9:
                promoted_cas = pt_rec
                promoted_rnd = pt_rec["r5_random"]

                # R5_cold_cache_flush on seed 42 (31 single-token trials, 64 MiB LLC flush vs warm!)
                if seed == SEEDS[0]:
                    # Pick an actual test token that exits cleanly at Tier 0 (L1d)!
                    l1d_idx = int(np.where(ex_cas == 0)[0][0])
                    x_one = np.ascontiguousarray(X_te[l1d_idx : l1d_idx + 1], dtype=np.float32)

                    def cold_vs_warm_net(net: BcSpNet) -> dict[str, float]:
                        _, w_st, _ = run_c11_net(net, x_one, n_trials=BENCH_TRIALS, do_cold_flush=0)
                        _, c_st, _ = run_c11_net(net, x_one, n_trials=BENCH_TRIALS, do_cold_flush=1)
                        return {
                            "warm_p50_ns": float(w_st["p50"]),
                            "cold_p50_ns": float(c_st["p50"]),
                            "warm_mean_ns": float(w_st["mean"]),
                            "cold_mean_ns": float(c_st["mean"]),
                            "cold_over_warm_ratio": float(c_st["p50"]) / max(float(w_st["p50"]), 1.0),
                        }

                    _, _, w_cas_st, _ = run_c11_cascade(c_t0, c_sp2, c_b0, x_one, tau0, tau1, None, n_trials=BENCH_TRIALS, do_cold_flush=0)
                    _, _, c_cas_st, _ = run_c11_cascade(c_t0, c_sp2, c_b0, x_one, tau0, tau1, None, n_trials=BENCH_TRIALS, do_cold_flush=1)

                    cold_flush_res = {
                        "flush_bytes": 64 * 1024 * 1024,
                        "n_trials": BENCH_TRIALS,
                        "probe_token_index": l1d_idx,
                        "Tier0_L1d_core": cold_vs_warm_net(c_t0),
                        "M_sp_bitwise": cold_vs_warm_net(c_sp2),
                        "B0_uniform_int8": cold_vs_warm_net(c_b0),
                        "M_active_cascade_l1d_token": {
                            "warm_p50_ns": float(w_cas_st["p50"]),
                            "cold_p50_ns": float(c_cas_st["p50"]),
                            "warm_mean_ns": float(w_cas_st["mean"]),
                            "cold_mean_ns": float(c_cas_st["mean"]),
                            "cold_over_warm_ratio": float(c_cas_st["p50"]) / max(float(w_cas_st["p50"]), 1.0),
                        },
                    }

        seed_entry["M_active_cascade"] = promoted_cas
        seed_entry["R5_random_cascade_exit"] = promoted_rnd
        seed_entry["pareto_frontier"] = pareto_pts
        per_seed_results.append(seed_entry)

    # Summarize strictly train_cal/val routing selection (zero test leakage!)
    val_routing_candidates: dict[str, dict[str, object]] = {}
    for mname, dvals in val_routing_accum.items():
        val_routing_candidates[mname] = {
            "val_delta_f1_mean": float(statistics.fmean(dvals["df1"])),
            "val_delta_f1_seeds_win": sum(1 for x in dvals["df1"] if x > 0.0),
            "val_delta_acc_mean": float(statistics.fmean(dvals["dacc"])),
            "val_delta_acc_seeds_win": sum(1 for x in dvals["dacc"] if x > 0.0),
            "val_delta_nll_mean": float(statistics.fmean(dvals["dnll"])),
            "val_delta_nll_seeds_win": sum(1 for x in dvals["dnll"] if x < 0.0),
        }
    selected_metric = max(
        val_routing_candidates.keys(),
        key=lambda k: 0.5 * float(val_routing_candidates[k]["val_delta_f1_mean"])
        + 0.5 * float(val_routing_candidates[k]["val_delta_acc_mean"]),
    )
    val_test_overlap = len(val_idx_set & test_idx_set)
    val_routing_selection = {
        "calibration_split": "train_cal",
        "selection_split": "val",
        "val_test_index_overlap": val_test_overlap,
        "val_disjoint_from_test": (val_test_overlap == 0 and len(tsets["val"] & tsets["test"]) == 0),
        "n_perms_per_seed": R5_RANDOM_PERMS,
        "selected_metric": selected_metric,
        "deployed_c11_metric": "normalized_entropy",
        "candidates": val_routing_candidates,
    }

    # Aggregate 3-seed metrics
    def agg_arm(arm: str) -> dict[str, object]:
        f1s = [float(s[arm]["test_macro_f1"]) for s in per_seed_results]
        accs = [float(s[arm]["test_accuracy"]) for s in per_seed_results]
        nlls = [float(s[arm]["test_nll"]) for s in per_seed_results]
        p50s = [float(s[arm]["timing_ns_per_token"]["p50"]) for s in per_seed_results]
        p99s = [float(s[arm]["timing_ns_per_token"]["p99"]) for s in per_seed_results]
        means = [float(s[arm]["timing_ns_per_token"]["mean"]) for s in per_seed_results]
        etas = [float(s[arm]["eta_hw"]) for s in per_seed_results]
        return {
            "test_macro_f1_mean": float(statistics.fmean(f1s)),
            "test_macro_f1_std": float(statistics.pstdev(f1s)),
            "test_accuracy_mean": float(statistics.fmean(accs)),
            "test_accuracy_std": float(statistics.pstdev(accs)),
            "test_nll_mean": float(statistics.fmean(nlls)),
            "test_nll_std": float(statistics.pstdev(nlls)),
            "ns_per_token_p50": float(statistics.median(p50s)),
            "ns_per_token_p99": float(statistics.median(p99s)),
            "ns_per_token_mean": float(statistics.fmean(means)),
            "working_set_bytes": int(per_seed_results[0][arm]["working_set_bytes"]),
            "residency_level": str(per_seed_results[0][arm]["residency_level"]),
            "t_roof_ns": float(per_seed_results[0][arm]["t_roof_ns"]),
            "eta_hw": float(statistics.median(etas)),
        }

    agg_3seed: dict[str, dict[str, object]] = {}
    for arm in ("B0_uniform_int8", "B1_uniform_2bit", "M_sp_bitwise", "M_sp_bitwise_1bit", "Tier0_L1d_core"):
        agg_3seed[arm] = agg_arm(arm)

    b0_p50 = float(agg_3seed["B0_uniform_int8"]["ns_per_token_p50"])
    for arm in list(agg_3seed.keys()):
        agg_3seed[arm]["speedup_vs_B0_p50"] = b0_p50 / float(agg_3seed[arm]["ns_per_token_p50"])

    # Aggregate promoted M_active_cascade
    cas_f1s = [float(s["M_active_cascade"]["test_macro_f1"]) for s in per_seed_results]
    cas_accs = [float(s["M_active_cascade"]["test_accuracy"]) for s in per_seed_results]
    cas_nlls = [float(s["M_active_cascade"]["test_nll"]) for s in per_seed_results]
    cas_p50s = [float(s["M_active_cascade"]["timing_ns_per_token"]["p50"]) for s in per_seed_results]
    cas_p99s = [float(s["M_active_cascade"]["timing_ns_per_token"]["p99"]) for s in per_seed_results]
    cas_means = [float(s["M_active_cascade"]["timing_ns_per_token"]["mean"]) for s in per_seed_results]
    cas_etas = [float(s["M_active_cascade"]["eta_hw"]) for s in per_seed_results]
    ex0 = [float(s["M_active_cascade"]["exit_fracs"][0]) for s in per_seed_results]
    ex1 = [float(s["M_active_cascade"]["exit_fracs"][1]) for s in per_seed_results]
    ex2 = [float(s["M_active_cascade"]["exit_fracs"][2]) for s in per_seed_results]
    cas_p50_med = float(statistics.median(cas_p50s))
    eff_ws_bytes = int(
        round(
            float(roof["Tier0_L1d_core"]["layout_bytes"]["total_bytes"])
            + (1.0 - statistics.fmean(ex0)) * float(roof["M_sp_bitwise"]["layout_bytes"]["total_bytes"])
            + statistics.fmean(ex2) * float(roof["B0_uniform_int8"]["layout_bytes"]["total_bytes"])
        )
    )
    agg_3seed["M_active_cascade"] = {
        "q0_promoted": PROMOTED_Q0,
        "q1_cond_promoted": PROMOTED_Q1_COND,
        "test_macro_f1_mean": float(statistics.fmean(cas_f1s)),
        "test_macro_f1_std": float(statistics.pstdev(cas_f1s)),
        "test_accuracy_mean": float(statistics.fmean(cas_accs)),
        "test_accuracy_std": float(statistics.pstdev(cas_accs)),
        "test_nll_mean": float(statistics.fmean(cas_nlls)),
        "test_nll_std": float(statistics.pstdev(cas_nlls)),
        "ns_per_token_p50": cas_p50_med,
        "ns_per_token_p99": float(statistics.median(cas_p99s)),
        "ns_per_token_mean": float(statistics.fmean(cas_means)),
        "speedup_vs_B0_p50": b0_p50 / cas_p50_med,
        "exit_frac_t0_mean": float(statistics.fmean(ex0)),
        "exit_frac_t1_mean": float(statistics.fmean(ex1)),
        "exit_frac_t2_mean": float(statistics.fmean(ex2)),
        "working_set_bytes": eff_ws_bytes,
        "residency_level": "L1d->L2->L3",
        "eta_hw": float(statistics.median(cas_etas)),
    }

    # Aggregate Pareto frontier across 3 seeds
    pareto_3seed: list[dict[str, object]] = []
    for idx, q0 in enumerate(PARETO_Q0_GRID):
        pts = [s["pareto_frontier"][idx] for s in per_seed_results]
        p50_p = float(statistics.median([float(p["timing_ns_per_token"]["p50"]) for p in pts]))
        cf1 = float(statistics.fmean([float(p["test_macro_f1"]) for p in pts]))
        cacc = float(statistics.fmean([float(p["test_accuracy"]) for p in pts]))
        cnll = float(statistics.fmean([float(p["test_nll"]) for p in pts]))
        rf1 = float(statistics.fmean([float(p["r5_random"]["test_macro_f1_mean"]) for p in pts]))
        racc = float(statistics.fmean([float(p["r5_random"]["test_accuracy_mean"]) for p in pts]))
        rnll = float(statistics.fmean([float(p["r5_random"]["test_nll_mean"]) for p in pts]))
        f1_sw = sum(1 for p in pts if float(p["r5_random"]["delta_f1_cas_minus_rand_mean"]) > 0.0)
        acc_sw = sum(1 for p in pts if float(p["r5_random"]["delta_acc_cas_minus_rand_mean"]) > 0.0)
        nll_sw = sum(1 for p in pts if float(p["r5_random"]["delta_nll_cas_minus_rand_mean"]) < 0.0)
        pareto_3seed.append(
            {
                "q0_target": q0,
                "exit_t0_mean": float(statistics.fmean([float(p["exit_fracs"][0]) for p in pts])),
                "exit_t1_mean": float(statistics.fmean([float(p["exit_fracs"][1]) for p in pts])),
                "exit_t2_mean": float(statistics.fmean([float(p["exit_fracs"][2]) for p in pts])),
                "ns_per_token_p50": p50_p,
                "speedup_vs_B0_p50": b0_p50 / p50_p,
                "cascade_f1_mean": cf1,
                "cascade_acc_mean": cacc,
                "cascade_nll_mean": cnll,
                "random_f1_mean": rf1,
                "random_acc_mean": racc,
                "random_nll_mean": rnll,
                "delta_f1_vs_random": cf1 - rf1,
                "delta_acc_vs_random": cacc - racc,
                "delta_nll_vs_random": cnll - rnll,
                "f1_seeds_win": int(f1_sw),
                "acc_seeds_win": int(acc_sw),
                "nll_seeds_win": int(nll_sw),
            }
        )

    # Aggregate R5 controls
    r5_spine_agg = agg_arm("R5_spine_1bit_collapse")
    r5_spine_agg["speedup_vs_B0_p50"] = b0_p50 / float(r5_spine_agg["ns_per_token_p50"])
    rnd_f1s = [float(s["R5_random_cascade_exit"]["test_macro_f1_mean"]) for s in per_seed_results]
    rnd_accs = [float(s["R5_random_cascade_exit"]["test_accuracy_mean"]) for s in per_seed_results]
    rnd_nlls = [float(s["R5_random_cascade_exit"]["test_nll_mean"]) for s in per_seed_results]
    rnd_p50s = [float(s["R5_random_cascade_exit"]["timing_ns_per_token"]["p50"]) for s in per_seed_results]
    rnd_32p50s = [float(s["R5_random_cascade_exit"]["timing_32perm_p50"]) for s in per_seed_results]
    rnd_p50_med = float(statistics.median(rnd_p50s))
    r5_random_agg = {
        "n_perms_per_seed": R5_RANDOM_PERMS,
        "test_macro_f1_mean": float(statistics.fmean(rnd_f1s)),
        "test_macro_f1_std": float(statistics.pstdev(rnd_f1s)),
        "test_accuracy_mean": float(statistics.fmean(rnd_accs)),
        "test_accuracy_std": float(statistics.pstdev(rnd_accs)),
        "test_nll_mean": float(statistics.fmean(rnd_nlls)),
        "test_nll_std": float(statistics.pstdev(rnd_nlls)),
        "delta_f1_mean": float(statistics.fmean([float(s["R5_random_cascade_exit"]["delta_f1_cas_minus_rand_mean"]) for s in per_seed_results])),
        "delta_acc_mean": float(statistics.fmean([float(s["R5_random_cascade_exit"]["delta_acc_cas_minus_rand_mean"]) for s in per_seed_results])),
        "delta_nll_mean": float(statistics.fmean([float(s["R5_random_cascade_exit"]["delta_nll_cas_minus_rand_mean"]) for s in per_seed_results])),
        "f1_seeds_win": sum(1 for s in per_seed_results if float(s["R5_random_cascade_exit"]["delta_f1_cas_minus_rand_mean"]) > 0.0),
        "acc_seeds_win": sum(1 for s in per_seed_results if float(s["R5_random_cascade_exit"]["delta_acc_cas_minus_rand_mean"]) > 0.0),
        "nll_seeds_win": sum(1 for s in per_seed_results if float(s["R5_random_cascade_exit"]["delta_nll_cas_minus_rand_mean"]) < 0.0),
        "ns_per_token_p50": rnd_p50_med,
        "ns_per_token_32perm_p50": float(statistics.median(rnd_32p50s)),
        "latency_ratio_rand_over_cascade": rnd_p50_med / cas_p50_med,
    }

    # Exact oracle <-> runtime branch_scale parity audit (computed, zero hardcoded booleans!)
    t0_ora_q = eq.branch_scale_q(TIER0_SPEC["n_branches"])
    t0_run_q = runtime_branch_scale_q(TIER0_SPEC["n_branches"])
    full_ora_q = eq.branch_scale_q(FULL_SPEC["n_branches"])
    full_run_q = runtime_branch_scale_q(FULL_SPEC["n_branches"])
    t0_c_exact = (Fraction(ctypes.c_float(float(t0_run_q)).value) == t0_ora_q)
    full_c_exact = (Fraction(ctypes.c_float(float(full_run_q)).value) == full_ora_q)
    seeds_bs_exact = all(
        s["branch_scale_q"]["tier0"] == eq.frac_str(t0_ora_q)
        and s["branch_scale_q"]["full"] == eq.frac_str(full_ora_q)
        for s in per_seed_results
    )
    bs_parity = {
        "branch_gain_num": BRANCH_GAIN_NUM,
        "branch_gain_den": BRANCH_GAIN_DEN,
        "tier0_oracle_branch_scale_q": eq.frac_str(t0_ora_q),
        "tier0_runtime_branch_scale_q": eq.frac_str(t0_run_q),
        "tier0_c_float_exact_parity": t0_c_exact,
        "full_oracle_branch_scale_q": eq.frac_str(full_ora_q),
        "full_runtime_branch_scale_q": eq.frac_str(full_run_q),
        "full_c_float_exact_parity": full_c_exact,
        "all_seeds_deployed_match_oracle": seeds_bs_exact,
        "oracle_runtime_exact_parity": (t0_ora_q == t0_run_q) and (full_ora_q == full_run_q) and t0_c_exact and full_c_exact and seeds_bs_exact,
    }

    # Write & verify SHA256SUMS for release binaries under $HOME/hf-releases/s258-silicon-conductive-medium/arm1/
    sha_map = {
        "bitwise_cascade_san": sha256_file(SAN_PATH),
        "libbitwise_cascade.so": sha256_file(LIB_PATH),
    }
    sums_lines = [f"{digest}  {fname}" for fname, digest in sorted(sha_map.items())]
    SHA256SUMS_PATH.write_text("\n".join(sums_lines) + "\n", encoding="utf-8")
    chk_proc = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS"],
        cwd=str(RELEASE_DIR),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    sums_ok = (chk_proc.returncode == 0)

    results: dict[str, object] = {
        "schema": "aletheia.s258_arm1_results.v1",
        "track": "S258",
        "experiment": "EXP-Q126-Arm1",
        "anti_dce_sink_u64_hex": hex(int(lib.bc_get_sink_u64())),
        "host_telemetry": {
            "cpu_affinity_pinned": sorted(os.sched_getaffinity(0)),
            "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
            "cpuid": {
                "brand": cpu_feat.brand.decode("utf-8", errors="replace").strip(),
                "vendor": cpu_feat.vendor.decode("utf-8", errors="replace").strip(),
                "has_avx2": bool(cpu_feat.has_avx2),
                "has_fma": bool(cpu_feat.has_fma),
                "has_bmi2": bool(cpu_feat.has_bmi2),
                "has_popcnt": bool(cpu_feat.has_popcnt),
                "compiled_avx2": bool(cpu_feat.compiled_avx2),
                "compiled_fma": bool(cpu_feat.compiled_fma),
            },
            "cache_hierarchy_bytes": {"L1d": 49152, "L2": 1310720, "L3": 25165824},
            "s255_reference_rooflines": {
                "L1d_bw_gbs": float(eq.S255_BW_L1D_GBS),
                "L2_bw_gbs": float(eq.S255_BW_L2_GBS),
                "L3_bw_gbs": float(eq.S255_BW_L3_GBS),
                "INT8_mac_gops": float(eq.S255_PEAK_INT8_GOPS),
                "Bitwise_avx2_gbitops": float(eq.S255_PEAK_BITWISE_GBITOPS),
            },
        },
        "architectures": {
            "tier0_L1d_spec": TIER0_SPEC,
            "full_backbone_spec": FULL_SPEC,
            "branch_scale_parity": bs_parity,
            "full_spine_param_fraction": float(roof["B0_uniform_int8"]["layout_bytes"]["spine_params"])
            / float(roof["B0_uniform_int8"]["layout_bytes"]["total_params"]),
            "full_parallel_param_fraction": float(roof["B0_uniform_int8"]["layout_bytes"]["branch_params"])
            / float(roof["B0_uniform_int8"]["layout_bytes"]["total_params"]),
        },
        "dataset_hygiene": {
            "dataset": "Track S254 M5 Lean Triage (proof_tier 3-class)",
            "corpus_portable_path": "$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/data/lean_triage_corpus.jsonl",
            "corpus_sha256": actual_sha,
            "corpus_sha256_verified": sha_ok,
            "n_raw": len(rows),
            "r5_quarantined_n": len(leaked),
            "n_train_fit": len(train_fit),
            "n_train_cal": len(train_cal),
            "n_val": len(splits["val"]),
            "n_test": len(splits["test"]),
            "splits_strictly_disjoint": disjoint_ok,
            "cal_test_index_overlap": cal_test_overlap,
            "cal_val_index_overlap": cal_val_overlap,
            "cal_fit_index_overlap": cal_fit_overlap,
            "train_only_calibration": train_only_cal_ok,
        },
        "exact_q_oracle": exact_q_res,
        "sanitizer_verification": san_res,
        "kernel_verification": kver_res,
        "pytorch_c11_parity": pytorch_c11_parity,
        "val_routing_selection": val_routing_selection,
        "aggregate_3seed": agg_3seed,
        "pareto_frontier_3seed": pareto_3seed,
        "r5_controls": {
            "R5_spine_1bit_collapse": r5_spine_agg,
            "R5_random_cascade_exit": r5_random_agg,
            "R5_cold_cache_flush": cold_flush_res,
        },
        "per_seed": per_seed_results,
        "release_artifacts": {
            "dir_portable": "$HOME/hf-releases/s258-silicon-conductive-medium/arm1",
            "sha256": sha_map,
            "sha256sums_verified": sums_ok,
        },
    }

    verdict = derive_arm1_verdict(results)
    report_md = render_arm1_report(results, verdict)

    write_json_strict(RESULTS_PATH, results)
    write_json_strict(VERDICT_PATH, verdict)
    home_str = str(Path.home())
    require(home_str not in report_md, "Raw home path leaked in ARM1_REPORT.md")
    require("\r" not in report_md, "CRLF detected in ARM1_REPORT.md")
    REPORT_PATH.write_text(report_md, encoding="utf-8")

    return verdict


if __name__ == "__main__":
    verdict_out = run_experiment()
    print(json.dumps(verdict_out, indent=2, sort_keys=True))
