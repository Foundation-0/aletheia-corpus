#!/usr/bin/env python3
"""EXP-Q126 (Track S258) Arm 3: Instantaneous Hardware Tile-Boundary Back-Pressure MoE on Live Silicon.

Pure Python standard library + ctypes binding to compiled C11 AVX2/FMA kernel
($HOME/hf-releases/s258-silicon-conductive-medium/arm3/libtile_moe.so).
CPU-only (CUDA_VISIBLE_DEVICES="", pinned strictly to logical CPU Core 2, <400 MiB RAM).

Run:
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_arm3_tile_moe.py [--quick]

Implements:
  1. Exact-Q (fractions.Fraction/int) Tile-Wave Packing Oracle (Theorems Q1..Q4).
  2. Real C11 AVX2/FMA tiled ReLU^2 MoE silicon metrology (E=8 and E=16, d=N*=256,
     B_tile in {8, 16}, FP32 max_abs_err < 1e-5, INT8 diff == 0, ISA -1 sentinel,
     ASan+UBSan rc=0 stderr="", 31-trial CLOCK_MONOTONIC_RAW median on Core 2).
  3. Matched 3-seed ([42, 137, 2026]) head-to-head router evaluation across THREE shift regimes:
       (a) m6_natural_shift  : Real Track S254 m6-harness-oracle group-disjoint natural shift
       (b) zipf_to_uniform   : EXP-Q125 Arm 1 skewed Zipf(s=1.35) train -> Uniform test shift
       (c) uniform_to_burst  : Reverse Uniform train -> Skewed Burst Zipf(s=1.50) test shift
     comparing B0_softmax_naive, B1_softmax_aux, B2_router_bias, B3_frozen_p3,
     M_inst_tile_p3 (zero frozen walls, zero aux loss, zero manual bias step),
     and mandatory R5 controls (R5_inverted_tile_pressure, R5_shuffled_labels).
  4. Real C11 AVX2 ns/token, executed SIMD tile waves, and wasted SIMD slots measured directly
     from every router's held-out test assignments across all seeds and shift regimes.
  5. Emits ARM3_RESULTS.json, programmatically derived ARM3_VERDICT.json (zero hardcoded booleans),
     and 100% JSON-derived ARM3_REPORT.md.
"""
from __future__ import annotations

import argparse
from collections import Counter
import ctypes
import hashlib
import json
import math
import os
import random
import re
import struct
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
TRACK_DIR = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exact_q_tile_oracle  # noqa: E402

SCHEMA_RESULTS = "s258.arm3.results.v1"
SCHEMA_VERDICT = "s258.arm3.verdict.v1"

CORE_PIN_ID = 2
SEEDS_FULL = (42, 137, 2026)
SEEDS_QUICK = (42,)

N_EXPERTS = 8
TOP_K = 2
HIDDEN_DIM = 16
BATCH_SIZE = 32
PRIMARY_B_TILE = 8
SECONDARY_BATCH_SIZE = 64
SECONDARY_B_TILE = 16
SILICON_D_MODEL = 256  # EXP-Q124 P4 cache-optimal N*=256 L2/L3 crossover
BENCH_TRIALS_FULL = 31
BENCH_TRIALS_QUICK = 9

BASE_LR = 0.015
WEIGHT_DECAY = 1e-4
ADAM_BETA1 = 0.9
ADAM_BETA2 = 0.999
ADAM_EPS = 1e-8

B1_AUX_ALPHA = 0.05
B2_BIAS_STEP = 0.005
B3_FROZEN_P_EXP = 3.0

EPOCHS_M6 = 30
EPOCHS_SHIFT = 25
EPOCHS_QUICK = 8

M6_EXPECTED_SHA256 = "2ee7a38bd063ca2a092cd3117157ebfb5bab443e65b245d69edd753b4a7a556b"
M6_LANES = (
    "LANE_ML_QUANT_INFERENCE",
    "LANE_FORMAL_LEAN_MATH",
    "LANE_SYSTEMS_UI_HOOKS",
    "LANE_UPSTREAM_PR_OPS",
    "LANE_EXCAVATION_RESEARCH",
)
M6_VOCAB_TERMS = 43
M6_CUE_CLIP = 5.0
M6_CUE_SCALE = 0.5
TOKEN_RE = re.compile(r"[a-z0-9_]{2,}")

# C11 status codes (must match tile_moe_kernel.c)
TM_OK = 0
TM_ERR_NO_ISA = -1

# Pre-committed kill-gate thresholds
KG_THRESHOLDS = {
    "fp32_parity_max_abs_err": 1e-5,
    "int8_parity_max_abs_diff": 0,
    "kg3_f1_drop_tol_vs_b0": 0.025,
    "kg3_f1_drop_tol_vs_b3": 0.025,
    "kg4_r5_eff_experts_drop_min": 1.5,
    "kg4_m6_shuffled_f1_max": 0.28,
    "kg4_synth_shuffled_f1_max": 0.32,
}


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> str:
    with open(path, "rb") as fh:
        return sha256_bytes(fh.read())


def sanitize_home_path(path: str) -> str:
    home = os.path.expanduser("~")
    abs_p = os.path.abspath(path)
    if abs_p == home:
        return "$HOME"
    prefix = home + os.sep
    if abs_p.startswith(prefix):
        return "$HOME/" + abs_p[len(prefix):]
    return abs_p


def canonical_json_bytes(obj: object) -> bytes:
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    return text.encode("utf-8")


def write_json(path: str, obj: object) -> str:
    raw = canonical_json_bytes(obj)
    with open(path, "wb") as fh:
        fh.write(raw)
    return sha256_bytes(raw)


def write_text(path: str, content: str) -> str:
    raw = content.encode("utf-8")
    with open(path, "wb") as fh:
        fh.write(raw)
    return sha256_bytes(raw)


def release_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "s258-silicon-conductive-medium", "arm3")


def lib_path() -> str:
    return os.path.join(release_dir(), "libtile_moe.so")


def san_path() -> str:
    return os.path.join(release_dir(), "tile_moe_san")


def pin_to_core(core_id: int = CORE_PIN_ID) -> dict:
    """Pin process to a single logical CPU core (Core 2) for clean hardware metrology."""
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    pinned = False
    affinity_after: list[int] = []
    if hasattr(os, "sched_setaffinity"):
        os.sched_setaffinity(0, {core_id})
        affinity_after = sorted(os.sched_getaffinity(0))
        pinned = affinity_after == [core_id]
    return {"requested_core": core_id, "pinned": pinned, "affinity": affinity_after}


# ---------------------------------------------------------------------------
# C11 AVX2/FMA Tiled MoE Kernel Bindings (ctypes)
# ---------------------------------------------------------------------------

class TmCpuInfo(ctypes.Structure):
    _fields_ = [
        ("has_avx2", ctypes.c_int32),
        ("has_fma", ctypes.c_int32),
        ("has_bmi2", ctypes.c_int32),
        ("compiled_avx2", ctypes.c_int32),
        ("compiled_fma", ctypes.c_int32),
        ("vendor", ctypes.c_char * 16),
        ("brand", ctypes.c_char * 64),
    ]


class TmWaveStats(ctypes.Structure):
    _fields_ = [
        ("n_tokens", ctypes.c_int32),
        ("n_experts", ctypes.c_int32),
        ("d_model", ctypes.c_int32),
        ("b_tile", ctypes.c_int32),
        ("total_waves", ctypes.c_int32),
        ("max_expert_waves", ctypes.c_int32),
        ("active_experts", ctypes.c_int32),
        ("active_slots", ctypes.c_int32),
        ("total_simd_slots", ctypes.c_int32),
        ("wasted_slots", ctypes.c_int32),
        ("simd_occupancy", ctypes.c_double),
        ("checksum", ctypes.c_uint64),
    ]


class TmBenchResult(ctypes.Structure):
    _fields_ = [
        ("median_ns_batch", ctypes.c_double),
        ("min_ns_batch", ctypes.c_double),
        ("p10_ns_batch", ctypes.c_double),
        ("p90_ns_batch", ctypes.c_double),
        ("max_ns_batch", ctypes.c_double),
        ("median_ns_token", ctypes.c_double),
        ("effective_gflops", ctypes.c_double),
        ("hardware_tile_gflops", ctypes.c_double),
        ("trials", ctypes.c_int32),
        ("total_waves", ctypes.c_int32),
        ("max_expert_waves", ctypes.c_int32),
        ("active_experts", ctypes.c_int32),
        ("active_slots", ctypes.c_int32),
        ("total_simd_slots", ctypes.c_int32),
        ("wasted_slots", ctypes.c_int32),
        ("simd_occupancy", ctypes.c_double),
        ("checksum", ctypes.c_uint64),
    ]


def load_tile_moe_lib(so_file: str | None = None) -> ctypes.CDLL:
    path = so_file or lib_path()
    require_ok(os.path.isfile(path), f"Missing compiled shared library at {sanitize_home_path(path)}")
    lib = ctypes.CDLL(path)

    f32p = ctypes.POINTER(ctypes.c_float)
    i32p = ctypes.POINTER(ctypes.c_int32)
    i8p = ctypes.POINTER(ctypes.c_int8)
    i64p = ctypes.POINTER(ctypes.c_int64)

    lib.tm_get_sink_u64.argtypes = []
    lib.tm_get_sink_u64.restype = ctypes.c_uint64

    lib.tm_set_force_disable_isa.argtypes = [ctypes.c_int32]
    lib.tm_set_force_disable_isa.restype = None

    lib.tm_get_cpu_info.argtypes = [ctypes.POINTER(TmCpuInfo)]
    lib.tm_get_cpu_info.restype = ctypes.c_int32

    lib.tm_moe_forward_scalar_f32.argtypes = [
        f32p, f32p, f32p, i32p, i32p, f32p, f32p, f32p,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(TmWaveStats),
    ]
    lib.tm_moe_forward_scalar_f32.restype = ctypes.c_int32

    lib.tm_moe_forward_avx2_f32.argtypes = list(lib.tm_moe_forward_scalar_f32.argtypes)
    lib.tm_moe_forward_avx2_f32.restype = ctypes.c_int32

    lib.tm_bench_moe_avx2_f32.argtypes = [
        f32p, f32p, f32p, i32p, i32p, f32p, f32p, f32p,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(TmBenchResult),
    ]
    lib.tm_bench_moe_avx2_f32.restype = ctypes.c_int32

    lib.tm_bench_moe_sequence_avx2_f32.argtypes = [
        f32p, f32p, f32p, i32p, i32p, f32p, f32p, f32p,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32, ctypes.POINTER(TmBenchResult),
    ]
    lib.tm_bench_moe_sequence_avx2_f32.restype = ctypes.c_int32

    lib.tm_moe_forward_scalar_i8.argtypes = [
        i8p, i8p, i8p, i32p, i32p, i32p, i32p, i64p,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(TmWaveStats),
    ]
    lib.tm_moe_forward_scalar_i8.restype = ctypes.c_int32

    lib.tm_moe_forward_avx2_i8.argtypes = list(lib.tm_moe_forward_scalar_i8.argtypes)
    lib.tm_moe_forward_avx2_i8.restype = ctypes.c_int32
    return lib


def _make_silicon_buffers_f32(n_tokens: int, n_experts: int, d_model: int, seed: int = 25801) -> tuple:
    """Deterministic FP32 silicon buffers (reused across matched router timings)."""
    rng = random.Random(seed)
    x_vals = [0.04 * (rng.randrange(21) - 10) for _ in range(n_tokens * d_model)]
    # Ensure token 0 has strictly active positive ReLU^2 signal so 1-ULP LSB flip is observable
    for k in range(min(16, d_model)):
        x_vals[k] = 0.55 + 0.03 * k
    w_len = n_experts * d_model * d_model
    wu_vals = [0.015 * (((i * 37 + 13) % 19) - 8) for i in range(w_len)]
    wd_vals = [0.015 * (((i * 53 + 7) % 17) - 7) for i in range(w_len)]
    x_c = (ctypes.c_float * len(x_vals))(*x_vals)
    wu_c = (ctypes.c_float * w_len)(*wu_vals)
    wd_c = (ctypes.c_float * w_len)(*wd_vals)
    y_c = (ctypes.c_float * (n_tokens * d_model))()
    return x_c, wu_c, wd_c, y_c


def _routing_for_counts(counts: list[int], n_tokens: int) -> tuple[list[int], list[int]]:
    """Build deterministic valid distinct top-2 routing realizing exact counts (sum == 2*B)."""
    rem = list(counts)
    require_ok(sum(rem) == 2 * n_tokens, "Counts must sum to 2*B")
    top0: list[int] = []
    top1: list[int] = []
    for _ in range(n_tokens):
        order = sorted(range(len(rem)), key=lambda e: (-rem[e], e))
        e0, e1 = order[0], order[1]
        require_ok(rem[e0] > 0 and rem[e1] > 0 and e0 != e1, "Unrealizable top-2 counts")
        top0.append(e0)
        top1.append(e1)
        rem[e0] -= 1
        rem[e1] -= 1
    require_ok(all(r == 0 for r in rem), "Leftover counts")
    return top0, top1


def _bench_result_to_dict(br: TmBenchResult) -> dict:
    return {
        "median_ns_batch": float(br.median_ns_batch),
        "min_ns_batch": float(br.min_ns_batch),
        "p10_ns_batch": float(br.p10_ns_batch),
        "p90_ns_batch": float(br.p90_ns_batch),
        "max_ns_batch": float(br.max_ns_batch),
        "median_ns_token": float(br.median_ns_token),
        "effective_gflops": float(br.effective_gflops),
        "hardware_tile_gflops": float(br.hardware_tile_gflops),
        "trials": int(br.trials),
        "total_waves": int(br.total_waves),
        "max_expert_waves": int(br.max_expert_waves),
        "active_experts": int(br.active_experts),
        "active_slots": int(br.active_slots),
        "total_simd_slots": int(br.total_simd_slots),
        "wasted_slots": int(br.wasted_slots),
        "simd_occupancy": float(br.simd_occupancy),
        "checksum_hex": f"0x{int(br.checksum):016x}",
    }


def run_silicon_hardware_calibration(lib: ctypes.CDLL, trials: int) -> dict:
    """Verify CPUID, ISA -1 sentinel, ASan/UBSan binary, FP32/INT8 parity, and E=8/16 cliffs."""
    info = TmCpuInfo()
    require_ok(lib.tm_get_cpu_info(ctypes.byref(info)) == TM_OK, "tm_get_cpu_info failed")
    cpu_dict = {
        "has_avx2": bool(info.has_avx2),
        "has_fma": bool(info.has_fma),
        "has_bmi2": bool(info.has_bmi2),
        "compiled_avx2": bool(info.compiled_avx2),
        "compiled_fma": bool(info.compiled_fma),
        "vendor": info.vendor.decode("ascii", errors="replace"),
        "brand": info.brand.decode("ascii", errors="replace").strip(),
    }

    # 1. Runtime ISA -1 sentinel verification
    lib.tm_set_force_disable_isa(1)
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
        st = TmWaveStats()
        br = TmBenchResult()
        rc_f32 = lib.tm_moe_forward_avx2_f32(fx, fw, fw, t0, t1, gw, gw, fy, 1, 2, 8, 8, ctypes.byref(st))
        rc_bf = lib.tm_bench_moe_avx2_f32(fx, fw, fw, t0, t1, gw, gw, fy, 1, 2, 8, 8, 1, 0, ctypes.byref(br))
        rc_sq = lib.tm_bench_moe_sequence_avx2_f32(fx, fw, fw, t0, t1, gw, gw, fy, 1, 1, 2, 8, 8, 1, 0, ctypes.byref(br))
        rc_i8 = lib.tm_moe_forward_avx2_i8(xi, wi, wi, t0, t1, gq, gq, yi, 1, 2, 8, 8, 4, ctypes.byref(st))
    finally:
        lib.tm_set_force_disable_isa(0)
    isa_sentinel_ok = (rc_f32 == TM_ERR_NO_ISA and rc_bf == TM_ERR_NO_ISA
                       and rc_sq == TM_ERR_NO_ISA and rc_i8 == TM_ERR_NO_ISA)

    # 2. ASan + UBSan standalone binary verification
    san_bin = san_path()
    require_ok(os.path.isfile(san_bin), f"Missing sanitizer binary at {sanitize_home_path(san_bin)}")
    san_env = dict(os.environ)
    san_env["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
    san_env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    proc = subprocess.run(
        [san_bin],
        env=san_env,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    san_report = {
        "binary": sanitize_home_path(san_bin),
        "sha256": sha256_file(san_bin),
        "returncode": int(proc.returncode),
        "stderr_bytes": len(proc.stderr.encode("utf-8")),
        "stdout_marker_ok": "TILE_MOE_SAN_PASS" in proc.stdout,
        "passed": (proc.returncode == 0 and proc.stderr == "" and "TILE_MOE_SAN_PASS" in proc.stdout),
    }

    # 3. Scalar <-> AVX2 FP32 parity (<1e-5) and R5-A 1-bit input sensitivity
    fp32_parity: list[dict] = []
    for cname, b_tok, e_cnt, d_mod, bt in (
        ("E8_d256_B32_Bt8", 32, 8, SILICON_D_MODEL, 8),
        ("E8_d256_B64_Bt16", 64, 8, SILICON_D_MODEL, 16),
        ("E16_d256_B128_Bt16", 128, 16, SILICON_D_MODEL, 16),
    ):
        xc, wuc, wdc, ya = _make_silicon_buffers_f32(b_tok, e_cnt, d_mod, seed=25810 + e_cnt + bt)
        ys = (ctypes.c_float * (b_tok * d_mod))()
        t0_l = [(t * 3 if t < b_tok // 2 else t) % e_cnt for t in range(b_tok)]
        t1_l = [(e0 + 1 + (t % (e_cnt - 1))) % e_cnt for t, e0 in enumerate(t0_l)]
        t0c = (ctypes.c_int32 * b_tok)(*t0_l)
        t1c = (ctypes.c_int32 * b_tok)(*t1_l)
        w0c = (ctypes.c_float * b_tok)(*([0.625] * b_tok))
        w1c = (ctypes.c_float * b_tok)(*([0.375] * b_tok))
        sts, sta, stp = TmWaveStats(), TmWaveStats(), TmWaveStats()
        require_ok(lib.tm_moe_forward_scalar_f32(xc, wuc, wdc, t0c, t1c, w0c, w1c, ys, b_tok, e_cnt, d_mod, bt, ctypes.byref(sts)) == TM_OK, "scalar f32")
        require_ok(lib.tm_moe_forward_avx2_f32(xc, wuc, wdc, t0c, t1c, w0c, w1c, ya, b_tok, e_cnt, d_mod, bt, ctypes.byref(sta)) == TM_OK, "avx2 f32")
        max_err = max(abs(ys[i] - ya[i]) for i in range(b_tok * d_mod))
        # R5-A: single-bit input flip on X[0] (mantissa bit 12 so 256-term dot survives FP32 ULP)
        bits = struct.unpack("<I", struct.pack("<f", xc[0]))[0] ^ (1 << 12)
        xc[0] = struct.unpack("<f", struct.pack("<I", bits))[0]
        require_ok(lib.tm_moe_forward_avx2_f32(xc, wuc, wdc, t0c, t1c, w0c, w1c, ya, b_tok, e_cnt, d_mod, bt, ctypes.byref(stp)) == TM_OK, "pert f32")
        fp32_parity.append(
            {
                "config": cname,
                "n_tokens": b_tok,
                "n_experts": e_cnt,
                "d_model": d_mod,
                "b_tile": bt,
                "max_abs_err": float(max_err),
                "waves_match": int(sts.total_waves) == int(sta.total_waves),
                "r5_1bit_changed_checksum": int(stp.checksum) != int(sta.checksum),
                "passed": (max_err < KG_THRESHOLDS["fp32_parity_max_abs_err"]
                           and int(sts.total_waves) == int(sta.total_waves)
                           and int(stp.checksum) != int(sta.checksum)),
            }
        )

    # 4. Scalar <-> AVX2 INT8 exact bit parity (diff == 0)
    int8_parity: list[dict] = []
    for cname, b_tok, e_cnt, d_mod, bt in (
        ("INT8_E8_d256_B32_Bt8", 32, 8, SILICON_D_MODEL, 8),
        ("INT8_E16_d256_B64_Bt16", 64, 16, SILICON_D_MODEL, 16),
    ):
        xsz = b_tok * d_mod
        wsz = e_cnt * d_mod * d_mod
        xi_list = [((i * 19 + 7) % 121) - 60 for i in range(xsz)]
        wui_list = [((i * 31 + 11) % 101) - 50 for i in range(wsz)]
        wdi_list = [((i * 43 + 5) % 101) - 50 for i in range(wsz)]
        xi = (ctypes.c_int8 * xsz)(*xi_list)
        wui = (ctypes.c_int8 * wsz)(*wui_list)
        wdi = (ctypes.c_int8 * wsz)(*wdi_list)
        ysi = (ctypes.c_int64 * xsz)()
        yai = (ctypes.c_int64 * xsz)()
        t0c = (ctypes.c_int32 * b_tok)(*[(t * 3) % e_cnt for t in range(b_tok)])
        t1c = (ctypes.c_int32 * b_tok)(*[((t * 3) + 1) % e_cnt for t in range(b_tok)])
        g0c = (ctypes.c_int32 * b_tok)(*([80] * b_tok))
        g1c = (ctypes.c_int32 * b_tok)(*([48] * b_tok))
        sts, sta, stp = TmWaveStats(), TmWaveStats(), TmWaveStats()
        require_ok(lib.tm_moe_forward_scalar_i8(xi, wui, wdi, t0c, t1c, g0c, g1c, ysi, b_tok, e_cnt, d_mod, bt, 8, ctypes.byref(sts)) == TM_OK, "scalar i8")
        require_ok(lib.tm_moe_forward_avx2_i8(xi, wui, wdi, t0c, t1c, g0c, g1c, yai, b_tok, e_cnt, d_mod, bt, 8, ctypes.byref(sta)) == TM_OK, "avx2 i8")
        max_diff = max(abs(int(ysi[i]) - int(yai[i])) for i in range(xsz))
        # R5-A: single-bit input flip on X[0] (bit 3 -> delta 8, crosses shift-8 boundary cleanly)
        xi[0] = ctypes.c_int8((int(xi[0]) & 0xFF) ^ (1 << 3))
        require_ok(lib.tm_moe_forward_avx2_i8(xi, wui, wdi, t0c, t1c, g0c, g1c, yai, b_tok, e_cnt, d_mod, bt, 8, ctypes.byref(stp)) == TM_OK, "pert i8")
        int8_parity.append(
            {
                "config": cname,
                "max_abs_diff": int(max_diff),
                "checksum_exact_match": int(sts.checksum) == int(sta.checksum),
                "r5_1bit_changed_checksum": int(stp.checksum) != int(sta.checksum),
                "passed": (max_diff == 0 and int(sts.checksum) == int(sta.checksum) and int(stp.checksum) != int(sta.checksum)),
            }
        )

    # 5. Live silicon tile-wave cliff sweep (E=8 B_tile=16, E=8 B_tile=8, E=16 B_tile=16)
    cliff_sweeps: dict[str, dict] = {}
    sweep_specs = [
        ("E8_d256_B64_Bt16", 8, 64, 16, [
            ("balanced_16x8", [16] * 8),
            ("1_straggler_17", [17, 15, 16, 16, 16, 16, 16, 16]),
            ("4_stragglers_17", [17, 17, 17, 17, 15, 15, 15, 15]),
            ("skew_12waves", [25, 21, 18, 17, 15, 13, 10, 9]),
            ("r5_burst_14waves", [56, 55, 5, 4, 3, 2, 2, 1]),
        ]),
        ("E8_d256_B32_Bt8", 8, 32, 8, [
            ("balanced_8x8", [8] * 8),
            ("1_straggler_9", [9, 7, 8, 8, 8, 8, 8, 8]),
            ("4_stragglers_9", [9, 9, 9, 9, 7, 7, 7, 7]),
            ("skew_12waves", [15, 11, 9, 9, 7, 6, 5, 2]),
            ("r5_burst_14waves", [25, 25, 4, 3, 2, 2, 2, 1]),
        ]),
        ("E16_d256_B128_Bt16", 16, 128, 16, [
            ("balanced_16x16", [16] * 16),
            ("4_stragglers_17", [17] * 4 + [15] * 4 + [16] * 8),
            ("8_stragglers_17", [17] * 8 + [15] * 8),
            ("skew_24waves", [28, 25, 22, 20, 19, 18, 17, 17, 15, 14, 13, 12, 11, 10, 8, 7]),
        ]),
    ]
    for sname, e_cnt, b_tok, bt, patterns in sweep_specs:
        xc, wuc, wdc, yc = _make_silicon_buffers_f32(b_tok, e_cnt, SILICON_D_MODEL, seed=25890 + e_cnt)
        w0c = (ctypes.c_float * b_tok)(*([0.6] * b_tok))
        w1c = (ctypes.c_float * b_tok)(*([0.4] * b_tok))
        rows: list[dict] = []
        base_ns: float | None = None
        for pname, cnts in patterns:
            t0_l, t1_l = _routing_for_counts(cnts, b_tok)
            t0c = (ctypes.c_int32 * b_tok)(*t0_l)
            t1c = (ctypes.c_int32 * b_tok)(*t1_l)
            br = TmBenchResult()
            require_ok(
                lib.tm_bench_moe_avx2_f32(
                    xc, wuc, wdc, t0c, t1c, w0c, w1c, yc,
                    b_tok, e_cnt, SILICON_D_MODEL, bt, trials, 0, ctypes.byref(br),
                ) == TM_OK,
                f"bench failed on {sname}/{pname}",
            )
            row = _bench_result_to_dict(br)
            row["pattern"] = pname
            row["counts"] = list(cnts)
            if base_ns is None:
                base_ns = row["median_ns_token"]
            row["slowdown_vs_balanced"] = row["median_ns_token"] / base_ns
            rows.append(row)
        cliff_sweeps[sname] = {
            "n_experts": e_cnt,
            "d_model": SILICON_D_MODEL,
            "n_tokens": b_tok,
            "b_tile": bt,
            "weight_bytes_total": 2 * e_cnt * SILICON_D_MODEL * SILICON_D_MODEL * 4,
            "weight_bytes_per_expert": 2 * SILICON_D_MODEL * SILICON_D_MODEL * 4,
            "patterns": rows,
        }

    return {
        "lib_path": sanitize_home_path(lib_path()),
        "lib_sha256": sha256_file(lib_path()),
        "cpu_info": cpu_dict,
        "isa_minus_one_sentinel_passed": isa_sentinel_ok,
        "asan_ubsan": san_report,
        "fp32_parity": fp32_parity,
        "int8_parity": int8_parity,
        "tile_wave_cliff_sweeps": cliff_sweeps,
    }


# ---------------------------------------------------------------------------
# Pure-Python Math, Classification, and Load Metrics
# ---------------------------------------------------------------------------

def _sigmoid(x: float) -> float:
    if x >= 0.0:
        z = math.exp(-x)
        return 1.0 / (1.0 + z)
    z = math.exp(x)
    return z / (1.0 + z)


def _softmax(logits: list[float]) -> list[float]:
    m = max(logits)
    exps = [math.exp(v - m) for v in logits]
    inv = 1.0 / sum(exps)
    return [v * inv for v in exps]


def _top2_indices(scores: list[float]) -> tuple[int, int]:
    b0, s0 = 0, scores[0]
    b1, s1 = 1, scores[1]
    if s1 > s0:
        b0, b1 = b1, b0
        s0, s1 = s1, s0
    for idx in range(2, len(scores)):
        v = scores[idx]
        if v > s0:
            b1, s1 = b0, s0
            b0, s0 = idx, v
        elif v > s1:
            b1, s1 = idx, v
    return b0, b1


def _mean_std(vals: list[float]) -> tuple[float, float]:
    require_ok(len(vals) > 0, "Empty sequence for mean/std")
    mu = sum(vals) / len(vals)
    var = sum((v - mu) * (v - mu) for v in vals) / len(vals)
    return mu, math.sqrt(var)


def compute_classification_metrics(y_true: list[int], y_pred: list[int], n_classes: int) -> dict:
    require_ok(len(y_true) == len(y_pred) and len(y_true) > 0, "Invalid labels")
    correct = 0
    tp = [0] * n_classes
    fp = [0] * n_classes
    fn = [0] * n_classes
    for yt, yp in zip(y_true, y_pred):
        if yt == yp:
            correct += 1
            tp[yt] += 1
        else:
            fp[yp] += 1
            fn[yt] += 1
    f1s: list[float] = []
    for c in range(n_classes):
        denom = 2 * tp[c] + fp[c] + fn[c]
        f1s.append((2.0 * tp[c] / denom) if denom > 0 else 0.0)
    return {
        "accuracy": correct / len(y_true),
        "macro_f1": sum(f1s) / n_classes,
        "per_class_f1": f1s,
    }


def compute_load_metrics(counts: list[int]) -> dict:
    n_exp = len(counts)
    total = sum(counts)
    require_ok(total > 0 and n_exp > 0, "Empty counts")
    shares = [c / total for c in counts]
    mean_s = 1.0 / n_exp
    var_s = sum((s - mean_s) * (s - mean_s) for s in shares) / n_exp
    cv = math.sqrt(var_s) / mean_s
    active_2pct = sum(1 for s in shares if s >= 0.02)
    active_5pct = sum(1 for s in shares if s >= 0.05)
    ent = 0.0
    for s in shares:
        if s > 0.0:
            ent -= s * math.log(s)
    norm_ent = ent / math.log(n_exp) if n_exp > 1 else 1.0
    eff_experts = math.exp(ent)
    phi3 = sum(s * s * s for s in shares)
    return {
        "load_cv": cv,
        "max_expert_share": max(shares),
        "min_expert_share": min(shares),
        "active_experts": active_2pct,
        "active_experts_5pct": active_5pct,
        "effective_experts": eff_experts,
        "routing_entropy_norm": norm_ent,
        "phi3_energy": phi3,
        "expert_shares": shares,
    }


# ---------------------------------------------------------------------------
# Three Shift Regimes (Strictly Leakage-Free, Matched to EXP-Q125 Arm 1)
# ---------------------------------------------------------------------------

def _default_m6_corpus_path() -> str:
    return os.path.join(
        os.path.expanduser("~"),
        "hf-releases",
        "aletheia-micromodels",
        "m6-harness-oracle",
        "data",
        "oracle_corpus.jsonl",
    )


def _structural_cues(text: str) -> list[float]:
    n_chars = len(text)
    toks = TOKEN_RE.findall(text.lower())
    n_toks = len(toks)
    n_lines = text.count("\n") + 1
    sym_cnt = sum(1 for ch in text if not ch.isalnum() and not ch.isspace())
    up_cnt = sum(1 for ch in text if ch.isupper())
    return [
        math.log1p(n_chars),
        math.log1p(n_toks),
        n_lines / max(1, n_toks),
        sym_cnt / max(1, n_chars),
        up_cnt / max(1, n_chars),
    ]


def load_m6_natural_shift_dataset(corpus_path: str | None = None) -> dict:
    """Regime A: Real Track S254 m6-harness-oracle group-disjoint natural shift."""
    path = corpus_path or _default_m6_corpus_path()
    require_ok(os.path.isfile(path), f"Missing M6 corpus at {sanitize_home_path(path)}")
    with open(path, "rb") as fh:
        raw = fh.read()
    digest = sha256_bytes(raw)
    require_ok(digest == M6_EXPECTED_SHA256, f"M6 SHA-256 mismatch: {digest}")

    lane_to_id = {name: idx for idx, name in enumerate(M6_LANES)}
    rows = [json.loads(line) for line in raw.decode("utf-8").splitlines() if line.strip()]
    splits_raw: dict[str, list[dict]] = {"train": [], "val": [], "test": []}
    for row in rows:
        sp = row["split"]
        require_ok(sp in splits_raw and row["task_lane"] in lane_to_id, "Invalid M6 row")
        splits_raw[sp].append(row)

    group_sets = {sp: {r["group_id"] for r in splits_raw[sp]} for sp in splits_raw}
    require_ok(not (group_sets["train"] & group_sets["val"]), "Group leak train/val")
    require_ok(not (group_sets["train"] & group_sets["test"]), "Group leak train/test")
    require_ok(not (group_sets["val"] & group_sets["test"]), "Group leak val/test")

    train_rows = splits_raw["train"]
    n_train = len(train_rows)
    n_classes = len(M6_LANES)
    class_counts = [0] * n_classes
    doc_freq: Counter[str] = Counter()
    class_df: dict[str, list[int]] = {}
    for r in train_rows:
        cid = lane_to_id[r["task_lane"]]
        class_counts[cid] += 1
        for tok in set(TOKEN_RE.findall(r["text"].lower())):
            doc_freq[tok] += 1
            arr = class_df.get(tok)
            if arr is None:
                arr = [0] * n_classes
                class_df[tok] = arr
            arr[cid] += 1

    scored_terms: list[tuple[float, str]] = []
    for tok, df_t in doc_freq.items():
        if df_t < 3 or df_t > n_train - 3:
            continue
        chi2 = 0.0
        obs_arr = class_df[tok]
        for c in range(n_classes):
            n_c = class_counts[c]
            exp_p = (df_t * n_c) / n_train
            exp_a = ((n_train - df_t) * n_c) / n_train
            obs_p = obs_arr[c]
            obs_a = n_c - obs_p
            if exp_p > 0.0:
                d = obs_p - exp_p
                chi2 += (d * d) / exp_p
            if exp_a > 0.0:
                d = obs_a - exp_a
                chi2 += (d * d) / exp_a
        scored_terms.append((chi2, tok))
    scored_terms.sort(key=lambda item: (-item[0], item[1]))
    vocab_list = [tok for _, tok in scored_terms[:M6_VOCAB_TERMS]]
    vocab_idx = {tok: i for i, tok in enumerate(vocab_list)}
    idf = [math.log((1.0 + n_train) / (1.0 + doc_freq[tok])) + 1.0 for tok in vocab_list]

    train_cues = [_structural_cues(r["text"]) for r in train_rows]
    n_cues = len(train_cues[0])
    cue_mu: list[float] = []
    cue_sd: list[float] = []
    for j in range(n_cues):
        mu, sd = _mean_std([rc[j] for rc in train_cues])
        cue_mu.append(mu)
        cue_sd.append(sd if sd > 1e-6 else 1e-6)

    def _featurize(split_rows: list[dict]) -> tuple[list[list[float]], list[int]]:
        xs: list[list[float]] = []
        ys: list[int] = []
        for r in split_rows:
            counts = Counter(TOKEN_RE.findall(r["text"].lower()))
            vec = [0.0] * M6_VOCAB_TERMS
            norm_sq = 0.0
            for tok, cnt in counts.items():
                j = vocab_idx.get(tok)
                if j is not None:
                    val = (1.0 + math.log(cnt)) * idf[j]
                    vec[j] = val
                    norm_sq += val * val
            if norm_sq > 0.0:
                inv_n = 1.0 / math.sqrt(norm_sq)
                vec = [v * inv_n for v in vec]
            raw_cues = _structural_cues(r["text"])
            for j in range(n_cues):
                z = (raw_cues[j] - cue_mu[j]) / cue_sd[j]
                z = max(-M6_CUE_CLIP, min(M6_CUE_CLIP, z))
                vec.append(z * M6_CUE_SCALE)
            xs.append(vec)
            ys.append(lane_to_id[r["task_lane"]])
        return xs, ys

    x_tr, y_tr = _featurize(splits_raw["train"])
    x_va, y_va = _featurize(splits_raw["val"])
    x_te, y_te = _featurize(splits_raw["test"])

    # Deterministic IID test stream order (identical across ALL routers; avoids disk group_id sort)
    te_rng = random.Random(202600)
    ord_te = list(range(len(x_te)))
    te_rng.shuffle(ord_te)
    x_te = [x_te[i] for i in ord_te]
    y_te = [y_te[i] for i in ord_te]

    return {
        "name": "m6_natural_shift",
        "shift_description": "Real Track S254 m6-harness-oracle group-disjoint natural train->test shift (IID microbatch stream)",
        "source": sanitize_home_path(path),
        "corpus_sha256": digest,
        "d_in": M6_VOCAB_TERMS + n_cues,
        "n_classes": n_classes,
        "splits": {"train": (x_tr, y_tr), "val": (x_va, y_va), "test": (x_te, y_te)},
        "split_sizes": {"train": len(y_tr), "val": len(y_va), "test": len(y_te)},
        "group_disjoint_verified": True,
    }


def _gram_schmidt_3x3(rng: random.Random) -> list[list[float]]:
    vecs: list[list[float]] = []
    for _ in range(3):
        while True:
            v = [rng.gauss(0.0, 1.0) for _ in range(3)]
            for u in vecs:
                dot = v[0] * u[0] + v[1] * u[1] + v[2] * u[2]
                v = [v[k] - dot * u[k] for k in range(3)]
            norm = math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2])
            if norm > 1e-3:
                vecs.append([v[k] / norm for k in range(3)])
                break
    return vecs


def _build_8regime_dataset(
    name: str,
    shift_desc: str,
    dataset_seed: int,
    train_regime_counts: list[int],
    val_regime_counts: list[int],
    test_regime_counts: list[int],
) -> dict:
    rng = random.Random(dataset_seed)
    n_regimes = 8
    d_in = 24
    n_classes = 4
    rotations = [_gram_schmidt_3x3(rng) for _ in range(n_regimes)]
    perms: list[list[int]] = []
    for _ in range(n_regimes):
        p = [0, 1, 2, 3]
        rng.shuffle(p)
        perms.append(p)
    offsets = [[(1.3 if ((r >> k) & 1) == 0 else -1.3) for k in range(3)] for r in range(n_regimes)]

    def _sample(r: int, count: int, srng: random.Random) -> tuple[list[list[float]], list[int]]:
        xs: list[list[float]] = []
        ys: list[int] = []
        rot, perm, off, base = rotations[r], perms[r], offsets[r], 3 * r
        for _ in range(count):
            q_id = srng.randrange(4)
            s0 = 1.2 if (q_id & 1) else -1.2
            s1 = 1.2 if (q_id & 2) else -1.2
            u0 = s0 + srng.gauss(0.0, 0.38)
            u1 = s1 + srng.gauss(0.0, 0.38)
            u2 = srng.gauss(0.0, 0.5)
            vec = [srng.gauss(0.0, 0.12) for _ in range(d_in)]
            for k in range(3):
                vec[base + k] += rot[k][0] * u0 + rot[k][1] * u1 + rot[k][2] * u2 + off[k]
            label = perm[q_id]
            if srng.random() < 0.05:
                label = (label + 1 + srng.randrange(n_classes - 1)) % n_classes
            xs.append(vec)
            ys.append(label)
        return xs, ys

    tr_x: list[list[float]] = []
    tr_y: list[int] = []
    va_x: list[list[float]] = []
    va_y: list[int] = []
    te_x: list[list[float]] = []
    te_y: list[int] = []

    tr_rng = random.Random(dataset_seed + 11)
    va_rng = random.Random(dataset_seed + 22)
    te_rng = random.Random(dataset_seed + 33)

    for r in range(n_regimes):
        xp, yp = _sample(r, train_regime_counts[r], tr_rng)
        tr_x.extend(xp)
        tr_y.extend(yp)
        xp, yp = _sample(r, val_regime_counts[r], va_rng)
        va_x.extend(xp)
        va_y.extend(yp)
        xp, yp = _sample(r, test_regime_counts[r], te_rng)
        te_x.extend(xp)
        te_y.extend(yp)

    # Deterministic IID shuffling within each split (identical across ALL routers)
    for xs, ys, sh_seed in (
        (tr_x, tr_y, dataset_seed + 77),
        (va_x, va_y, dataset_seed + 88),
        (te_x, te_y, dataset_seed + 99),
    ):
        srng = random.Random(sh_seed)
        ord_i = list(range(len(xs)))
        srng.shuffle(ord_i)
        xs[:] = [xs[i] for i in ord_i]
        ys[:] = [ys[i] for i in ord_i]

    meta_hash = sha256_bytes(
        json.dumps(
            {
                "seed": dataset_seed,
                "train_counts": train_regime_counts,
                "val_counts": val_regime_counts,
                "test_counts": test_regime_counts,
            },
            sort_keys=True,
        ).encode("utf-8")
    )
    return {
        "name": name,
        "shift_description": shift_desc,
        "source": f"synthetic_deterministic(seed={dataset_seed})",
        "corpus_sha256": meta_hash,
        "d_in": d_in,
        "n_classes": n_classes,
        "train_regime_counts": list(train_regime_counts),
        "test_regime_counts": list(test_regime_counts),
        "splits": {"train": (tr_x, tr_y), "val": (va_x, va_y), "test": (te_x, te_y)},
        "split_sizes": {"train": len(tr_y), "val": len(va_y), "test": len(te_y)},
        "group_disjoint_verified": True,
    }


def build_zipf_to_uniform_dataset(dataset_seed: int = 202601) -> dict:
    """Regime B: Exact EXP-Q125 Arm 1 skewed Zipf(s=1.35) train -> Uniform test."""
    raw_w = [(r + 1) ** (-1.35) for r in range(8)]
    w_sum = sum(raw_w)
    tr_cnts = [max(16, int(round(960 * w / w_sum))) for w in raw_w]
    tr_cnts[0] += 960 - sum(tr_cnts)
    return _build_8regime_dataset(
        name="zipf_to_uniform",
        shift_desc="Skewed Zipf(s=1.35) train -> Uniform test (EXP-Q125 Arm 1 frozen-wall shift regime)",
        dataset_seed=dataset_seed,
        train_regime_counts=tr_cnts,
        val_regime_counts=[40] * 8,
        test_regime_counts=[60] * 8,
    )


def build_uniform_to_burst_dataset(dataset_seed: int = 202602) -> dict:
    """Regime C: Reverse shift — Uniform train -> Skewed Burst Zipf(s=1.50) test."""
    raw_w = [(r + 1) ** (-1.50) for r in range(8)]
    w_sum = sum(raw_w)
    te_cnts = [max(8, int(round(480 * w / w_sum))) for w in raw_w]
    te_cnts[0] += 480 - sum(te_cnts)
    return _build_8regime_dataset(
        name="uniform_to_burst",
        shift_desc="Uniform train -> Skewed Burst Zipf(s=1.50) test (reverse test-time congestion shift)",
        dataset_seed=dataset_seed,
        train_regime_counts=[120] * 8,
        val_regime_counts=[40] * 8,
        test_regime_counts=te_cnts,
    )


# ---------------------------------------------------------------------------
# Instantaneous Hardware Tile-Boundary Turbulent p=3 Conductance Law
# ---------------------------------------------------------------------------

def g_inst_tile_p3(
    count: int,
    cap_tile: int,
    b_tile: int,
    n_experts: int,
    invert: bool = False,
) -> float:
    """Quantized Tile-Boundary Turbulent p=3 Conductance G_inst(c).

    ZERO frozen training walls, ZERO auxiliary loss, ZERO manual bias step:
      - Inside an open partial tile (r = c mod B_tile > 0):
          A_tile(c) = 1 + r / (TOP_K * B_tile), R_turb(c) = 1 + (w_full / w_cap)^2
          so once a SIMD tile wave is paid for, remaining lanes pack cleanly.
      - At a closed tile boundary (r == 0):
          below cap_tile: R_turb(c) = 1 + (w_full / w_cap)^2;
          at/above cap_tile (about to trigger overflow wave ov_waves = (c - cap)//B_tile + 1):
          sharp turbulent p=3 reflected barrier R_turb(c) = 1 + (E / TOP_K) * ov_waves^2.
      - R5_inverted_tile_pressure: exact reciprocal G_R5(c) = 1 / G_inst(c).
    """
    r = count % b_tile
    w_full = count // b_tile
    w_cap = max(1, cap_tile // b_tile)
    wall_k = n_experts / TOP_K
    if r > 0:
        attr = 1.0 + (r / (TOP_K * b_tile))
        uw = w_full / w_cap
        res = 1.0 + uw * uw
    else:
        attr = 1.0
        if count < cap_tile:
            uw = w_full / w_cap
            res = 1.0 + uw * uw
        else:
            ov_waves = (count - cap_tile) // b_tile + 1
            res = 1.0 + wall_k * (ov_waves * ov_waves)
    g = attr / res
    return (1.0 / g) if invert else g


def balanced_cap_tile(batch_len: int, n_experts: int, b_tile: int) -> int:
    total_slots = TOP_K * batch_len
    waves_per_exp = (total_slots + n_experts * b_tile - 1) // (n_experts * b_tile)
    return max(b_tile, waves_per_exp * b_tile)


# ---------------------------------------------------------------------------
# Matched 8-Expert Top-2 ReLU^2 MicroMoE Model + Pluggable Routers
# ---------------------------------------------------------------------------

class TileMicroMoE:
    """Matched 8-expert top-2 ReLU^2 MoE with strictly identical parameter layout across routers."""

    def __init__(
        self,
        d_in: int,
        n_classes: int,
        seed: int,
        router_kind: str,
        b_tile: int = PRIMARY_B_TILE,
        n_experts: int = N_EXPERTS,
        hidden_dim: int = HIDDEN_DIM,
    ) -> None:
        self.d_in = d_in
        self.n_classes = n_classes
        self.n_experts = n_experts
        self.hidden_dim = hidden_dim
        self.router_kind = router_kind
        self.b_tile = b_tile

        rng = random.Random(seed)
        r_scale = math.sqrt(2.0 / (d_in + n_experts))
        w1_scale = math.sqrt(2.0 / d_in)
        w2_scale = math.sqrt(1.0 / hidden_dim)

        self.w_r = [[rng.gauss(0.0, r_scale) for _ in range(d_in)] for _ in range(n_experts)]
        self.b_r = [0.0] * n_experts
        self.w1 = [
            [[rng.gauss(0.0, w1_scale) for _ in range(d_in)] for _ in range(hidden_dim)]
            for _ in range(n_experts)
        ]
        self.b1 = [[0.0] * hidden_dim for _ in range(n_experts)]
        self.w2 = [
            [[rng.gauss(0.0, w2_scale) for _ in range(hidden_dim)] for _ in range(n_classes)]
            for _ in range(n_experts)
        ]
        self.b2 = [[0.0] * n_classes for _ in range(n_experts)]

        # Non-gradient baseline router state (unused / identically zero for M_inst_tile_p3!)
        self.router_bias = [0.0] * n_experts
        self.wall_resistance = [1.0] * n_experts

    def param_count(self) -> int:
        e, d, h, c = self.n_experts, self.d_in, self.hidden_dim, self.n_classes
        return e * (d + 1) + e * (h * d + h + c * h + c)

    def _router_logits(self, x: list[float]) -> list[float]:
        e_cnt = self.n_experts
        d_in = self.d_in
        w_r = self.w_r
        b_r = self.b_r
        logits = [0.0] * e_cnt
        for e in range(e_cnt):
            row = w_r[e]
            acc = b_r[e]
            for i in range(d_in):
                xi = x[i]
                if xi != 0.0:
                    acc += row[i] * xi
            logits[e] = acc
        return logits

    def route_microbatch(
        self,
        bx: list[list[float]],
        b_tile_override: int | None = None,
    ) -> tuple[list[tuple[int, int, float, float, list[float]]], list[int]]:
        """Route an entire microbatch of B tokens; returns (per_token_route, batch_counts)."""
        b_len = len(bx)
        e_cnt = self.n_experts
        bt = b_tile_override if b_tile_override is not None else self.b_tile
        kind = self.router_kind

        if kind in ("inst_tile_p3", "r5_inverted_tile"):
            cap = balanced_cap_tile(b_len, e_cnt, bt)
            invert = kind == "r5_inverted_tile"
            probs_all: list[list[float]] = []
            confs: list[tuple[float, int]] = []
            inv_e = 1.0 / e_cnt
            for t, x in enumerate(bx):
                probs = _softmax(self._router_logits(x))
                probs_all.append(probs)
                confs.append((max(probs) - inv_e, -t))
            # Confidence-ordered permutation-invariant microbatch dispatch
            confs.sort(reverse=True)
            order = [-item[1] for item in confs]

            bc = [0] * e_cnt
            routed: list[tuple[int, int, float, float, list[float]] | None] = [None] * b_len
            for t in order:
                probs = probs_all[t]
                sel = [probs[e] * g_inst_tile_p3(bc[e], cap, bt, e_cnt, invert=invert) for e in range(e_cnt)]
                e0, e1 = _top2_indices(sel)
                denom = probs[e0] + probs[e1]
                if denom <= 1e-15:
                    w0, w1 = 0.5, 0.5
                else:
                    inv_d = 1.0 / denom
                    w0, w1 = probs[e0] * inv_d, probs[e1] * inv_d
                bc[e0] += 1
                bc[e1] += 1
                routed[t] = (e0, e1, w0, w1, probs)
            final_routed = [item for item in routed if item is not None]
            require_ok(len(final_routed) == b_len, "Incomplete microbatch route")
            return final_routed, bc

        # Static per-token baselines (B0, B1, B2, B3_frozen_p3)
        bc = [0] * e_cnt
        out_routed: list[tuple[int, int, float, float, list[float]]] = []
        mults_b3 = [1.0 / r for r in self.wall_resistance] if kind == "frozen_p3" else [1.0] * e_cnt
        for x in bx:
            logits = self._router_logits(x)
            if kind in ("softmax_naive", "softmax_aux"):
                probs = _softmax(logits)
                e0, e1 = _top2_indices(probs)
                denom = probs[e0] + probs[e1]
                w0, w1 = (probs[e0] / denom, probs[e1] / denom) if denom > 1e-15 else (0.5, 0.5)
                aux_v = probs
            elif kind == "router_bias":
                sigs = [_sigmoid(z) for z in logits]
                sel = [sigs[e] + self.router_bias[e] for e in range(e_cnt)]
                e0, e1 = _top2_indices(sel)
                denom = sigs[e0] + sigs[e1]
                w0, w1 = (sigs[e0] / denom, sigs[e1] / denom) if denom > 1e-15 else (0.5, 0.5)
                aux_v = sigs
            elif kind == "frozen_p3":
                sigs = [_sigmoid(z) for z in logits]
                g = [sigs[e] * mults_b3[e] for e in range(e_cnt)]
                e0, e1 = _top2_indices(g)
                denom = g[e0] + g[e1]
                w0, w1 = (g[e0] / denom, g[e1] / denom) if denom > 1e-15 else (0.5, 0.5)
                aux_v = sigs
            else:
                raise ValueError(f"Unknown router_kind: {kind}")
            bc[e0] += 1
            bc[e1] += 1
            out_routed.append((e0, e1, w0, w1, aux_v))
        return out_routed, bc

    def forward_expert(self, e: int, x: list[float]) -> tuple[list[float], list[float], list[float]]:
        d_in = self.d_in
        h_dim = self.hidden_dim
        c_dim = self.n_classes
        w1_e, b1_e = self.w1[e], self.b1[e]
        raw_r = [0.0] * h_dim
        h_vec = [0.0] * h_dim
        for h in range(h_dim):
            row = w1_e[h]
            acc = b1_e[h]
            for i in range(d_in):
                xi = x[i]
                if xi != 0.0:
                    acc += row[i] * xi
            if acc > 0.0:
                raw_r[h] = acc
                h_vec[h] = acc * acc
        w2_e, b2_e = self.w2[e], self.b2[e]
        out = [0.0] * c_dim
        for c in range(c_dim):
            row2 = w2_e[c]
            acc2 = b2_e[c]
            for h in range(h_dim):
                hh = h_vec[h]
                if hh != 0.0:
                    acc2 += row2[h] * hh
            out[c] = acc2
        return raw_r, h_vec, out

    def evaluate_split(
        self,
        xs: list[list[float]],
        ys: list[int],
        batch_size: int = BATCH_SIZE,
        b_tile: int = PRIMARY_B_TILE,
    ) -> dict:
        """Evaluate split in microbatches; also return exact per-token routing for C11 hardware timing."""
        e_cnt = self.n_experts
        tot_counts = [0] * e_cnt
        tot_waves = 0
        tot_wmax = 0
        tot_waste = 0
        preds: list[int] = []
        total_loss = 0.0
        top0_all: list[int] = []
        top1_all: list[int] = []
        w0_all: list[float] = []
        w1_all: list[float] = []

        for st in range(0, len(xs), batch_size):
            bx = xs[st:st + batch_size]
            by = ys[st:st + batch_size]
            routed, bc = self.route_microbatch(bx, b_tile_override=b_tile)
            for e in range(e_cnt):
                tot_counts[e] += bc[e]
            ws = [(c + b_tile - 1) // b_tile for c in bc]
            tot_waves += sum(ws)
            tot_wmax += max(ws)
            tot_waste += sum(ws) * b_tile - TOP_K * len(bx)

            for x, y, (e0, e1, w0, w1, _) in zip(bx, by, routed):
                top0_all.append(e0)
                top1_all.append(e1)
                w0_all.append(w0)
                w1_all.append(w1)
                _, _, y0 = self.forward_expert(e0, x)
                _, _, y1 = self.forward_expert(e1, x)
                logits = [w0 * y0[c] + w1 * y1[c] for c in range(self.n_classes)]
                probs = _softmax(logits)
                p_y = probs[y]
                total_loss -= math.log(p_y if p_y > 1e-15 else 1e-15)
                best_c = 0
                best_v = logits[0]
                for c in range(1, self.n_classes):
                    if logits[c] > best_v:
                        best_v = logits[c]
                        best_c = c
                preds.append(best_c)

        cls_m = compute_classification_metrics(ys, preds, self.n_classes)
        load_m = compute_load_metrics(tot_counts)
        tot_slots = tot_waves * b_tile
        return {
            "accuracy": cls_m["accuracy"],
            "macro_f1": cls_m["macro_f1"],
            "ce_loss": total_loss / len(ys),
            "load_cv": load_m["load_cv"],
            "max_expert_share": load_m["max_expert_share"],
            "min_expert_share": load_m["min_expert_share"],
            "active_experts": load_m["active_experts"],
            "active_experts_5pct": load_m["active_experts_5pct"],
            "effective_experts": load_m["effective_experts"],
            "routing_entropy_norm": load_m["routing_entropy_norm"],
            "phi3_energy": load_m["phi3_energy"],
            "expert_shares": load_m["expert_shares"],
            "total_waves": tot_waves,
            "sum_max_expert_waves": tot_wmax,
            "wasted_slots": tot_waste,
            "simd_occupancy": (TOP_K * len(ys)) / tot_slots if tot_slots > 0 else 0.0,
            "routing_trace": (top0_all, top1_all, w0_all, w1_all),
        }


def _zero_like_model(model: TileMicroMoE) -> tuple:
    e_cnt, d_in, h_dim, c_dim = model.n_experts, model.d_in, model.hidden_dim, model.n_classes
    gw_r = [[0.0] * d_in for _ in range(e_cnt)]
    gb_r = [0.0] * e_cnt
    gw1 = [[[0.0] * d_in for _ in range(h_dim)] for _ in range(e_cnt)]
    gb1 = [[0.0] * h_dim for _ in range(e_cnt)]
    gw2 = [[[0.0] * h_dim for _ in range(c_dim)] for _ in range(e_cnt)]
    gb2 = [[0.0] * c_dim for _ in range(e_cnt)]
    return gw_r, gb_r, gw1, gb1, gw2, gb2


def compute_batch_gradients(
    model: TileMicroMoE,
    batch_x: list[list[float]],
    batch_y: list[int],
    aux_alpha: float = B1_AUX_ALPHA,
) -> tuple[float, tuple, list[int]]:
    """Exact mini-batch forward + backward; returns (ce_loss, grads, batch_counts)."""
    bsz = len(batch_x)
    require_ok(bsz > 0, "Empty batch")
    inv_b = 1.0 / bsz
    e_cnt = model.n_experts
    d_in = model.d_in
    h_dim = model.hidden_dim
    c_dim = model.n_classes
    kind = model.router_kind

    routed, counts = model.route_microbatch(batch_x)
    gw_r, gb_r, gw1, gb1, gw2, gb2 = _zero_like_model(model)
    total_ce = 0.0
    aux_cache: list[tuple[list[float], list[float]]] = []

    for x, y, (e0, e1, w0, w1, aux_v) in zip(batch_x, batch_y, routed):
        if kind == "softmax_aux":
            aux_cache.append((x, aux_v))

        r0, h0, y0 = model.forward_expert(e0, x)
        r1, h1, y1 = model.forward_expert(e1, x)
        logits = [w0 * y0[c] + w1 * y1[c] for c in range(c_dim)]
        probs = _softmax(logits)
        p_y = probs[y]
        total_ce -= math.log(p_y if p_y > 1e-15 else 1e-15)

        do = [probs[c] * inv_b for c in range(c_dim)]
        do[y] -= inv_b

        gw0 = 0.0
        gw1_s = 0.0
        for c in range(c_dim):
            doc = do[c]
            gw0 += doc * y0[c]
            gw1_s += doc * y1[c]
        mean_gw = w0 * gw0 + w1 * gw1_s

        if kind in ("softmax_naive", "softmax_aux", "inst_tile_p3", "r5_inverted_tile"):
            dz0 = w0 * (gw0 - mean_gw)
            dz1 = w1 * (gw1_s - mean_gw)
        else:
            # Sigmoid top-2 routers (B2_router_bias, B3_frozen_p3)
            dz0 = w0 * (1.0 - aux_v[e0]) * (gw0 - mean_gw)
            dz1 = w1 * (1.0 - aux_v[e1]) * (gw1_s - mean_gw)

        gb_r[e0] += dz0
        gb_r[e1] += dz1
        gwr0, gwr1 = gw_r[e0], gw_r[e1]
        for i in range(d_in):
            xi = x[i]
            if xi != 0.0:
                gwr0[i] += dz0 * xi
                gwr1[i] += dz1 * xi

        for e_id, w_e, r_vec, h_vec in ((e0, w0, r0, h0), (e1, w1, r1, h1)):
            w2_e = model.w2[e_id]
            gw2_e, gb2_e = gw2[e_id], gb2[e_id]
            gw1_e, gb1_e = gw1[e_id], gb1[e_id]
            dy = [w_e * do[c] for c in range(c_dim)]
            dh = [0.0] * h_dim
            for c in range(c_dim):
                dyc = dy[c]
                gb2_e[c] += dyc
                gw2_ec, w2_ec = gw2_e[c], w2_e[c]
                for h in range(h_dim):
                    hh = h_vec[h]
                    if hh != 0.0:
                        gw2_ec[h] += dyc * hh
                    if r_vec[h] > 0.0:
                        dh[h] += w2_ec[h] * dyc
            for h in range(h_dim):
                rh = r_vec[h]
                if rh > 0.0:
                    da = dh[h] * (2.0 * rh)
                    gb1_e[h] += da
                    gw1_eh = gw1_e[h]
                    for i in range(d_in):
                        xi = x[i]
                        if xi != 0.0:
                            gw1_eh[i] += da * xi

    if kind == "softmax_aux":
        total_assign = TOP_K * bsz
        f_vec = [cnt / total_assign for cnt in counts]
        coeff = aux_alpha * e_cnt * inv_b
        for x, probs in aux_cache:
            dot_pf = sum(probs[e] * f_vec[e] for e in range(e_cnt))
            for e in range(e_cnt):
                dz_aux = coeff * probs[e] * (f_vec[e] - dot_pf)
                gb_r[e] += dz_aux
                gwr_e = gw_r[e]
                for i in range(d_in):
                    xi = x[i]
                    if xi != 0.0:
                        gwr_e[i] += dz_aux * xi

    return total_ce * inv_b, (gw_r, gb_r, gw1, gb1, gw2, gb2), counts


def _adam_update_1d(
    param: list[float],
    grad: list[float],
    m: list[float],
    v: list[float],
    lr: float,
    wd: float,
    bc1: float,
    bc2: float,
) -> None:
    b1, b2 = ADAM_BETA1, ADAM_BETA2
    om1, om2 = 1.0 - b1, 1.0 - b2
    eps = ADAM_EPS
    for i in range(len(param)):
        g = grad[i]
        if wd != 0.0:
            g += wd * param[i]
        mi = b1 * m[i] + om1 * g
        vi = b2 * v[i] + om2 * g * g
        m[i] = mi
        v[i] = vi
        param[i] -= lr * (mi * bc1) / (math.sqrt(vi * bc2) + eps)


def benchmark_routing_on_silicon(
    lib: ctypes.CDLL,
    silicon_bufs: tuple,
    routing_trace: tuple[list[int], list[int], list[float], list[float]],
    b_micro: int,
    b_tile: int,
    trials: int,
) -> dict:
    """Measure REAL C11 AVX2/FMA ns/token, waves, and wasted slots for an exact test routing trace."""
    x_c, wu_c, wd_c, y_c = silicon_bufs
    top0_l, top1_l, w0_l, w1_l = routing_trace
    n_tot = len(top0_l)
    t0c = (ctypes.c_int32 * n_tot)(*top0_l)
    t1c = (ctypes.c_int32 * n_tot)(*top1_l)
    w0c = (ctypes.c_float * n_tot)(*w0_l)
    w1c = (ctypes.c_float * n_tot)(*w1_l)
    br = TmBenchResult()
    rc = lib.tm_bench_moe_sequence_avx2_f32(
        x_c, wu_c, wd_c, t0c, t1c, w0c, w1c, y_c,
        n_tot, b_micro, N_EXPERTS, SILICON_D_MODEL, b_tile, trials, 0, ctypes.byref(br),
    )
    require_ok(rc == TM_OK, f"tm_bench_moe_sequence_avx2_f32 failed rc={rc}")
    return _bench_result_to_dict(br)


def train_and_benchmark_router(
    dataset: dict,
    seed: int,
    router_kind: str,
    epochs: int,
    shuffle_labels: bool,
    lib: ctypes.CDLL,
    silicon_bufs: tuple,
    bench_trials: int,
) -> tuple[TileMicroMoE, dict]:
    """Train matched TileMicroMoE and evaluate BOTH held-out F1 AND real C11 AVX2 silicon ns/token."""
    x_tr, y_tr_orig = dataset["splits"]["train"]
    x_va, y_va = dataset["splits"]["val"]
    x_te, y_te = dataset["splits"]["test"]

    if shuffle_labels:
        shuf_rng = random.Random(seed * 7919 + 31337)
        y_tr = list(y_tr_orig)
        shuf_rng.shuffle(y_tr)
    else:
        y_tr = y_tr_orig

    model = TileMicroMoE(
        d_in=dataset["d_in"],
        n_classes=dataset["n_classes"],
        seed=seed,
        router_kind=router_kind,
        b_tile=PRIMARY_B_TILE,
    )

    mw_r, mb_r, mw1, mb1, mw2, mb2 = _zero_like_model(model)
    vw_r, vb_r, vw1, vb1, vw2, vb2 = _zero_like_model(model)

    n_train = len(x_tr)
    e_cnt = model.n_experts
    step = 0
    total_steps = max(1, epochs * ((n_train + BATCH_SIZE - 1) // BATCH_SIZE))
    h_wall = 1.0 / (e_cnt * max(1.0, B3_FROZEN_P_EXP - 1.0))
    batch_rng = random.Random(seed * 10007 + 991)
    last_epoch_counts = [0] * e_cnt

    for _ in range(epochs):
        order = list(range(n_train))
        batch_rng.shuffle(order)
        ep_counts = [0] * e_cnt
        for start in range(0, n_train, BATCH_SIZE):
            idx_sl = order[start:start + BATCH_SIZE]
            bx = [x_tr[i] for i in idx_sl]
            by = [y_tr[i] for i in idx_sl]

            _, grads, counts = compute_batch_gradients(model, bx, by, aux_alpha=B1_AUX_ALPHA)
            gw_r, gb_r, gw1, gb1, gw2, gb2 = grads
            for e in range(e_cnt):
                ep_counts[e] += counts[e]

            step += 1
            cos_mult = 0.1 + 0.9 * 0.5 * (1.0 + math.cos(math.pi * (step - 1) / total_steps))
            lr = BASE_LR * cos_mult
            bc1 = 1.0 / (1.0 - (ADAM_BETA1 ** step))
            bc2 = 1.0 / (1.0 - (ADAM_BETA2 ** step))

            _adam_update_1d(model.b_r, gb_r, mb_r, vb_r, lr, 0.0, bc1, bc2)
            for e in range(e_cnt):
                _adam_update_1d(model.w_r[e], gw_r[e], mw_r[e], vw_r[e], lr, WEIGHT_DECAY, bc1, bc2)
                _adam_update_1d(model.b1[e], gb1[e], mb1[e], vb1[e], lr, 0.0, bc1, bc2)
                _adam_update_1d(model.b2[e], gb2[e], mb2[e], vb2[e], lr, 0.0, bc1, bc2)
                for h in range(model.hidden_dim):
                    _adam_update_1d(model.w1[e][h], gw1[e][h], mw1[e][h], vw1[e][h], lr, WEIGHT_DECAY, bc1, bc2)
                for c in range(model.n_classes):
                    _adam_update_1d(model.w2[e][c], gw2[e][c], mw2[e][c], vw2[e][c], lr, WEIGHT_DECAY, bc1, bc2)

            # Non-gradient baseline state updates ONLY for B2 and B3 (ZERO frozen state for M_inst_tile_p3!)
            total_assign = TOP_K * len(bx)
            f_batch = [cnt / total_assign for cnt in counts]
            if router_kind == "router_bias":
                target = 1.0 / e_cnt
                for e in range(e_cnt):
                    err = target - f_batch[e]
                    if err > 0.0:
                        model.router_bias[e] += B2_BIAS_STEP
                    elif err < 0.0:
                        model.router_bias[e] -= B2_BIAS_STEP
            elif router_kind == "frozen_p3":
                step_h = h_wall * cos_mult
                exp_pow = B3_FROZEN_P_EXP - 1.0
                for e in range(e_cnt):
                    ratio = 0.5 * (1.0 + ((e_cnt * f_batch[e]) ** exp_pow))
                    model.wall_resistance[e] *= ratio ** step_h
                log_gm = sum(math.log(r if r > 1e-12 else 1e-12) for r in model.wall_resistance) / e_cnt
                gm = math.exp(log_gm)
                for e in range(e_cnt):
                    r_norm = model.wall_resistance[e] / gm
                    model.wall_resistance[e] = max(1e-3, min(1e3, r_norm))
        last_epoch_counts = ep_counts

    train_load = compute_load_metrics(last_epoch_counts)
    val_eval = model.evaluate_split(x_va, y_va, batch_size=BATCH_SIZE, b_tile=PRIMARY_B_TILE)
    test_eval_bt8 = model.evaluate_split(x_te, y_te, batch_size=BATCH_SIZE, b_tile=PRIMARY_B_TILE)
    test_eval_bt16 = model.evaluate_split(x_te, y_te, batch_size=SECONDARY_BATCH_SIZE, b_tile=SECONDARY_B_TILE)

    # Real C11 AVX2/FMA live silicon timings on Core 2 (E=8, d=256) for BOTH B_tile=8 and B_tile=16
    hw_bt8 = benchmark_routing_on_silicon(
        lib, silicon_bufs, test_eval_bt8["routing_trace"],
        b_micro=BATCH_SIZE, b_tile=PRIMARY_B_TILE, trials=bench_trials,
    )
    hw_bt16 = benchmark_routing_on_silicon(
        lib, silicon_bufs, test_eval_bt16["routing_trace"],
        b_micro=SECONDARY_BATCH_SIZE, b_tile=SECONDARY_B_TILE, trials=bench_trials,
    )
    # Cross-check exact Python <-> C11 wave count parity
    require_ok(
        hw_bt8["total_waves"] == test_eval_bt8["total_waves"]
        and hw_bt8["wasted_slots"] == test_eval_bt8["wasted_slots"],
        "Python vs C11 B_tile=8 wave stats mismatch",
    )
    require_ok(
        hw_bt16["total_waves"] == test_eval_bt16["total_waves"]
        and hw_bt16["wasted_slots"] == test_eval_bt16["wasted_slots"],
        "Python vs C11 B_tile=16 wave stats mismatch",
    )

    record = {
        "seed": seed,
        "router_kind": router_kind,
        "shuffle_labels": shuffle_labels,
        "param_count": model.param_count(),
        "train_load_cv": train_load["load_cv"],
        "train_active_experts": train_load["active_experts"],
        "val_macro_f1": val_eval["macro_f1"],
        "test_macro_f1": test_eval_bt8["macro_f1"],
        "test_accuracy": test_eval_bt8["accuracy"],
        "test_ce_loss": test_eval_bt8["ce_loss"],
        "test_load_cv": test_eval_bt8["load_cv"],
        "test_max_expert_share": test_eval_bt8["max_expert_share"],
        "test_min_expert_share": test_eval_bt8["min_expert_share"],
        "test_active_experts": test_eval_bt8["active_experts"],
        "test_active_experts_5pct": test_eval_bt8["active_experts_5pct"],
        "test_effective_experts": test_eval_bt8["effective_experts"],
        "test_routing_entropy_norm": test_eval_bt8["routing_entropy_norm"],
        "test_phi3_energy": test_eval_bt8["phi3_energy"],
        "test_expert_shares": test_eval_bt8["expert_shares"],
        # Primary B_tile=8 (B=32) real C11 hardware telemetry
        "bt8_total_waves": hw_bt8["total_waves"],
        "bt8_max_expert_waves": hw_bt8["max_expert_waves"],
        "bt8_wasted_slots": hw_bt8["wasted_slots"],
        "bt8_simd_occupancy": hw_bt8["simd_occupancy"],
        "bt8_c11_ns_per_token": hw_bt8["median_ns_token"],
        "bt8_c11_ns_per_split": hw_bt8["median_ns_batch"],
        "bt8_c11_effective_gflops": hw_bt8["effective_gflops"],
        "bt8_c11_checksum_hex": hw_bt8["checksum_hex"],
        # Secondary B_tile=16 (B=64) real C11 hardware telemetry
        "bt16_test_macro_f1": test_eval_bt16["macro_f1"],
        "bt16_test_load_cv": test_eval_bt16["load_cv"],
        "bt16_total_waves": hw_bt16["total_waves"],
        "bt16_max_expert_waves": hw_bt16["max_expert_waves"],
        "bt16_wasted_slots": hw_bt16["wasted_slots"],
        "bt16_simd_occupancy": hw_bt16["simd_occupancy"],
        "bt16_c11_ns_per_token": hw_bt16["median_ns_token"],
        "bt16_c11_effective_gflops": hw_bt16["effective_gflops"],
        "bt16_c11_checksum_hex": hw_bt16["checksum_hex"],
    }
    return model, record


def _aggregate_router_runs(runs: list[dict]) -> dict:
    keys = (
        "train_load_cv",
        "val_macro_f1",
        "test_macro_f1",
        "test_accuracy",
        "test_ce_loss",
        "test_load_cv",
        "test_max_expert_share",
        "test_active_experts",
        "test_active_experts_5pct",
        "test_effective_experts",
        "test_routing_entropy_norm",
        "test_phi3_energy",
        "bt8_total_waves",
        "bt8_max_expert_waves",
        "bt8_wasted_slots",
        "bt8_simd_occupancy",
        "bt8_c11_ns_per_token",
        "bt8_c11_effective_gflops",
        "bt16_test_macro_f1",
        "bt16_test_load_cv",
        "bt16_total_waves",
        "bt16_max_expert_waves",
        "bt16_wasted_slots",
        "bt16_simd_occupancy",
        "bt16_c11_ns_per_token",
        "bt16_c11_effective_gflops",
    )
    summary: dict[str, object] = {
        "n_seeds": len(runs),
        "param_count": runs[0]["param_count"],
        "router_kind": runs[0]["router_kind"],
    }
    for k in keys:
        mu, sd = _mean_std([float(r[k]) for r in runs])
        summary[f"{k}_mean"] = mu
        summary[f"{k}_std"] = sd
    return summary


def benchmark_routing_interleaved_on_silicon(
    lib: ctypes.CDLL,
    silicon_bufs: tuple,
    traces_by_key: dict[str, tuple[list[int], list[int], list[float], list[float]]],
    b_micro: int,
    b_tile: int,
    trials: int,
) -> dict[str, dict]:
    """Interleaved round-robin C11 AVX2/FMA silicon timing across all routers.

    Eliminates inter-router thermal / DVFS frequency drift by executing all routers
    back-to-back within each of the `trials` rounds on Core 2, then taking each
    router's exact median across the `trials` rounds.
    """
    x_c, wu_c, wd_c, y_c = silicon_bufs
    keys = list(traces_by_key.keys())
    prepared: dict[str, tuple] = {}
    for k in keys:
        top0_l, top1_l, w0_l, w1_l = traces_by_key[k]
        n_tot = len(top0_l)
        prepared[k] = (
            n_tot,
            (ctypes.c_int32 * n_tot)(*top0_l),
            (ctypes.c_int32 * n_tot)(*top1_l),
            (ctypes.c_float * n_tot)(*w0_l),
            (ctypes.c_float * n_tot)(*w1_l),
        )

    # Warmup round across all keys
    for k in keys:
        n_tot, t0c, t1c, w0c, w1c = prepared[k]
        br = TmBenchResult()
        rc = lib.tm_bench_moe_sequence_avx2_f32(
            x_c, wu_c, wd_c, t0c, t1c, w0c, w1c, y_c,
            n_tot, b_micro, N_EXPERTS, SILICON_D_MODEL, b_tile, 1, 0, ctypes.byref(br),
        )
        require_ok(rc == TM_OK, f"Warmup C11 bench failed for {k}")

    samples_batch: dict[str, list[float]] = {k: [] for k in keys}
    meta: dict[str, dict] = {}
    for tr in range(trials):
        # Rotate order each round to cancel intra-round thermal slope too
        rot = tr % len(keys)
        round_keys = keys[rot:] + keys[:rot]
        for k in round_keys:
            n_tot, t0c, t1c, w0c, w1c = prepared[k]
            br = TmBenchResult()
            rc = lib.tm_bench_moe_sequence_avx2_f32(
                x_c, wu_c, wd_c, t0c, t1c, w0c, w1c, y_c,
                n_tot, b_micro, N_EXPERTS, SILICON_D_MODEL, b_tile, 1, 0, ctypes.byref(br),
            )
            require_ok(rc == TM_OK, f"Interleaved C11 bench failed for {k}")
            samples_batch[k].append(float(br.median_ns_batch))
            if k not in meta:
                meta[k] = _bench_result_to_dict(br)

    out: dict[str, dict] = {}
    for k in keys:
        s_sorted = sorted(samples_batch[k])
        n_tot = prepared[k][0]
        mid = len(s_sorted) // 2
        idx_p10 = (len(s_sorted) * 10) // 100
        idx_p90 = min(len(s_sorted) - 1, (len(s_sorted) * 90) // 100)
        med = s_sorted[mid]
        m = dict(meta[k])
        active_slots = 2 * n_tot
        eff_flops = 4.0 * active_slots * SILICON_D_MODEL * SILICON_D_MODEL
        hw_flops = 4.0 * m["total_simd_slots"] * SILICON_D_MODEL * SILICON_D_MODEL
        m["median_ns_batch"] = med
        m["min_ns_batch"] = s_sorted[0]
        m["p10_ns_batch"] = s_sorted[idx_p10]
        m["p90_ns_batch"] = s_sorted[idx_p90]
        m["max_ns_batch"] = s_sorted[-1]
        m["median_ns_token"] = med / n_tot
        m["effective_gflops"] = eff_flops / med
        m["hardware_tile_gflops"] = hw_flops / med
        m["trials"] = trials
        out[k] = m
    return out


def run_shift_regime(
    dataset: dict,
    seeds: tuple[int, ...],
    epochs: int,
    lib: ctypes.CDLL,
    bench_trials: int,
) -> dict:
    """Run all matched routers + R5 controls across all seeds with interleaved C11 timing."""
    router_specs = [
        ("B0_softmax_naive", "softmax_naive", False),
        ("B1_softmax_aux", "softmax_aux", False),
        ("B2_router_bias", "router_bias", False),
        ("B3_frozen_p3", "frozen_p3", False),
        ("M_inst_tile_p3", "inst_tile_p3", False),
        ("R5_inverted_tile_pressure", "r5_inverted_tile", False),
        ("R5_shuffled_labels", "inst_tile_p3", True),
    ]

    n_test = dataset["split_sizes"]["test"]
    silicon_bufs = _make_silicon_buffers_f32(n_test, N_EXPERTS, SILICON_D_MODEL, seed=25800 + n_test)
    per_router: dict[str, list[dict]] = {name: [] for name, _, _ in router_specs}
    expected_params: int | None = None
    x_te, y_te = dataset["splits"]["test"]

    for seed in seeds:
        seed_records: dict[str, dict] = {}
        traces_bt8: dict[str, tuple[list[int], list[int], list[float], list[float]]] = {}
        traces_bt16: dict[str, tuple[list[int], list[int], list[float], list[float]]] = {}

        for arm_name, r_kind, shuf in router_specs:
            model, rec = train_and_benchmark_router(
                dataset=dataset,
                seed=seed,
                router_kind=r_kind,
                epochs=epochs,
                shuffle_labels=shuf,
                lib=lib,
                silicon_bufs=silicon_bufs,
                bench_trials=1,
            )
            if expected_params is None:
                expected_params = rec["param_count"]
            else:
                require_ok(
                    rec["param_count"] == expected_params,
                    f"Param mismatch on {arm_name}: {rec['param_count']} vs {expected_params}",
                )
            ev8 = model.evaluate_split(x_te, y_te, batch_size=BATCH_SIZE, b_tile=PRIMARY_B_TILE)
            ev16 = model.evaluate_split(x_te, y_te, batch_size=SECONDARY_BATCH_SIZE, b_tile=SECONDARY_B_TILE)
            traces_bt8[arm_name] = ev8["routing_trace"]
            traces_bt16[arm_name] = ev16["routing_trace"]
            seed_records[arm_name] = rec

        # Interleaved round-robin 31-trial live silicon C11 timing across all 7 routers!
        hw8_map = benchmark_routing_interleaved_on_silicon(
            lib, silicon_bufs, traces_bt8, b_micro=BATCH_SIZE, b_tile=PRIMARY_B_TILE, trials=bench_trials,
        )
        hw16_map = benchmark_routing_interleaved_on_silicon(
            lib, silicon_bufs, traces_bt16, b_micro=SECONDARY_BATCH_SIZE, b_tile=SECONDARY_B_TILE, trials=bench_trials,
        )

        for arm_name, _, _ in router_specs:
            rec = seed_records[arm_name]
            h8 = hw8_map[arm_name]
            h16 = hw16_map[arm_name]
            require_ok(h8["total_waves"] == rec["bt8_total_waves"], "Interleaved bt8 wave mismatch")
            require_ok(h16["total_waves"] == rec["bt16_total_waves"], "Interleaved bt16 wave mismatch")
            rec["bt8_c11_ns_per_token"] = h8["median_ns_token"]
            rec["bt8_c11_ns_per_split"] = h8["median_ns_batch"]
            rec["bt8_c11_effective_gflops"] = h8["effective_gflops"]
            rec["bt8_c11_checksum_hex"] = h8["checksum_hex"]
            rec["bt16_c11_ns_per_token"] = h16["median_ns_token"]
            rec["bt16_c11_effective_gflops"] = h16["effective_gflops"]
            rec["bt16_c11_checksum_hex"] = h16["checksum_hex"]
            per_router[arm_name].append(rec)

    summary = {name: _aggregate_router_runs(runs) for name, runs in per_router.items()}
    return {
        "dataset": {
            "name": dataset["name"],
            "shift_description": dataset["shift_description"],
            "source": dataset["source"],
            "corpus_sha256": dataset["corpus_sha256"],
            "d_in": dataset["d_in"],
            "n_classes": dataset["n_classes"],
            "split_sizes": dataset["split_sizes"],
            "group_disjoint_verified": dataset["group_disjoint_verified"],
        },
        "config": {
            "seeds": list(seeds),
            "epochs": epochs,
            "n_experts": N_EXPERTS,
            "top_k": TOP_K,
            "hidden_dim": HIDDEN_DIM,
            "batch_size_primary": BATCH_SIZE,
            "b_tile_primary": PRIMARY_B_TILE,
            "batch_size_secondary": SECONDARY_BATCH_SIZE,
            "b_tile_secondary": SECONDARY_B_TILE,
            "silicon_d_model": SILICON_D_MODEL,
            "bench_trials": bench_trials,
            "param_count_matched": expected_params,
        },
        "routers_summary": summary,
        "routers_per_seed": per_router,
    }


# ---------------------------------------------------------------------------
# Strict Programmatic Verdict Derivation (ZERO Hardcoded Booleans)
# ---------------------------------------------------------------------------

def derive_verdict(
    results: dict,
    results_sha256: str,
    interpose_sha256: str,
) -> dict:
    """Strictly derive every kill gate and overall verdict from ARM3_RESULTS.json."""
    require_ok(results.get("schema") == SCHEMA_RESULTS, "Unexpected results schema")

    # KG-0: Exact-Q Tile-Wave Packing Oracle
    eq = results["exact_q_oracle"]
    kg0_checks = {
        "q1_tile_wave_packing_bounds": bool(eq["q1_tile_wave_packing_bounds"]["passed"]),
        "q2_straggler_redirection_descent": bool(eq["q2_straggler_redirection_descent"]["passed"]),
        "q3_instantaneous_conductance_law": bool(eq["q3_instantaneous_conductance_law"]["passed"]),
        "q4_discrete_microbatch_stream": bool(eq["q4_discrete_microbatch_stream"]["passed"]),
        "exact_q_all_passed": bool(eq["all_passed"]),
    }
    kg0_pass = all(kg0_checks.values())

    # KG-1: Real C11 AVX2/FMA Kernel Parity, ASan/UBSan, ISA Sentinel, and Hardware Cliff
    hw = results["silicon_hardware_calibration"]
    sweeps = hw["tile_wave_cliff_sweeps"]
    e8_bt16_rows = {r["pattern"]: r for r in sweeps["E8_d256_B64_Bt16"]["patterns"]}
    e8_bt8_rows = {r["pattern"]: r for r in sweeps["E8_d256_B32_Bt8"]["patterns"]}
    e16_bt16_rows = {r["pattern"]: r for r in sweeps["E16_d256_B128_Bt16"]["patterns"]}

    kg1_checks = {
        "cpuid_avx2_fma": bool(hw["cpu_info"]["has_avx2"] and hw["cpu_info"]["has_fma"]),
        "isa_minus_one_sentinel": bool(hw["isa_minus_one_sentinel_passed"]),
        "asan_ubsan_rc0_stderr_empty": bool(hw["asan_ubsan"]["passed"]),
        "fp32_parity_lt_1e5_all": all(bool(r["passed"]) for r in hw["fp32_parity"]),
        "int8_parity_diff0_all": all(bool(r["passed"]) for r in hw["int8_parity"]),
        "e8_bt16_straggler_cliff_measured": (
            e8_bt16_rows["4_stragglers_17"]["median_ns_token"]
            > e8_bt16_rows["1_straggler_17"]["median_ns_token"]
            > e8_bt16_rows["balanced_16x8"]["median_ns_token"]
        ),
        "e8_bt8_straggler_cliff_measured": (
            e8_bt8_rows["4_stragglers_9"]["median_ns_token"]
            > e8_bt8_rows["balanced_8x8"]["median_ns_token"]
        ),
        "e16_bt16_straggler_cliff_measured": (
            e16_bt16_rows["8_stragglers_17"]["median_ns_token"]
            > e16_bt16_rows["balanced_16x16"]["median_ns_token"]
        ),
    }
    kg1_pass = all(kg1_checks.values())

    # KG-2: Shift Balance & Live Silicon C11 Hardware Speedup across ALL 3 Regimes
    regimes = ("m6_natural_shift", "zipf_to_uniform", "uniform_to_burst")
    baselines = ("B0_softmax_naive", "B1_softmax_aux", "B2_router_bias", "B3_frozen_p3")
    bms = results["shift_regimes"]

    kg2_regimes: dict[str, dict] = {}
    kg3_regimes: dict[str, dict] = {}
    r5_checks: dict[str, bool] = {}

    for rname in regimes:
        rs = bms[rname]["routers_summary"]
        mi = rs["M_inst_tile_p3"]
        r5_inv = rs["R5_inverted_tile_pressure"]
        r5_shuf = rs["R5_shuffled_labels"]

        min_base_cv = min(rs[b]["test_load_cv_mean"] for b in baselines)
        min_base_w8 = min(rs[b]["bt8_total_waves_mean"] for b in baselines)
        min_base_w16 = min(rs[b]["bt16_total_waves_mean"] for b in baselines)
        min_base_ns8 = min(rs[b]["bt8_c11_ns_per_token_mean"] for b in baselines)
        min_base_ns16 = min(rs[b]["bt16_c11_ns_per_token_mean"] for b in baselines)

        cv_beats_all = mi["test_load_cv_mean"] < min_base_cv
        w8_beats_all = mi["bt8_total_waves_mean"] < min_base_w8
        w16_beats_all = mi["bt16_total_waves_mean"] < min_base_w16
        ns8_beats_all = mi["bt8_c11_ns_per_token_mean"] < min_base_ns8
        ns16_beats_all = mi["bt16_c11_ns_per_token_mean"] < min_base_ns16
        full_active = mi["test_active_experts_mean"] == float(N_EXPERTS)

        kg2_ok = bool(cv_beats_all and w8_beats_all and w16_beats_all and ns8_beats_all and ns16_beats_all and full_active)
        kg2_regimes[rname] = {
            "te_cv_beats_all_b0_b3": cv_beats_all,
            "bt8_waves_beats_all_b0_b3": w8_beats_all,
            "bt16_waves_beats_all_b0_b3": w16_beats_all,
            "bt8_c11_ns_tok_beats_all_b0_b3": ns8_beats_all,
            "bt16_c11_ns_tok_beats_all_b0_b3": ns16_beats_all,
            "full_active_experts": full_active,
            "te_cv_reduction_vs_b3_ratio": rs["B3_frozen_p3"]["test_load_cv_mean"] / max(1e-9, mi["test_load_cv_mean"]),
            "bt8_wave_reduction_pct_vs_best_baseline": 100.0 * (min_base_w8 - mi["bt8_total_waves_mean"]) / min_base_w8,
            "bt8_ns_tok_speedup_vs_best_baseline": min_base_ns8 / mi["bt8_c11_ns_per_token_mean"],
            "bt16_ns_tok_speedup_vs_best_baseline": min_base_ns16 / mi["bt16_c11_ns_per_token_mean"],
            "passed": kg2_ok,
        }

        # KG-3: Held-out Test Macro-F1 preservation across shifts
        d_b0 = mi["test_macro_f1_mean"] - rs["B0_softmax_naive"]["test_macro_f1_mean"]
        d_b1 = mi["test_macro_f1_mean"] - rs["B1_softmax_aux"]["test_macro_f1_mean"]
        d_b2 = mi["test_macro_f1_mean"] - rs["B2_router_bias"]["test_macro_f1_mean"]
        d_b3 = mi["test_macro_f1_mean"] - rs["B3_frozen_p3"]["test_macro_f1_mean"]
        f1_ok_b0 = d_b0 >= -KG_THRESHOLDS["kg3_f1_drop_tol_vs_b0"]
        f1_ok_b3 = d_b3 >= -KG_THRESHOLDS["kg3_f1_drop_tol_vs_b3"]
        kg3_regimes[rname] = {
            "delta_f1_vs_b0": d_b0,
            "delta_f1_vs_b1": d_b1,
            "delta_f1_vs_b2": d_b2,
            "delta_f1_vs_b3": d_b3,
            "f1_within_tol_vs_b0": f1_ok_b0,
            "f1_within_tol_vs_b3": f1_ok_b3,
            "passed": bool(f1_ok_b0 and f1_ok_b3),
        }

        # KG-4: Mandatory R5 Falsification Controls
        shuf_lim = (
            KG_THRESHOLDS["kg4_m6_shuffled_f1_max"]
            if rname == "m6_natural_shift"
            else KG_THRESHOLDS["kg4_synth_shuffled_f1_max"]
        )
        r5_checks[f"{rname}_r5_inv_inflates_bt8_waves"] = r5_inv["bt8_total_waves_mean"] > mi["bt8_total_waves_mean"]
        r5_checks[f"{rname}_r5_inv_worsens_bt8_c11_ns_tok"] = (
            r5_inv["bt8_c11_ns_per_token_mean"] > mi["bt8_c11_ns_per_token_mean"]
        )
        r5_checks[f"{rname}_r5_inv_worsens_te_cv"] = r5_inv["test_load_cv_mean"] > mi["test_load_cv_mean"]
        r5_checks[f"{rname}_r5_inv_collapses_effective_experts"] = (
            (mi["test_effective_experts_mean"] - r5_inv["test_effective_experts_mean"])
            >= KG_THRESHOLDS["kg4_r5_eff_experts_drop_min"]
        )
        r5_checks[f"{rname}_r5_shuffled_labels_chance_f1"] = r5_shuf["test_macro_f1_mean"] <= shuf_lim

    kg2_passed_count = sum(1 for r in kg2_regimes.values() if r["passed"])
    kg2_status = "PASS" if kg2_passed_count == 3 else ("PARTIAL" if kg2_passed_count > 0 else "FALSIFIED")

    kg3_passed_count = sum(1 for r in kg3_regimes.values() if r["passed"])
    kg3_status = "PASS" if kg3_passed_count == 3 else ("PARTIAL" if kg3_passed_count >= 2 else "FALSIFIED")

    kg4_pass = all(r5_checks.values())

    if kg0_pass and kg1_pass and kg2_status == "PASS" and kg3_status == "PASS" and kg4_pass:
        overall = "PASS"
    elif kg0_pass and kg1_pass and kg2_status == "PASS" and kg3_status == "PARTIAL" and kg4_pass:
        overall = "PARTIAL"
    else:
        overall = "FALSIFIED"

    return {
        "schema": SCHEMA_VERDICT,
        "experiment": "EXP-Q126",
        "track": "Track S258",
        "arm": "Arm 3: Instantaneous Hardware Tile-Boundary Back-Pressure MoE on Live Silicon",
        "novelty_tag": "N0",
        "novelty_note": (
            "N0 synthesis / empirical silicon characterization pending blinded external multi-architecture "
            "verification; prior art explicitly credited (Switch/GShard, DeepSeek-V3/Ergo router_bias, "
            "EXP-Q124 P4 cache cliff, EXP-Q125 Arm 1 p-Laplacian back-pressure)."
        ),
        "overall_verdict": overall,
        "provenance": {
            "interpose_sha256": interpose_sha256,
            "results_sha256": results_sha256,
            "libtile_moe_sha256": hw["lib_sha256"],
            "tile_moe_san_sha256": hw["asan_ubsan"]["sha256"],
        },
        "thresholds": dict(KG_THRESHOLDS),
        "kill_gates": {
            "KG_0_exact_q_tile_oracle": {
                "status": "PASS" if kg0_pass else "FALSIFIED",
                "passed": kg0_pass,
                "checks": kg0_checks,
            },
            "KG_1_silicon_c11_avx2_kernel": {
                "status": "PASS" if kg1_pass else "FALSIFIED",
                "passed": kg1_pass,
                "checks": kg1_checks,
            },
            "KG_2_shift_balance_and_silicon_speedup": {
                "status": kg2_status,
                "passed": kg2_status == "PASS",
                "regimes": kg2_regimes,
            },
            "KG_3_heldout_f1_preservation": {
                "status": kg3_status,
                "passed": kg3_status == "PASS",
                "regimes": kg3_regimes,
            },
            "KG_4_r5_falsification_controls": {
                "status": "PASS" if kg4_pass else "FALSIFIED",
                "passed": kg4_pass,
                "checks": r5_checks,
            },
        },
    }


# ---------------------------------------------------------------------------
# 100% JSON-Derived Report Renderer (ZERO Hardcoded Stale Literals)
# ---------------------------------------------------------------------------

def render_report(results: dict, verdict: dict) -> str:
    """Render ARM3_REPORT.md with every numeric entry derived strictly from JSON."""
    lines: list[str] = []
    lines.append("# EXP-Q126 (Track S258) Arm 3 Report: Instantaneous Hardware Tile-Boundary Back-Pressure MoE on Live Silicon")
    lines.append("")
    lines.append(f"- **Overall Arm 3 Verdict:** `{verdict['overall_verdict']}`")
    lines.append(f"- **Novelty Tag:** `{verdict['novelty_tag']}` ({verdict['novelty_note']})")
    lines.append(f"- **CPU Pinning:** Core `{results['runtime']['pinning']['requested_core']}` (`pinned={results['runtime']['pinning']['pinned']}`, `affinity={results['runtime']['pinning']['affinity']}`)")
    lines.append(f"- **CPU (CPUID):** `{results['silicon_hardware_calibration']['cpu_info']['brand']}` (`AVX2={results['silicon_hardware_calibration']['cpu_info']['has_avx2']}`, `FMA={results['silicon_hardware_calibration']['cpu_info']['has_fma']}`, `BMI2={results['silicon_hardware_calibration']['cpu_info']['has_bmi2']}`)")
    lines.append(f"- **INTERPOSE SHA-256:** `{verdict['provenance']['interpose_sha256']}`")
    lines.append(f"- **ARM3_RESULTS SHA-256:** `{verdict['provenance']['results_sha256']}`")
    lines.append(f"- **`libtile_moe.so` SHA-256:** `{verdict['provenance']['libtile_moe_sha256']}`")
    lines.append(f"- **`tile_moe_san` SHA-256:** `{verdict['provenance']['tile_moe_san_sha256']}`")
    lines.append("")

    # 1. Kill-Gate Summary
    lines.append("## 1. Kill-Gate Summary (Strictly Derived from `ARM3_RESULTS.json`)")
    lines.append("")
    lines.append("| Kill Gate | Status | Passed |")
    lines.append("|---|---|---|")
    for kname in sorted(verdict["kill_gates"].keys()):
        ko = verdict["kill_gates"][kname]
        lines.append(f"| `{kname}` | `{ko['status']}` | `{ko['passed']}` |")
    lines.append("")

    # 2. Exact-Q Tile-Wave Packing Oracle
    eq = results["exact_q_oracle"]
    lines.append("## 2. Exact-$\\mathbb{Q}$ (`fractions.Fraction` / `int`) Tile-Wave Packing Oracle (`KG_0`)")
    lines.append("")
    lines.append(f"- **All Exact-$\\mathbb{{Q}}$ Theorems Passed:** `{eq['all_passed']}` (`arithmetic={eq['arithmetic']}`)")
    lines.append(f"- **Theorem Q1 (Packing Bounds & Balanced-Window Optimality):** `{eq['q1_tile_wave_packing_bounds']['passed']}` ({len(eq['q1_tile_wave_packing_bounds']['exhaustive_composition_proofs'])} exhaustive composition grids + {len(eq['q1_tile_wave_packing_bounds']['hardware_shape_proofs'])} hardware shapes)")
    lines.append(f"- **Theorem Q2 (Straggler-Redirection Wave & $\\Phi_3$ Descent Identity):** `{eq['q2_straggler_redirection_descent']['passed']}` ({len(eq['q2_straggler_redirection_descent']['cases'])} exact rational cases)")
    lines.append(f"- **Theorem Q3 (Instantaneous Tile-Boundary $p=3$ Conductance & Continuity Law):** `{eq['q3_instantaneous_conductance_law']['passed']}` ({len(eq['q3_instantaneous_conductance_law']['configs'])} exact configs)")
    lines.append(f"- **Theorem Q4 (Discrete Microbatch Stream vs Naive/Frozen/R5):** `{eq['q4_discrete_microbatch_stream']['passed']}`")
    lines.append("")
    lines.append("| Exact-Q Scenario | Lower Bound $W_{\\min}$ | `naive` $W$ ($W_{\\max}$) | `frozen_skew_p3` $W$ ($W_{\\max}$) | `inst_tile_p3` $W$ ($W_{\\max}$) | `r5_inverted` $W$ ($W_{\\max}$) | Spread $\\le B_{\\text{tile}}$ |")
    lines.append("|---|---:|---:|---:|---:|---:|---|")
    for sc in eq["q4_discrete_microbatch_stream"]["scenarios"]:
        w = sc["waves"]
        wm = sc["max_expert_waves"]
        lines.append(
            f"| `{sc['scenario']}` | {sc['w_lower_bound']} | {w['naive']} ({wm['naive']}) | "
            f"{w['frozen_skew_p3']} ({wm['frozen_skew_p3']}) | **{w['inst_tile_p3']} ({wm['inst_tile_p3']})** | "
            f"{w['r5_inverted']} ({wm['r5_inverted']}) | `{sc['inst_spread']} <= {sc['b_tile']}` |"
        )
    lines.append("")

    # 3. Live Silicon C11 AVX2/FMA Kernel Calibration & Tile-Wave Cliff
    hw = results["silicon_hardware_calibration"]
    lines.append("## 3. Live Silicon C11 AVX2/FMA Tiled MoE Calibration & Tile-Wave Cliff (`KG_1`)")
    lines.append("")
    lines.append(
        f"- **ASan + UBSan (`tile_moe_san`):** `rc={hw['asan_ubsan']['returncode']}`, "
        f"`stderr_bytes={hw['asan_ubsan']['stderr_bytes']}`, `marker={hw['asan_ubsan']['stdout_marker_ok']}`, "
        f"`passed={hw['asan_ubsan']['passed']}`"
    )
    lines.append(f"- **Runtime `-1` ISA Sentinel (`TM_ERR_NO_ISA`):** `{hw['isa_minus_one_sentinel_passed']}`")
    fp32_errs = ", ".join(f"`{r['config']}: {r['max_abs_err']:.2e}`" for r in hw["fp32_parity"])
    i8_diffs = ", ".join(f"`{r['config']}: diff={r['max_abs_diff']}`" for r in hw["int8_parity"])
    lines.append(f"- **FP32 Scalar↔AVX2 Parity (`<1e-5`):** {fp32_errs}")
    lines.append(f"- **INT8 Scalar↔AVX2 Exact Parity (`diff==0`):** {i8_diffs}")
    lines.append("")

    for sname in sorted(hw["tile_wave_cliff_sweeps"].keys()):
        sdata = hw["tile_wave_cliff_sweeps"][sname]
        lines.append(
            f"### Silicon Cliff: `{sname}` (`E={sdata['n_experts']}`, `d={sdata['d_model']}`, "
            f"`B={sdata['n_tokens']}`, `B_tile={sdata['b_tile']}`, "
            f"total weights=`{sdata['weight_bytes_total'] // 1024} KiB`)"
        )
        lines.append("")
        lines.append("| Pattern | Waves $W$ | $W_{\\max}$ | Wasted Slots | SIMD Occ | Median `ns/tok` | Slowdown | Effective GFLOP/s | Hardware Tile GFLOP/s |")
        lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
        for row in sdata["patterns"]:
            lines.append(
                f"| `{row['pattern']}` | {row['total_waves']} | {row['max_expert_waves']} | "
                f"{row['wasted_slots']} | {row['simd_occupancy']:.3f} | "
                f"{row['median_ns_token']:.1f} | {row['slowdown_vs_balanced']:.3f}x | "
                f"{row['effective_gflops']:.1f} | {row['hardware_tile_gflops']:.1f} |"
            )
        lines.append("")

    # 4. Three Shift Regimes (Multi-Seed Quality + Real Silicon C11 Timing)
    lines.append("## 4. Multi-Seed Shift Regimes: Held-Out F1, Load Balance, and Real C11 AVX2 `ns/token` (`KG_2`, `KG_3`)")
    lines.append("")
    order_arms = [
        "B0_softmax_naive",
        "B1_softmax_aux",
        "B2_router_bias",
        "B3_frozen_p3",
        "M_inst_tile_p3",
        "R5_inverted_tile_pressure",
        "R5_shuffled_labels",
    ]
    for rname in ("m6_natural_shift", "zipf_to_uniform", "uniform_to_burst"):
        bm = results["shift_regimes"][rname]
        ds = bm["dataset"]
        cfg = bm["config"]
        rs = bm["routers_summary"]
        lines.append(f"### Regime: `{rname}` — {ds['shift_description']}")
        lines.append("")
        lines.append(
            f"- **Splits:** train=`{ds['split_sizes']['train']}`, val=`{ds['split_sizes']['val']}`, "
            f"test=`{ds['split_sizes']['test']}` | `d_in={ds['d_in']}`, `C={ds['n_classes']}`, "
            f"matched params=`{cfg['param_count_matched']}`, seeds=`{cfg['seeds']}`, epochs=`{cfg['epochs']}`, "
            f"silicon=`E={cfg['n_experts']}, d={cfg['silicon_d_model']}, trials={cfg['bench_trials']}`"
        )
        lines.append("")
        lines.append("| Router | Test Macro-F1 | Test Load CV | Train Load CV | Active / Eff Exp | `Bt=8` Waves (Waste) | `Bt=8` C11 `ns/tok` | `Bt=16` Waves | `Bt=16` C11 `ns/tok` |")
        lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
        for arm in order_arms:
            a = rs[arm]
            lines.append(
                f"| `{arm}` | {a['test_macro_f1_mean']:.4f} ± {a['test_macro_f1_std']:.4f} | "
                f"{a['test_load_cv_mean']:.4f} ± {a['test_load_cv_std']:.4f} | "
                f"{a['train_load_cv_mean']:.4f} ± {a['train_load_cv_std']:.4f} | "
                f"{a['test_active_experts_mean']:.2f} / {a['test_effective_experts_mean']:.2f} | "
                f"{a['bt8_total_waves_mean']:.1f} ({a['bt8_wasted_slots_mean']:.1f}) | "
                f"{a['bt8_c11_ns_per_token_mean']:.1f} ± {a['bt8_c11_ns_per_token_std']:.1f} | "
                f"{a['bt16_total_waves_mean']:.1f} | "
                f"{a['bt16_c11_ns_per_token_mean']:.1f} ± {a['bt16_c11_ns_per_token_std']:.1f} |"
            )
        lines.append("")

    # 5. Mandatory R5 Falsification Controls
    lines.append("## 5. Mandatory R5 Falsification Controls (`KG_4`)")
    lines.append("")
    lines.append("| R5 Control Check | Passed |")
    lines.append("|---|---|")
    r5_map = verdict["kill_gates"]["KG_4_r5_falsification_controls"]["checks"]
    for ck in sorted(r5_map.keys()):
        lines.append(f"| `{ck}` | `{r5_map[ck]}` |")
    lines.append("")

    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description="EXP-Q126 Arm 3 Live-Silicon Tile-Boundary MoE Runner")
    parser.add_argument("--out-dir", default=SCRIPT_DIR, help="Directory for JSON/MD outputs")
    parser.add_argument("--quick", action="store_true", help="Fast 1-seed smoke run")
    args = parser.parse_args()

    t_start = time.time()
    pin_info = pin_to_core(CORE_PIN_ID)
    lib = load_tile_moe_lib()

    seeds = SEEDS_QUICK if args.quick else SEEDS_FULL
    ep_m6 = EPOCHS_QUICK if args.quick else EPOCHS_M6
    ep_sh = EPOCHS_QUICK if args.quick else EPOCHS_SHIFT
    trials = BENCH_TRIALS_QUICK if args.quick else BENCH_TRIALS_FULL

    eq_report = exact_q_tile_oracle.run_exact_q_tile_oracle()
    hw_report = run_silicon_hardware_calibration(lib, trials=trials)

    ds_m6 = load_m6_natural_shift_dataset()
    ds_zp = build_zipf_to_uniform_dataset(dataset_seed=202601)
    ds_ub = build_uniform_to_burst_dataset(dataset_seed=202602)

    bm_m6 = run_shift_regime(ds_m6, seeds=seeds, epochs=ep_m6, lib=lib, bench_trials=trials)
    bm_zp = run_shift_regime(ds_zp, seeds=seeds, epochs=ep_sh, lib=lib, bench_trials=trials)
    bm_ub = run_shift_regime(ds_ub, seeds=seeds, epochs=ep_sh, lib=lib, bench_trials=trials)

    elapsed_s = time.time() - t_start
    results = {
        "schema": SCHEMA_RESULTS,
        "experiment": "EXP-Q126",
        "track": "Track S258",
        "arm": "arm3_tile_moe",
        "mode": "quick" if args.quick else "full",
        "runtime": {
            "pinning": pin_info,
            "elapsed_seconds": elapsed_s,
            "python_version": sys.version.split()[0],
        },
        "exact_q_oracle": eq_report,
        "silicon_hardware_calibration": hw_report,
        "shift_regimes": {
            "m6_natural_shift": bm_m6,
            "zipf_to_uniform": bm_zp,
            "uniform_to_burst": bm_ub,
        },
    }

    os.makedirs(args.out_dir, exist_ok=True)
    res_path = os.path.join(args.out_dir, "ARM3_RESULTS.json")
    ver_path = os.path.join(args.out_dir, "ARM3_VERDICT.json")
    rep_path = os.path.join(args.out_dir, "ARM3_REPORT.md")

    interpose_path = os.path.join(TRACK_DIR, "INTERPOSE_Q126.json")
    require_ok(os.path.isfile(interpose_path), f"Missing {sanitize_home_path(interpose_path)}")
    interpose_sha = sha256_file(interpose_path)

    res_sha = write_json(res_path, results)
    verdict = derive_verdict(results=results, results_sha256=res_sha, interpose_sha256=interpose_sha)
    ver_sha = write_json(ver_path, verdict)
    report_md = render_report(results=results, verdict=verdict)
    rep_sha = write_text(rep_path, report_md)

    print(
        json.dumps(
            {
                "overall_verdict": verdict["overall_verdict"],
                "kill_gates": {k: v["status"] for k, v in verdict["kill_gates"].items()},
                "elapsed_seconds": round(elapsed_s, 2),
                "results_sha256": res_sha,
                "verdict_sha256": ver_sha,
                "report_sha256": rep_sha,
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
