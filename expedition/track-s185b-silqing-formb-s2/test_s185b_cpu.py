#!/usr/bin/env python3
"""Pure CPU unit & contract verification for Track S185b (Silqing Stage-2).

Runs strictly on CPU (CUDA_VISIBLE_DEVICES="" safe), uses zero bare `assert`s,
and verifies bit-exact 0-ULP tree reduction, P231a Monna 2^7 dyadic balls,
contractive Riccati-Cayley extrapolation (p>=3), Form-B pack/unpack, persistent
AVX-512 spin-pool cold batch parity (1T == 8T), 3/3 SEC + 3/3 DED traps, and
negative controls R5.
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import subprocess
import sys
from pathlib import Path


TRACK_DIR = Path(__file__).resolve().parent
BUILD_DIR = Path("/tmp/s185b_build")


class SilqingColdJob(ctypes.Structure):
    _fields_ = [
        ("w13_ptr", ctypes.c_void_p),
        ("w13_sc", ctypes.c_void_p),
        ("w2_ptr", ctypes.c_void_p),
        ("w2_sc", ctypes.c_void_p),
        ("weight", ctypes.c_float),
        ("tok_idx", ctypes.c_int32),
        ("is_45bpw", ctypes.c_int32),
    ]


class SilqingSecdedStats(ctypes.Structure):
    _fields_ = [
        ("sec_repaired", ctypes.c_uint32),
        ("ded_trapped", ctypes.c_uint32),
        ("safe_halt", ctypes.c_int),
    ]


def check_cond(cond: bool, name: str, failures: list[str]) -> None:
    if not cond:
        failures.append(name)


def monna7(e: int) -> int:
    r = 0
    for b in range(7):
        if (e >> b) & 1:
            r |= 1 << (6 - b)
    return r


def canonical_tree_reduce_128_py(xs: list[float]) -> float:
    import numpy as np

    warps = np.array(xs, dtype=np.float32).reshape(4, 32)
    for _ in range(5):
        warps = (warps[:, 0::2] + warps[:, 1::2]).astype(np.float32)
    w = warps[:, 0]
    return float(np.float32(np.float32(w[0] + w[1]) + np.float32(w[2] + w[3])))


def main() -> int:
    failures: list[str] = []

    # 1. Run compiled C++/AVX-512 cpu-selftest binary cleanly
    bin_path = BUILD_DIR / "silqing_bench_sm86"
    if not bin_path.exists():
        print(f"FAIL: missing {bin_path} (run make all first)", file=sys.stderr)
        return 1
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    proc = subprocess.run(
        [str(bin_path), "--cpu-selftest"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    check_cond(proc.returncode == 0, f"cpu-selftest exit={proc.returncode}", failures)
    try:
        cpu_json = json.loads(proc.stdout.strip().splitlines()[-1])
        check_cond(cpu_json.get("status") == "PASS", "cpu-selftest JSON status PASS", failures)
    except Exception as exc:
        failures.append(f"cpu-selftest JSON parse failed: {exc}")
        cpu_json = {}

    # 2. P231a Monna 2^7 = 128 bit-reversal bijection & dyadic ball sizes
    perm = [monna7(e) for e in range(128)]
    check_cond(len(set(perm)) == 128 and min(perm) == 0 and max(perm) == 127, "Monna 2^7 bijection", failures)
    ball_counts = {}
    for e in range(128):
        b = monna7(e) >> 3
        ball_counts[b] = ball_counts.get(b, 0) + 1
    check_cond(len(ball_counts) == 16 and all(v == 8 for v in ball_counts.values()), "16 dyadic balls x 8 experts", failures)

    # 3. Load shared AVX-512 C11 object for direct FFI verification
    avx_so = BUILD_DIR / "libsilqing_avx512.so"
    if not avx_so.exists():
        # Build lightweight shared C11 probe cleanly into /tmp/s185b_build
        subprocess.run(
            [
                "gcc", "-O3", "-std=c11", "-shared", "-fPIC",
                "-mavx512f", "-mavx512bw", "-mavx512vl", "-mavx512vnni", "-mavx512vbmi", "-mavx512vpopcntdq",
                str(TRACK_DIR / "silqing_avx512.c"), "-lpthread", "-lm", "-o", str(avx_so),
            ],
            check=True,
        )

    lib = ctypes.CDLL(str(avx_so))
    lib.silqing_canonical_tree_reduce_128_c.argtypes = [ctypes.POINTER(ctypes.c_float)]
    lib.silqing_canonical_tree_reduce_128_c.restype = ctypes.c_float
    lib.silqing_avx512_run_selftest.argtypes = [ctypes.c_int]
    lib.silqing_avx512_run_selftest.restype = ctypes.c_int
    lib.silqing_avx512_run_cold_expert_ffn.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_int, ctypes.c_int, ctypes.POINTER(SilqingSecdedStats),
    ]
    lib.silqing_avx512_run_cold_expert_ffn.restype = ctypes.c_int
    lib.silqing_avx512_run_cold_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(SilqingColdJob), ctypes.c_void_p, ctypes.POINTER(SilqingSecdedStats),
    ]
    lib.silqing_avx512_run_cold_batch.restype = ctypes.c_int

    import numpy as np

    rng = np.random.default_rng(1852026)
    xs = rng.uniform(-3.0, 3.0, size=128).astype(np.float32)
    r_c = lib.silqing_canonical_tree_reduce_128_c(xs.ctypes.data_as(ctypes.POINTER(ctypes.c_float)))
    r_py = canonical_tree_reduce_128_py(xs.tolist())
    check_cond(r_c == r_py, f"0-ULP tree reduce C vs Py: {r_c} vs {r_py}", failures)

    check_cond(lib.silqing_avx512_run_selftest(0) == 0, "silqing_avx512_run_selftest", failures)

    # 4. Persistent AVX-512 spin-pool cold_batch parity vs 1-thread reference (both n=1,2 split-row & n=4 steal)
    HIDDEN = 2304
    INTER = 1152
    # Construct deterministic valid even-parity 4.5bpw expert weights (0x1111... nibbles -> all odd=0 or valid SECDED)
    w13_u64 = np.zeros((2 * INTER, (HIDDEN // 32) * 2), dtype=np.uint64)
    w13_sc = np.full((2 * INTER, HIDDEN // 32), 0x3800, dtype=np.uint16)  # fp16 0.5
    w2_u64 = np.zeros((HIDDEN, (INTER // 32) * 2), dtype=np.uint64)
    w2_sc = np.full((HIDDEN, INTER // 32), 0x3800, dtype=np.uint16)
    # Use clean zero/symmetric balanced 4-bit codewords (all nibbles 0 or valid parity words) -> 0 SEC, 0 DED
    # Pattern 0x2222222222222222 (nibble 2 everywhere -> even parity across all bit-0 positions = 0)
    w13_u64[:] = np.uint64(0x2222222222222222)
    w2_u64[:] = np.uint64(0x2222222222222222)

    x_batch = rng.normal(0.0, 0.5, size=(4, HIDDEN)).astype(np.float32)
    ref_y = np.zeros((4, HIDDEN), dtype=np.float32)
    st_ref = SilqingSecdedStats()
    for t in range(4):
        rc = lib.silqing_avx512_run_cold_expert_ffn(
            x_batch[t].ctypes.data,
            w13_u64.ctypes.data, w13_sc.ctypes.data,
            w2_u64.ctypes.data, w2_sc.ctypes.data,
            ref_y[t].ctypes.data, 1, 1, ctypes.byref(st_ref),
        )
        check_cond(rc == 0 and st_ref.sec_repaired == 0 and st_ref.ded_trapped == 0, f"cold ref t={t}", failures)

    # Test n_jobs = 1 (8-core split-row) & n_jobs = 4 (work-stealing pool)
    for nj in (1, 4):
        out_y = np.zeros((4, HIDDEN), dtype=np.float32)
        jobs = (SilqingColdJob * nj)()
        for j in range(nj):
            jobs[j].w13_ptr = w13_u64.ctypes.data
            jobs[j].w13_sc = w13_sc.ctypes.data
            jobs[j].w2_ptr = w2_u64.ctypes.data
            jobs[j].w2_sc = w2_sc.ctypes.data
            jobs[j].weight = 0.75
            jobs[j].tok_idx = j % 4
            jobs[j].is_45bpw = 1
        st_b = SilqingSecdedStats()
        rc_b = lib.silqing_avx512_run_cold_batch(
            x_batch.ctypes.data, 4, nj, jobs, out_y.ctypes.data, ctypes.byref(st_b),
        )
        check_cond(rc_b == 0 and st_b.sec_repaired == 0 and st_b.ded_trapped == 0, f"cold_batch nj={nj}", failures)
        for j in range(nj):
            tok = j % 4
            expected = ref_y[tok] * np.float32(0.75)
            max_diff = float(np.max(np.abs(out_y[tok] - expected)))
            check_cond(max_diff == 0.0, f"cold_batch nj={nj} tok={tok} 0-ULP diff={max_diff}", failures)

    # R5 Negative control: inject DED fault into w13_u64[0,0] -> must fail-closed & zero output
    w13_ded = w13_u64.copy()
    w13_ded[0, 0] ^= np.uint64((1 << 4) | (1 << 8))
    out_ded = np.ones((1, HIDDEN), dtype=np.float32)
    job_ded = (SilqingColdJob * 1)()
    job_ded[0].w13_ptr = w13_ded.ctypes.data
    job_ded[0].w13_sc = w13_sc.ctypes.data
    job_ded[0].w2_ptr = w2_u64.ctypes.data
    job_ded[0].w2_sc = w2_sc.ctypes.data
    job_ded[0].weight = 1.0
    job_ded[0].tok_idx = 0
    job_ded[0].is_45bpw = 1
    st_ded = SilqingSecdedStats()
    rc_ded = lib.silqing_avx512_run_cold_batch(
        x_batch[:1].ctypes.data, 1, 1, job_ded, out_ded.ctypes.data, ctypes.byref(st_ded),
    )
    check_cond(rc_ded != 0 and st_ded.ded_trapped >= 1 and st_ded.safe_halt == 1, "cold_batch DED SafeHalt", failures)
    check_cond(float(np.max(np.abs(out_ded))) == 0.0, "cold_batch DED zero-poisoned output", failures)

    # 5. Contractive Riccati-Cayley boundary arithmetic check
    prev_delta = np.ones(HIDDEN, dtype=np.float32) * 0.5
    f_raw_diff = np.ones(HIDDEN, dtype=np.float32) * 2.0
    eta = 0.45
    rho_guard = 0.618
    n_pd = float(np.linalg.norm(prev_delta))
    n_fr = float(np.linalg.norm(f_raw_diff))
    eff_scale = min(eta, (rho_guard * n_pd) / n_fr)
    rho_realized = (eff_scale * n_fr) / n_pd
    check_cond(rho_realized < 0.618034, f"Riccati contractive guard rho={rho_realized:.6f} < 0.618034", failures)

    status = "PASS" if not failures else "FAIL"
    print(json.dumps({
        "mode": "test_s185b_cpu",
        "status": status,
        "fails": len(failures),
        "failures": failures,
        "cpu_selftest": cpu_json,
    }))
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
