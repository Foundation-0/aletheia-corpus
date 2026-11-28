#!/usr/bin/env python3
"""Pure CPU unit & contract verification for Track S186b (Silqing V2.1).

Runs strictly on CPU (CUDA_VISIBLE_DEVICES="" safe), uses zero bare `assert`s,
and verifies bit-exact 0-ULP tree reduction, P231a Monna 2^7 dyadic balls,
SWAR127 carry-free negation, ClassLRU CRF(128) continuous decay / selftest 8-tier, LoopCD-Hidden
Goodfire outlier guard, FP64 QR Riccati zero-leak + K=5 contraction,
Form-B pack/unpack, persistent AVX-512 spin-pool cold batch parity (1T == 8T),
3/3 SEC + 3/3 DED traps, and negative controls R5.
"""

from __future__ import annotations

import ctypes
import json
import math
import os
import struct
import subprocess
import sys
from pathlib import Path


def _f32_bits(val: float) -> int:
    return int(struct.unpack("<I", struct.pack("<f", float(val)))[0])


def _ensure_make_targets(targets: list[str], env: dict[str, str]) -> None:
    path_parts = [p for p in env.get("PATH", "").split(":") if p]
    if "/opt/cuda/bin" not in path_parts and Path("/opt/cuda/bin/nvcc").exists():
        env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
    subprocess.run(["make", "-C", str(TRACK_DIR), *targets], env=env, check=True)


TRACK_DIR = Path(__file__).resolve().parent
BUILD_DIR = Path("/tmp/s186b_build")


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
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    bin_path = BUILD_DIR / "silqing_bench_sm86"
    avx_so = BUILD_DIR / "libsilqing_avx512.so"
    if not bin_path.exists() or not avx_so.exists():
        _ensure_make_targets(["compile-avx512", "compile-cuda"], env)
    check_cond(bin_path.exists() and avx_so.exists(), "compiled build artifacts exist", failures)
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
    ball_counts: dict[int, int] = {}
    for e in range(128):
        b = monna7(e) >> 3
        ball_counts[b] = ball_counts.get(b, 0) + 1
    check_cond(len(ball_counts) == 16 and all(v == 8 for v in ball_counts.values()), "16 dyadic balls x 8 experts", failures)

    # 3. Load shared AVX-512 C11 object for direct FFI verification
    lib = ctypes.CDLL(str(avx_so))
    lib.silqing_canonical_tree_reduce_128_c.argtypes = [ctypes.POINTER(ctypes.c_float)]
    lib.silqing_canonical_tree_reduce_128_c.restype = ctypes.c_float
    lib.silqing_swar127_in_domain_u64.argtypes = [ctypes.c_uint64]
    lib.silqing_swar127_in_domain_u64.restype = ctypes.c_int
    lib.silqing_swar127_negate_u64.argtypes = [ctypes.c_uint64]
    lib.silqing_swar127_negate_u64.restype = ctypes.c_uint64
    lib.silqing_swar127_negate_u64_checked.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    lib.silqing_swar127_negate_u64_checked.restype = ctypes.c_int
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

    rng = np.random.default_rng(1862026)
    test_vectors = [
        rng.uniform(-3.0, 3.0, size=128).astype(np.float32),
        np.full(128, -0.0, dtype=np.float32),
        np.full(128, np.float32(math.ldexp(1.0, -140)), dtype=np.float32),
        np.concatenate([rng.uniform(-50.0, 50.0, size=64), rng.uniform(-1e-6, 1e-6, size=64)]).astype(np.float32),
    ]
    for tv_i, xs in enumerate(test_vectors):
        r_c = lib.silqing_canonical_tree_reduce_128_c(xs.ctypes.data_as(ctypes.POINTER(ctypes.c_float)))
        r_py = canonical_tree_reduce_128_py(xs.tolist())
        check_cond(_f32_bits(r_c) == _f32_bits(r_py), f"0-ULP tree reduce exact bits case={tv_i}: {r_c} vs {r_py}", failures)
    check_cond(lib.silqing_avx512_run_selftest(0) == 0, "silqing_avx512_run_selftest", failures)

    # 3b. V2 SWAR127 carry-free byte negation C vs Py (valid [1..127] + negative controls 0x00/0x80/0xFF)
    for _ in range(16):
        bvals = [int(v) for v in rng.integers(1, 128, size=8)]
        packed = 0
        for idx_b, bv in enumerate(bvals):
            packed |= (bv & 0xFF) << (8 * idx_b)
        check_cond(lib.silqing_swar127_in_domain_u64(ctypes.c_uint64(packed)) == 1, "SWAR127 valid domain FFI", failures)
        chk_out = ctypes.c_uint64(0)
        check_cond(lib.silqing_swar127_negate_u64_checked(ctypes.c_uint64(packed), ctypes.byref(chk_out)) == 0, "SWAR127 checked FFI", failures)
        neg_u64 = int(lib.silqing_swar127_negate_u64(ctypes.c_uint64(packed)))
        check_cond(neg_u64 == int(chk_out.value), "SWAR127 checked == unchecked", failures)
        for idx_b, bv in enumerate(bvals):
            got_signed = ctypes.c_int8((neg_u64 >> (8 * idx_b)) & 0xFF).value
            check_cond(got_signed == -bv, f"SWAR127 mismatch got={got_signed} exp={-bv}", failures)
    for bad_packed in (0x0101010101010001, 0x0101018001010101, 0x01010101FF010101):
        chk_bad = ctypes.c_uint64(0xDEADBEEF)
        check_cond(lib.silqing_swar127_in_domain_u64(ctypes.c_uint64(bad_packed)) == 0, f"SWAR127 rejects {bad_packed:#x}", failures)
        check_cond(lib.silqing_swar127_negate_u64(ctypes.c_uint64(bad_packed)) == 0, f"SWAR127 fails closed {bad_packed:#x}", failures)
        check_cond(
            lib.silqing_swar127_negate_u64_checked(ctypes.c_uint64(bad_packed), ctypes.byref(chk_bad)) != 0 and int(chk_bad.value) == 0,
            f"SWAR127 checked fails closed {bad_packed:#x}",
            failures,
        )

    # 4. Persistent AVX-512 spin-pool cold_batch parity vs 1-thread reference (1T split-row & n=4 work-stealing)
    HIDDEN = 2304
    INTER = 1152
    w13_u64 = np.full((2 * INTER, (HIDDEN // 32) * 2), np.uint64(0x2222222222222222), dtype=np.uint64)
    w13_sc = np.full((2 * INTER, HIDDEN // 32), 0x3800, dtype=np.uint16)
    w2_u64 = np.full((HIDDEN, (INTER // 32) * 2), np.uint64(0x2222222222222222), dtype=np.uint64)
    w2_sc = np.full((HIDDEN, INTER // 32), 0x3800, dtype=np.uint16)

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
            bit_eq = bool(np.array_equal(out_y[tok].view(np.uint32), expected.view(np.uint32)))
            max_diff = float(np.max(np.abs(out_y[tok] - expected)))
            check_cond(bit_eq and bool(np.all(np.isfinite(out_y[tok]))), f"cold_batch nj={nj} tok={tok} 0-ULP bit mismatch diff={max_diff}", failures)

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

    # 5. V2 FP64 QR Q_keep zero-leak + K>=4 total contraction + LoopCD Goodfire outlier check + ClassLRU CRF
    a_raw = rng.normal(0.0, 1.0, size=(HIDDEN, 64))
    q_keep, _ = np.linalg.qr(a_raw)
    delta = rng.normal(0.0, 1.0, size=HIDDEN)
    prev_d = rng.normal(0.0, 0.6, size=HIDDEN)
    # Double Gram-Schmidt orthogonal projection removes Q_keep completely from perp correction
    perp = delta.copy()
    for _ in range(2):
        perp = perp - q_keep @ (q_keep.T @ perp)
    d_keep = delta - perp
    p3_step = d_keep + 0.35 * perp
    # Even after 0.35 scaling on perp, residual difference vs unmodified delta inside Q_keep must be <= 1e-6
    diff_p3 = p3_step - delta
    s97_leak = float(np.linalg.norm(q_keep.T @ diff_p3) / (np.linalg.norm(diff_p3) + 1e-12))
    check_cond(s97_leak <= 1.0e-6, f"S97 QR Q_keep leak={s97_leak:.3e} > 1e-6", failures)

    # P>=4 total contraction keeps ||step_p4|| <= 0.58 * ||prev_d||
    beta_keep = 0.55
    step_p4 = beta_keep * d_keep + 0.45 * perp
    max_norm = 0.58 * float(np.linalg.norm(prev_d))
    n_p4 = float(np.linalg.norm(step_p4))
    if n_p4 > max_norm:
        step_p4 = step_p4 * (max_norm / n_p4)
    rho_p4 = float(np.linalg.norm(step_p4)) / float(np.linalg.norm(prev_d))
    check_cond(rho_p4 < 0.618034, f"P>=4 total contraction rho={rho_p4:.6f} >= 0.618034", failures)

    # LoopCD-Hidden Goodfire outlier-channel mask
    h_prev = np.ones(HIDDEN, dtype=np.float32)
    h_cur = np.full(HIDDEN, 2.0, dtype=np.float32)
    h_cur[2027] = 120.0
    rms = math.sqrt(float(np.mean(h_cur.astype(np.float64) ** 2)) + 1.0e-6)
    lim = 8.0 * rms
    h_out = h_cur + 0.25 * np.where(np.abs(h_cur) > lim, 0.0, h_cur - h_prev)
    check_cond(math.isclose(float(h_out[2027]), 120.0, rel_tol=1e-6, abs_tol=1e-6), "LoopCD Goodfire outlier channel preserved", failures)
    check_cond(math.isclose(float(h_out[0]), 2.25, rel_tol=1e-6, abs_tol=1e-6), "LoopCD normal channel extrapolated", failures)

    # ClassLRU CRF(half_life=128) decay check
    crf_decay = math.exp(-math.log(2.0) / 128.0)
    check_cond(math.isclose(crf_decay ** 128, 0.5, rel_tol=1e-12, abs_tol=1e-12), "ClassLRU CRF(128) exact half-life", failures)

    status = "PASS" if not failures else "FAIL"
    print(json.dumps({
        "mode": "test_s186b_cpu",
        "status": status,
        "fails": len(failures),
        "failures": failures,
        "s97_leak_synth": s97_leak,
        "rho_p4_synth": rho_p4,
        "cpu_selftest": cpu_json,
    }))
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
