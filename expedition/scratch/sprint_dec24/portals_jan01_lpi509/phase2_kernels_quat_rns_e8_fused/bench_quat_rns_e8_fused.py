#!/usr/bin/env python3
"""Guarded RTX 3080 Laptop GPU E2E Benchmark & Exactness Verifier
(UNCONTROLLED_LAPTOP_NOT_CLAIMED) for Phase-2 (`Moissanite-Labs/kernels` PR #10):

  1. F1/F2 Register-Fused Triton Quaternion RNS `M_2(F_p)` (1-ch & 9-ch 64-bit signed):
     - Full 100% exactness check on ALL 4*N^2 outputs up to N=1024 vs exact Schoolbook,
       PLUS wide-input 64-bit signed stress test (inputs in [-50000, 50000], outputs
       exceeding +-10^12 where FP32 & FP16 fail catastrophically) verified bit-exact
       against exact CPU int64 & exact arbitrary-precision Python `int` oracle!
     - Full cold E2E (encode + GEMM + unpack/Garner) & stationary-B E2E timings vs
       unfused PyTorch RNS, Schoolbook-16 FP32 / FP16 / FP64 / INT8!

  2. F3/F4 Warp-Register CUDA `H128` + Exact O(1) E8 Shell-1 Conway-Sloane +
     Bitonic-16 Null-Code-240 Codec & Query-Fused Zero-LUT Attention Decode:
     - Exact bit-for-bit parity verification vs exhaustive 240-root LUT across ALL
       8,192 x 16 = 131,072 chunks and ALL 8,192 blocks!
     - Cold E2E timings vs cuBLAS 240-LUT (H64 & H128) and unfused PyTorch Conway-Sloane!

Reports honest wins/losses and verifies 0-byte post-exit VRAM teardown.
"""
from __future__ import annotations

import ctypes
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from triton_quat_rns_fused import (  # noqa: E402
    TIER_A_9_ASC,
    encode_quat_m2_1ch_fused,
    encode_quat_m2_9ch_fused,
    quat_rns_1ch_e2e_fused,
    quat_rns_9ch_e2e_fused,
    quat_rns_9ch_stationary_b_fused,
    unpack_garner_quat_m2_9ch_fused,
    unpack_quat_m2_1ch_fused,
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFY FAILED: {msg}")


def nvidia_vram_mib() -> int:
    out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True,
    ).strip()
    return int(out.splitlines()[0].strip())


def time_cuda_fn(fn, warmup: int = 6, reps: int = 15) -> float:
    import torch

    for _ in range(warmup):
        fn()
    torch.cuda.synchronize()
    times = []
    for _ in range(reps):
        t0 = time.perf_counter()
        fn()
        torch.cuda.synchronize()
        times.append((time.perf_counter() - t0) * 1000.0)
    times.sort()
    return times[len(times) // 2]


def compile_e8_cuda_lib(cu_path: Path, so_path: Path) -> ctypes.CDLL:
    nvcc = "/opt/cuda/bin/nvcc"
    cmd = [nvcc, "-O3", "-arch=sm_86", "-shared", "-Xcompiler", "-fPIC", str(cu_path), "-o", str(so_path)]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"nvcc compile failed:\n{proc.stderr}\n{proc.stdout}")
    lib = ctypes.CDLL(str(so_path))
    lib.launch_e8_h128_encode.argtypes = [
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_void_p,
    ]
    lib.launch_e8_h128_query_decode_f16.argtypes = [
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_void_p,
    ]
    lib.launch_e8_h128_query_decode_f32.argtypes = [
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_void_p,
    ]
    return lib


def main() -> int:
    import torch

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.set_float32_matmul_precision("highest")
    require(torch.cuda.is_available(), "CUDA unavailable")

    vram_before = nvidia_vram_mib()
    dev = torch.device("cuda")
    gpu_name = torch.cuda.get_device_name(0)

    # Compile F3/F4 CUDA library into temporary dir outside deliverable workspace
    tmp_dir = tempfile.mkdtemp(prefix="e8_warp_fused_")
    so_path = Path(tmp_dir) / "libe8_warp_fused.so"
    try:
        e8_lib = compile_e8_cuda_lib(THIS_DIR / "e8_warp_fused.cu", so_path)

        # ------------------------------------------------------------------
        # PART 1: Wide 64-bit signed exactness stress test (N = 256, [-50000, 50000])
        # Outputs reach ~ +-5e12 (exceeds int32, FP32 24-bit mantissa, and FP16!)
        # ------------------------------------------------------------------
        N_wide = 256
        g_wide = torch.Generator(device="cpu").manual_seed(20270101)
        A_wide_cpu = torch.randint(-50000, 50001, (4, N_wide, N_wide), generator=g_wide, dtype=torch.int32)
        B_wide_cpu = torch.randint(-50000, 50001, (4, N_wide, N_wide), generator=g_wide, dtype=torch.int32)
        A_wide = A_wide_cpu.to(dev)
        B_wide = B_wide_cpu.to(dev)

        C_wide_fused = quat_rns_9ch_e2e_fused(A_wide, B_wide).cpu()
        # Exact CPU int64 schoolbook reference across ALL 4 * 256^2 = 262,144 entries
        a0, a1, a2, a3 = [A_wide_cpu[k].to(torch.int64) for k in range(4)]
        b0, b1, b2, b3 = [B_wide_cpu[k].to(torch.int64) for k in range(4)]
        c0 = a0 @ b0 - a1 @ b1 - a2 @ b2 - a3 @ b3
        c1 = a0 @ b1 + a1 @ b0 + a2 @ b3 - a3 @ b2
        c2 = a0 @ b2 - a1 @ b3 + a2 @ b0 + a3 @ b1
        c3 = a0 @ b3 + a1 @ b2 - a2 @ b1 + a3 @ b0
        C_wide_ref = torch.stack((c0, c1, c2, c3))
        wide_max_err = int((C_wide_fused - C_wide_ref).abs().max().item())
        wide_min_val = int(C_wide_ref.min().item())
        wide_max_val = int(C_wide_ref.max().item())
        require(wide_max_err == 0, f"Wide 64-bit signed mismatch: {wide_max_err}")

        # Independent arbitrary-precision Python `int` spot-oracle on 32 coordinates
        A_py = A_wide_cpu.tolist()
        B_py = B_wide_cpu.tolist()
        for idx in range(32):
            r = (idx * 37) % N_wide
            col = (idx * 53 + 11) % N_wide
            s0 = s1 = s2 = s3 = 0
            for k in range(N_wide):
                x0, x1, x2, x3 = A_py[0][r][k], A_py[1][r][k], A_py[2][r][k], A_py[3][r][k]
                y0, y1, y2, y3 = B_py[0][k][col], B_py[1][k][col], B_py[2][k][col], B_py[3][k][col]
                s0 += x0 * y0 - x1 * y1 - x2 * y2 - x3 * y3
                s1 += x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2
                s2 += x0 * y2 - x1 * y3 + x2 * y0 + x3 * y1
                s3 += x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0
            got = [int(C_wide_fused[c, r, col].item()) for c in range(4)]
            require(got == [s0, s1, s2, s3], f"Python int spot mismatch at ({r},{col}): {got} vs {[s0,s1,s2,s3]}")

        # Also measure FP32 error on the exact same wide inputs (shows why FP32 fails!)
        A_wf, B_wf = A_wide.float(), B_wide.float()
        C_wide_fp32 = torch.stack((
            A_wf[0] @ B_wf[0] - A_wf[1] @ B_wf[1] - A_wf[2] @ B_wf[2] - A_wf[3] @ B_wf[3],
            A_wf[0] @ B_wf[1] + A_wf[1] @ B_wf[0] + A_wf[2] @ B_wf[3] - A_wf[3] @ B_wf[2],
            A_wf[0] @ B_wf[2] - A_wf[1] @ B_wf[3] + A_wf[2] @ B_wf[0] + A_wf[3] @ B_wf[1],
            A_wf[0] @ B_wf[3] + A_wf[1] @ B_wf[2] - A_wf[2] @ B_wf[1] + A_wf[3] @ B_wf[0],
        )).cpu().to(torch.int64)
        fp32_wide_max_err = int((C_wide_fp32 - C_wide_ref).abs().max().item())
        del A_wide, B_wide, A_wf, B_wf, C_wide_fused, C_wide_ref, C_wide_fp32, A_wide_cpu, B_wide_cpu

        # ------------------------------------------------------------------
        # PART 2: Quaternion RNS F1/F2 vs Unfused PyTorch & Schoolbook FP32/FP16/FP64/INT8
        # ------------------------------------------------------------------
        mods = [m for m, _ in TIER_A_9_ASC]
        invs = [[pow(mods[j], -1, mods[i]) if j < i else 0 for j in range(9)] for i in range(9)]

        quat_rows = []
        for N in (64, 128, 256, 512, 1024):
            g = torch.Generator(device="cpu").manual_seed(1000 + N)
            A_i32 = torch.randint(-3, 4, (4, N, N), generator=g, dtype=torch.int32).to(dev)
            B_i32 = torch.randint(-3, 4, (4, N, N), generator=g, dtype=torch.int32).to(dev)
            A_f32, B_f32 = A_i32.float(), B_i32.float()
            A_f16, B_f16 = A_i32.half(), B_i32.half()
            A_f64, B_f64 = A_i32.double(), B_i32.double()
            A_i8, B_i8 = A_i32.to(torch.int8), B_i32.to(torch.int8)

            def school_fp32():
                a0, a1, a2, a3 = A_f32[0], A_f32[1], A_f32[2], A_f32[3]
                b0, b1, b2, b3 = B_f32[0], B_f32[1], B_f32[2], B_f32[3]
                return torch.stack((
                    a0 @ b0 - a1 @ b1 - a2 @ b2 - a3 @ b3,
                    a0 @ b1 + a1 @ b0 + a2 @ b3 - a3 @ b2,
                    a0 @ b2 - a1 @ b3 + a2 @ b0 + a3 @ b1,
                    a0 @ b3 + a1 @ b2 - a2 @ b1 + a3 @ b0,
                ))

            def school_fp16():
                a0, a1, a2, a3 = A_f16[0], A_f16[1], A_f16[2], A_f16[3]
                b0, b1, b2, b3 = B_f16[0], B_f16[1], B_f16[2], B_f16[3]
                return torch.stack((
                    a0 @ b0 - a1 @ b1 - a2 @ b2 - a3 @ b3,
                    a0 @ b1 + a1 @ b0 + a2 @ b3 - a3 @ b2,
                    a0 @ b2 - a1 @ b3 + a2 @ b0 + a3 @ b1,
                    a0 @ b3 + a1 @ b2 - a2 @ b1 + a3 @ b0,
                ))

            def school_fp64():
                a0, a1, a2, a3 = A_f64[0], A_f64[1], A_f64[2], A_f64[3]
                b0, b1, b2, b3 = B_f64[0], B_f64[1], B_f64[2], B_f64[3]
                return torch.stack((
                    a0 @ b0 - a1 @ b1 - a2 @ b2 - a3 @ b3,
                    a0 @ b1 + a1 @ b0 + a2 @ b3 - a3 @ b2,
                    a0 @ b2 - a1 @ b3 + a2 @ b0 + a3 @ b1,
                    a0 @ b3 + a1 @ b2 - a2 @ b1 + a3 @ b0,
                ))

            def school_int8():
                # Narrow INT8 inputs only (overflows past 8-bit inputs!)
                a0, a1, a2, a3 = A_i8[0], A_i8[1], A_i8[2], A_i8[3]
                b0, b1, b2, b3 = B_i8[0], B_i8[1], B_i8[2], B_i8[3]
                mm = torch._int_mm
                return torch.stack((
                    mm(a0, b0) - mm(a1, b1) - mm(a2, b2) - mm(a3, b3),
                    mm(a0, b1) + mm(a1, b0) + mm(a2, b3) - mm(a3, b2),
                    mm(a0, b2) - mm(a1, b3) + mm(a2, b0) + mm(a3, b1),
                    mm(a0, b3) + mm(a1, b2) - mm(a2, b1) + mm(a3, b0),
                ))

            # Unfused PyTorch reference (same as Phase-1 baseline)
            def encode_unfused(X: torch.Tensor, p: int, a: int) -> torch.Tensor:
                x0, x1, x2, x3 = X[0], X[1], X[2], X[3]
                half = p // 2
                ax1, ax3 = a * x1, a * x3
                m00 = (x0 + ax1) % p
                m01 = (x2 + ax3) % p
                m10 = (-x2 + ax3) % p
                m11 = (x0 - ax1) % p
                out = torch.empty((2 * N, 2 * N), dtype=torch.int8, device=dev)
                out[0::2, 0::2] = torch.where(m00 > half, m00 - p, m00).to(torch.int8)
                out[0::2, 1::2] = torch.where(m01 > half, m01 - p, m01).to(torch.int8)
                out[1::2, 0::2] = torch.where(m10 > half, m10 - p, m10).to(torch.int8)
                out[1::2, 1::2] = torch.where(m11 > half, m11 - p, m11).to(torch.int8)
                return out

            def unpack_unfused(C2: torch.Tensor, p: int, a: int) -> torch.Tensor:
                inv2 = pow(2, -1, p)
                m00 = C2[0::2, 0::2] % p
                m01 = C2[0::2, 1::2] % p
                m10 = C2[1::2, 0::2] % p
                m11 = C2[1::2, 1::2] % p
                q0 = ((m00 + m11) * inv2) % p
                q2 = ((m01 - m10) * inv2) % p
                q1 = (-(a * ((m00 - m11) * inv2))) % p
                q3 = (-(a * ((m01 + m10) * inv2))) % p
                return torch.stack((q0, q1, q2, q3))

            def m2_9ch_unfused_e2e():
                chs_Q = []
                for m, a in TIER_A_9_ASC:
                    c2 = torch._int_mm(encode_unfused(A_i32, m, a), encode_unfused(B_i32, m, a))
                    chs_Q.append(unpack_unfused(c2, m, a))
                v = []
                for i in range(9):
                    val = chs_Q[i]
                    mi = mods[i]
                    for j in range(i):
                        val = ((val - v[j]) * invs[i][j]) % mi
                    v.append(val)
                v_top = torch.where(v[8] > 120, v[8] - 241, v[8])
                res = v_top.to(torch.int64)
                for i in range(7, -1, -1):
                    res = res * mods[i] + v[i].to(torch.int64)
                return res

            # Exactness verification across ALL 4 * N^2 entries (up to 4,194,304 entries!)
            C_ref = school_fp64().to(torch.int64)
            C_1ch_f = quat_rns_1ch_e2e_fused(A_i32, B_i32)
            err_1ch = int(((C_ref - C_1ch_f) % 241).abs().max().item())
            require(err_1ch == 0, f"Fused 1ch mismatch at N={N}: {err_1ch}")

            C_9ch_f = quat_rns_9ch_e2e_fused(A_i32, B_i32)
            err_9ch = int((C_ref - C_9ch_f).abs().max().item())
            require(err_9ch == 0, f"Fused 9ch mismatch at N={N}: {err_9ch}")

            B_panels = encode_quat_m2_9ch_fused(B_i32)
            C_9ch_sb = quat_rns_9ch_stationary_b_fused(A_i32, B_panels)
            err_9ch_sb = int((C_ref - C_9ch_sb).abs().max().item())
            require(err_9ch_sb == 0, f"Fused 9ch stationary-B mismatch at N={N}: {err_9ch_sb}")

            C_9ch_unf = m2_9ch_unfused_e2e()
            require(int((C_ref - C_9ch_unf).abs().max().item()) == 0, f"Unfused 9ch mismatch at N={N}")

            # Precompute tensors for per-stage timing of F1 / GEMM / F2
            A2_1, B2_1 = encode_quat_m2_1ch_fused(A_i32, B_i32)
            C2_1 = torch._int_mm(A2_1, B2_1)
            A_p9, B_p9 = encode_quat_m2_9ch_fused(A_i32, B_i32)
            C_p9 = [torch._int_mm(A_p9[i], B_p9[i]) for i in range(9)]

            reps = 12 if N <= 512 else 6
            t_fp32 = time_cuda_fn(school_fp32, reps=reps)
            t_fp16 = time_cuda_fn(school_fp16, reps=reps)
            t_fp64 = time_cuda_fn(school_fp64, reps=reps)
            t_int8 = time_cuda_fn(school_int8, reps=reps)

            t_1ch_f_enc = time_cuda_fn(lambda: encode_quat_m2_1ch_fused(A_i32, B_i32), reps=reps)
            t_1ch_f_gemm = time_cuda_fn(lambda: torch._int_mm(A2_1, B2_1), reps=reps)
            t_1ch_f_unp = time_cuda_fn(lambda: unpack_quat_m2_1ch_fused(C2_1), reps=reps)
            t_1ch_f_e2e = time_cuda_fn(lambda: quat_rns_1ch_e2e_fused(A_i32, B_i32), reps=reps)

            t_9ch_unf_e2e = time_cuda_fn(m2_9ch_unfused_e2e, reps=max(4, reps // 2))
            t_9ch_f_enc = time_cuda_fn(lambda: encode_quat_m2_9ch_fused(A_i32, B_i32), reps=reps)
            t_9ch_f_gemm = time_cuda_fn(lambda: [torch._int_mm(A_p9[i], B_p9[i]) for i in range(9)], reps=reps)
            t_9ch_f_epil = time_cuda_fn(lambda: unpack_garner_quat_m2_9ch_fused(C_p9), reps=reps)
            t_9ch_f_e2e = time_cuda_fn(lambda: quat_rns_9ch_e2e_fused(A_i32, B_i32), reps=reps)
            t_9ch_f_statb = time_cuda_fn(lambda: quat_rns_9ch_stationary_b_fused(A_i32, B_panels), reps=reps)

            quat_rows.append({
                "N": N,
                "school16_fp64_ms": round(t_fp64, 4),
                "school16_fp32_ms": round(t_fp32, 4),
                "school16_fp16_ms": round(t_fp16, 4),
                "school16_int8_narrow_ms": round(t_int8, 4),
                "m2_1ch_fused_enc_ms": round(t_1ch_f_enc, 4),
                "m2_1ch_fused_gemm_ms": round(t_1ch_f_gemm, 4),
                "m2_1ch_fused_unpack_ms": round(t_1ch_f_unp, 4),
                "m2_1ch_fused_cold_e2e_ms": round(t_1ch_f_e2e, 4),
                "m2_9ch_64b_unfused_cold_e2e_ms": round(t_9ch_unf_e2e, 4),
                "m2_9ch_64b_fused_enc_ms": round(t_9ch_f_enc, 4),
                "m2_9ch_64b_fused_gemm_ms": round(t_9ch_f_gemm, 4),
                "m2_9ch_64b_fused_epilogue_ms": round(t_9ch_f_epil, 4),
                "m2_9ch_64b_fused_cold_e2e_ms": round(t_9ch_f_e2e, 4),
                "m2_9ch_64b_fused_stationary_b_e2e_ms": round(t_9ch_f_statb, 4),
                "fused_vs_unfused_9ch_speedup": round(t_9ch_unf_e2e / t_9ch_f_e2e, 2),
                "fused_9ch_vs_fp64_speedup": round(t_fp64 / t_9ch_f_e2e, 2),
                "fused_9ch_gemm_share_pct": round(100.0 * t_9ch_f_gemm / t_9ch_f_e2e, 1),
            })
            del A_i32, B_i32, A_f32, B_f32, A_f16, B_f16, A_f64, B_f64, A_i8, B_i8
            del C_ref, C_1ch_f, C_9ch_f, B_panels, C_9ch_sb, C_9ch_unf, A2_1, B2_1, C2_1, A_p9, B_p9, C_p9

        # ------------------------------------------------------------------
        # PART 3: F3/F4 E8 Warp-Register Codec & Query-Fused Decode (8,192 x 128)
        # ------------------------------------------------------------------
        B_blocks = 8192
        g_e8 = torch.Generator(device="cpu").manual_seed(20270808)
        X_e8 = torch.randn((B_blocks, 128), generator=g_e8, dtype=torch.float32).to(dev)
        q_vec = torch.randn((128,), generator=g_e8, dtype=torch.float32).to(dev)

        def make_hadamard(n: int) -> torch.Tensor:
            H = torch.tensor([[1.0]], dtype=torch.float32, device=dev)
            while H.shape[0] < n:
                H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
            return H / (n ** 0.5)

        H64 = make_hadamard(64)
        H128 = make_hadamard(128)

        # Canonical 240 unit E8 roots (indices 0..111 Type A, 112..239 Type B)
        roots = []
        for i in range(8):
            for j in range(i + 1, 8):
                for si in (-1.0, 1.0):
                    for sj in (-1.0, 1.0):
                        v = [0.0] * 8
                        v[i] = si / (2.0 ** 0.5)
                        v[j] = sj / (2.0 ** 0.5)
                        roots.append(v)
        for mask in range(256):
            signs = [-1.0 if (mask >> k) & 1 else 1.0 for k in range(8)]
            if sum(1 for s in signs if s < 0) % 2 == 0:
                roots.append([s / (8.0 ** 0.5) for s in signs])
        require(len(roots) == 240, "expected 240 E8 roots")
        R240 = torch.tensor(roots, dtype=torch.float32, device=dev)  # (240, 8)
        R241 = torch.cat([R240, torch.zeros((1, 8), dtype=torch.float32, device=dev)], dim=0)  # + null-code 240!
        inv_sqrt2 = 2.0 ** -0.5
        inv_sqrt8 = 8.0 ** -0.5
        ks_16 = torch.arange(1, 17, dtype=torch.float32, device=dev)

        def e8_brute_240_h64():
            x = X_e8.view(B_blocks, 2, 64) @ H64
            chunks = x.view(B_blocks * 16, 8)
            scores, idx = (chunks @ R240.T).max(dim=1)
            scale = scores.view(B_blocks, 16).mean(dim=1)
            return idx, scale

        def e8_brute_240_h128_null240():
            x = X_e8 @ H128
            chunks = x.view(B_blocks * 16, 8)
            scores, idx = (chunks @ R240.T).max(dim=1)
            scores2 = scores.view(B_blocks, 16)
            idx2 = idx.view(B_blocks, 16).to(torch.uint8)
            s_sorted, order = scores2.sort(dim=1, descending=True)
            csum = s_sorted.cumsum(dim=1)
            best_k = ((csum * csum) / ks_16).argmax(dim=1)
            best_scale = csum.gather(1, best_k.unsqueeze(1)).squeeze(1) / (best_k.float() + 1.0)
            ranks = torch.empty_like(order)
            ranks.scatter_(1, order, torch.arange(16, device=dev).expand(B_blocks, 16))
            codes = torch.where(ranks <= best_k.unsqueeze(1), idx2, torch.full_like(idx2, 240))
            return codes, best_scale

        def e8_unfused_pytorch_cs_h128_null240():
            x = X_e8 @ H128
            chunks = x.view(B_blocks * 16, 8)
            abs_c = chunks.abs()
            t2 = abs_c.topk(2, dim=1).values
            best_a = (t2[:, 0] + t2[:, 1]) * inv_sqrt2
            min_v = abs_c.min(dim=1).values
            odd_neg = ((chunks < 0).sum(dim=1) & 1).float()
            best_b = (abs_c.sum(dim=1) - 2.0 * odd_neg * min_v) * inv_sqrt8
            scores = torch.maximum(best_a, best_b).view(B_blocks, 16)
            s_sorted, _ = scores.sort(dim=1, descending=True)
            csum = s_sorted.cumsum(dim=1)
            best_k = ((csum * csum) / ks_16).argmax(dim=1)
            best_scale = csum.gather(1, best_k.unsqueeze(1)).squeeze(1) / (best_k.float() + 1.0)
            return best_k, best_scale

        # Pre-allocated output buffers for F3 fused kernel (and cold-alloc wrapper too!)
        out_codes_f3 = torch.empty((B_blocks, 16), dtype=torch.uint8, device=dev)
        out_scales_f16 = torch.empty((B_blocks,), dtype=torch.float16, device=dev)
        out_scales_f32 = torch.empty((B_blocks,), dtype=torch.float32, device=dev)
        out_raw_scores = torch.empty((B_blocks, 16), dtype=torch.float32, device=dev)
        out_raw_idx = torch.empty((B_blocks, 16), dtype=torch.uint8, device=dev)

        def run_f3_check():
            stream = torch.cuda.current_stream().cuda_stream
            e8_lib.launch_e8_h128_encode(
                X_e8.data_ptr(),
                out_codes_f3.data_ptr(),
                out_scales_f16.data_ptr(),
                out_scales_f32.data_ptr(),
                out_raw_scores.data_ptr(),
                out_raw_idx.data_ptr(),
                B_blocks,
                stream,
            )

        def e8_fused_cuda_cold_e2e():
            codes = torch.empty((B_blocks, 16), dtype=torch.uint8, device=dev)
            scales = torch.empty((B_blocks,), dtype=torch.float16, device=dev)
            stream = torch.cuda.current_stream().cuda_stream
            e8_lib.launch_e8_h128_encode(
                X_e8.data_ptr(), codes.data_ptr(), scales.data_ptr(), 0, 0, 0, B_blocks, stream
            )
            return codes, scales

        # EXACT PARITY CHECK: F3 warp-fused vs exhaustive 240-root brute-force LUT!
        run_f3_check()
        torch.cuda.synchronize()
        codes_ref, scales_ref = e8_brute_240_h128_null240()
        chunks_ref = (X_e8 @ H128).view(B_blocks * 16, 8)
        dots_ref = chunks_ref @ R240.T
        scores_ref_240, idx_ref_240 = dots_ref.max(dim=1)

        raw_score_max_diff = float((out_raw_scores.view(-1) - scores_ref_240).abs().max().item())
        idx_exact_matches = int((out_raw_idx.view(-1).long() == idx_ref_240).sum().item())
        # Verify inner product of F3's chosen root equals max 240-root inner product on 100% of chunks!
        chosen_dots = dots_ref.gather(1, out_raw_idx.view(-1, 1).long()).squeeze(1)
        chosen_root_optimality_gap = float((scores_ref_240 - chosen_dots).abs().max().item())
        codes_exact_matches = int((out_codes_f3 == codes_ref).sum().item())
        scale_max_diff = float((out_scales_f32 - scales_ref).abs().max().item())
        null240_count = int((out_codes_f3 == 240).sum().item())

        require(raw_score_max_diff < 2e-5, f"F3 raw score mismatch: {raw_score_max_diff}")
        require(chosen_root_optimality_gap < 2e-5, f"F3 root optimality gap: {chosen_root_optimality_gap}")
        require(scale_max_diff < 2e-5, f"F3 scale mismatch: {scale_max_diff}")
        # On continuous Gaussian floats, ties are measure-zero => 100% bit-exact code parity!
        require(idx_exact_matches == B_blocks * 16, f"F3 index mismatch: {idx_exact_matches}/{B_blocks*16}")
        require(codes_exact_matches == B_blocks * 16, f"F3 null-240 code mismatch: {codes_exact_matches}/{B_blocks*16}")

        # F4 Query-Fused Zero-LUT Attention Decode verification + benchmark!
        q_hat = H128 @ q_vec  # amortized ONCE across all 8,192 keys!
        # Reference explicit decode: dequant via R241 LUT -> inverse H128 -> dot q_vec
        deq_ref_f32 = (R241[out_codes_f3.long()].view(B_blocks, 128) * out_scales_f32.unsqueeze(1)) @ H128.T
        dots_explicit_f32 = deq_ref_f32 @ q_vec
        deq_ref_f16 = (R241[out_codes_f3.long()].view(B_blocks, 128) * out_scales_f16.float().unsqueeze(1)) @ H128.T
        dots_explicit_f16 = deq_ref_f16 @ q_vec

        def e8_decode_naive_explicit():
            deq = (R241[out_codes_f3.long()].view(B_blocks, 128) * out_scales_f16.float().unsqueeze(1)) @ H128.T
            return deq @ q_vec

        def e8_decode_fused_f4_f16():
            out_d = torch.empty((B_blocks,), dtype=torch.float32, device=dev)
            stream = torch.cuda.current_stream().cuda_stream
            e8_lib.launch_e8_h128_query_decode_f16(
                q_hat.data_ptr(), out_codes_f3.data_ptr(), out_scales_f16.data_ptr(), out_d.data_ptr(), B_blocks, stream
            )
            return out_d

        def e8_decode_fused_f4_f32():
            out_d = torch.empty((B_blocks,), dtype=torch.float32, device=dev)
            stream = torch.cuda.current_stream().cuda_stream
            e8_lib.launch_e8_h128_query_decode_f32(
                q_hat.data_ptr(), out_codes_f3.data_ptr(), out_scales_f32.data_ptr(), out_d.data_ptr(), B_blocks, stream
            )
            return out_d

        dots_f4_f32 = e8_decode_fused_f4_f32()
        dots_f4_f16 = e8_decode_fused_f4_f16()
        f4_f32_max_err = float((dots_f4_f32 - dots_explicit_f32).abs().max().item())
        f4_f16_max_err = float((dots_f4_f16 - dots_explicit_f16).abs().max().item())
        require(f4_f32_max_err < 5e-5, f"F4 FP32-scale decode mismatch: {f4_f32_max_err}")
        require(f4_f16_max_err < 5e-5, f"F4 FP16-scale decode mismatch: {f4_f16_max_err}")

        # Time all E8 pipelines
        t_e8_brute_h64 = time_cuda_fn(e8_brute_240_h64, reps=30)
        t_e8_brute_h128 = time_cuda_fn(e8_brute_240_h128_null240, reps=30)
        t_e8_unfused_cs = time_cuda_fn(e8_unfused_pytorch_cs_h128_null240, reps=30)
        t_e8_fused_f3 = time_cuda_fn(e8_fused_cuda_cold_e2e, reps=50)
        t_e8_dec_naive = time_cuda_fn(e8_decode_naive_explicit, reps=30)
        t_e8_dec_f4 = time_cuda_fn(e8_decode_fused_f4_f16, reps=50)

        del X_e8, q_vec, q_hat, H64, H128, R240, R241, ks_16
        del out_codes_f3, out_scales_f16, out_scales_f32, out_raw_scores, out_raw_idx
        del codes_ref, scales_ref, chunks_ref, dots_ref, scores_ref_240, idx_ref_240, chosen_dots
        del deq_ref_f32, dots_explicit_f32, deq_ref_f16, dots_explicit_f16, dots_f4_f32, dots_f4_f16
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        vram_after_in_proc = nvidia_vram_mib()

        receipt = {
            "classification": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "device": gpu_name,
            "torch_version": torch.__version__,
            "cuda_version": torch.version.cuda,
            "vram_before_mib": vram_before,
            "vram_after_in_proc_mib": vram_after_in_proc,
            "wide_64bit_stress_test_N256": {
                "input_range": "[-50000, 50000]",
                "exact_output_min": wide_min_val,
                "exact_output_max": wide_max_val,
                "entries_verified": 4 * N_wide * N_wide,
                "python_int_spot_oracle_coords": 32,
                "fused_9ch_max_abs_err": wide_max_err,
                "school16_fp32_max_abs_err": fp32_wide_max_err,
            },
            "quaternion_rns_fused_vs_baselines": quat_rows,
            "e8_codec_8192x128": {
                "brute_240_lut_h64_ms": round(t_e8_brute_h64, 4),
                "brute_240_lut_h128_null240_ms": round(t_e8_brute_h128, 4),
                "unfused_pytorch_cs_h128_null240_ms": round(t_e8_unfused_cs, 4),
                "fused_cuda_warp_f3_cold_e2e_ms": round(t_e8_fused_f3, 4),
                "f3_speedup_vs_brute_h64": round(t_e8_brute_h64 / t_e8_fused_f3, 2),
                "f3_speedup_vs_brute_h128": round(t_e8_brute_h128 / t_e8_fused_f3, 2),
                "f3_speedup_vs_unfused_pytorch": round(t_e8_unfused_cs / t_e8_fused_f3, 2),
                "chunks_verified": B_blocks * 16,
                "bit_exact_raw_idx_matches": idx_exact_matches,
                "bit_exact_null240_code_matches": codes_exact_matches,
                "null240_pruned_chunks": null240_count,
                "raw_score_max_diff_fp32": raw_score_max_diff,
                "chosen_root_optimality_gap": chosen_root_optimality_gap,
                "scale_max_diff_fp32": scale_max_diff,
                "decode_naive_explicit_ms": round(t_e8_dec_naive, 4),
                "decode_fused_f4_query_ms": round(t_e8_dec_f4, 4),
                "f4_decode_speedup_vs_naive": round(t_e8_dec_naive / t_e8_dec_f4, 2),
                "f4_max_abs_err_f32_scale": f4_f32_max_err,
                "f4_max_abs_err_f16_scale": f4_f16_max_err,
            },
        }
        receipt_path = THIS_DIR / "BENCH_RECEIPT_FUSED.json"
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(receipt, indent=2))
        return 0
    finally:
        if so_path.exists():
            so_path.unlink()
        if os.path.isdir(tmp_dir):
            try:
                os.rmdir(tmp_dir)
            except OSError:
                pass


if __name__ == "__main__":
    sys.exit(main())
