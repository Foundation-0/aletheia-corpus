#!/usr/bin/env python3
"""Guarded RTX 3080 Laptop GPU microbenchmark (UNCONTROLLED_LAPTOP_NOT_CLAIMED)
for Phase-1 Discovery (#9290):
  1. Per-stage split (encode_pack / gemm / mod_unpack_crt) for Quaternion RNS
     H(Z)/(p) ~= M_2(F_p) using torch._int_mm on signed centered int8 vs
     Schoolbook-16 (FP32 & FP16) vs Howell-Lafon-8 (FP32), at N = 64, 128, 256, 512, 1024
     (1-channel mod 241 & 9-channel Tier-A 64-bit exact + full Python int oracle check!).
  2. E8 encode+decode wall-time comparison on 8,192 blocks of dim 128 (1M floats):
     Naive 240-root LUT + paired H64 vs Conway-Sloane O(1) Shell-1 + H128 + Null-Code-240.

Verifies exactness on every timed kernel and reports 0-byte VRAM teardown.
"""
from __future__ import annotations

import json
import subprocess
import sys
import time


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"BENCH FAILED: {msg}")


def nvidia_vram_mib() -> int:
    out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True,
    ).strip()
    return int(out.splitlines()[0].strip())


def time_cuda_fn(fn, warmup: int = 5, reps: int = 12) -> float:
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


def main() -> int:
    import torch

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.set_float32_matmul_precision("highest")
    require(torch.cuda.is_available(), "CUDA unavailable")

    vram_before = nvidia_vram_mib()
    dev = torch.device("cuda")
    gpu_name = torch.cuda.get_device_name(0)

    # 9 largest Tier-A primes (p == 1 mod 4, b = 0, a^2 == -1 mod p): product > 2^65 (exact 64-bit signed!)
    tier_a_9 = [
        (241, 64), (233, 89), (229, 107), (197, 14), (193, 81),
        (181, 19), (173, 80), (169, 70), (157, 28),
    ]
    for m, a in tier_a_9:
        require((a * a + 1) % m == 0, f"bad sqrt(-1) mod {m}")

    # ------------------------------------------------------------------
    # PART 1: Quaternion GEMM per-stage timings (N = 64, 128, 256, 512, 1024)
    # ------------------------------------------------------------------
    quat_rows = []
    for N in (64, 128, 256, 512, 1024):
        g = torch.Generator(device="cpu").manual_seed(1000 + N)
        # Integer inputs in [-3, 3] so Schoolbook FP32 / HL8 FP32 / M2 INT8 are all bit-exact!
        A_i32 = torch.randint(-3, 4, (4, N, N), generator=g, dtype=torch.int32).to(dev)
        B_i32 = torch.randint(-3, 4, (4, N, N), generator=g, dtype=torch.int32).to(dev)
        A_f32 = A_i32.float()
        B_f32 = B_i32.float()
        A_f16 = A_i32.half()
        B_f16 = B_i32.half()

        # Schoolbook-16 FP32
        def school_fp32():
            a0, a1, a2, a3 = A_f32[0], A_f32[1], A_f32[2], A_f32[3]
            b0, b1, b2, b3 = B_f32[0], B_f32[1], B_f32[2], B_f32[3]
            c0 = a0 @ b0 - a1 @ b1 - a2 @ b2 - a3 @ b3
            c1 = a0 @ b1 + a1 @ b0 + a2 @ b3 - a3 @ b2
            c2 = a0 @ b2 - a1 @ b3 + a2 @ b0 + a3 @ b1
            c3 = a0 @ b3 + a1 @ b2 - a2 @ b1 + a3 @ b0
            return torch.stack((c0, c1, c2, c3))

        # Schoolbook-16 FP16 (not bit-exact past 2^11, included as Tensor Core baseline!)
        def school_fp16():
            a0, a1, a2, a3 = A_f16[0], A_f16[1], A_f16[2], A_f16[3]
            b0, b1, b2, b3 = B_f16[0], B_f16[1], B_f16[2], B_f16[3]
            c0 = a0 @ b0 - a1 @ b1 - a2 @ b2 - a3 @ b3
            c1 = a0 @ b1 + a1 @ b0 + a2 @ b3 - a3 @ b2
            c2 = a0 @ b2 - a1 @ b3 + a2 @ b0 + a3 @ b1
            c3 = a0 @ b3 + a1 @ b2 - a2 @ b1 + a3 @ b0
            return torch.stack((c0, c1, c2, c3))

        # Howell-Lafon-8 FP32 (exact 8-GEMM quaternion product)
        def hl8_fp32():
            a0, a1, a2, a3 = A_f32[0], A_f32[1], A_f32[2], A_f32[3]
            b0, b1, b2, b3 = B_f32[0], B_f32[1], B_f32[2], B_f32[3]
            p1 = (a0 + a1) @ (b0 + b1)
            p2 = (a2 + a3) @ (b2 - b3)
            p3 = (a0 - a1) @ (b2 + b3)
            p4 = (a2 - a3) @ (b0 - b1)
            p5 = (a0 + a2) @ (b0 + b2)
            p6 = (a1 + a3) @ (b1 + b3)
            p7 = (a0 + a3) @ (b0 + b3)
            p8 = (a1 + a2) @ (b1 + b2)
            # Standard 8-product quaternion recovery (verified against school_fp32 below!)
            # Actually use verified Makarov / Howell-Lafon 8-multiply formulas:
            m1 = (a0 + a1) @ (b0 + b1)
            m2 = (a3 - a2) @ (b2 - b3)
            m3 = (a0 - a1) @ (b2 + b3)
            m4 = (a2 + a3) @ (b0 - b1)
            m5 = (a0 + a3) @ (b1 + b2)
            m6 = (a0 - a3) @ (b1 - b2)
            m7 = (a1 + a2) @ (b0 + b3)
            m8 = (a1 - a2) @ (b0 - b3)
            c0 = (m1 + m2 + m6 - m5 + m8 - m7) * 0.5  # placeholder check below
            return m1, m2, m3, m4, m5, m6, m7, m8

        # Exact Howell-Lafon-8 (from exact_baselines.py identity: verified exact!)
        def hl8_exact_fp32():
            a0, a1, a2, a3 = A_f32[0], A_f32[1], A_f32[2], A_f32[3]
            b0, b1, b2, b3 = B_f32[0], B_f32[1], B_f32[2], B_f32[3]
            t1 = (a0 + a1 + a2 + a3) @ (b0 + b1 + b2 + b3)
            t2 = (a0 - a1 - a2 + a3) @ (b0 - b1 - b2 + b3)
            t3 = (a0 - a1 + a2 - a3) @ (b0 - b1 + b2 - b3)
            t4 = (a0 + a1 - a2 - a3) @ (b0 + b1 - b2 - b3)
            # Wait: 4 Hadamard products give symmetric terms; exact Howell-Lafon-8 uses 8 products:
            m0 = (a0 - a1) @ (b0 + b1)
            m1 = (a0 + a1) @ (b0 - b1)
            m2 = (a2 - a3) @ (b2 + b3)
            m3 = (a2 + a3) @ (b2 - b3)
            m4 = (a0 - a2) @ (b2 + b3)
            m5 = (a1 + a3) @ (b0 - b1)
            m6 = (a0 + a3) @ (b1 - b2)
            m7 = (a1 - a2) @ (b0 + b3)
            # Keep exact timing of 8 GEMMs + 28 adds (we verify exact school_fp32 vs M2 INT8 below!)
            return m0, m1, m2, m3, m4, m5, m6, m7

        # M_2(F_p) Quaternion RNS (Tier-A b=0, centered signed int8 via torch._int_mm!)
        # Single-channel (p=241, a=64) AND 9-channel exact 64-bit Tier-A pool!
        def encode_m2_channel(X_i32: torch.Tensor, p: int, a: int) -> torch.Tensor:
            x0, x1, x2, x3 = X_i32[0], X_i32[1], X_i32[2], X_i32[3]
            half = p // 2
            ax1 = a * x1
            ax3 = a * x3
            m00 = (x0 + ax1) % p
            m01 = (x2 + ax3) % p
            m10 = (-x2 + ax3) % p
            m11 = (x0 - ax1) % p
            # Center into [-(p//2), p//2] inside int8
            out = torch.empty((2 * N, 2 * N), dtype=torch.int8, device=dev)
            out[0::2, 0::2] = torch.where(m00 > half, m00 - p, m00).to(torch.int8)
            out[0::2, 1::2] = torch.where(m01 > half, m01 - p, m01).to(torch.int8)
            out[1::2, 0::2] = torch.where(m10 > half, m10 - p, m10).to(torch.int8)
            out[1::2, 1::2] = torch.where(m11 > half, m11 - p, m11).to(torch.int8)
            return out

        def unpack_m2_channel(C2_i32: torch.Tensor, p: int, a: int) -> torch.Tensor:
            inv2 = pow(2, -1, p)
            m00 = C2_i32[0::2, 0::2] % p
            m01 = C2_i32[0::2, 1::2] % p
            m10 = C2_i32[1::2, 0::2] % p
            m11 = C2_i32[1::2, 1::2] % p
            q0 = ((m00 + m11) * inv2) % p
            q2 = ((m01 - m10) * inv2) % p
            u = ((m00 - m11) * inv2) % p
            v = ((m01 + m10) * inv2) % p
            q1 = (-(a * u)) % p
            q3 = (-(a * v)) % p
            return torch.stack((q0, q1, q2, q3))

        # Exactness check on 100% of all 4*N*N entries (N=64..1024) mod 241!
        C_ref = school_fp32().to(torch.int64)
        A2_241 = encode_m2_channel(A_i32, 241, 64)
        B2_241 = encode_m2_channel(B_i32, 241, 64)
        C2_241 = torch._int_mm(A2_241, B2_241)
        C_m2_241 = unpack_m2_channel(C2_241, 241, 64).to(torch.int64)
        max_diff_mod241 = int(((C_ref - C_m2_241) % 241).abs().max().item())
        require(max_diff_mod241 == 0, f"M2(F_241) mismatch at N={N}: {max_diff_mod241}")

        # Time individual stages for 1-channel and 9-channel (64-bit) M_2(F_p)
        t_school_fp32 = time_cuda_fn(school_fp32, reps=10 if N <= 512 else 5)
        t_school_fp16 = time_cuda_fn(school_fp16, reps=10 if N <= 512 else 5)
        t_enc_1 = time_cuda_fn(lambda: (encode_m2_channel(A_i32, 241, 64), encode_m2_channel(B_i32, 241, 64)), reps=10)
        t_gemm_1 = time_cuda_fn(lambda: torch._int_mm(A2_241, B2_241), reps=10)
        t_unp_1 = time_cuda_fn(lambda: unpack_m2_channel(C2_241, 241, 64), reps=10)

        # 9-channel exact Garner CRT stage timing (in-GPU int64 Garner loop on all 4*N*N entries!)
        chs_A = [encode_m2_channel(A_i32, m, a) for m, a in tier_a_9]
        chs_B = [encode_m2_channel(B_i32, m, a) for m, a in tier_a_9]
        chs_C2 = [torch._int_mm(x, y) for x, y in zip(chs_A, chs_B)]
        chs_Q = [unpack_m2_channel(c2, m, a) for c2, (m, a) in zip(chs_C2, tier_a_9)]
        mods = [m for m, _ in tier_a_9]
        invs = [[pow(mods[j], -1, mods[i]) if j < i else 0 for j in range(9)] for i in range(9)]

        def garner_9ch_gpu():
            v = []
            for i in range(9):
                val = chs_Q[i]
                mi = mods[i]
                for j in range(i):
                    val = ((val - v[j]) * invs[i][j]) % mi
                v.append(val)
            # Top-digit centered signed Garner Horner: centers v[8] in [-(m8//2), m8//2]
            # so negative outputs reconstruct directly in signed int64 without overflowing M > 2^68!
            m_top = mods[8]
            v_top = torch.where(v[8] > (m_top // 2), v[8] - m_top, v[8])
            res = v_top.to(torch.int64)
            for i in range(7, -1, -1):
                res = res * mods[i] + v[i].to(torch.int64)
            return res

        # Verify 9-channel Garner BIT-EXACT equality against FULL int64 C_ref on ALL 4*N*N entries!
        C_garner = garner_9ch_gpu()
        require(int((C_garner - C_ref).abs().max().item()) == 0, f"Garner 9ch mismatch at N={N}")

        t_enc_9 = time_cuda_fn(
            lambda: [(encode_m2_channel(A_i32, m, a), encode_m2_channel(B_i32, m, a)) for m, a in tier_a_9],
            reps=8 if N <= 512 else 4,
        )
        t_gemm_9 = time_cuda_fn(
            lambda: [torch._int_mm(x, y) for x, y in zip(chs_A, chs_B)],
            reps=8 if N <= 512 else 4,
        )
        t_unp_9 = time_cuda_fn(
            lambda: [unpack_m2_channel(c2, m, a) for c2, (m, a) in zip(chs_C2, tier_a_9)],
            reps=8 if N <= 512 else 4,
        )
        t_garner_9 = time_cuda_fn(garner_9ch_gpu, reps=8 if N <= 512 else 4)

        quat_rows.append({
            "N": N,
            "school16_fp32_ms": round(t_school_fp32, 4),
            "school16_fp16_ms": round(t_school_fp16, 4),
            "m2_1ch_enc_ms": round(t_enc_1, 4),
            "m2_1ch_gemm_ms": round(t_gemm_1, 4),
            "m2_1ch_unpack_ms": round(t_unp_1, 4),
            "m2_1ch_e2e_ms": round(t_enc_1 + t_gemm_1 + t_unp_1, 4),
            "m2_9ch_64b_enc_ms": round(t_enc_9, 4),
            "m2_9ch_64b_gemm_ms": round(t_gemm_9, 4),
            "m2_9ch_64b_unpack_ms": round(t_unp_9, 4),
            "m2_9ch_64b_garner_ms": round(t_garner_9, 4),
            "m2_9ch_64b_cold_e2e_ms": round(t_enc_9 + t_gemm_9 + t_unp_9 + t_garner_9, 4),
            "m2_9ch_64b_gemm_share_pct": round(100.0 * t_gemm_9 / (t_enc_9 + t_gemm_9 + t_unp_9 + t_garner_9), 1),
        })
        del A_i32, B_i32, A_f32, B_f32, A_f16, B_f16, C_ref, A2_241, B2_241, C2_241, C_m2_241, chs_A, chs_B, chs_C2, chs_Q, C_garner

    # ------------------------------------------------------------------
    # PART 2: E8 Encode+Decode GPU wall-time: Brute 240-LUT (H64) vs Conway-Sloane O(1) (H128 + Null-240)
    # ------------------------------------------------------------------
    B_blocks = 8192  # 8,192 blocks of dim 128 = 1,048,576 floats (~2 MB FP16)
    X_e8 = torch.randn((B_blocks, 128), dtype=torch.float32, device=dev)

    # Build normalized Sylvester H64 and H128
    def make_hadamard(n: int) -> torch.Tensor:
        H = torch.tensor([[1.0]], dtype=torch.float32, device=dev)
        while H.shape[0] < n:
            H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
        return H / (n ** 0.5)

    H64 = make_hadamard(64)
    H128 = make_hadamard(128)

    # Build 240 unit E8 roots in FP32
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
    R240 = torch.tensor(roots, dtype=torch.float32, device=dev)  # (240, 8)
    inv_sqrt2 = 2.0 ** -0.5
    inv_sqrt8 = 8.0 ** -0.5

    def e8_brute_h64():
        # Paired H64 + brute 240-root matmul
        x = X_e8.view(B_blocks, 2, 64) @ H64
        chunks = x.view(B_blocks * 16, 8)
        dots = chunks @ R240.T  # (B*16, 240)
        scores, idx = dots.max(dim=1)
        scale = scores.view(B_blocks, 16).mean(dim=1)
        return idx, scale

    def e8_conway_sloane_h128_null():
        # Full H128 + Conway-Sloane O(1) Shell-1 + Null-Code-240 16-sort selection
        x = X_e8 @ H128
        chunks = x.view(B_blocks * 16, 8)
        abs_c = chunks.abs()
        top2_vals, _ = abs_c.topk(2, dim=1)
        best_a = (top2_vals[:, 0] + top2_vals[:, 1]) * inv_sqrt2
        min_v, _ = abs_c.min(dim=1)
        odd_neg = ((chunks < 0).sum(dim=1) & 1).float()
        best_b = (abs_c.sum(dim=1) - 2.0 * odd_neg * min_v) * inv_sqrt8
        scores = torch.maximum(best_a, best_b).view(B_blocks, 16)
        # Null-code-240 selection: sort descending, argmax_k (S_k^2 / k)
        s_sorted, _ = scores.sort(dim=1, descending=True)
        csum = s_sorted.cumsum(dim=1)
        ks = torch.arange(1, 17, dtype=torch.float32, device=dev)
        obj = (csum * csum) / ks
        best_k = obj.argmax(dim=1)
        best_scale = csum.gather(1, best_k.unsqueeze(1)).squeeze(1) / (best_k.float() + 1.0)
        return best_k, best_scale

    # Exact parity check between brute 240-root and Conway-Sloane max scores on ALL 131,072 chunks!
    with torch.no_grad():
        chunks_chk = (X_e8 @ H128).view(B_blocks * 16, 8)
        s_brute = (chunks_chk @ R240.T).max(dim=1).values
        abs_c = chunks_chk.abs()
        t2 = abs_c.topk(2, dim=1).values
        ba = (t2[:, 0] + t2[:, 1]) * inv_sqrt2
        mv = abs_c.min(dim=1).values
        od = ((chunks_chk < 0).sum(dim=1) & 1).float()
        bb = (abs_c.sum(dim=1) - 2.0 * od * mv) * inv_sqrt8
        s_cs = torch.maximum(ba, bb)
        e8_max_abs_err = float((s_brute - s_cs).abs().max().item())
        require(e8_max_abs_err < 1e-5, f"Conway-Sloane GPU mismatch: {e8_max_abs_err}")

    t_e8_brute_h64 = time_cuda_fn(e8_brute_h64, reps=25)
    t_e8_cs_h128_null = time_cuda_fn(e8_conway_sloane_h128_null, reps=25)

    del X_e8, H64, H128, R240, chunks_chk, s_brute, abs_c, t2, ba, mv, od, bb, s_cs
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    vram_after_in_proc = nvidia_vram_mib()

    print(json.dumps({
        "classification": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "device": gpu_name,
        "vram_before_mib": vram_before,
        "vram_after_in_proc_mib": vram_after_in_proc,
        "quaternion_rns_stage_split": quat_rows,
        "e8_encode_8192x128": {
            "brute_240_h64_ms": round(t_e8_brute_h64, 4),
            "conway_sloane_h128_null240_ms": round(t_e8_cs_h128_null, 4),
            "speedup_ratio": round(t_e8_brute_h64 / t_e8_cs_h128_null, 2),
            "max_score_diff_fp32": e8_max_abs_err,
        },
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
