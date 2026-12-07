// SPDX-License-Identifier: Apache-2.0
// ============================================================================
// Track S180b (EXP-Q74d): Live RTX 3080 (sm_86) Pure C++20/CUDA Benchmark
//   - Zero Python / PyTorch inside the benchmark binary
//   - Direct inclusion of S180 kernels (silinative_a16_lora4_sm86.cu) and
//     S159 Monarch-2 + FWHT_256 x bent4 head (s159_monarch2_head_launcher_sm86.cu)
//   - KG-CU1: Live SECDED (2,048 codewords, 16/16 SEC healed, 3/3 DED caught),
//             G-ALIGN-3 FP32 vs FP64 parity (< 1e-5), G-ALIGN-2 Cayley-Woodbury
//             unit-norm preservation (10,000 random vectors + 4 corner cases)
//   - KG-CU2: Fused G-ALIGN-3 vs Unfused Two-Kernel Baseline (CUDA-Event &
//             CUDA-Graph AB/BA >= 500 trials/order) + G-ALIGN-2 vs Euclidean LoRA
//   - KG-CU3: Full HoloSphere-V5 6L Pure-C++20 Static-Arena CUDA Graph Decode
//             Throughput, Boot Latency (< 2 ms), Zero-Malloc Proof, 30 kHz PLC
//
// Compile (temp binary only; delete post-run so ELF = 0 in expedition/):
//   nvcc -O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings
//     -Xcompiler -Wall,-Wextra,-Werror s180b_silinative_bench.cu -o /tmp/s180b_bench
// ============================================================================

#include "../track-s180-silinative-holosphere-s1/silinative_a16_lora4_sm86.cu"
#include "../track-s159-holosphere-v4-15m-flagship/s159_monarch2_head_launcher_sm86.cu"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <malloc.h>
#include <string>
#include <vector>

namespace s180b_gpu {

// ----------------------------------------------------------------------------
// Helper Device Kernels (All 0 B stack, 0 B spill, <= 20,480 B SMEM)
// ----------------------------------------------------------------------------

// Multi-row (32 rows/CTA, 4 rows per half-warp) G-ALIGN-3 Fused A_16 + Rank-4 GEMV.
// Shares x_rot = 0.5*H_4(x) AND u = A_rot @ x_rot across 32 rows/CTA (4x fewer x/A reads).
__device__ __forceinline__ void eval_a16_row_secded(
    bool active_row,
    const uint64_t* row_u64,
    const __half* row_sc,
    int g_local,
    int g_glob,
    int tile_g32,
    const float4* smem_x_rot4,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    int lane,
    float& acc_bulk
) {
    bool valid_g = active_row && (g_local < tile_g32);
    uint64_t w0 = 0ULL, w1 = 0ULL;
    float sc = 0.0f;
    uint32_t syn0 = 0u, syn1 = 0u;
    if (valid_g) {
        w0 = __ldg(&row_u64[2 * g_glob + 0]);
        w1 = __ldg(&row_u64[2 * g_glob + 1]);
        sc = __half2float(__ldg(&row_sc[g_glob]));
        syn0 = silinative_sm86::a16_secded_lop3_popc_syndrome(w0);
        syn1 = silinative_sm86::a16_secded_lop3_popc_syndrome(w1);
    }
    uint32_t any = __ballot_sync(0xFFFFFFFFu, (syn0 | syn1) != 0u);
    if (__builtin_expect(any != 0u, 0)) {
        uint32_t l_sec = 0u, l_ded = 0u, diag = 0u;
        if (syn0 != 0u) {
            if (syn0 & 1u) {
                w0 ^= (1ULL << (((syn0 >> 1) & 15u) * 4u));
                l_sec = 1u;
                diag = syn0 & 0x1Fu;
            } else {
                l_ded = 1u;
                diag = (1u << 5) | (syn0 & 0x1Fu);
            }
        }
        if (syn1 != 0u) {
            if (syn1 & 1u) {
                w1 ^= (1ULL << (((syn1 >> 1) & 15u) * 4u));
                l_sec = 1u;
                if (diag == 0u) diag = (1u << 8) | (syn1 & 0x1Fu);
            } else {
                l_ded = 1u;
                diag = (1u << 8) | (1u << 5) | (syn1 & 0x1Fu);
            }
        }
        silinative_sm86::razor_canary_emit_sys(host_canary, l_sec, l_ded, diag, lane);
    }
    if (valid_g) {
        float dot32 = silinative_sm86::a16_nibble_dot16_xrot(w0, smem_x_rot4 + g_local * 8 + 0)
                    + silinative_sm86::a16_nibble_dot16_xrot(w1, smem_x_rot4 + g_local * 8 + 4);
        acc_bulk = fmaf(dot32, sc, acc_bulk);
    }
}

__device__ __forceinline__ void emit_fused_row_out(
    bool active_row,
    int row,
    int hlane,
    float acc_bulk,
    float4 uv,
    const float4* __restrict__ b_f4,
    float lora_alpha,
    float* __restrict__ y_out
) {
    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    if (active_row && hlane == 0) {
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

__global__ __launch_bounds__(128, 2)
void silinative_a16_h4_lora4_fp32_r32_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    const float4* __restrict__ a_rot_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    float lora_alpha,
    int out_dim,
    int in_dim
) {
    __shared__ float4 smem_x_rot4[silinative_sm86::TILE_K_F4]; // 4,096 B
    __shared__ float4 smem_u_warp[4];                          // 64 B
    __shared__ float4 smem_u;                                  // 16 B

    const int tid       = threadIdx.x;
    const int warp_id   = tid >> 5;
    const int lane      = tid & 31;
    const int hw_in_cta = tid >> 4;
    const int hlane     = tid & 15;

    const int base_row = blockIdx.x * 32 + hw_in_cta * 4;
    const int row0 = base_row + 0;
    const int row1 = base_row + 1;
    const int row2 = base_row + 2;
    const int row3 = base_row + 3;
    const bool act0 = (row0 < out_dim);
    const bool act1 = (row1 < out_dim);
    const bool act2 = (row2 < out_dim);
    const bool act3 = (row3 < out_dim);

    const int n_grp32 = in_dim >> 5;
    const int64_t stride_u64 = int64_t(n_grp32) * 2;
    const uint64_t* ru0 = act0 ? (w_packed_u64 + int64_t(row0) * stride_u64) : nullptr;
    const uint64_t* ru1 = act1 ? (w_packed_u64 + int64_t(row1) * stride_u64) : nullptr;
    const uint64_t* ru2 = act2 ? (w_packed_u64 + int64_t(row2) * stride_u64) : nullptr;
    const uint64_t* ru3 = act3 ? (w_packed_u64 + int64_t(row3) * stride_u64) : nullptr;
    const __half* rs0 = act0 ? (w_scales_f16 + int64_t(row0) * int64_t(n_grp32)) : nullptr;
    const __half* rs1 = act1 ? (w_scales_f16 + int64_t(row1) * int64_t(n_grp32)) : nullptr;
    const __half* rs2 = act2 ? (w_scales_f16 + int64_t(row2) * int64_t(n_grp32)) : nullptr;
    const __half* rs3 = act3 ? (w_scales_f16 + int64_t(row3) * int64_t(n_grp32)) : nullptr;

    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);
    const int in_f4 = in_dim >> 2;

    float acc0 = 0.0f, acc1 = 0.0f, acc2 = 0.0f, acc3 = 0.0f;
    float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;

    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += silinative_sm86::TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < silinative_sm86::TILE_K) ? rem_elems : silinative_sm86::TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        for (int i = tid; i < tile_f4; i += 128) {
            float4 xv = __ldg(&x_g4[tile_base_f4 + i]);
            float s01 = xv.x + xv.y;
            float d01 = xv.x - xv.y;
            float s23 = xv.z + xv.w;
            float d23 = xv.z - xv.w;
            smem_x_rot4[i] = make_float4(
                0.5f * (s01 + s23),
                0.5f * (d01 + d23),
                0.5f * (s01 - s23),
                0.5f * (d01 - d23)
            );
        }
        __syncthreads();

        for (int i = tid; i < tile_f4; i += 128) {
            float4 xr = smem_x_rot4[i];
            int k4 = tile_base_f4 + i;
            float4 a0 = __ldg(&a_rot_f4[0 * in_f4 + k4]);
            float4 a1 = __ldg(&a_rot_f4[1 * in_f4 + k4]);
            float4 a2 = __ldg(&a_rot_f4[2 * in_f4 + k4]);
            float4 a3 = __ldg(&a_rot_f4[3 * in_f4 + k4]);
            u0 = fmaf(a0.x, xr.x, fmaf(a0.y, xr.y, fmaf(a0.z, xr.z, fmaf(a0.w, xr.w, u0))));
            u1 = fmaf(a1.x, xr.x, fmaf(a1.y, xr.y, fmaf(a1.z, xr.z, fmaf(a1.w, xr.w, u1))));
            u2 = fmaf(a2.x, xr.x, fmaf(a2.y, xr.y, fmaf(a2.z, xr.z, fmaf(a2.w, xr.w, u2))));
            u3 = fmaf(a3.x, xr.x, fmaf(a3.y, xr.y, fmaf(a3.z, xr.z, fmaf(a3.w, xr.w, u3))));
        }

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded(act0, ru0, rs0, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc0);
            eval_a16_row_secded(act1, ru1, rs1, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc1);
            eval_a16_row_secded(act2, ru2, rs2, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc2);
            eval_a16_row_secded(act3, ru3, rs3, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc3);
        }
        __syncthreads();
    }

    u0 = silinative_sm86::warp_sum_32(u0);
    u1 = silinative_sm86::warp_sum_32(u1);
    u2 = silinative_sm86::warp_sum_32(u2);
    u3 = silinative_sm86::warp_sum_32(u3);
    if (lane == 0) {
        smem_u_warp[warp_id] = make_float4(u0, u1, u2, u3);
    }
    __syncthreads();

    if (tid == 0) {
        float4 s0 = smem_u_warp[0], s1 = smem_u_warp[1], s2 = smem_u_warp[2], s3 = smem_u_warp[3];
        smem_u = make_float4(
            s0.x + s1.x + s2.x + s3.x,
            s0.y + s1.y + s2.y + s3.y,
            s0.z + s1.z + s2.z + s3.z,
            s0.w + s1.w + s2.w + s3.w
        );
    }
    __syncthreads();

    float4 uv = smem_u;
    emit_fused_row_out(act0, row0, hlane, acc0, uv, b_f4, lora_alpha, y_out);
    emit_fused_row_out(act1, row1, hlane, acc1, uv, b_f4, lora_alpha, y_out);
    emit_fused_row_out(act2, row2, hlane, acc2, uv, b_f4, lora_alpha, y_out);
    emit_fused_row_out(act3, row3, hlane, acc3, uv, b_f4, lora_alpha, y_out);
}

// Unfused Baseline Kernel 1: Separate A_16 Block-H4 GEMV (8 rows/CTA, exact S180 bulk layout)
__global__ __launch_bounds__(128, 4)
void unfused_a16_h4_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    float* __restrict__ y_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    int out_dim,
    int in_dim
) {
    __shared__ float4 smem_x_rot4[silinative_sm86::TILE_K_F4]; // 4,096 B

    const int tid        = threadIdx.x;
    const int lane       = tid & 31;
    const int hw_in_cta  = tid >> 4;
    const int hlane      = tid & 15;
    const int row        = blockIdx.x * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const uint64_t* row_u64 = active_row ? (w_packed_u64 + int64_t(row) * int64_t(n_grp32_total * 2)) : nullptr;
    const __half*   row_sc  = active_row ? (w_scales_f16 + int64_t(row) * int64_t(n_grp32_total)) : nullptr;
    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);

    float acc_bulk = 0.0f;

    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += silinative_sm86::TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < silinative_sm86::TILE_K) ? rem_elems : silinative_sm86::TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        for (int i = tid; i < tile_f4; i += 128) {
            float4 xv = __ldg(&x_g4[tile_base_f4 + i]);
            float s01 = xv.x + xv.y;
            float d01 = xv.x - xv.y;
            float s23 = xv.z + xv.w;
            float d23 = xv.z - xv.w;
            smem_x_rot4[i] = make_float4(
                0.5f * (s01 + s23),
                0.5f * (d01 + d23),
                0.5f * (s01 - s23),
                0.5f * (d01 - d23)
            );
        }
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded(active_row, row_u64, row_sc, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc_bulk);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    if (active_row && hlane == 0) {
        y_out[row] = acc_bulk;
    }
}

// Unfused Baseline Kernel 1b (Matched 32-row/CTA A_16 Block-H4 GEMV for apples-to-apples vs r32)
__global__ __launch_bounds__(128, 2)
void unfused_a16_h4_r32_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    float* __restrict__ y_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    int out_dim,
    int in_dim
) {
    __shared__ float4 smem_x_rot4[silinative_sm86::TILE_K_F4];

    const int tid       = threadIdx.x;
    const int lane      = tid & 31;
    const int hw_in_cta = tid >> 4;
    const int hlane     = tid & 15;

    const int base_row = blockIdx.x * 32 + hw_in_cta * 4;
    const int row0 = base_row + 0, row1 = base_row + 1, row2 = base_row + 2, row3 = base_row + 3;
    const bool act0 = (row0 < out_dim), act1 = (row1 < out_dim), act2 = (row2 < out_dim), act3 = (row3 < out_dim);

    const int n_grp32 = in_dim >> 5;
    const int64_t stride_u64 = int64_t(n_grp32) * 2;
    const uint64_t* ru0 = act0 ? (w_packed_u64 + int64_t(row0) * stride_u64) : nullptr;
    const uint64_t* ru1 = act1 ? (w_packed_u64 + int64_t(row1) * stride_u64) : nullptr;
    const uint64_t* ru2 = act2 ? (w_packed_u64 + int64_t(row2) * stride_u64) : nullptr;
    const uint64_t* ru3 = act3 ? (w_packed_u64 + int64_t(row3) * stride_u64) : nullptr;
    const __half* rs0 = act0 ? (w_scales_f16 + int64_t(row0) * int64_t(n_grp32)) : nullptr;
    const __half* rs1 = act1 ? (w_scales_f16 + int64_t(row1) * int64_t(n_grp32)) : nullptr;
    const __half* rs2 = act2 ? (w_scales_f16 + int64_t(row2) * int64_t(n_grp32)) : nullptr;
    const __half* rs3 = act3 ? (w_scales_f16 + int64_t(row3) * int64_t(n_grp32)) : nullptr;

    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);
    float acc0 = 0.0f, acc1 = 0.0f, acc2 = 0.0f, acc3 = 0.0f;

    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += silinative_sm86::TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < silinative_sm86::TILE_K) ? rem_elems : silinative_sm86::TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        for (int i = tid; i < tile_f4; i += 128) {
            float4 xv = __ldg(&x_g4[tile_base_f4 + i]);
            float s01 = xv.x + xv.y;
            float d01 = xv.x - xv.y;
            float s23 = xv.z + xv.w;
            float d23 = xv.z - xv.w;
            smem_x_rot4[i] = make_float4(
                0.5f * (s01 + s23),
                0.5f * (d01 + d23),
                0.5f * (s01 - s23),
                0.5f * (d01 - d23)
            );
        }
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded(act0, ru0, rs0, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc0);
            eval_a16_row_secded(act1, ru1, rs1, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc1);
            eval_a16_row_secded(act2, ru2, rs2, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc2);
            eval_a16_row_secded(act3, ru3, rs3, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc3);
        }
        __syncthreads();
    }

    auto write_bulk = [&](bool act, int row, float acc) {
        #pragma unroll
        for (int mask = 8; mask >= 1; mask >>= 1) {
            acc += __shfl_xor_sync(0xFFFFFFFFu, acc, mask);
        }
        if (act && hlane == 0) {
            y_out[row] = acc;
        }
    };
    write_bulk(act0, row0, acc0);
    write_bulk(act1, row1, acc1);
    write_bulk(act2, row2, acc2);
    write_bulk(act3, row3, acc3);
}

// Unfused Baseline Kernel 2: Separate Rank-4 LoRA Kernel (128 rows/CTA, strong two-kernel baseline)
__global__ __launch_bounds__(128, 4)
void unfused_lora4_add_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_orig_f4, // [4, in_dim / 4]
    const float4* __restrict__ b_f4,      // [out_dim]
    float* __restrict__ y_out,
    float lora_alpha,
    int out_dim,
    int in_dim
) {
    __shared__ float4 smem_u_warp[4];
    __shared__ float4 smem_u;

    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    const int in_f4 = in_dim >> 2;
    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);

    float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;
    for (int i = tid; i < in_f4; i += 128) {
        float4 xv = __ldg(&x_g4[i]);
        float4 a0 = __ldg(&a_orig_f4[0 * in_f4 + i]);
        float4 a1 = __ldg(&a_orig_f4[1 * in_f4 + i]);
        float4 a2 = __ldg(&a_orig_f4[2 * in_f4 + i]);
        float4 a3 = __ldg(&a_orig_f4[3 * in_f4 + i]);
        u0 = fmaf(a0.x, xv.x, fmaf(a0.y, xv.y, fmaf(a0.z, xv.z, fmaf(a0.w, xv.w, u0))));
        u1 = fmaf(a1.x, xv.x, fmaf(a1.y, xv.y, fmaf(a1.z, xv.z, fmaf(a1.w, xv.w, u1))));
        u2 = fmaf(a2.x, xv.x, fmaf(a2.y, xv.y, fmaf(a2.z, xv.z, fmaf(a2.w, xv.w, u2))));
        u3 = fmaf(a3.x, xv.x, fmaf(a3.y, xv.y, fmaf(a3.z, xv.z, fmaf(a3.w, xv.w, u3))));
    }

    u0 = silinative_sm86::warp_sum_32(u0);
    u1 = silinative_sm86::warp_sum_32(u1);
    u2 = silinative_sm86::warp_sum_32(u2);
    u3 = silinative_sm86::warp_sum_32(u3);
    if (lane == 0) {
        smem_u_warp[warp_id] = make_float4(u0, u1, u2, u3);
    }
    __syncthreads();

    if (tid == 0) {
        float4 s0 = smem_u_warp[0], s1 = smem_u_warp[1], s2 = smem_u_warp[2], s3 = smem_u_warp[3];
        smem_u = make_float4(
            s0.x + s1.x + s2.x + s3.x,
            s0.y + s1.y + s2.y + s3.y,
            s0.z + s1.z + s2.z + s3.z,
            s0.w + s1.w + s2.w + s3.w
        );
    }
    __syncthreads();

    const int row = blockIdx.x * 128 + tid;
    if (row < out_dim) {
        float4 uv = smem_u;
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, y_out[row]);
    }
}

// Euclidean Additive LoRA Kernel (Matched <<<1, 256>>> layout for G-ALIGN-2 overhead comparison)
__global__ __launch_bounds__(256, 2)
void euclidean_lora_r4_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_f4, // [d_model] float4s: A[i, 0..3]
    const float4* __restrict__ b_f4, // [d_model] float4s: B[i, 0..3]
    float* __restrict__ y_out,
    float alpha_scale,
    int d_model
) {
    __shared__ float4 smem_u_warp[8]; // 128 B
    __shared__ float4 smem_u;         // 16 B

    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;

    float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;
    for (int i = tid; i < d_model; i += 256) {
        float xi = __ldg(&x_in[i]);
        float4 av = __ldg(&a_f4[i]);
        u0 = fmaf(av.x, xi, u0);
        u1 = fmaf(av.y, xi, u1);
        u2 = fmaf(av.z, xi, u2);
        u3 = fmaf(av.w, xi, u3);
    }
    u0 = silinative_sm86::warp_sum_32(u0);
    u1 = silinative_sm86::warp_sum_32(u1);
    u2 = silinative_sm86::warp_sum_32(u2);
    u3 = silinative_sm86::warp_sum_32(u3);
    if (lane == 0) {
        smem_u_warp[warp_id] = make_float4(u0, u1, u2, u3);
    }
    __syncthreads();

    if (tid == 0) {
        float4 s = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
        #pragma unroll
        for (int w = 0; w < 8; ++w) {
            float4 sw = smem_u_warp[w];
            s.x += sw.x;
            s.y += sw.y;
            s.z += sw.z;
            s.w += sw.w;
        }
        smem_u = s;
    }
    __syncthreads();

    float4 uv = smem_u;
    for (int i = tid; i < d_model; i += 256) {
        float4 bv = __ldg(&b_f4[i]);
        float delta = alpha_scale * fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[i] = x_in[i] + delta;
    }
}

// ----------------------------------------------------------------------------
// HoloSphere-V5 6L Glue Kernels (All 0 B stack, 0 B spills)
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(512, 1)
void silinative_vring_step_sm86(
    const float* __restrict__ x_in,
    const float* __restrict__ q_raw,
    const float* __restrict__ k_raw,
    float* __restrict__ ctrl_io,
    float* __restrict__ k_ring_l,
    float* __restrict__ v_ring_l,
    float* __restrict__ y_mem_out,
    const int32_t* __restrict__ conv_pos_ptr,
    int n_heads
) {
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    if (warp_id >= n_heads) return;

    const float qi_raw = q_raw[tid];
    const float ki_raw = k_raw[tid];
    const float q_inv = rsqrtf(silinative_sm86::warp_sum_32(qi_raw * qi_raw) + 1.0e-12f);
    const float k_inv = rsqrtf(silinative_sm86::warp_sum_32(ki_raw * ki_raw) + 1.0e-12f);
    const float q_i = qi_raw * q_inv;
    const float k_i = ki_raw * k_inv;

    const float c0 = 1.0f / (1.0f + __expf(-ctrl_io[warp_id * 3 + 0]));
    const float c1 = 1.0f / (1.0f + __expf(-ctrl_io[warp_id * 3 + 1]));
    const float c2 = 1.0f / (1.0f + __expf(-ctrl_io[warp_id * 3 + 2]));

    const int t_pos = conv_pos_ptr[0] - 1;
    const int t_eff = (t_pos >= 0) ? t_pos : 0;
    const int slot = (t_eff >> 5) & 7;
    const int base = warp_id * 256;
    const float x_i = x_in[tid];

    if (t_eff == 0 || (t_eff & 31) == 0) {
        k_ring_l[base + slot * 32 + lane] = k_i;
        float prev_v = (t_eff == 0) ? x_i : v_ring_l[base + slot * 32 + lane];
        float gw = c0 * c1;
        float vn = fmaf(1.0f - gw, prev_v, gw * x_i);
        float vn_inv = rsqrtf(silinative_sm86::warp_sum_32(vn * vn) + 1.0e-12f);
        v_ring_l[base + slot * 32 + lane] = vn * vn_inv;
    }

    int n_val = (t_eff >> 5) + 1;
    if (n_val > 8) n_val = 8;

    int best_m = 0;
    float best_sc = -1.0e30f;
    #pragma unroll
    for (int m = 0; m < 8; ++m) {
        if (m < n_val) {
            float sc = silinative_sm86::warp_sum_32(q_i * k_ring_l[base + m * 32 + lane]) * 0.17677669529663688f;
            if (sc > best_sc) {
                best_sc = sc;
                best_m = m;
            }
        }
    }
    y_mem_out[tid] = v_ring_l[base + best_m * 32 + lane];
    if (lane == 0) {
        ctrl_io[warp_id] = c2;
    }
}

__global__ __launch_bounds__(512, 1)
void silinative_vring_mix_sm86(
    const float* __restrict__ x_in,
    const float* __restrict__ mproj_in,
    const float* __restrict__ rgate_in,
    float alpha_ring,
    float* __restrict__ hgen_out,
    int d_model
) {
    __shared__ float smem_sq[16];
    const int tid = threadIdx.x;
    if (tid >= d_model) return;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;

    float mf = mproj_in[tid] * rgate_in[warp_id];
    float mf_sq = 0.0f;
    float w_mf = silinative_sm86::warp_sum_32(mf * mf);
    if (lane == 0) smem_sq[warp_id] = w_mf;
    __syncthreads();
    if (warp_id == 0) {
        float v = (lane < (d_model >> 5)) ? smem_sq[lane] : 0.0f;
        mf_sq = silinative_sm86::warp_sum_32(v);
        if (lane == 0) smem_sq[0] = rsqrtf(mf_sq + 1.0e-12f);
    }
    __syncthreads();

    float mf_u = mf * smem_sq[0];
    float ga = fabsf(alpha_ring);
    if (ga > 0.95f) ga = 0.95f;
    float hg = fmaf(1.0f - ga, x_in[tid], ga * mf_u);

    float w_hg = silinative_sm86::warp_sum_32(hg * hg);
    if (lane == 0) smem_sq[warp_id] = w_hg;
    __syncthreads();
    if (warp_id == 0) {
        float v = (lane < (d_model >> 5)) ? smem_sq[lane] : 0.0f;
        float hg_sq = silinative_sm86::warp_sum_32(v);
        if (lane == 0) smem_sq[0] = rsqrtf(hg_sq + 1.0e-12f);
    }
    __syncthreads();
    hgen_out[tid] = hg * smem_sq[0];
}

__global__ __launch_bounds__(512, 1)
void silinative_sphere_resid_sm86(
    const float* __restrict__ x_base,
    const float* __restrict__ delta_raw,
    float alpha_res,
    float* __restrict__ x_out,
    int d_model
) {
    __shared__ float smem_sq[16];
    const int tid = threadIdx.x;
    if (tid >= d_model) return;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;

    float dr = delta_raw[tid];
    float w_dr = silinative_sm86::warp_sum_32(dr * dr);
    if (lane == 0) smem_sq[warp_id] = w_dr;
    __syncthreads();
    if (warp_id == 0) {
        float v = (lane < (d_model >> 5)) ? smem_sq[lane] : 0.0f;
        float tot = silinative_sm86::warp_sum_32(v);
        if (lane == 0) smem_sq[0] = rsqrtf(tot + 1.0e-12f);
    }
    __syncthreads();

    float du = dr * smem_sq[0];
    float xb = x_base[tid];
    float xr = fmaf(fabsf(alpha_res), du - xb, xb);

    float w_xr = silinative_sm86::warp_sum_32(xr * xr);
    if (lane == 0) smem_sq[warp_id] = w_xr;
    __syncthreads();
    if (warp_id == 0) {
        float v = (lane < (d_model >> 5)) ? smem_sq[lane] : 0.0f;
        float tot = silinative_sm86::warp_sum_32(v);
        if (lane == 0) smem_sq[0] = rsqrtf(tot + 1.0e-12f);
    }
    __syncthreads();
    x_out[tid] = xr * smem_sq[0];
}

__global__ __launch_bounds__(256, 4)
void silinative_swiglu_mul_sm86(
    float* __restrict__ gate_io,
    const float* __restrict__ up_in,
    int d_ff
) {
    int idx = blockIdx.x * 256 + threadIdx.x;
    if (idx < d_ff) {
        float g = gate_io[idx];
        float s = g / (1.0f + __expf(-g));
        gate_io[idx] = s * up_in[idx];
    }
}

__global__ __launch_bounds__(256, 1)
void silinative_argmax_256_sm86(
    const float* __restrict__ logits,
    int32_t* __restrict__ tok_out,
    float* __restrict__ score_out
) {
    __shared__ float smem_val[8];
    __shared__ int32_t smem_idx[8];
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;

    float v = logits[tid];
    int idx = tid;
    #pragma unroll
    for (int mask = 16; mask >= 1; mask >>= 1) {
        float ov = __shfl_xor_sync(0xFFFFFFFFu, v, mask);
        int oidx = __shfl_xor_sync(0xFFFFFFFFu, idx, mask);
        if (ov > v || (ov == v && oidx < idx)) {
            v = ov;
            idx = oidx;
        }
    }
    if (lane == 0) {
        smem_val[warp_id] = v;
        smem_idx[warp_id] = idx;
    }
    __syncthreads();
    if (tid == 0) {
        float bv = smem_val[0];
        int bi = smem_idx[0];
        #pragma unroll
        for (int w = 1; w < 8; ++w) {
            if (smem_val[w] > bv || (smem_val[w] == bv && smem_idx[w] < bi)) {
                bv = smem_val[w];
                bi = smem_idx[w];
            }
        }
        tok_out[0] = bi;
        score_out[0] = bv;
    }
}

// ----------------------------------------------------------------------------
// Host PRNG, [16, 11, 4] Encoder, H_4 Helpers, and CUDA Utilities
// ----------------------------------------------------------------------------

#define CUDA_RC_OK(rc_expr) do { int rc_ = (rc_expr); if (rc_ != 0) { std::fprintf(stderr, "CUDA rc=%d at %s:%d\n", rc_, __FILE__, __LINE__); std::exit(1); } } while (0)

#define CUDA_OK(call)                                                                           \
    do {                                                                                        \
        cudaError_t err_ = (call);                                                              \
        if (err_ != cudaSuccess) {                                                              \
            std::fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,               \
                         cudaGetErrorString(err_));                                             \
            std::exit(1);                                                                       \
        }                                                                                       \
    } while (0)

struct SplitMix64 {
    uint64_t s;
    explicit SplitMix64(uint64_t seed) : s(seed) {}
    uint64_t next_u64() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    float next_sym_f32() {
        uint64_t r = next_u64() >> 40;
        return (static_cast<float>(r) * (1.0f / 8388608.0f)) - 1.0f;
    }
    double next_sym_f64() {
        uint64_t r = next_u64() >> 11;
        return (static_cast<double>(r) * (1.0 / 4503599627370496.0)) - 1.0;
    }
};

static uint32_t a16_encode_data11(uint32_t data11) {
    static constexpr int kDataPos[11] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    static constexpr uint32_t kMasks[4] = {0xAAAAu, 0xCCCCu, 0xF0F0u, 0xFF00u};
    static constexpr uint32_t kPbits[4] = {1u, 2u, 4u, 8u};
    uint32_t odd16 = 0u;
    for (int i = 0; i < 11; ++i) {
        if ((data11 >> i) & 1u) {
            odd16 |= (1u << kDataPos[i]);
        }
    }
    for (int p = 0; p < 4; ++p) {
        if ((__builtin_popcount(odd16 & kMasks[p]) & 1) != 0) {
            odd16 |= (1u << kPbits[p]);
        }
    }
    if ((__builtin_popcount(odd16) & 1) != 0) {
        odd16 |= 1u;
    }
    return odd16;
}

static uint64_t pack_a16_codeword(uint32_t data11, SplitMix64& rng, int8_t out_nibs[16]) {
    uint32_t odd16 = a16_encode_data11(data11 & 0x7FFu);
    uint64_t w64 = 0ULL;
    for (int j = 0; j < 16; ++j) {
        int lsb = static_cast<int>((odd16 >> j) & 1u);
        int k = static_cast<int>(rng.next_u64() % 7ULL) - 3; // in [-3, 3]
        int v = 2 * k + lsb;
        if (v < -7) v += 2;
        if (v > 7) v -= 2;
        out_nibs[j] = static_cast<int8_t>(v);
        w64 |= (uint64_t(uint32_t(v) & 0xFu) << (4 * j));
    }
    return w64;
}

static void h4_apply_f64(const double in[4], double out[4]) {
    const double s01 = in[0] + in[1];
    const double d01 = in[0] - in[1];
    const double s23 = in[2] + in[3];
    const double d23 = in[2] - in[3];
    out[0] = 0.5 * (s01 + s23);
    out[1] = 0.5 * (d01 + d23);
    out[2] = 0.5 * (s01 - s23);
    out[3] = 0.5 * (d01 - d23);
}

static void h4_apply_f32_row(const std::vector<float>& in, std::vector<float>& out, int n) {
    out.resize(static_cast<size_t>(n));
    for (int i = 0; i < n; i += 4) {
        double v[4] = {in[size_t(i + 0)], in[size_t(i + 1)], in[size_t(i + 2)], in[size_t(i + 3)]};
        double o[4];
        h4_apply_f64(v, o);
        out[size_t(i + 0)] = static_cast<float>(o[0]);
        out[size_t(i + 1)] = static_cast<float>(o[1]);
        out[size_t(i + 2)] = static_cast<float>(o[2]);
        out[size_t(i + 3)] = static_cast<float>(o[3]);
    }
}

static void unpack_a16_nibs_host(uint64_t w64, int8_t out_nibs[16]) {
    for (int j = 0; j < 16; ++j) {
        int32_t u = static_cast<int32_t>((w64 >> (4 * j)) & 0xFu);
        out_nibs[j] = static_cast<int8_t>((u << 28) >> 28);
    }
}

static void compute_a16_lora4_fp64_ref(
    int out_dim,
    int in_dim,
    const std::vector<float>& x,
    const std::vector<uint64_t>& w_u64,
    const std::vector<__half>& w_sc,
    const std::vector<float>& a_orig, // [4, in_dim]
    const std::vector<float>& b_mat,  // [out_dim, 4]
    float lora_alpha,
    std::vector<double>& y_ref
) {
    y_ref.assign(size_t(out_dim), 0.0);
    double u[4] = {0.0, 0.0, 0.0, 0.0};
    for (int r = 0; r < 4; ++r) {
        double acc = 0.0;
        for (int k = 0; k < in_dim; ++k) {
            acc += static_cast<double>(a_orig[size_t(r) * size_t(in_dim) + size_t(k)]) * static_cast<double>(x[size_t(k)]);
        }
        u[r] = acc;
    }
    const int n_grp32 = in_dim >> 5;
    for (int row = 0; row < out_dim; ++row) {
        double bulk = 0.0;
        for (int g = 0; g < n_grp32; ++g) {
            double sc = static_cast<double>(__half2float(w_sc[size_t(row) * size_t(n_grp32) + size_t(g)]));
            for (int half = 0; half < 2; ++half) {
                int8_t nibs[16];
                unpack_a16_nibs_host(w_u64[size_t(row) * size_t(n_grp32 * 2) + size_t(g * 2 + half)], nibs);
                for (int b4 = 0; b4 < 4; ++b4) {
                    double qv[4] = {
                        static_cast<double>(nibs[b4 * 4 + 0]),
                        static_cast<double>(nibs[b4 * 4 + 1]),
                        static_cast<double>(nibs[b4 * 4 + 2]),
                        static_cast<double>(nibs[b4 * 4 + 3])
                    };
                    double wv[4];
                    h4_apply_f64(qv, wv);
                    int k_base = g * 32 + half * 16 + b4 * 4;
                    for (int t = 0; t < 4; ++t) {
                        bulk += sc * wv[t] * static_cast<double>(x[size_t(k_base + t)]);
                    }
                }
            }
        }
        double tan = 0.0;
        for (int r = 0; r < 4; ++r) {
            tan += static_cast<double>(b_mat[size_t(row) * 4u + size_t(r)]) * u[r];
        }
        y_ref[size_t(row)] = bulk + static_cast<double>(lora_alpha) * tan;
    }
}

static bool solve_8x8_fp64(double aug[8][9], double x_sol[8]) {
    for (int col = 0; col < 8; ++col) {
        int piv = col;
        double best = std::fabs(aug[col][col]);
        for (int r = col + 1; r < 8; ++r) {
            double cand = std::fabs(aug[r][col]);
            if (cand > best) {
                best = cand;
                piv = r;
            }
        }
        if (best < 1.0e-14) return false;
        if (piv != col) {
            for (int c = 0; c < 9; ++c) {
                std::swap(aug[col][c], aug[piv][c]);
            }
        }
        double inv = 1.0 / aug[col][col];
        for (int c = col; c < 9; ++c) {
            aug[col][c] *= inv;
        }
        for (int r = 0; r < 8; ++r) {
            if (r != col) {
                double f = aug[r][col];
                for (int c = col; c < 9; ++c) {
                    aug[r][c] -= f * aug[col][c];
                }
            }
        }
    }
    for (int r = 0; r < 8; ++r) x_sol[r] = aug[r][8];
    return true;
}

static void compute_woodbury_fp64_ref(
    int d_model,
    const std::vector<float>& x,
    const std::vector<float>& a_colmajor4, // [d_model, 4]
    const std::vector<float>& b_colmajor4, // [d_model, 4]
    float alpha_scale,
    std::vector<double>& y_ref
) {
    double aug[8][9];
    std::memset(aug, 0, sizeof(aug));
    for (int r = 0; r < 8; ++r) aug[r][r] = 1.0;

    for (int i = 0; i < d_model; ++i) {
        double v[8], u[8];
        for (int k = 0; k < 4; ++k) {
            double av = static_cast<double>(a_colmajor4[size_t(i) * 4u + size_t(k)]);
            double bv = static_cast<double>(b_colmajor4[size_t(i) * 4u + size_t(k)]);
            v[k] = av;
            v[4 + k] = bv;
            u[k] = bv;
            u[4 + k] = -av;
        }
        double xi = static_cast<double>(x[size_t(i)]);
        double half_s = 0.5 * static_cast<double>(alpha_scale);
        for (int r = 0; r < 8; ++r) {
            for (int c = 0; c < 8; ++c) {
                aug[r][c] -= half_s * v[r] * u[c];
            }
            aug[r][8] += v[r] * xi;
        }
    }
    double c_sol[8];
    if (!solve_8x8_fp64(aug, c_sol)) {
        std::fprintf(stderr, "FP64 Woodbury solver failed unexpectedly!\n");
        std::exit(1);
    }
    y_ref.resize(static_cast<size_t>(d_model));
    for (int i = 0; i < d_model; ++i) {
        double delta = 0.0;
        for (int k = 0; k < 4; ++k) {
            double av = static_cast<double>(a_colmajor4[size_t(i) * 4u + size_t(k)]);
            double bv = static_cast<double>(b_colmajor4[size_t(i) * 4u + size_t(k)]);
            delta += bv * c_sol[k] - av * c_sol[4 + k];
        }
        y_ref[size_t(i)] = static_cast<double>(x[size_t(i)]) + static_cast<double>(alpha_scale) * delta;
    }
}

static double median_of(std::vector<double> vals) {
    if (vals.empty()) return 0.0;
    std::sort(vals.begin(), vals.end());
    size_t n = vals.size();
    if ((n & 1u) == 1u) return vals[n / 2u];
    return 0.5 * (vals[n / 2u - 1u] + vals[n / 2u]);
}

static double p95_of(std::vector<double> vals) {
    if (vals.empty()) return 0.0;
    std::sort(vals.begin(), vals.end());
    size_t idx = (95u * (vals.size() - 1u)) / 100u;
    return vals[idx];
}

// ----------------------------------------------------------------------------
// Helper Struct for Linear Weights on Device
// ----------------------------------------------------------------------------

struct DeviceA16LoRA4 {
    int out_dim = 0;
    int in_dim = 0;
    float lora_alpha = 0.25f;
    uint64_t* d_w_u64 = nullptr;
    __half* d_w_sc = nullptr;
    float4* d_a_rot = nullptr;
    float4* d_a_orig = nullptr;
    float4* d_b = nullptr;

    std::vector<uint64_t> h_w_u64;
    std::vector<__half> h_w_sc;
    std::vector<float> h_a_orig; // [4, in_dim]
    std::vector<float> h_a_rot;  // [4, in_dim]
    std::vector<float> h_b;      // [out_dim, 4]

    void init_random(int m, int k, float alpha, SplitMix64& rng, bool cycle_all_codewords = false) {
        out_dim = m;
        in_dim = k;
        lora_alpha = alpha;
        const int n_grp32 = k >> 5;
        const int n_blk16 = n_grp32 * 2;
        h_w_u64.resize(size_t(m) * size_t(n_blk16));
        h_w_sc.resize(size_t(m) * size_t(n_grp32));
        uint32_t cw_idx = 0u;
        for (int r = 0; r < m; ++r) {
            for (int g = 0; g < n_grp32; ++g) {
                float sc_f = 0.04f + 0.03f * std::fabs(rng.next_sym_f32());
                h_w_sc[size_t(r) * size_t(n_grp32) + size_t(g)] = __float2half(sc_f);
                for (int h = 0; h < 2; ++h) {
                    int8_t nibs[16];
                    uint32_t code = cycle_all_codewords ? (cw_idx++ & 0x7FFu) : static_cast<uint32_t>(rng.next_u64() & 0x7FFu);
                    h_w_u64[size_t(r) * size_t(n_blk16) + size_t(g * 2 + h)] = pack_a16_codeword(code, rng, nibs);
                }
            }
        }
        h_a_orig.resize(size_t(4) * size_t(k));
        h_a_rot.resize(size_t(4) * size_t(k));
        for (int r = 0; r < 4; ++r) {
            std::vector<float> row_in(static_cast<size_t>(k)), row_rot;
            for (int c = 0; c < k; ++c) {
                row_in[size_t(c)] = 0.05f * rng.next_sym_f32();
                h_a_orig[size_t(r) * size_t(k) + size_t(c)] = row_in[size_t(c)];
            }
            h4_apply_f32_row(row_in, row_rot, k);
            for (int c = 0; c < k; ++c) {
                h_a_rot[size_t(r) * size_t(k) + size_t(c)] = row_rot[size_t(c)];
            }
        }
        h_b.resize(size_t(m) * 4u);
        for (size_t i = 0; i < h_b.size(); ++i) {
            h_b[i] = 0.05f * rng.next_sym_f32();
        }
    }

    void upload() {
        CUDA_OK(cudaMalloc(&d_w_u64, h_w_u64.size() * sizeof(uint64_t)));
        CUDA_OK(cudaMalloc(&d_w_sc, h_w_sc.size() * sizeof(__half)));
        CUDA_OK(cudaMalloc(&d_a_rot, h_a_rot.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_a_orig, h_a_orig.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_b, h_b.size() * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_w_u64, h_w_u64.data(), h_w_u64.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_w_sc, h_w_sc.data(), h_w_sc.size() * sizeof(__half), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_a_rot, h_a_rot.data(), h_a_rot.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_a_orig, h_a_orig.data(), h_a_orig.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_b, h_b.data(), h_b.size() * sizeof(float), cudaMemcpyHostToDevice));
    }

    void free_dev() {
        if (d_w_u64) cudaFree(d_w_u64);
        if (d_w_sc) cudaFree(d_w_sc);
        if (d_a_rot) cudaFree(d_a_rot);
        if (d_a_orig) cudaFree(d_a_orig);
        if (d_b) cudaFree(d_b);
        d_w_u64 = nullptr;
        d_w_sc = nullptr;
        d_a_rot = nullptr;
        d_a_orig = nullptr;
        d_b = nullptr;
    }
};

// ----------------------------------------------------------------------------
// KG-CU1: Live SECDED + G-ALIGN-3 FP64 Parity + G-ALIGN-2 10k Vectors + Corners
// ----------------------------------------------------------------------------

struct KgCu1Results {
    bool pass = false;
    int secded_codewords_checked = 0;
    int secded_clean_sec_count = -1;
    int secded_clean_ded_count = -1;
    double secded_clean_max_err = 1.0;
    int sec_positions_healed = 0;
    double sec_healed_max_err = 1.0;
    int ded_pairs_caught = 0;
    bool ded_safehalt_triggered = false;

    struct ParityShapeRes {
        int out_dim = 0;
        int in_dim = 0;
        double fp32_r8_max_err = 0.0;
        double fp32_r32_max_err = 0.0;
        double dp4a_r8_max_err = 0.0;
    };
    std::vector<ParityShapeRes> parity_shapes;

    int woodbury_random_vectors = 0;
    double woodbury_random_max_norm2_drift = 0.0;
    double woodbury_random_max_fp64_err = 0.0;
    double euclidean_ctrl_max_norm2_drift = 0.0;
    struct CornerRes {
        std::string name;
        double norm2_drift = 0.0;
        double fp64_err = 0.0;
        bool pass = false;
    };
    std::vector<CornerRes> woodbury_corners;
};

static KgCu1Results run_kg_cu1(SplitMix64& rng) {
    KgCu1Results out;

    silinative_sm86::HoloSphereRazorCanary64* host_canary = nullptr;
    silinative_sm86::HoloSphereRazorCanary64* dev_canary = nullptr;
    CUDA_OK(cudaHostAlloc(&host_canary, sizeof(silinative_sm86::HoloSphereRazorCanary64), cudaHostAllocMapped));
    CUDA_OK(cudaHostGetDevicePointer(&dev_canary, host_canary, 0));

    // 1. Live 2,048/2,048 SECDED + 16/16 SEC + 3/3 DED on sm_86
    {
        const int M = 128, K = 256; // 128 * 16 = 2,048 codewords!
        DeviceA16LoRA4 mat;
        mat.init_random(M, K, 0.25f, rng, true);
        mat.upload();

        std::vector<float> h_x(static_cast<size_t>(K));
        double sq = 0.0;
        for (int i = 0; i < K; ++i) {
            h_x[size_t(i)] = rng.next_sym_f32();
            sq += double(h_x[size_t(i)]) * double(h_x[size_t(i)]);
        }
        double inv_n = 1.0 / std::sqrt(sq);
        for (int i = 0; i < K; ++i) h_x[size_t(i)] = static_cast<float>(h_x[size_t(i)] * inv_n);

        std::vector<double> y_ref;
        compute_a16_lora4_fp64_ref(M, K, h_x, mat.h_w_u64, mat.h_w_sc, mat.h_a_orig, mat.h_b, mat.lora_alpha, y_ref);

        float *d_x = nullptr, *d_y = nullptr;
        CUDA_OK(cudaMalloc(&d_x, size_t(K) * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_y, size_t(M) * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_x, h_x.data(), size_t(K) * sizeof(float), cudaMemcpyHostToDevice));

        std::memset(host_canary, 0, sizeof(*host_canary));
        CUDA_RC_OK(launch_silinative_a16_h4_lora4_fp32_gemv(
            d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary,
            mat.lora_alpha, M, K, nullptr));
        CUDA_OK(cudaDeviceSynchronize());

        std::vector<float> h_y(static_cast<size_t>(M));
        CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
        double max_err = 0.0;
        for (int i = 0; i < M; ++i) max_err = std::max(max_err, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));

        out.secded_codewords_checked = M * (K / 16);
        out.secded_clean_sec_count = static_cast<int>(host_canary->sec_count_u32);
        out.secded_clean_ded_count = static_cast<int>(host_canary->ded_count_u32);
        out.secded_clean_max_err = max_err;

        // 16/16 single-bit SEC fault injection (one per position j=0..15 across distinct rows/blocks)
        double sec_max_err = 0.0;
        int sec_healed = 0;
        for (int j = 0; j < 16; ++j) {
            std::vector<uint64_t> w_corrupt = mat.h_w_u64;
            w_corrupt[size_t(j) * 16u + size_t(j)] ^= (1ULL << (4 * j));
            CUDA_OK(cudaMemcpy(mat.d_w_u64, w_corrupt.data(), w_corrupt.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
            std::memset(host_canary, 0, sizeof(*host_canary));
            CUDA_RC_OK(launch_silinative_a16_h4_lora4_fp32_gemv(
                d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary,
                mat.lora_alpha, M, K, nullptr));
            CUDA_OK(cudaDeviceSynchronize());
            CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
            double err_j = 0.0;
            for (int i = 0; i < M; ++i) err_j = std::max(err_j, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));
            sec_max_err = std::max(sec_max_err, err_j);
            if (host_canary->sec_count_u32 == 1u && host_canary->ded_count_u32 == 0u && err_j < 1.0e-5) {
                sec_healed += 1;
            }
        }
        out.sec_positions_healed = sec_healed;
        out.sec_healed_max_err = sec_max_err;

        // 3/3 double-bit DED fault injection + PLC SafeHalt trigger
        const int ded_pairs[3][2] = {{0, 1}, {3, 13}, {7, 15}};
        int ded_caught = 0;
        bool all_halted = true;
        for (int p = 0; p < 3; ++p) {
            std::vector<uint64_t> w_ded = mat.h_w_u64;
            w_ded[size_t(p) * 16u] ^= (1ULL << (4 * ded_pairs[p][0])) ^ (1ULL << (4 * ded_pairs[p][1]));
            CUDA_OK(cudaMemcpy(mat.d_w_u64, w_ded.data(), w_ded.size() * sizeof(uint64_t), cudaMemcpyHostToDevice));
            std::memset(host_canary, 0, sizeof(*host_canary));
            CUDA_RC_OK(launch_silinative_a16_h4_lora4_fp32_gemv(
                d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary,
                mat.lora_alpha, M, K, nullptr));
            CUDA_OK(cudaDeviceSynchronize());
            silinative_sm86::SiliNativePlcGovernor gov{};
            gov.slew_kr_q16 = 3 << 16;
            gov.piwl_lim_min_q16 = -(32 << 16);
            gov.piwl_lim_max_q16 = (32 << 16);
            gov.scan_deadline_ns = silinative_sm86::PLC_SCAN_PERIOD_NS;
            auto act = silinative_sm86::plc_scan_cycle_step(gov, 1 << 16, 0, 10000u, host_canary);
            if (host_canary->ded_count_u32 == 1u && (host_canary->last_syndrome_u32 & 0x1Fu) != 0u &&
                (host_canary->last_syndrome_u32 & 1u) == 0u) {
                ded_caught += 1;
            }
            if (act != silinative_sm86::WatchdogAction::SAFE_HALT_DED_ROLLBACK || !gov.safe_halted) {
                all_halted = false;
            }
        }
        out.ded_pairs_caught = ded_caught;
        out.ded_safehalt_triggered = all_halted;

        CUDA_OK(cudaFree(d_x));
        CUDA_OK(cudaFree(d_y));
        mat.free_dev();
    }

    // 2. G-ALIGN-3 Fused A_16 + Rank-4 Parity Across All 7 Shapes vs FP64 Host Ref
    const int shapes[7][2] = {
        {512, 512}, {800, 512}, {512, 800},
        {256, 1536}, {1536, 1536}, {8960, 1536}, {1536, 8960}
    };
    bool all_parity_ok = true;
    for (int si = 0; si < 7; ++si) {
        int M = shapes[si][0], K = shapes[si][1];
        DeviceA16LoRA4 mat;
        mat.init_random(M, K, 0.25f, rng, false);
        mat.upload();

        std::vector<float> h_x(static_cast<size_t>(K));
        double sq = 0.0;
        for (int i = 0; i < K; ++i) {
            h_x[size_t(i)] = rng.next_sym_f32();
            sq += double(h_x[size_t(i)]) * double(h_x[size_t(i)]);
        }
        double inv_n = 1.0 / std::sqrt(sq);
        for (int i = 0; i < K; ++i) h_x[size_t(i)] = static_cast<float>(h_x[size_t(i)] * inv_n);

        std::vector<double> y_ref;
        compute_a16_lora4_fp64_ref(M, K, h_x, mat.h_w_u64, mat.h_w_sc, mat.h_a_orig, mat.h_b, mat.lora_alpha, y_ref);

        float *d_x = nullptr, *d_y = nullptr;
        CUDA_OK(cudaMalloc(&d_x, size_t(K) * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_y, size_t(M) * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_x, h_x.data(), size_t(K) * sizeof(float), cudaMemcpyHostToDevice));

        std::vector<float> h_y(static_cast<size_t>(M));
        std::memset(host_canary, 0, sizeof(*host_canary));

        // S180 fp32 r8
        CUDA_RC_OK(launch_silinative_a16_h4_lora4_fp32_gemv(
            d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary,
            mat.lora_alpha, M, K, nullptr));
        CUDA_OK(cudaDeviceSynchronize());
        CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
        double err_r8 = 0.0;
        for (int i = 0; i < M; ++i) err_r8 = std::max(err_r8, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));

        // S180b fp32 r32
        int blocks_r32 = (M + 31) / 32;
        silinative_a16_h4_lora4_fp32_r32_gemv_sm86<<<blocks_r32, 128>>>(
            d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary,
            mat.lora_alpha, M, K);
        CUDA_OK(cudaGetLastError());
        CUDA_OK(cudaDeviceSynchronize());
        CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
        double err_r32 = 0.0;
        for (int i = 0; i < M; ++i) err_r32 = std::max(err_r32, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));

        // S180 dp4a r8 (quantized int8 input -> bounded approx vs FP64)
        CUDA_RC_OK(launch_silinative_a16_h4_lora4_dp4a_gemv(
            d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary,
            mat.lora_alpha, M, K, nullptr));
        CUDA_OK(cudaDeviceSynchronize());
        CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
        double err_dp4a = 0.0;
        for (int i = 0; i < M; ++i) err_dp4a = std::max(err_dp4a, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));

        if (host_canary->sec_count_u32 != 0u || host_canary->ded_count_u32 != 0u || err_r8 >= 1.0e-5 || err_r32 >= 1.0e-5) {
            all_parity_ok = false;
        }
        out.parity_shapes.push_back({M, K, err_r8, err_r32, err_dp4a});

        CUDA_OK(cudaFree(d_x));
        CUDA_OK(cudaFree(d_y));
        mat.free_dev();
    }

    // 3. G-ALIGN-2 Cayley-Woodbury: 10,000 Random Vectors + 4 Singular Corner Cases
    {
        const int D = 512;
        const int N_VEC = 10000;
        std::vector<float> h_a(size_t(D) * 4u), h_b(size_t(D) * 4u);
        for (size_t i = 0; i < h_a.size(); ++i) {
            h_a[i] = 0.35f * rng.next_sym_f32();
            h_b[i] = 0.35f * rng.next_sym_f32();
        }
        float *d_a = nullptr, *d_b = nullptr, *d_x = nullptr, *d_y = nullptr;
        CUDA_OK(cudaMalloc(&d_a, h_a.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_b, h_b.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_x, size_t(D) * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_y, size_t(D) * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_a, h_a.data(), h_a.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_b, h_b.data(), h_b.size() * sizeof(float), cudaMemcpyHostToDevice));

        std::vector<float> h_x(static_cast<size_t>(D)), h_y(static_cast<size_t>(D)), h_ye(static_cast<size_t>(D));
        double max_norm2_drift = 0.0;
        double max_fp64_err = 0.0;
        double max_euclid_drift = 0.0;
        const float alpha_s = 0.85f;

        for (int vi = 0; vi < N_VEC; ++vi) {
            double sq = 0.0;
            for (int i = 0; i < D; ++i) {
                float v = rng.next_sym_f32();
                h_x[size_t(i)] = v;
                sq += double(v) * double(v);
            }
            double inv_n = 1.0 / std::sqrt(sq);
            for (int i = 0; i < D; ++i) h_x[size_t(i)] = static_cast<float>(h_x[size_t(i)] * inv_n);

            CUDA_OK(cudaMemcpy(d_x, h_x.data(), size_t(D) * sizeof(float), cudaMemcpyHostToDevice));
            CUDA_RC_OK(launch_silinative_cayley_woodbury_r4(d_x, d_a, d_b, d_y, alpha_s, D, nullptr));
            CUDA_OK(cudaDeviceSynchronize());
            CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(D) * sizeof(float), cudaMemcpyDeviceToHost));

            double nx2 = 0.0, ny2 = 0.0;
            for (int i = 0; i < D; ++i) {
                nx2 += double(h_x[size_t(i)]) * double(h_x[size_t(i)]);
                ny2 += double(h_y[size_t(i)]) * double(h_y[size_t(i)]);
            }
            max_norm2_drift = std::max(max_norm2_drift, std::fabs(ny2 - nx2));

            // Cross-check FP64 exact reference on first 100 + every 100th vector (and measure Euclidean drift ctrl)
            if (vi < 100 || (vi % 100) == 0) {
                std::vector<double> y_ref;
                compute_woodbury_fp64_ref(D, h_x, h_a, h_b, alpha_s, y_ref);
                for (int i = 0; i < D; ++i) {
                    max_fp64_err = std::max(max_fp64_err, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));
                }
                euclidean_lora_r4_sm86<<<1, 256>>>(d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, alpha_s, D);
                CUDA_OK(cudaGetLastError());
                CUDA_OK(cudaDeviceSynchronize());
                CUDA_OK(cudaMemcpy(h_ye.data(), d_y, size_t(D) * sizeof(float), cudaMemcpyDeviceToHost));
                double nye2 = 0.0;
                for (int i = 0; i < D; ++i) nye2 += double(h_ye[size_t(i)]) * double(h_ye[size_t(i)]);
                max_euclid_drift = std::max(max_euclid_drift, std::fabs(nye2 - nx2));
            }
        }
        out.woodbury_random_vectors = N_VEC;
        out.woodbury_random_max_norm2_drift = max_norm2_drift;
        out.woodbury_random_max_fp64_err = max_fp64_err;
        out.euclidean_ctrl_max_norm2_drift = max_euclid_drift;

        // 4 Singular Corner Cases
        auto run_corner = [&](const std::string& name, const std::vector<float>& ca, const std::vector<float>& cb, float a_sc) {
            double sq = 0.0;
            for (int i = 0; i < D; ++i) {
                h_x[size_t(i)] = rng.next_sym_f32();
                sq += double(h_x[size_t(i)]) * double(h_x[size_t(i)]);
            }
            double inv_n = 1.0 / std::sqrt(sq);
            for (int i = 0; i < D; ++i) h_x[size_t(i)] = static_cast<float>(h_x[size_t(i)] * inv_n);
            CUDA_OK(cudaMemcpy(d_x, h_x.data(), size_t(D) * sizeof(float), cudaMemcpyHostToDevice));
            CUDA_OK(cudaMemcpy(d_a, ca.data(), ca.size() * sizeof(float), cudaMemcpyHostToDevice));
            CUDA_OK(cudaMemcpy(d_b, cb.data(), cb.size() * sizeof(float), cudaMemcpyHostToDevice));
            CUDA_RC_OK(launch_silinative_cayley_woodbury_r4(d_x, d_a, d_b, d_y, a_sc, D, nullptr));
            CUDA_OK(cudaDeviceSynchronize());
            CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(D) * sizeof(float), cudaMemcpyDeviceToHost));
            std::vector<double> y_ref;
            compute_woodbury_fp64_ref(D, h_x, ca, cb, a_sc, y_ref);
            double nx2 = 0.0, ny2 = 0.0, ferr = 0.0;
            for (int i = 0; i < D; ++i) {
                nx2 += double(h_x[size_t(i)]) * double(h_x[size_t(i)]);
                ny2 += double(h_y[size_t(i)]) * double(h_y[size_t(i)]);
                ferr = std::max(ferr, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));
            }
            double drift = std::fabs(ny2 - nx2);
            bool ok = (drift < 1.0e-5) && (ferr < 1.0e-5);
            out.woodbury_corners.push_back({name, drift, ferr, ok});
        };

        // Corner 1: top-left 4x4 of M = I_4 - 0.5 A^T B == 0 (A[k,k]=2, B[k,k]=1, alpha=1)
        {
            std::vector<float> ca(size_t(D) * 4u, 0.0f), cb(size_t(D) * 4u, 0.0f);
            for (int k = 0; k < 4; ++k) {
                ca[size_t(k) * 4u + size_t(k)] = 2.0f;
                cb[size_t(k) * 4u + size_t(k)] = 1.0f;
            }
            run_corner("top_left_4x4_zero", ca, cb, 1.0f);
        }
        // Corner 2: zero A, B
        {
            std::vector<float> ca(size_t(D) * 4u, 0.0f), cb(size_t(D) * 4u, 0.0f);
            run_corner("zero_a_b", ca, cb, 1.0f);
        }
        // Corner 3: collinear A == B (Omega = 0, singular V^T U)
        {
            std::vector<float> ca(size_t(D) * 4u, 0.0f);
            for (size_t i = 0; i < ca.size(); ++i) ca[i] = 0.5f * rng.next_sym_f32();
            run_corner("collinear_a_eq_b", ca, ca, 1.5f);
        }
        // Corner 4: high alpha_scale = 4.0
        {
            run_corner("high_alpha_scale_4p0", h_a, h_b, 4.0f);
        }

        CUDA_OK(cudaFree(d_a));
        CUDA_OK(cudaFree(d_b));
        CUDA_OK(cudaFree(d_x));
        CUDA_OK(cudaFree(d_y));
    }

    CUDA_OK(cudaFreeHost(host_canary));

    bool corners_ok = true;
    for (const auto& c : out.woodbury_corners) {
        if (!c.pass) corners_ok = false;
    }
    out.pass = (out.secded_codewords_checked == 2048) &&
               (out.secded_clean_sec_count == 0) &&
               (out.secded_clean_ded_count == 0) &&
               (out.secded_clean_max_err < 1.0e-5) &&
               (out.sec_positions_healed == 16) &&
               (out.sec_healed_max_err < 1.0e-5) &&
               (out.ded_pairs_caught == 3) &&
               out.ded_safehalt_triggered &&
               all_parity_ok &&
               (out.woodbury_random_vectors == 10000) &&
               (out.woodbury_random_max_norm2_drift < 1.0e-5) &&
               (out.woodbury_random_max_fp64_err < 1.0e-5) &&
               corners_ok;
    return out;
}

// ----------------------------------------------------------------------------
// KG-CU2: Fused G-ALIGN-3 vs Unfused Two-Kernel Baseline + Woodbury vs Euclid
// ----------------------------------------------------------------------------

template <typename Fn>
static std::pair<double, double> bench_abba_cuda_event_us(
    cudaStream_t stream,
    Fn&& launch_fn,
    int warmup,
    int trials_per_half
) {
    cudaEvent_t ev0 = nullptr, ev1 = nullptr;
    CUDA_OK(cudaEventCreate(&ev0));
    CUDA_OK(cudaEventCreate(&ev1));
    for (int i = 0; i < warmup; ++i) {
        launch_fn(stream);
    }
    CUDA_OK(cudaStreamSynchronize(stream));
    std::vector<double> us;
    us.reserve(static_cast<size_t>(trials_per_half));
    for (int i = 0; i < trials_per_half; ++i) {
        CUDA_OK(cudaEventRecord(ev0, stream));
        launch_fn(stream);
        CUDA_OK(cudaEventRecord(ev1, stream));
        CUDA_OK(cudaEventSynchronize(ev1));
        float ms = 0.0f;
        CUDA_OK(cudaEventElapsedTime(&ms, ev0, ev1));
        us.push_back(double(ms) * 1000.0);
    }
    CUDA_OK(cudaEventDestroy(ev0));
    CUDA_OK(cudaEventDestroy(ev1));
    return {median_of(us), p95_of(us)};
}

template <typename FnA, typename FnB>
static void measure_abba_pair_us(
    cudaStream_t stream,
    FnA&& fn_a,
    FnB&& fn_b,
    int warmup,
    int trials_per_order,
    double& med_a_us,
    double& p95_a_us,
    double& med_b_us,
    double& p95_b_us
) {
    // Capture both into CUDA Graphs as well as direct events when called with graph or direct fn!
    std::vector<double> a_all, b_all;
    a_all.reserve(static_cast<size_t>(2 * trials_per_order));
    b_all.reserve(static_cast<size_t>(2 * trials_per_order));

    cudaEvent_t ev0 = nullptr, ev1 = nullptr;
    CUDA_OK(cudaEventCreate(&ev0));
    CUDA_OK(cudaEventCreate(&ev1));

    for (int i = 0; i < warmup; ++i) {
        fn_a(stream);
        fn_b(stream);
    }
    CUDA_OK(cudaStreamSynchronize(stream));

    // Order 1: A then B
    for (int i = 0; i < trials_per_order; ++i) {
        float ms = 0.0f;
        CUDA_OK(cudaEventRecord(ev0, stream));
        fn_a(stream);
        CUDA_OK(cudaEventRecord(ev1, stream));
        CUDA_OK(cudaEventSynchronize(ev1));
        CUDA_OK(cudaEventElapsedTime(&ms, ev0, ev1));
        a_all.push_back(double(ms) * 1000.0);
    }
    for (int i = 0; i < trials_per_order; ++i) {
        float ms = 0.0f;
        CUDA_OK(cudaEventRecord(ev0, stream));
        fn_b(stream);
        CUDA_OK(cudaEventRecord(ev1, stream));
        CUDA_OK(cudaEventSynchronize(ev1));
        CUDA_OK(cudaEventElapsedTime(&ms, ev0, ev1));
        b_all.push_back(double(ms) * 1000.0);
    }
    // Order 2: B then A
    for (int i = 0; i < trials_per_order; ++i) {
        float ms = 0.0f;
        CUDA_OK(cudaEventRecord(ev0, stream));
        fn_b(stream);
        CUDA_OK(cudaEventRecord(ev1, stream));
        CUDA_OK(cudaEventSynchronize(ev1));
        CUDA_OK(cudaEventElapsedTime(&ms, ev0, ev1));
        b_all.push_back(double(ms) * 1000.0);
    }
    for (int i = 0; i < trials_per_order; ++i) {
        float ms = 0.0f;
        CUDA_OK(cudaEventRecord(ev0, stream));
        fn_a(stream);
        CUDA_OK(cudaEventRecord(ev1, stream));
        CUDA_OK(cudaEventSynchronize(ev1));
        CUDA_OK(cudaEventElapsedTime(&ms, ev0, ev1));
        a_all.push_back(double(ms) * 1000.0);
    }

    CUDA_OK(cudaEventDestroy(ev0));
    CUDA_OK(cudaEventDestroy(ev1));
    med_a_us = median_of(a_all);
    p95_a_us = p95_of(a_all);
    med_b_us = median_of(b_all);
    p95_b_us = p95_of(b_all);
}

template <typename Fn>
static cudaGraphExec_t capture_single_graph(cudaStream_t stream, Fn&& fn, cudaGraph_t& graph_out) {
    CUDA_OK(cudaStreamBeginCapture(stream, cudaStreamCaptureModeThreadLocal));
    fn(stream);
    CUDA_OK(cudaStreamEndCapture(stream, &graph_out));
    cudaGraphExec_t exec = nullptr;
    CUDA_OK(cudaGraphInstantiate(&exec, graph_out, nullptr, nullptr, 0));
    return exec;
}

struct KgCu2ShapeRes {
    std::string family;
    int out_dim = 0;
    int in_dim = 0;
    double event_unfused_r8_us = 0.0;
    double event_unfused_r32_us = 0.0;
    double event_fused_s180_fp32_r8_us = 0.0;
    double event_fused_s180_dp4a_r8_us = 0.0;
    double event_fused_s180b_fp32_r32_us = 0.0;

    double graph_unfused_r8_us = 0.0;
    double graph_unfused_r32_us = 0.0;
    double graph_fused_s180_fp32_r8_us = 0.0;
    double graph_fused_s180_dp4a_r8_us = 0.0;
    double graph_fused_s180b_fp32_r32_us = 0.0;

    double graph_speedup_s180_r8_vs_unfused_r8 = 0.0;
    double graph_speedup_s180_dp4a_vs_unfused_r8 = 0.0;
    double graph_speedup_s180b_r32_vs_unfused_r8 = 0.0;
    double graph_speedup_s180b_r32_vs_unfused_r32 = 0.0;
    double event_speedup_s180_r8_vs_unfused_r8 = 0.0;
    double event_speedup_s180b_r32_vs_unfused_r32 = 0.0;
};

struct KgCu2WoodburyRes {
    int d_model = 0;
    double event_euclid_us = 0.0;
    double event_woodbury_us = 0.0;
    double event_overhead_frac = 0.0;
    double graph_euclid_us = 0.0;
    double graph_woodbury_us = 0.0;
    double graph_overhead_frac = 0.0;
};

struct KgCu2Results {
    bool pass = false;
    bool all_shapes_fp32_r8_ge_1p15 = false;
    bool all_shapes_best_fused_ge_1p15 = false;
    bool all_woodbury_le_15pct = false;
    std::vector<KgCu2ShapeRes> shapes;
    std::vector<KgCu2WoodburyRes> woodbury;
};

static KgCu2Results run_kg_cu2(SplitMix64& rng) {
    KgCu2Results out;
    cudaStream_t stream = nullptr;
    CUDA_OK(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));

    silinative_sm86::HoloSphereRazorCanary64* host_canary = nullptr;
    silinative_sm86::HoloSphereRazorCanary64* dev_canary = nullptr;
    CUDA_OK(cudaHostAlloc(&host_canary, sizeof(silinative_sm86::HoloSphereRazorCanary64), cudaHostAllocMapped));
    CUDA_OK(cudaHostGetDevicePointer(&dev_canary, host_canary, 0));
    std::memset(host_canary, 0, sizeof(*host_canary));

    struct ShapeSpec { const char* family; int m; int k; };
    const ShapeSpec specs[7] = {
        {"holosphere_v4_15m", 512, 512},
        {"holosphere_v4_15m", 800, 512},
        {"holosphere_v4_15m", 512, 800},
        {"qwen25_1p5b", 256, 1536},
        {"qwen25_1p5b", 1536, 1536},
        {"qwen25_1p5b", 8960, 1536},
        {"qwen25_1p5b", 1536, 8960},
    };
    const int WARMUP = 100;
    const int TRIALS = 500; // ABBA = 1000 samples/arm

    bool all_r8_ok = true;
    bool all_best_ok = true;

    for (int si = 0; si < 7; ++si) {
        int M = specs[si].m;
        int K = specs[si].k;
        DeviceA16LoRA4 mat;
        mat.init_random(M, K, 0.25f, rng, false);
        mat.upload();

        std::vector<float> h_x(static_cast<size_t>(K));
        for (int i = 0; i < K; ++i) h_x[size_t(i)] = 0.05f * rng.next_sym_f32();
        float *d_x = nullptr, *d_y = nullptr;
        CUDA_OK(cudaMalloc(&d_x, size_t(K) * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_y, size_t(M) * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_x, h_x.data(), size_t(K) * sizeof(float), cudaMemcpyHostToDevice));

        int blk_r8 = (M + 7) / 8;
        int blk_r32 = (M + 31) / 32;
        int blk_lora = (M + 127) / 128;

        auto fn_fused_r8 = [&](cudaStream_t st) {
            silinative_sm86::silinative_a16_h4_lora4_fp32_gemv_sm86<<<blk_r8, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary, mat.lora_alpha, M, K);
        };
        auto fn_fused_dp4a = [&](cudaStream_t st) {
            silinative_sm86::silinative_a16_h4_lora4_dp4a_gemv_sm86<<<blk_r8, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary, mat.lora_alpha, M, K);
        };
        auto fn_fused_r32 = [&](cudaStream_t st) {
            silinative_a16_h4_lora4_fp32_r32_gemv_sm86<<<blk_r32, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary, mat.lora_alpha, M, K);
        };
        auto fn_unfused_r8 = [&](cudaStream_t st) {
            unfused_a16_h4_gemv_sm86<<<blk_r8, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, d_y, dev_canary, M, K);
            unfused_lora4_add_sm86<<<blk_lora, 128, 0, st>>>(
                d_x, mat.d_a_orig, mat.d_b, d_y, mat.lora_alpha, M, K);
        };
        auto fn_unfused_r32 = [&](cudaStream_t st) {
            unfused_a16_h4_r32_gemv_sm86<<<blk_r32, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, d_y, dev_canary, M, K);
            unfused_lora4_add_sm86<<<blk_lora, 128, 0, st>>>(
                d_x, mat.d_a_orig, mat.d_b, d_y, mat.lora_alpha, M, K);
        };

        KgCu2ShapeRes sr;
        sr.family = specs[si].family;
        sr.out_dim = M;
        sr.in_dim = K;

        double p95_tmp = 0.0;
        // Direct CUDA-event ABBA
        measure_abba_pair_us(stream, fn_fused_r8, fn_unfused_r8, WARMUP, TRIALS,
                             sr.event_fused_s180_fp32_r8_us, p95_tmp, sr.event_unfused_r8_us, p95_tmp);
        measure_abba_pair_us(stream, fn_fused_r32, fn_unfused_r32, WARMUP, TRIALS,
                             sr.event_fused_s180b_fp32_r32_us, p95_tmp, sr.event_unfused_r32_us, p95_tmp);
        auto dp4a_ev = bench_abba_cuda_event_us(stream, fn_fused_dp4a, WARMUP, TRIALS * 2);
        sr.event_fused_s180_dp4a_r8_us = dp4a_ev.first;

        // CUDA-Graph ABBA
        cudaGraph_t g_fr8 = nullptr, g_fdp = nullptr, g_fr32 = nullptr, g_ur8 = nullptr, g_ur32 = nullptr;
        cudaGraphExec_t e_fr8 = capture_single_graph(stream, fn_fused_r8, g_fr8);
        cudaGraphExec_t e_fdp = capture_single_graph(stream, fn_fused_dp4a, g_fdp);
        cudaGraphExec_t e_fr32 = capture_single_graph(stream, fn_fused_r32, g_fr32);
        cudaGraphExec_t e_ur8 = capture_single_graph(stream, fn_unfused_r8, g_ur8);
        cudaGraphExec_t e_ur32 = capture_single_graph(stream, fn_unfused_r32, g_ur32);

        auto gfn = [](cudaGraphExec_t ex) {
            return [ex](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(ex, st)); };
        };
        measure_abba_pair_us(stream, gfn(e_fr8), gfn(e_ur8), WARMUP, TRIALS,
                             sr.graph_fused_s180_fp32_r8_us, p95_tmp, sr.graph_unfused_r8_us, p95_tmp);
        measure_abba_pair_us(stream, gfn(e_fr32), gfn(e_ur32), WARMUP, TRIALS,
                             sr.graph_fused_s180b_fp32_r32_us, p95_tmp, sr.graph_unfused_r32_us, p95_tmp);
        auto dp4a_gr = bench_abba_cuda_event_us(stream, gfn(e_fdp), WARMUP, TRIALS * 2);
        sr.graph_fused_s180_dp4a_r8_us = dp4a_gr.first;

        sr.graph_speedup_s180_r8_vs_unfused_r8 = sr.graph_unfused_r8_us / sr.graph_fused_s180_fp32_r8_us;
        sr.graph_speedup_s180_dp4a_vs_unfused_r8 = sr.graph_unfused_r8_us / sr.graph_fused_s180_dp4a_r8_us;
        sr.graph_speedup_s180b_r32_vs_unfused_r8 = sr.graph_unfused_r8_us / sr.graph_fused_s180b_fp32_r32_us;
        sr.graph_speedup_s180b_r32_vs_unfused_r32 = sr.graph_unfused_r32_us / sr.graph_fused_s180b_fp32_r32_us;
        sr.event_speedup_s180_r8_vs_unfused_r8 = sr.event_unfused_r8_us / sr.event_fused_s180_fp32_r8_us;
        sr.event_speedup_s180b_r32_vs_unfused_r32 = sr.event_unfused_r32_us / sr.event_fused_s180b_fp32_r32_us;

        if (sr.graph_speedup_s180_r8_vs_unfused_r8 < 1.15) all_r8_ok = false;
        double best_matched = std::max(sr.graph_speedup_s180_r8_vs_unfused_r8, sr.graph_speedup_s180b_r32_vs_unfused_r32);
        if (best_matched < 1.15) all_best_ok = false;

        out.shapes.push_back(sr);

        CUDA_OK(cudaGraphExecDestroy(e_fr8)); CUDA_OK(cudaGraphDestroy(g_fr8));
        CUDA_OK(cudaGraphExecDestroy(e_fdp)); CUDA_OK(cudaGraphDestroy(g_fdp));
        CUDA_OK(cudaGraphExecDestroy(e_fr32)); CUDA_OK(cudaGraphDestroy(g_fr32));
        CUDA_OK(cudaGraphExecDestroy(e_ur8)); CUDA_OK(cudaGraphDestroy(g_ur8));
        CUDA_OK(cudaGraphExecDestroy(e_ur32)); CUDA_OK(cudaGraphDestroy(g_ur32));
        CUDA_OK(cudaFree(d_x));
        CUDA_OK(cudaFree(d_y));
        mat.free_dev();
    }

    // G-ALIGN-2 Cayley-Woodbury vs Euclidean Additive LoRA overhead at D in {512, 1536}
    const int w_dims[2] = {512, 1536};
    bool all_wb_ok = true;
    for (int di = 0; di < 2; ++di) {
        int D = w_dims[di];
        std::vector<float> h_x(static_cast<size_t>(D)), h_a(size_t(D) * 4u), h_b(size_t(D) * 4u);
        for (int i = 0; i < D; ++i) h_x[size_t(i)] = 0.05f * rng.next_sym_f32();
        for (size_t i = 0; i < h_a.size(); ++i) {
            h_a[i] = 0.1f * rng.next_sym_f32();
            h_b[i] = 0.1f * rng.next_sym_f32();
        }
        float *d_x = nullptr, *d_y = nullptr, *d_a = nullptr, *d_b = nullptr;
        CUDA_OK(cudaMalloc(&d_x, size_t(D) * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_y, size_t(D) * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_a, h_a.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&d_b, h_b.size() * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_x, h_x.data(), size_t(D) * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_a, h_a.data(), h_a.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_b, h_b.data(), h_b.size() * sizeof(float), cudaMemcpyHostToDevice));

        auto fn_euclid = [&](cudaStream_t st) {
            euclidean_lora_r4_sm86<<<1, 256, 0, st>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, 0.5f, D);
        };
        auto fn_wb = [&](cudaStream_t st) {
            silinative_sm86::silinative_cayley_woodbury_r4_sm86<<<1, 256, 0, st>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, 0.5f, D);
        };

        KgCu2WoodburyRes wr;
        wr.d_model = D;
        double p95_tmp = 0.0;
        measure_abba_pair_us(stream, fn_euclid, fn_wb, WARMUP, TRIALS,
                             wr.event_euclid_us, p95_tmp, wr.event_woodbury_us, p95_tmp);
        wr.event_overhead_frac = (wr.event_woodbury_us - wr.event_euclid_us) / wr.event_euclid_us;

        cudaGraph_t g_eu = nullptr, g_wb = nullptr;
        cudaGraphExec_t e_eu = capture_single_graph(stream, fn_euclid, g_eu);
        cudaGraphExec_t e_wb = capture_single_graph(stream, fn_wb, g_wb);
        measure_abba_pair_us(
            stream,
            [e_eu](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_eu, st)); },
            [e_wb](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_wb, st)); },
            WARMUP, TRIALS,
            wr.graph_euclid_us, p95_tmp, wr.graph_woodbury_us, p95_tmp
        );
        wr.graph_overhead_frac = (wr.graph_woodbury_us - wr.graph_euclid_us) / wr.graph_euclid_us;
        if (wr.graph_overhead_frac > 0.15) all_wb_ok = false;

        out.woodbury.push_back(wr);

        CUDA_OK(cudaGraphExecDestroy(e_eu)); CUDA_OK(cudaGraphDestroy(g_eu));
        CUDA_OK(cudaGraphExecDestroy(e_wb)); CUDA_OK(cudaGraphDestroy(g_wb));
        CUDA_OK(cudaFree(d_x));
        CUDA_OK(cudaFree(d_y));
        CUDA_OK(cudaFree(d_a));
        CUDA_OK(cudaFree(d_b));
    }

    CUDA_OK(cudaFreeHost(host_canary));
    CUDA_OK(cudaStreamDestroy(stream));

    out.all_shapes_fp32_r8_ge_1p15 = all_r8_ok;
    out.all_shapes_best_fused_ge_1p15 = all_best_ok;
    out.all_woodbury_le_15pct = all_wb_ok;
    out.pass = all_best_ok && all_wb_ok;
    return out;
}

// ----------------------------------------------------------------------------
// KG-CU3: Full HoloSphere-V5 6L Static-Arena CUDA Graph Decode + Boot + PLC
// ----------------------------------------------------------------------------

struct V5LayerDev {
    DeviceA16LoRA4 w_q_ring, w_k_ring, w_ring_ctrl, w_mem_out, w_omega, w_cell_out;
    DeviceA16LoRA4 w_gate, w_up, w_down;
    float* d_wb_a = nullptr; // [D, 4] G-ALIGN-2 Cayley-Woodbury A
    float* d_wb_b = nullptr; // [D, 4] G-ALIGN-2 Cayley-Woodbury B
    float* d_omega_scale = nullptr;
    float* d_w_q_fast = nullptr;
};

struct KgCu3Results {
    bool pass = false;
    size_t arena_slab_bytes = 0;
    size_t state_snapshot_bytes = 0;
    int total_a16_blocks = 0;
    double boot_cold_init_ms = 0.0;
    double boot_contract_median_ms = 0.0;
    double boot_contract_p95_ms = 0.0;
    double decode_6l_median_ms = 0.0;
    double decode_6l_p95_ms = 0.0;
    double decode_6l_tok_per_s = 0.0;
    size_t host_heap_delta_bytes = 0;
    size_t device_free_vram_delta_bytes = 0;
    int decode_clean_sec = -1;
    int decode_clean_ded = -1;
    bool plc_continue_ok = false;
    bool plc_rmp_ok = false;
    bool plc_piwl_ok = false;
    bool plc_overrun_safehalt_ok = false;
    bool plc_live_gpu_ded_safehalt_ok = false;
};

static KgCu3Results run_kg_cu3(SplitMix64& rng) {
    KgCu3Results out;
    const int L = 6, D = 512, H = 16, D_FF = 800, V_OUT = 256;

    // Allocate fixed read-only model parameters (outside decode arena!)
    float *d_conv_w = nullptr;
    uint4 *d_b1 = nullptr, *d_b2 = nullptr;
    __half *d_bias = nullptr;
    {
        std::vector<float> h_cw(size_t(D) * 4u);
        for (size_t i = 0; i < h_cw.size(); ++i) h_cw[i] = 0.25f * rng.next_sym_f32();
        CUDA_OK(cudaMalloc(&d_conv_w, h_cw.size() * sizeof(float)));
        CUDA_OK(cudaMemcpy(d_conv_w, h_cw.data(), h_cw.size() * sizeof(float), cudaMemcpyHostToDevice));

        std::vector<__half> h_b1(256u * 16u), h_b2(256u * 16u), h_bi(256u);
        for (size_t i = 0; i < h_b1.size(); ++i) {
            h_b1[i] = __float2half(0.15f * rng.next_sym_f32());
            h_b2[i] = __float2half(0.15f * rng.next_sym_f32());
        }
        for (size_t i = 0; i < h_bi.size(); ++i) h_bi[i] = __float2half(0.05f * rng.next_sym_f32());
        CUDA_OK(cudaMalloc(&d_b1, h_b1.size() * sizeof(__half)));
        CUDA_OK(cudaMalloc(&d_b2, h_b2.size() * sizeof(__half)));
        CUDA_OK(cudaMalloc(&d_bias, h_bi.size() * sizeof(__half)));
        CUDA_OK(cudaMemcpy(d_b1, h_b1.data(), h_b1.size() * sizeof(__half), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_b2, h_b2.data(), h_b2.size() * sizeof(__half), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(d_bias, h_bi.data(), h_bi.size() * sizeof(__half), cudaMemcpyHostToDevice));
    }

    std::vector<V5LayerDev> layers(static_cast<size_t>(L));
    int total_blocks = 0;
    for (int l = 0; l < L; ++l) {
        auto& ly = layers[size_t(l)];
        ly.w_q_ring.init_random(D, D, 0.1f, rng);        ly.w_q_ring.upload();
        ly.w_k_ring.init_random(D, D, 0.1f, rng);        ly.w_k_ring.upload();
        ly.w_ring_ctrl.init_random(3 * H, D, 0.1f, rng); ly.w_ring_ctrl.upload();
        ly.w_mem_out.init_random(D, D, 0.1f, rng);       ly.w_mem_out.upload();
        ly.w_omega.init_random(3 * H * 8, D, 0.1f, rng); ly.w_omega.upload();
        ly.w_cell_out.init_random(D, D, 0.1f, rng);      ly.w_cell_out.upload();
        ly.w_gate.init_random(D_FF, D, 0.1f, rng);       ly.w_gate.upload();
        ly.w_up.init_random(D_FF, D, 0.1f, rng);         ly.w_up.upload();
        ly.w_down.init_random(D, D_FF, 0.1f, rng);       ly.w_down.upload();
        total_blocks += static_cast<int>(
            ly.w_q_ring.h_w_u64.size() + ly.w_k_ring.h_w_u64.size() + ly.w_ring_ctrl.h_w_u64.size() +
            ly.w_mem_out.h_w_u64.size() + ly.w_omega.h_w_u64.size() + ly.w_cell_out.h_w_u64.size() +
            ly.w_gate.h_w_u64.size() + ly.w_up.h_w_u64.size() + ly.w_down.h_w_u64.size());

        std::vector<float> h_wa(size_t(D) * 4u), h_wb(size_t(D) * 4u);
        for (size_t i = 0; i < h_wa.size(); ++i) {
            h_wa[i] = 0.05f * rng.next_sym_f32();
            h_wb[i] = 0.05f * rng.next_sym_f32();
        }
        CUDA_OK(cudaMalloc(&ly.d_wb_a, h_wa.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&ly.d_wb_b, h_wb.size() * sizeof(float)));
        CUDA_OK(cudaMemcpy(ly.d_wb_a, h_wa.data(), h_wa.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(ly.d_wb_b, h_wb.data(), h_wb.size() * sizeof(float), cudaMemcpyHostToDevice));

        std::vector<float> h_os(size_t(H) * 8u, 0.1f), h_wq(size_t(H) * 1024u);
        for (size_t i = 0; i < h_wq.size(); ++i) h_wq[i] = 0.05f * rng.next_sym_f32();
        CUDA_OK(cudaMalloc(&ly.d_omega_scale, h_os.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&ly.d_w_q_fast, h_wq.size() * sizeof(float)));
        CUDA_OK(cudaMemcpy(ly.d_omega_scale, h_os.data(), h_os.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(ly.d_w_q_fast, h_wq.data(), h_wq.size() * sizeof(float), cudaMemcpyHostToDevice));
    }
    out.total_a16_blocks = total_blocks;

    // Measure Cold Runtime Init + 6L CUDA Graph Capture + 1st Boot SECDED Step
    auto t_cold0 = std::chrono::steady_clock::now();
    silinative_sm86::SiliNativeRuntime rt{};
    if (silinative_runtime_init(&rt, L, D, H, D_FF, V_OUT) != 0) {
        std::fprintf(stderr, "silinative_runtime_init failed\n");
        std::exit(1);
    }
    out.arena_slab_bytes = rt.layout.total_slab_bytes;
    out.state_snapshot_bytes = rt.layout.state_snapshot_bytes;

    auto reset_u_state = [&]() {
        std::vector<float> h_u(size_t(L * H * 8 * 4), 0.0f);
        for (int idx = 0; idx < L * H * 8; ++idx) h_u[size_t(idx) * 4u] = 1.0f;
        CUDA_OK(cudaMemsetAsync(rt.device_slab, 0, rt.layout.total_slab_bytes, rt.stream));
        CUDA_OK(cudaMemcpyAsync(rt.device_slab + rt.layout.off_u_state_f32, h_u.data(),
                                h_u.size() * sizeof(float), cudaMemcpyHostToDevice, rt.stream));
        std::memset(rt.host_canary, 0, sizeof(*rt.host_canary));
        CUDA_OK(cudaStreamSynchronize(rt.stream));
    };
    reset_u_state();

    // Capture full 6L HoloSphere-V5 forward graph into rt.graph / rt.graph_exec
    {
        uint8_t* slab = rt.device_slab;
        const auto& AL = rt.layout;
        auto* tok_in     = reinterpret_cast<int32_t*>(slab + AL.off_tok_in_i32);
        auto* tok_out    = reinterpret_cast<int32_t*>(slab + AL.off_tok_out_i32);
        auto* score_out  = reinterpret_cast<float*>(slab + AL.off_argmax_score_f32);
        auto* conv_ring  = reinterpret_cast<float*>(slab + AL.off_conv_ring_f32);
        auto* conv_pos   = reinterpret_cast<int32_t*>(slab + AL.off_conv_pos_i32);
        auto* x_cur      = reinterpret_cast<float*>(slab + AL.off_x_cur_f32);
        auto* x_tmp      = reinterpret_cast<float*>(slab + AL.off_x_tmp_f32);
        auto* q_ring     = reinterpret_cast<float*>(slab + AL.off_q_ring_f32);
        auto* k_ring_raw = reinterpret_cast<float*>(slab + AL.off_k_ring_raw_f32);
        auto* ctrl_raw   = reinterpret_cast<float*>(slab + AL.off_ctrl_raw_f32);
        auto* y_cell     = reinterpret_cast<float*>(slab + AL.off_y_cell_f32);
        auto* ffn_gate   = reinterpret_cast<float*>(slab + AL.off_ffn_gate_f32);
        auto* ffn_up     = reinterpret_cast<float*>(slab + AL.off_ffn_up_f32);
        auto* logits     = reinterpret_cast<float*>(slab + AL.off_logits_f32);
        auto* s_fast_all = reinterpret_cast<float*>(slab + AL.off_s_fast_f32);
        auto* u_all      = reinterpret_cast<float4*>(slab + AL.off_u_state_f32);
        auto* k_ring_all = reinterpret_cast<float*>(slab + AL.off_k_ring_f32);
        auto* v_ring_all = reinterpret_cast<float*>(slab + AL.off_v_ring_f32);

        CUDA_OK(cudaStreamBeginCapture(rt.stream, cudaStreamCaptureModeThreadLocal));
        silinative_sm86::silinative_inject_byteconv4_sm86<<<1, D, 0, rt.stream>>>(
            tok_in, d_conv_w, conv_ring, conv_pos, x_cur, D);

        for (int l = 0; l < L; ++l) {
            const auto& ly = layers[size_t(l)];
            auto gemv_fuse = [&](const DeviceA16LoRA4& w, const float* in_p, float* out_p) {
                int blks = (w.out_dim + 7) / 8;
                silinative_sm86::silinative_a16_h4_lora4_fp32_gemv_sm86<<<blks, 128, 0, rt.stream>>>(
                    in_p, w.d_w_u64, w.d_w_sc, w.d_a_rot, w.d_b, out_p,
                    rt.dev_canary, w.lora_alpha, w.out_dim, w.in_dim);
            };
            gemv_fuse(ly.w_q_ring, x_cur, q_ring);
            gemv_fuse(ly.w_k_ring, x_cur, k_ring_raw);
            gemv_fuse(ly.w_ring_ctrl, x_cur, ctrl_raw);

            float* k_ring_l = k_ring_all + l * H * 256;
            float* v_ring_l = v_ring_all + l * H * 256;
            silinative_vring_step_sm86<<<1, D, 0, rt.stream>>>(
                x_cur, q_ring, k_ring_raw, ctrl_raw, k_ring_l, v_ring_l, y_cell, conv_pos, H);
            gemv_fuse(ly.w_mem_out, y_cell, x_tmp);
            silinative_vring_mix_sm86<<<1, D, 0, rt.stream>>>(x_cur, x_tmp, ctrl_raw, 0.25f, y_cell, D);

            // G-ALIGN-2 Cayley-Woodbury tangent steering on residual state
            silinative_sm86::silinative_cayley_woodbury_r4_sm86<<<1, 256, 0, rt.stream>>>(
                y_cell, reinterpret_cast<const float4*>(ly.d_wb_a),
                reinterpret_cast<const float4*>(ly.d_wb_b), x_cur, 0.35f, D);

            gemv_fuse(ly.w_omega, x_cur, ffn_gate); // 3*H*8 = 384 <= 800
            silinative_sm86::silinative_cayley_su2_sfast_step_sm86<<<1, H * 32, 0, rt.stream>>>(
                x_cur, reinterpret_cast<const float3*>(ffn_gate), ly.d_omega_scale,
                ly.d_w_q_fast, s_fast_all + l * H * 1024, u_all + l * H * 8, y_cell,
                0.25f, 0.90f, 0.15f, 1.0e-6f, H);
            gemv_fuse(ly.w_cell_out, y_cell, x_tmp);
            silinative_sphere_resid_sm86<<<1, D, 0, rt.stream>>>(x_cur, x_tmp, 0.25f, y_cell, D);

            gemv_fuse(ly.w_gate, y_cell, ffn_gate);
            gemv_fuse(ly.w_up, y_cell, ffn_up);
            silinative_swiglu_mul_sm86<<<(D_FF + 255) / 256, 256, 0, rt.stream>>>(ffn_gate, ffn_up, D_FF);
            gemv_fuse(ly.w_down, ffn_gate, x_tmp);
            silinative_sphere_resid_sm86<<<1, D, 0, rt.stream>>>(y_cell, x_tmp, 0.25f, x_cur, D);
        }

        holosphere_v4_head_sm86::holosphere_v4_monarch2_bias_fwht_head_sm86<<<1, 512, 0, rt.stream>>>(
            x_cur, d_b1, d_b2, d_bias, logits);
        silinative_argmax_256_sm86<<<1, 256, 0, rt.stream>>>(logits, tok_out, score_out);

        CUDA_OK(cudaStreamEndCapture(rt.stream, &rt.graph));
        CUDA_OK(cudaGraphInstantiate(&rt.graph_exec, rt.graph, nullptr, nullptr, 0));
        rt.graph_ready = true;
    }

    // Complete 1st live 6L SECDED boot contract pass
    if (silinative_decode_step_zero_malloc(&rt, 256, 10000u) != 0) {
        std::fprintf(stderr, "Boot step failed\n");
        std::exit(1);
    }
    auto t_cold1 = std::chrono::steady_clock::now();
    out.boot_cold_init_ms = std::chrono::duration<double, std::milli>(t_cold1 - t_cold0).count();

    // 50-trial Boot Self-Test Contract Latency (< 2 ms gate: full 6L SECDED sweep + Razor canary verify)
    std::vector<double> boot_ms;
    boot_ms.reserve(50);
    for (int bi = 0; bi < 50; ++bi) {
        auto b0 = std::chrono::steady_clock::now();
        std::memset(rt.host_canary, 0, sizeof(*rt.host_canary));
        int rc = silinative_decode_step_zero_malloc(&rt, 65 + (bi & 31), 10000u);
        uint32_t sec = __atomic_load_n(&rt.host_canary->sec_count_u32, __ATOMIC_ACQUIRE);
        uint32_t ded = __atomic_load_n(&rt.host_canary->ded_count_u32, __ATOMIC_ACQUIRE);
        auto b1 = std::chrono::steady_clock::now();
        if (rc != 0 || sec != 0u || ded != 0u) {
            std::fprintf(stderr, "Boot selftest SECDED/PLC failed rc=%d sec=%u ded=%u\n", rc, sec, ded);
            std::exit(1);
        }
        boot_ms.push_back(std::chrono::duration<double, std::milli>(b1 - b0).count());
    }
    out.boot_contract_median_ms = median_of(boot_ms);
    out.boot_contract_p95_ms = p95_of(boot_ms);

    // Warmup 100 steps, then measure 1000 steps of silinative_decode_step_zero_malloc
    reset_u_state();
    for (int wi = 0; wi < 100; ++wi) {
        if (silinative_decode_step_zero_malloc(&rt, (wi & 127), 10000u) != 0) {
            std::fprintf(stderr, "Warmup decode failed\n");
            std::exit(1);
        }
    }

    std::vector<double> step_ms(1000, 0.0);
    size_t vram_free_before = 0, vram_tot = 0;
    CUDA_OK(cudaMemGetInfo(&vram_free_before, &vram_tot));
    struct mallinfo2 mi_before = mallinfo2();

    for (int ti = 0; ti < 1000; ++ti) {
        auto s0 = std::chrono::steady_clock::now();
        int rc = silinative_decode_step_zero_malloc(&rt, 32 + (ti % 95), 10000u);
        auto s1 = std::chrono::steady_clock::now();
        if (rc != 0) {
            std::fprintf(stderr, "Measured decode step failed rc=%d\n", rc);
            std::exit(1);
        }
        step_ms[static_cast<size_t>(ti)] = std::chrono::duration<double, std::milli>(s1 - s0).count();
    }

    struct mallinfo2 mi_after = mallinfo2();
    size_t vram_free_after = 0;
    CUDA_OK(cudaMemGetInfo(&vram_free_after, &vram_tot));

    out.host_heap_delta_bytes = (mi_after.uordblks > mi_before.uordblks) ? (mi_after.uordblks - mi_before.uordblks) : 0u;
    out.device_free_vram_delta_bytes = (vram_free_before > vram_free_after) ? (vram_free_before - vram_free_after) : 0u;
    out.decode_6l_median_ms = median_of(step_ms);
    out.decode_6l_p95_ms = p95_of(step_ms);
    out.decode_6l_tok_per_s = 1000.0 / out.decode_6l_median_ms;
    out.decode_clean_sec = static_cast<int>(rt.host_canary->sec_count_u32);
    out.decode_clean_ded = static_cast<int>(rt.host_canary->ded_count_u32);

    // 30 kHz PLC ScanCycle Watchdog Checks + Live GPU DED Injection -> SafeHalt
    {
        silinative_sm86::SiliNativePlcGovernor gov{};
        gov.slew_kr_q16 = 3;
        gov.piwl_lim_min_q16 = -10;
        gov.piwl_lim_max_q16 = 10;
        gov.scan_deadline_ns = silinative_sm86::PLC_SCAN_PERIOD_NS;

        auto a1 = silinative_sm86::plc_scan_cycle_step(gov, 10, 5, 20000u, rt.host_canary);
        auto a2 = silinative_sm86::plc_scan_cycle_step(gov, 10, 5, 20000u, rt.host_canary);
        auto a3 = silinative_sm86::plc_scan_cycle_step(gov, 10, 5, 20000u, rt.host_canary);
        auto a4 = silinative_sm86::plc_scan_cycle_step(gov, 10, 5, 20000u, rt.host_canary);
        out.plc_rmp_ok = (a1 == silinative_sm86::WatchdogAction::RAMP_SLEW_CAPPED &&
                          a2 == silinative_sm86::WatchdogAction::RAMP_SLEW_CAPPED &&
                          a3 == silinative_sm86::WatchdogAction::RAMP_SLEW_CAPPED &&
                          a4 == silinative_sm86::WatchdogAction::CONTINUE &&
                          gov.current_val_q16 == 10);
        out.plc_continue_ok = (a4 == silinative_sm86::WatchdogAction::CONTINUE);

        // Saturate PIWL integrator at 10, then test zero-lag reversal
        for (int k = 0; k < 5; ++k) {
            silinative_sm86::plc_scan_cycle_step(gov, 10, 5, 20000u, rt.host_canary);
        }
        int32_t sat_val = gov.piwl_integ_q16;
        silinative_sm86::plc_scan_cycle_step(gov, 10, -2, 20000u, rt.host_canary);
        out.plc_piwl_ok = (sat_val == 10 && gov.piwl_integ_q16 == 8);

        // Overrun 33,334 ns > 33,333 ns
        silinative_sm86::SiliNativePlcGovernor gov_over = gov;
        auto a_over = silinative_sm86::plc_scan_cycle_step(gov_over, 10, 0, 33334u, rt.host_canary);
        out.plc_overrun_safehalt_ok = (a_over == silinative_sm86::WatchdogAction::SAFE_HALT_DEADLINE_OVERRUN && gov_over.safe_halted);

        // Live GPU DED injection into layer 0 w_q_ring -> silinative_decode_step_zero_malloc catches -2!
        uint64_t orig_w = layers[0].w_q_ring.h_w_u64[0];
        uint64_t ded_w = orig_w ^ (1ULL << 0) ^ (1ULL << 4);
        CUDA_OK(cudaMemcpy(layers[0].w_q_ring.d_w_u64, &ded_w, sizeof(uint64_t), cudaMemcpyHostToDevice));
        std::memset(rt.host_canary, 0, sizeof(*rt.host_canary));
        int rc_step_with_ded = silinative_decode_step_zero_malloc(&rt, 42, 10000u); // runs graph, sets dev_canary->ded=1
        int rc_next_step = silinative_decode_step_zero_malloc(&rt, 43, 10000u);     // 0-cycle SafeHalt BEFORE launch!
        out.plc_live_gpu_ded_safehalt_ok = (rc_step_with_ded == 0 &&
                                            rt.host_canary->ded_count_u32 >= 1u &&
                                            rc_next_step == -2 &&
                                            rt.governor.safe_halted);
        CUDA_OK(cudaMemcpy(layers[0].w_q_ring.d_w_u64, &orig_w, sizeof(uint64_t), cudaMemcpyHostToDevice));
    }

    silinative_runtime_destroy(&rt);
    for (int l = 0; l < L; ++l) {
        layers[size_t(l)].w_q_ring.free_dev();
        layers[size_t(l)].w_k_ring.free_dev();
        layers[size_t(l)].w_ring_ctrl.free_dev();
        layers[size_t(l)].w_mem_out.free_dev();
        layers[size_t(l)].w_omega.free_dev();
        layers[size_t(l)].w_cell_out.free_dev();
        layers[size_t(l)].w_gate.free_dev();
        layers[size_t(l)].w_up.free_dev();
        layers[size_t(l)].w_down.free_dev();
        CUDA_OK(cudaFree(layers[size_t(l)].d_wb_a));
        CUDA_OK(cudaFree(layers[size_t(l)].d_wb_b));
        CUDA_OK(cudaFree(layers[size_t(l)].d_omega_scale));
        CUDA_OK(cudaFree(layers[size_t(l)].d_w_q_fast));
    }
    CUDA_OK(cudaFree(d_conv_w));
    CUDA_OK(cudaFree(d_b1));
    CUDA_OK(cudaFree(d_b2));
    CUDA_OK(cudaFree(d_bias));

    out.pass = (out.arena_slab_bytes == 1240064u) &&
               (out.state_snapshot_bytes == 610308u) &&
               (out.boot_contract_median_ms < 2.0) &&
               (out.host_heap_delta_bytes == 0u) &&
               (out.device_free_vram_delta_bytes == 0u) &&
               (out.decode_clean_sec == 0) &&
               (out.decode_clean_ded == 0) &&
               out.plc_continue_ok && out.plc_rmp_ok && out.plc_piwl_ok &&
               out.plc_overrun_safehalt_ok && out.plc_live_gpu_ded_safehalt_ok;
    return out;
}

} // namespace s180b_gpu

int main(int argc, char** argv) {
    const char* out_path = nullptr;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--json-out") == 0 && (i + 1) < argc) {
            out_path = argv[++i];
        }
    }

    int dev_count = 0;
    CUDA_OK(cudaGetDeviceCount(&dev_count));
    if (dev_count <= 0) {
        std::fprintf(stderr, "No CUDA device available\n");
        return 1;
    }
    CUDA_OK(cudaSetDevice(0));
    cudaDeviceProp prop{};
    CUDA_OK(cudaGetDeviceProperties(&prop, 0));

    // Warm CUDA context cleanly
    CUDA_OK(cudaFree(nullptr));

    auto t_wall0 = std::chrono::steady_clock::now();
    s180b_gpu::SplitMix64 rng(20261127ULL);

    auto cu1 = s180b_gpu::run_kg_cu1(rng);
    auto cu2 = s180b_gpu::run_kg_cu2(rng);
    auto cu3 = s180b_gpu::run_kg_cu3(rng);

    auto t_wall1 = std::chrono::steady_clock::now();
    double total_wall_s = std::chrono::duration<double>(t_wall1 - t_wall0).count();

    char buf[65536];
    int pos = 0;
    auto app = [&](const char* fmt, auto... args) {
        int n = std::snprintf(buf + pos, sizeof(buf) - size_t(pos), fmt, args...);
        if (n > 0) pos += n;
    };

    app("{\n");
    app("  \"schema\": \"aletheia.s180b.gpu_bench.v1\",\n");
    app("  \"device_name\": \"%s\",\n", prop.name);
    app("  \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
    app("  \"total_wall_s\": %.6f,\n", total_wall_s);
    app("  \"energy_power_status\": \"UNCONTROLLED_LAPTOP_NOT_CLAIMED\",\n");

    app("  \"kg_cu1\": {\n");
    app("    \"pass\": %s,\n", cu1.pass ? "true" : "false");
    app("    \"secded_codewords_checked\": %d,\n", cu1.secded_codewords_checked);
    app("    \"secded_clean_sec_count\": %d,\n", cu1.secded_clean_sec_count);
    app("    \"secded_clean_ded_count\": %d,\n", cu1.secded_clean_ded_count);
    app("    \"secded_clean_max_err\": %.12g,\n", cu1.secded_clean_max_err);
    app("    \"sec_positions_healed\": %d,\n", cu1.sec_positions_healed);
    app("    \"sec_healed_max_err\": %.12g,\n", cu1.sec_healed_max_err);
    app("    \"ded_pairs_caught\": %d,\n", cu1.ded_pairs_caught);
    app("    \"ded_safehalt_triggered\": %s,\n", cu1.ded_safehalt_triggered ? "true" : "false");
    app("    \"parity_shapes\": [\n");
    for (size_t i = 0; i < cu1.parity_shapes.size(); ++i) {
        const auto& p = cu1.parity_shapes[i];
        app("      {\"out_dim\": %d, \"in_dim\": %d, \"fp32_r8_max_err\": %.12g, \"fp32_r32_max_err\": %.12g, \"dp4a_r8_max_err\": %.12g}%s\n",
            p.out_dim, p.in_dim, p.fp32_r8_max_err, p.fp32_r32_max_err, p.dp4a_r8_max_err,
            (i + 1 < cu1.parity_shapes.size()) ? "," : "");
    }
    app("    ],\n");
    app("    \"woodbury_random_vectors\": %d,\n", cu1.woodbury_random_vectors);
    app("    \"woodbury_random_max_norm2_drift\": %.12g,\n", cu1.woodbury_random_max_norm2_drift);
    app("    \"woodbury_random_max_fp64_err\": %.12g,\n", cu1.woodbury_random_max_fp64_err);
    app("    \"euclidean_ctrl_max_norm2_drift\": %.12g,\n", cu1.euclidean_ctrl_max_norm2_drift);
    app("    \"woodbury_corners\": [\n");
    for (size_t i = 0; i < cu1.woodbury_corners.size(); ++i) {
        const auto& c = cu1.woodbury_corners[i];
        app("      {\"name\": \"%s\", \"norm2_drift\": %.12g, \"fp64_err\": %.12g, \"pass\": %s}%s\n",
            c.name.c_str(), c.norm2_drift, c.fp64_err, c.pass ? "true" : "false",
            (i + 1 < cu1.woodbury_corners.size()) ? "," : "");
    }
    app("    ]\n");
    app("  },\n");

    app("  \"kg_cu2\": {\n");
    app("    \"pass\": %s,\n", cu2.pass ? "true" : "false");
    app("    \"all_shapes_fp32_r8_ge_1p15\": %s,\n", cu2.all_shapes_fp32_r8_ge_1p15 ? "true" : "false");
    app("    \"all_shapes_best_fused_ge_1p15\": %s,\n", cu2.all_shapes_best_fused_ge_1p15 ? "true" : "false");
    app("    \"all_woodbury_le_15pct\": %s,\n", cu2.all_woodbury_le_15pct ? "true" : "false");
    app("    \"shapes\": [\n");
    for (size_t i = 0; i < cu2.shapes.size(); ++i) {
        const auto& s = cu2.shapes[i];
        app("      {\"family\": \"%s\", \"out_dim\": %d, \"in_dim\": %d, "
            "\"event_unfused_r8_us\": %.6f, \"event_unfused_r32_us\": %.6f, "
            "\"event_fused_s180_fp32_r8_us\": %.6f, \"event_fused_s180_dp4a_r8_us\": %.6f, \"event_fused_s180b_fp32_r32_us\": %.6f, "
            "\"graph_unfused_r8_us\": %.6f, \"graph_unfused_r32_us\": %.6f, "
            "\"graph_fused_s180_fp32_r8_us\": %.6f, \"graph_fused_s180_dp4a_r8_us\": %.6f, \"graph_fused_s180b_fp32_r32_us\": %.6f, "
            "\"graph_speedup_s180_r8_vs_unfused_r8\": %.6f, \"graph_speedup_s180_dp4a_vs_unfused_r8\": %.6f, "
            "\"graph_speedup_s180b_r32_vs_unfused_r8\": %.6f, \"graph_speedup_s180b_r32_vs_unfused_r32\": %.6f, "
            "\"event_speedup_s180_r8_vs_unfused_r8\": %.6f, \"event_speedup_s180b_r32_vs_unfused_r32\": %.6f}%s\n",
            s.family.c_str(), s.out_dim, s.in_dim,
            s.event_unfused_r8_us, s.event_unfused_r32_us,
            s.event_fused_s180_fp32_r8_us, s.event_fused_s180_dp4a_r8_us, s.event_fused_s180b_fp32_r32_us,
            s.graph_unfused_r8_us, s.graph_unfused_r32_us,
            s.graph_fused_s180_fp32_r8_us, s.graph_fused_s180_dp4a_r8_us, s.graph_fused_s180b_fp32_r32_us,
            s.graph_speedup_s180_r8_vs_unfused_r8, s.graph_speedup_s180_dp4a_vs_unfused_r8,
            s.graph_speedup_s180b_r32_vs_unfused_r8, s.graph_speedup_s180b_r32_vs_unfused_r32,
            s.event_speedup_s180_r8_vs_unfused_r8, s.event_speedup_s180b_r32_vs_unfused_r32,
            (i + 1 < cu2.shapes.size()) ? "," : "");
    }
    app("    ],\n");
    app("    \"woodbury_vs_euclidean\": [\n");
    for (size_t i = 0; i < cu2.woodbury.size(); ++i) {
        const auto& w = cu2.woodbury[i];
        app("      {\"d_model\": %d, \"event_euclid_us\": %.6f, \"event_woodbury_us\": %.6f, \"event_overhead_frac\": %.6f, "
            "\"graph_euclid_us\": %.6f, \"graph_woodbury_us\": %.6f, \"graph_overhead_frac\": %.6f}%s\n",
            w.d_model, w.event_euclid_us, w.event_woodbury_us, w.event_overhead_frac,
            w.graph_euclid_us, w.graph_woodbury_us, w.graph_overhead_frac,
            (i + 1 < cu2.woodbury.size()) ? "," : "");
    }
    app("    ]\n");
    app("  },\n");

    app("  \"kg_cu3\": {\n");
    app("    \"pass\": %s,\n", cu3.pass ? "true" : "false");
    app("    \"arena_slab_bytes\": %zu,\n", cu3.arena_slab_bytes);
    app("    \"state_snapshot_bytes\": %zu,\n", cu3.state_snapshot_bytes);
    app("    \"total_a16_blocks\": %d,\n", cu3.total_a16_blocks);
    app("    \"boot_cold_init_ms\": %.6f,\n", cu3.boot_cold_init_ms);
    app("    \"boot_contract_median_ms\": %.6f,\n", cu3.boot_contract_median_ms);
    app("    \"boot_contract_p95_ms\": %.6f,\n", cu3.boot_contract_p95_ms);
    app("    \"decode_6l_median_ms\": %.6f,\n", cu3.decode_6l_median_ms);
    app("    \"decode_6l_p95_ms\": %.6f,\n", cu3.decode_6l_p95_ms);
    app("    \"decode_6l_tok_per_s\": %.4f,\n", cu3.decode_6l_tok_per_s);
    app("    \"host_heap_delta_bytes\": %zu,\n", cu3.host_heap_delta_bytes);
    app("    \"device_free_vram_delta_bytes\": %zu,\n", cu3.device_free_vram_delta_bytes);
    app("    \"decode_clean_sec\": %d,\n", cu3.decode_clean_sec);
    app("    \"decode_clean_ded\": %d,\n", cu3.decode_clean_ded);
    app("    \"plc_continue_ok\": %s,\n", cu3.plc_continue_ok ? "true" : "false");
    app("    \"plc_rmp_ok\": %s,\n", cu3.plc_rmp_ok ? "true" : "false");
    app("    \"plc_piwl_ok\": %s,\n", cu3.plc_piwl_ok ? "true" : "false");
    app("    \"plc_overrun_safehalt_ok\": %s,\n", cu3.plc_overrun_safehalt_ok ? "true" : "false");
    app("    \"plc_live_gpu_ded_safehalt_ok\": %s\n", cu3.plc_live_gpu_ded_safehalt_ok ? "true" : "false");
    app("  }\n");
    app("}\n");

    if (out_path != nullptr) {
        std::ofstream ofs(out_path, std::ios::binary);
        ofs.write(buf, pos);
    } else {
        std::fwrite(buf, 1, size_t(pos), stdout);
    }
    CUDA_OK(cudaDeviceReset());
    return 0;
}
