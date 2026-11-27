// SPDX-License-Identifier: Apache-2.0
// ============================================================================
// Track S180c (EXP-Q74e): Live RTX 3080 (sm_86) Pure C++20/CUDA
// Universal Timescale-Hoisting Optimization Benchmark
//   - Zero Python / PyTorch inside the benchmark binary
//   - Direct inclusion of S180 kernels (silinative_a16_lora4_sm86.cu) and
//     S159 Monarch-2 + FWHT_256 x bent4 head (s159_monarch2_head_launcher_sm86.cu)
//   - KG-H1: Hoisted 8x8 Woodbury inverse M^{-1} (precomputed ONCE per update
//            into a 256 B constant buffer) + Pre-Kernel u[4] (A_rot @ x_rot)
//            with <= 48-reg A_16 bulk+epilogue kernel (0 B stack/spill, 0 LDL/STL)
//   - KG-H2: Hoisted HoloSphere-V5 6L dp4a CUDA Graph throughput (>= 1,800 tok/s,
//            < 0.56 ms/tok, boot < 1 ms, 0 B arena delta over 1,000 steps)
//   - KG-H3: Exact Frozen-Prefix L0..L9 Timescale Hoist across 2P = 16
//            antithetic mid-stack LoRA-ES rollouts on 28L Qwen2.5-1.5B shape
//            (<= 1e-5 parity, >= 1.35x speedup)
//
// Compile (temp binary only; delete post-run so ELF = 0 in expedition/):
//   nvcc -O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings
//     -Xcompiler -Wall,-Wextra,-Werror s180c_hoist_bench.cu -o /tmp/s180c_bench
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

namespace s180c_gpu {

// ----------------------------------------------------------------------------
// 256 B Constant Buffers for Timescale-Hoisted 8x8 Woodbury Inverse M^{-1}
// ----------------------------------------------------------------------------
__constant__ float c_wb_inv_256b[64];      // Exact 256 B (8x8 FP32) for single-layer KG-H1
__constant__ float c_wb_inv_6l[6][64];     // 6 x 256 B slots for 6L HoloSphere-V5 KG-H2

// ----------------------------------------------------------------------------
// Shared Device Inline Helpers (0 B stack, 0 B spill)
// ----------------------------------------------------------------------------

__device__ __forceinline__ void eval_a16_row_secded_fp32(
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

__device__ __forceinline__ void eval_a16_row_secded_dp4a(
    bool active_row,
    const uint64_t* row_u64,
    const __half* row_sc,
    int g_local,
    int g_glob,
    int tile_g32,
    const int32_t* smem_x_q8,
    const float* smem_x_sc,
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
        sc = __half2float(__ldg(&row_sc[g_glob])) * smem_x_sc[g_local];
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
        int32_t idot32 = silinative_sm86::a16_nibble_dp4a16_xrot(w0, smem_x_q8 + g_local * 8 + 0)
                       + silinative_sm86::a16_nibble_dp4a16_xrot(w1, smem_x_q8 + g_local * 8 + 4);
        acc_bulk = fmaf(float(idot32), sc, acc_bulk);
    }
}

__device__ __forceinline__ float4 h4_rot_f4(float4 xv) {
    float s01 = xv.x + xv.y;
    float d01 = xv.x - xv.y;
    float s23 = xv.z + xv.w;
    float d23 = xv.z - xv.w;
    return make_float4(
        0.5f * (s01 + s23),
        0.5f * (d01 + d23),
        0.5f * (s01 - s23),
        0.5f * (d01 - d23)
    );
}

// ----------------------------------------------------------------------------
// KG-H1A: Update-Time 8x8 Woodbury Inverse Precompute (ONCE per update, NOT per token)
// Computes M = I_8 - 0.5 * alpha_scale * V^T U and solves M^{-1} into 256 B buffer.
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(256, 2)
void silinative_precompute_woodbury_inv8_sm86(
    const float4* __restrict__ a_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ m_inv_out_64,
    float alpha_scale,
    int d_model
) {
    __shared__ float smem_aug[8][16]; // 512 B: [M | I_8]

    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;

    float m0 = 0.0f, m1 = 0.0f, m2 = 0.0f, m3 = 0.0f;
    float m4 = 0.0f, m5 = 0.0f, m6 = 0.0f, m7 = 0.0f;

    for (int i = lane; i < d_model; i += 32) {
        float4 av = __ldg(&a_f4[i]);
        float4 bv = __ldg(&b_f4[i]);
        float vw = 0.0f;
        if (warp_id == 0) vw = av.x;
        else if (warp_id == 1) vw = av.y;
        else if (warp_id == 2) vw = av.z;
        else if (warp_id == 3) vw = av.w;
        else if (warp_id == 4) vw = bv.x;
        else if (warp_id == 5) vw = bv.y;
        else if (warp_id == 6) vw = bv.z;
        else vw = bv.w;

        m0 = fmaf(vw, bv.x, m0);
        m1 = fmaf(vw, bv.y, m1);
        m2 = fmaf(vw, bv.z, m2);
        m3 = fmaf(vw, bv.w, m3);
        m4 = fmaf(vw, -av.x, m4);
        m5 = fmaf(vw, -av.y, m5);
        m6 = fmaf(vw, -av.z, m6);
        m7 = fmaf(vw, -av.w, m7);
    }

    m0 = silinative_sm86::warp_sum_32(m0); m1 = silinative_sm86::warp_sum_32(m1);
    m2 = silinative_sm86::warp_sum_32(m2); m3 = silinative_sm86::warp_sum_32(m3);
    m4 = silinative_sm86::warp_sum_32(m4); m5 = silinative_sm86::warp_sum_32(m5);
    m6 = silinative_sm86::warp_sum_32(m6); m7 = silinative_sm86::warp_sum_32(m7);

    if (lane == 0) {
        const float half_s = 0.5f * alpha_scale;
        smem_aug[warp_id][0] = ((warp_id == 0) ? 1.0f : 0.0f) - half_s * m0;
        smem_aug[warp_id][1] = ((warp_id == 1) ? 1.0f : 0.0f) - half_s * m1;
        smem_aug[warp_id][2] = ((warp_id == 2) ? 1.0f : 0.0f) - half_s * m2;
        smem_aug[warp_id][3] = ((warp_id == 3) ? 1.0f : 0.0f) - half_s * m3;
        smem_aug[warp_id][4] = ((warp_id == 4) ? 1.0f : 0.0f) - half_s * m4;
        smem_aug[warp_id][5] = ((warp_id == 5) ? 1.0f : 0.0f) - half_s * m5;
        smem_aug[warp_id][6] = ((warp_id == 6) ? 1.0f : 0.0f) - half_s * m6;
        smem_aug[warp_id][7] = ((warp_id == 7) ? 1.0f : 0.0f) - half_s * m7;
        for (int c = 0; c < 8; ++c) {
            smem_aug[warp_id][8 + c] = (warp_id == c) ? 1.0f : 0.0f;
        }
    }
    __syncthreads();

    if (warp_id == 0) {
        #pragma unroll 1
        for (int col = 0; col < 8; ++col) {
            float best_val = (lane >= col && lane < 8) ? fabsf(smem_aug[lane][col]) : -1.0f;
            int best_row = lane;
            #pragma unroll
            for (int mask = 4; mask >= 1; mask >>= 1) {
                float ov = __shfl_xor_sync(0xFFFFFFFFu, best_val, mask);
                int orow = __shfl_xor_sync(0xFFFFFFFFu, best_row, mask);
                bool take = (ov > best_val) || ((ov == best_val) && (orow < best_row));
                best_val = fmaxf(best_val, ov);
                best_row = take ? orow : best_row;
            }
            int piv = __shfl_sync(0xFFFFFFFFu, best_row, 0);
            if (piv != col && lane < 16) {
                float tmp = smem_aug[col][lane];
                smem_aug[col][lane] = smem_aug[piv][lane];
                smem_aug[piv][lane] = tmp;
            }
            __syncwarp();

            float inv_piv = 1.0f / smem_aug[col][col];
            if (lane < 16) {
                smem_aug[col][lane] *= inv_piv;
            }
            __syncwarp();

            #pragma unroll
            for (int r = 0; r < 8; ++r) {
                if (r != col) {
                    float factor = smem_aug[r][col];
                    __syncwarp();
                    if (lane < 16) {
                        smem_aug[r][lane] = fmaf(-factor, smem_aug[col][lane], smem_aug[r][lane]);
                    }
                    __syncwarp();
                } else {
                    __syncwarp();
                    __syncwarp();
                }
            }
        }
    }
    __syncthreads();

    if (tid < 64) {
        int r = tid >> 3;
        int c = tid & 7;
        m_inv_out_64[tid] = smem_aug[r][8 + c];
    }
}

// ----------------------------------------------------------------------------
// KG-H1B: Per-Token Hoisted Cayley-Woodbury r=4 Decode Kernel
// Consumes precomputed 256 B constant buffer c_wb_inv_256b (0 Gauss-Jordan, 0 divisions!)
// ----------------------------------------------------------------------------

__device__ __forceinline__ void cayley_woodbury_r4_hoisted_4warp_impl(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    float alpha_scale,
    int d_model,
    const float4* __restrict__ cinv4
) {
    __shared__ float4 sw[4][2];
    __shared__ float sc_buf[8];

    const int tid = threadIdx.x;
    const int wid = tid >> 5;
    const int lane = tid & 31;

    float z0 = 0.0f, z1 = 0.0f, z2 = 0.0f, z3 = 0.0f;
    float z4 = 0.0f, z5 = 0.0f, z6 = 0.0f, z7 = 0.0f;

    for (int i = tid; i < d_model; i += 128) {
        float xi = __ldg(&x_in[i]);
        float4 av = __ldg(&a_f4[i]);
        float4 bv = __ldg(&b_f4[i]);
        z0 = fmaf(av.x, xi, z0); z1 = fmaf(av.y, xi, z1);
        z2 = fmaf(av.z, xi, z2); z3 = fmaf(av.w, xi, z3);
        z4 = fmaf(bv.x, xi, z4); z5 = fmaf(bv.y, xi, z5);
        z6 = fmaf(bv.z, xi, z6); z7 = fmaf(bv.w, xi, z7);
    }

    z0 = silinative_sm86::warp_sum_32(z0); z1 = silinative_sm86::warp_sum_32(z1);
    z2 = silinative_sm86::warp_sum_32(z2); z3 = silinative_sm86::warp_sum_32(z3);
    z4 = silinative_sm86::warp_sum_32(z4); z5 = silinative_sm86::warp_sum_32(z5);
    z6 = silinative_sm86::warp_sum_32(z6); z7 = silinative_sm86::warp_sum_32(z7);

    if (lane == 0) {
        sw[wid][0] = make_float4(z0, z1, z2, z3);
        sw[wid][1] = make_float4(z4, z5, z6, z7);
    }
    __syncthreads();

    if (wid == 0 && lane < 8) {
        float4 s0 = sw[0][0], s1 = sw[1][0], s2 = sw[2][0], s3 = sw[3][0];
        float4 t0 = sw[0][1], t1 = sw[1][1], t2 = sw[2][1], t3 = sw[3][1];
        float4 zv0 = make_float4(s0.x + s1.x + s2.x + s3.x, s0.y + s1.y + s2.y + s3.y,
                                 s0.z + s1.z + s2.z + s3.z, s0.w + s1.w + s2.w + s3.w);
        float4 zv1 = make_float4(t0.x + t1.x + t2.x + t3.x, t0.y + t1.y + t2.y + t3.y,
                                 t0.z + t1.z + t2.z + t3.z, t0.w + t1.w + t2.w + t3.w);
        float4 r0 = cinv4[lane * 2 + 0];
        float4 r1 = cinv4[lane * 2 + 1];
        sc_buf[lane] = alpha_scale * (
            fmaf(r0.x, zv0.x, fmaf(r0.y, zv0.y, fmaf(r0.z, zv0.z, r0.w * zv0.w)))
            + fmaf(r1.x, zv1.x, fmaf(r1.y, zv1.y, fmaf(r1.z, zv1.z, r1.w * zv1.w)))
        );
    }
    __syncthreads();

    const float4 c03 = *reinterpret_cast<const float4*>(&sc_buf[0]);
    const float4 c47 = *reinterpret_cast<const float4*>(&sc_buf[4]);

    for (int i = tid; i < d_model; i += 128) {
        float4 av = __ldg(&a_f4[i]);
        float4 bv = __ldg(&b_f4[i]);
        float delta = fmaf(bv.x, c03.x, fmaf(bv.y, c03.y, fmaf(bv.z, c03.z, bv.w * c03.w)))
                    - fmaf(av.x, c47.x, fmaf(av.y, c47.y, fmaf(av.z, c47.z, av.w * c47.w)));
        y_out[i] = x_in[i] + delta;
    }
}

__global__ __launch_bounds__(128, 4)
void silinative_cayley_woodbury_r4_hoisted_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    float alpha_scale,
    int d_model
) {
    cayley_woodbury_r4_hoisted_4warp_impl(
        x_in, a_f4, b_f4, y_out, alpha_scale, d_model,
        reinterpret_cast<const float4*>(c_wb_inv_256b)
    );
}

// Multi-layer constant slot variant for 6L HoloSphere-V5 (uses c_wb_inv_6l[layer_idx])
__global__ __launch_bounds__(128, 4)
void silinative_cayley_woodbury_r4_hoisted_6l_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    float alpha_scale,
    int d_model,
    int layer_idx
) {
    cayley_woodbury_r4_hoisted_4warp_impl(
        x_in, a_f4, b_f4, y_out, alpha_scale, d_model,
        reinterpret_cast<const float4*>(c_wb_inv_6l[layer_idx])
    );
}

// Euclidean matched baseline (identical to S180b)
__global__ __launch_bounds__(256, 2)
void euclidean_lora_r4_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_f4,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    float alpha_scale,
    int d_model
) {
    __shared__ float4 smem_u_warp[8];
    __shared__ float4 smem_u;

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
            s.x += sw.x; s.y += sw.y; s.z += sw.z; s.w += sw.w;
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
// KG-H1C: Pre-Kernel u[4] = A_rot @ x_rot + <= 48-Reg Hoisted A_16 Bulk+Epilogue
// Eliminates 26.9 MB redundant L2 reads of a_rot AND drops A_16 regs to <= 48!
// ----------------------------------------------------------------------------

__global__ __launch_bounds__(256, 4)
void silinative_precompute_u4_h4_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_rot_f4, // [4, in_dim / 4]
    float4* __restrict__ u4_out,
    int in_dim
) {
    __shared__ float4 smem_u_warp[8];
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    const int in_f4 = in_dim >> 2;
    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);

    float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;
    for (int i = tid; i < in_f4; i += 256) {
        float4 xr = h4_rot_f4(__ldg(&x_g4[i]));
        float4 a0 = __ldg(&a_rot_f4[0 * in_f4 + i]);
        float4 a1 = __ldg(&a_rot_f4[1 * in_f4 + i]);
        float4 a2 = __ldg(&a_rot_f4[2 * in_f4 + i]);
        float4 a3 = __ldg(&a_rot_f4[3 * in_f4 + i]);
        u0 = fmaf(a0.x, xr.x, fmaf(a0.y, xr.y, fmaf(a0.z, xr.z, fmaf(a0.w, xr.w, u0))));
        u1 = fmaf(a1.x, xr.x, fmaf(a1.y, xr.y, fmaf(a1.z, xr.z, fmaf(a1.w, xr.w, u1))));
        u2 = fmaf(a2.x, xr.x, fmaf(a2.y, xr.y, fmaf(a2.z, xr.z, fmaf(a2.w, xr.w, u2))));
        u3 = fmaf(a3.x, xr.x, fmaf(a3.y, xr.y, fmaf(a3.z, xr.z, fmaf(a3.w, xr.w, u3))));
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
            s.x += sw.x; s.y += sw.y; s.z += sw.z; s.w += sw.w;
        }
        u4_out[0] = s;
    }
}

__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_hoisted_u4_fp32_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    const float4* __restrict__ u4_in,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    float lora_alpha,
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
            smem_x_rot4[i] = h4_rot_f4(__ldg(&x_g4[tile_base_f4 + i]));
        }
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded_fp32(active_row, row_u64, row_sc, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc_bulk);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    if (active_row && hlane == 0) {
        float4 uv = __ldg(u4_in);
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_hoisted_u4_dp4a_gemv_sm86(
    const float* __restrict__ x_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    const float4* __restrict__ u4_in,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    float lora_alpha,
    int out_dim,
    int in_dim
) {
    __shared__ int32_t smem_x_q8[silinative_sm86::TILE_K_F4]; // 1,024 B
    __shared__ float   smem_x_sc[silinative_sm86::TILE_K_G32]; // 128 B
    // Total SMEM: 1,152 B (no smem_x_rot4 needed because u[4] is hoisted!)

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

        for (int i = tid; i < silinative_sm86::TILE_K_F4; i += 128) {
            bool active_f4 = (i < tile_f4);
            float4 xr = active_f4 ? h4_rot_f4(__ldg(&x_g4[tile_base_f4 + i])) : make_float4(0.0f, 0.0f, 0.0f, 0.0f);
            float amax = fmaxf(fmaxf(fabsf(xr.x), fabsf(xr.y)), fmaxf(fabsf(xr.z), fabsf(xr.w)));
            #pragma unroll
            for (int mask = 4; mask >= 1; mask >>= 1) {
                amax = fmaxf(amax, __shfl_xor_sync(0xFFFFFFFFu, amax, mask));
            }
            float sc = (amax > 1.0e-12f) ? (amax * (1.0f / 127.0f)) : 1.0e-12f;
            float inv_sc = 1.0f / sc;
            if (active_f4) {
                int32_t q0 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.x * inv_sc)));
                int32_t q1 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.y * inv_sc)));
                int32_t q2 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.z * inv_sc)));
                int32_t q3 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.w * inv_sc)));
                smem_x_q8[i] = silinative_sm86::pack4_s8(q0, q1, q2, q3);
                if ((i & 7) == 0) {
                    smem_x_sc[i >> 3] = sc;
                }
            }
        }
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded_dp4a(active_row, row_u64, row_sc, g_local, g_glob, tile_g32, smem_x_q8, smem_x_sc, host_canary, lane, acc_bulk);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    if (active_row && hlane == 0) {
        float4 uv = __ldg(u4_in);
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

// Unfused baselines for apples-to-apples KG-H1 comparison (identical to S180b)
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
    __shared__ float4 smem_x_rot4[silinative_sm86::TILE_K_F4];

    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int hw_in_cta = tid >> 4;
    const int hlane = tid & 15;
    const int row = blockIdx.x * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const uint64_t* row_u64 = active_row ? (w_packed_u64 + int64_t(row) * int64_t(n_grp32_total * 2)) : nullptr;
    const __half* row_sc = active_row ? (w_scales_f16 + int64_t(row) * int64_t(n_grp32_total)) : nullptr;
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
            smem_x_rot4[i] = h4_rot_f4(__ldg(&x_g4[tile_base_f4 + i]));
        }
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded_fp32(active_row, row_u64, row_sc, g_local, g_glob, tile_g32, smem_x_rot4, host_canary, lane, acc_bulk);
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

__global__ __launch_bounds__(128, 4)
void unfused_lora4_add_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a_orig_f4,
    const float4* __restrict__ b_f4,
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
    if (lane == 0) smem_u_warp[warp_id] = make_float4(u0, u1, u2, u3);
    __syncthreads();

    if (tid == 0) {
        float4 s0 = smem_u_warp[0], s1 = smem_u_warp[1], s2 = smem_u_warp[2], s3 = smem_u_warp[3];
        smem_u = make_float4(s0.x + s1.x + s2.x + s3.x, s0.y + s1.y + s2.y + s3.y,
                             s0.z + s1.z + s2.z + s3.z, s0.w + s1.w + s2.w + s3.w);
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

// ----------------------------------------------------------------------------
// HoloSphere-V5 6L Glue Kernels + Batched Input-Hoist Helper for KG-H2
// ----------------------------------------------------------------------------

// Hoist shared x_rot_q8 + up to 3 u[4] vectors for projections sharing x_in (e.g. Q/K/Ctrl or Gate/Up)
__global__ __launch_bounds__(256, 2)
void silinative_precompute_xrot_q8_multi_u4_sm86(
    const float* __restrict__ x_in,
    const float4* __restrict__ a0_rot_f4,
    const float4* __restrict__ a1_rot_f4,
    const float4* __restrict__ a2_rot_f4,
    int32_t* __restrict__ x_q8_out,
    float* __restrict__ x_sc_out,
    float4* __restrict__ u4_out, // [n_proj]
    int in_dim,
    int n_proj
) {
    __shared__ float4 smem_u_warp[8][3]; // 384 B
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    const int in_f4 = in_dim >> 2;
    const float4* x_g4 = reinterpret_cast<const float4*>(x_in);

    float u0[3] = {0.0f, 0.0f, 0.0f};
    float u1[3] = {0.0f, 0.0f, 0.0f};
    float u2[3] = {0.0f, 0.0f, 0.0f};
    float u3[3] = {0.0f, 0.0f, 0.0f};

    for (int i = tid; i < in_f4; i += 256) {
        float4 xr = h4_rot_f4(__ldg(&x_g4[i]));
        float amax = fmaxf(fmaxf(fabsf(xr.x), fabsf(xr.y)), fmaxf(fabsf(xr.z), fabsf(xr.w)));
        #pragma unroll
        for (int mask = 4; mask >= 1; mask >>= 1) {
            amax = fmaxf(amax, __shfl_xor_sync(0xFFFFFFFFu, amax, mask));
        }
        float sc = (amax > 1.0e-12f) ? (amax * (1.0f / 127.0f)) : 1.0e-12f;
        float inv_sc = 1.0f / sc;
        int32_t q0 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.x * inv_sc)));
        int32_t q1 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.y * inv_sc)));
        int32_t q2 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.z * inv_sc)));
        int32_t q3 = __float2int_rn(fminf(127.0f, fmaxf(-127.0f, xr.w * inv_sc)));
        x_q8_out[i] = silinative_sm86::pack4_s8(q0, q1, q2, q3);
        if ((i & 7) == 0) {
            x_sc_out[i >> 3] = sc;
        }

        const float4* a_ptrs[3] = {a0_rot_f4, a1_rot_f4, a2_rot_f4};
        #pragma unroll
        for (int p = 0; p < 3; ++p) {
            if (p < n_proj) {
                float4 a0 = __ldg(&a_ptrs[p][0 * in_f4 + i]);
                float4 a1 = __ldg(&a_ptrs[p][1 * in_f4 + i]);
                float4 a2 = __ldg(&a_ptrs[p][2 * in_f4 + i]);
                float4 a3 = __ldg(&a_ptrs[p][3 * in_f4 + i]);
                u0[p] = fmaf(a0.x, xr.x, fmaf(a0.y, xr.y, fmaf(a0.z, xr.z, fmaf(a0.w, xr.w, u0[p]))));
                u1[p] = fmaf(a1.x, xr.x, fmaf(a1.y, xr.y, fmaf(a1.z, xr.z, fmaf(a1.w, xr.w, u1[p]))));
                u2[p] = fmaf(a2.x, xr.x, fmaf(a2.y, xr.y, fmaf(a2.z, xr.z, fmaf(a2.w, xr.w, u2[p]))));
                u3[p] = fmaf(a3.x, xr.x, fmaf(a3.y, xr.y, fmaf(a3.z, xr.z, fmaf(a3.w, xr.w, u3[p]))));
            }
        }
    }

    #pragma unroll
    for (int p = 0; p < 3; ++p) {
        if (p < n_proj) {
            float r0 = silinative_sm86::warp_sum_32(u0[p]);
            float r1 = silinative_sm86::warp_sum_32(u1[p]);
            float r2 = silinative_sm86::warp_sum_32(u2[p]);
            float r3 = silinative_sm86::warp_sum_32(u3[p]);
            if (lane == 0) smem_u_warp[warp_id][p] = make_float4(r0, r1, r2, r3);
        }
    }
    __syncthreads();

    if (tid < n_proj) {
        float4 s = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
        #pragma unroll
        for (int w = 0; w < 8; ++w) {
            float4 sw = smem_u_warp[w][tid];
            s.x += sw.x; s.y += sw.y; s.z += sw.z; s.w += sw.w;
        }
        u4_out[tid] = s;
    }
}

__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_preq8_u4_dp4a_gemv_sm86(
    const int32_t* __restrict__ x_q8_in,
    const float* __restrict__ x_sc_in,
    const uint64_t* __restrict__ w_packed_u64,
    const __half* __restrict__ w_scales_f16,
    const float4* __restrict__ u4_in,
    const float4* __restrict__ b_f4,
    float* __restrict__ y_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    float lora_alpha,
    int out_dim,
    int in_dim
) {
    __shared__ int32_t smem_x_q8[silinative_sm86::TILE_K_F4]; // 1,024 B
    __shared__ float   smem_x_sc[silinative_sm86::TILE_K_G32]; // 128 B

    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int hw_in_cta = tid >> 4;
    const int hlane = tid & 15;
    const int row = blockIdx.x * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const uint64_t* row_u64 = active_row ? (w_packed_u64 + int64_t(row) * int64_t(n_grp32_total * 2)) : nullptr;
    const __half* row_sc = active_row ? (w_scales_f16 + int64_t(row) * int64_t(n_grp32_total)) : nullptr;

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
            smem_x_q8[i] = __ldg(&x_q8_in[tile_base_f4 + i]);
        }
        if (tid < tile_g32) {
            smem_x_sc[tid] = __ldg(&x_sc_in[tile_base_g32 + tid]);
        }
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded_dp4a(active_row, row_u64, row_sc, g_local, g_glob, tile_g32, smem_x_q8, smem_x_sc, host_canary, lane, acc_bulk);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    }
    if (active_row && hlane == 0) {
        float4 uv = __ldg(u4_in);
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

// Horizontally Fused Q_ring + K_ring + Ring_ctrl dp4a GEMV consuming pre-quantized x_q8 + u4[0..2]
__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_preq8_qkc_dp4a_sm86(
    const int32_t* __restrict__ x_q8_in,
    const float* __restrict__ x_sc_in,
    const uint64_t* __restrict__ w_q_u64, const __half* __restrict__ w_q_sc, const float4* __restrict__ b_q_f4, float alpha_q, float* __restrict__ q_out, int out_q,
    const uint64_t* __restrict__ w_k_u64, const __half* __restrict__ w_k_sc, const float4* __restrict__ b_k_f4, float alpha_k, float* __restrict__ k_out, int out_k,
    const uint64_t* __restrict__ w_c_u64, const __half* __restrict__ w_c_sc, const float4* __restrict__ b_c_f4, float alpha_c, float* __restrict__ c_out, int out_c,
    const float4* __restrict__ u4_multi,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    int in_dim
) {
    __shared__ int32_t smem_x_q8[silinative_sm86::TILE_K_F4];
    __shared__ float   smem_x_sc[silinative_sm86::TILE_K_G32];

    const int blk_q = (out_q + 7) >> 3;
    const int blk_k = (out_k + 7) >> 3;
    int which = 0;
    int local_blk = int(blockIdx.x);
    int out_dim = out_q;
    const uint64_t* w_u64 = w_q_u64;
    const __half* w_sc = w_q_sc;
    const float4* b_f4 = b_q_f4;
    float lora_alpha = alpha_q;
    float* y_out = q_out;

    if (local_blk >= blk_q + blk_k) {
        which = 2;
        local_blk -= (blk_q + blk_k);
        out_dim = out_c; w_u64 = w_c_u64; w_sc = w_c_sc; b_f4 = b_c_f4; lora_alpha = alpha_c; y_out = c_out;
    } else if (local_blk >= blk_q) {
        which = 1;
        local_blk -= blk_q;
        out_dim = out_k; w_u64 = w_k_u64; w_sc = w_k_sc; b_f4 = b_k_f4; lora_alpha = alpha_k; y_out = k_out;
    }

    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int hw_in_cta = tid >> 4;
    const int hlane = tid & 15;
    const int row = local_blk * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const uint64_t* row_u64 = active_row ? (w_u64 + int64_t(row) * int64_t(n_grp32_total * 2)) : nullptr;
    const __half* row_sc = active_row ? (w_sc + int64_t(row) * int64_t(n_grp32_total)) : nullptr;

    float acc_bulk = 0.0f;
    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += silinative_sm86::TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < silinative_sm86::TILE_K) ? rem_elems : silinative_sm86::TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        for (int i = tid; i < tile_f4; i += 128) smem_x_q8[i] = __ldg(&x_q8_in[tile_base_f4 + i]);
        if (tid < tile_g32) smem_x_sc[tid] = __ldg(&x_sc_in[tile_base_g32 + tid]);
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded_dp4a(active_row, row_u64, row_sc, g_local, g_glob, tile_g32, smem_x_q8, smem_x_sc, host_canary, lane, acc_bulk);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) acc_bulk += __shfl_xor_sync(0xFFFFFFFFu, acc_bulk, mask);
    if (active_row && hlane == 0) {
        float4 uv = __ldg(&u4_multi[which]);
        float4 bv = __ldg(&b_f4[row]);
        float tangent = fmaf(bv.x, uv.x, fmaf(bv.y, uv.y, fmaf(bv.z, uv.z, bv.w * uv.w)));
        y_out[row] = fmaf(lora_alpha, tangent, acc_bulk);
    }
}

// Horizontally Fused Gate + Up + SwiGLU dp4a GEMV consuming pre-quantized x_q8 + u4[0..1]
__global__ __launch_bounds__(128, 4)
void silinative_a16_h4_preq8_gate_up_swiglu_dp4a_sm86(
    const int32_t* __restrict__ x_q8_in,
    const float* __restrict__ x_sc_in,
    const uint64_t* __restrict__ wg_u64, const __half* __restrict__ wg_sc, const float4* __restrict__ bg_f4, float alpha_g,
    const uint64_t* __restrict__ wu_u64, const __half* __restrict__ wu_sc, const float4* __restrict__ bu_f4, float alpha_u,
    const float4* __restrict__ u4_multi,
    float* __restrict__ ffn_gate_out,
    silinative_sm86::HoloSphereRazorCanary64* host_canary,
    int out_dim,
    int in_dim
) {
    __shared__ int32_t smem_x_q8[silinative_sm86::TILE_K_F4];
    __shared__ float   smem_x_sc[silinative_sm86::TILE_K_G32];

    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int hw_in_cta = tid >> 4;
    const int hlane = tid & 15;
    const int row = int(blockIdx.x) * 8 + hw_in_cta;
    const bool active_row = (row < out_dim);

    const int n_grp32_total = in_dim >> 5;
    const int64_t row_off_u64 = int64_t(row) * int64_t(n_grp32_total * 2);
    const int64_t row_off_sc = int64_t(row) * int64_t(n_grp32_total);
    const uint64_t* rg_u64 = active_row ? (wg_u64 + row_off_u64) : nullptr;
    const __half* rg_sc = active_row ? (wg_sc + row_off_sc) : nullptr;
    const uint64_t* ru_u64 = active_row ? (wu_u64 + row_off_u64) : nullptr;
    const __half* ru_sc = active_row ? (wu_sc + row_off_sc) : nullptr;

    float acc_g = 0.0f;
    float acc_u = 0.0f;

    #pragma unroll 1
    for (int tile_base = 0; tile_base < in_dim; tile_base += silinative_sm86::TILE_K) {
        const int rem_elems = in_dim - tile_base;
        const int tile_elems = (rem_elems < silinative_sm86::TILE_K) ? rem_elems : silinative_sm86::TILE_K;
        const int tile_f4 = tile_elems >> 2;
        const int tile_base_f4 = tile_base >> 2;
        const int tile_base_g32 = tile_base >> 5;
        const int tile_g32 = tile_elems >> 5;

        for (int i = tid; i < tile_f4; i += 128) smem_x_q8[i] = __ldg(&x_q8_in[tile_base_f4 + i]);
        if (tid < tile_g32) smem_x_sc[tid] = __ldg(&x_sc_in[tile_base_g32 + tid]);
        __syncthreads();

        const int n_iters = (tile_g32 + 15) >> 4;
        #pragma unroll 1
        for (int it = 0; it < n_iters; ++it) {
            int g_local = it * 16 + hlane;
            int g_glob = tile_base_g32 + g_local;
            eval_a16_row_secded_dp4a(active_row, rg_u64, rg_sc, g_local, g_glob, tile_g32, smem_x_q8, smem_x_sc, host_canary, lane, acc_g);
            eval_a16_row_secded_dp4a(active_row, ru_u64, ru_sc, g_local, g_glob, tile_g32, smem_x_q8, smem_x_sc, host_canary, lane, acc_u);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int mask = 8; mask >= 1; mask >>= 1) {
        acc_g += __shfl_xor_sync(0xFFFFFFFFu, acc_g, mask);
        acc_u += __shfl_xor_sync(0xFFFFFFFFu, acc_u, mask);
    }
    if (active_row && hlane == 0) {
        float4 ug = __ldg(&u4_multi[0]);
        float4 uu = __ldg(&u4_multi[1]);
        float4 bg = __ldg(&bg_f4[row]);
        float4 bu = __ldg(&bu_f4[row]);
        float tg = fmaf(bg.x, ug.x, fmaf(bg.y, ug.y, fmaf(bg.z, ug.z, bg.w * ug.w)));
        float tu = fmaf(bu.x, uu.x, fmaf(bu.y, uu.y, fmaf(bu.z, uu.z, bu.w * uu.w)));
        float gv = fmaf(alpha_g, tg, acc_g);
        float uv = fmaf(alpha_u, tu, acc_u);
        float silu_g = gv / (1.0f + __expf(-gv));
        ffn_gate_out[row] = silu_g * uv;
    }
}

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
    if (lane == 0) ctrl_io[warp_id] = c2;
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
    float w_mf = silinative_sm86::warp_sum_32(mf * mf);
    if (lane == 0) smem_sq[warp_id] = w_mf;
    __syncthreads();
    if (warp_id == 0) {
        float v = (lane < (d_model >> 5)) ? smem_sq[lane] : 0.0f;
        float mf_sq = silinative_sm86::warp_sum_32(v);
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

// Generic residual add + RMSNorm for 28L Qwen2.5-1.5B KG-H3 rollout (supports D=1536, 512 threads)
__global__ __launch_bounds__(512, 1)
void silinative_resid_rmsnorm_sm86(
    float* __restrict__ x_io,
    const float* __restrict__ delta,
    int d_model
) {
    __shared__ float smem_sq[16];
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;

    float local_sq = 0.0f;
    for (int i = tid; i < d_model; i += 512) {
        float v = x_io[i] + delta[i];
        x_io[i] = v;
        local_sq = fmaf(v, v, local_sq);
    }
    float w_sq = silinative_sm86::warp_sum_32(local_sq);
    if (lane == 0) smem_sq[warp_id] = w_sq;
    __syncthreads();

    if (warp_id == 0) {
        float v = (lane < 16) ? smem_sq[lane] : 0.0f;
        float tot = silinative_sm86::warp_sum_32(v);
        if (lane == 0) smem_sq[0] = rsqrtf(tot / float(d_model) + 1.0e-6f);
    }
    __syncthreads();

    float inv_rms = smem_sq[0];
    for (int i = tid; i < d_model; i += 512) {
        x_io[i] *= inv_rms;
    }
}

// Residual projection-free copy/head-norm for attention block in KG-H3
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
            v = ov; idx = oidx;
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
                bv = smem_val[w]; bi = smem_idx[w];
            }
        }
        tok_out[0] = bi;
        score_out[0] = bv;
    }
}

// ----------------------------------------------------------------------------
// Host PRNG, [16, 11, 4] Encoder, FP64 Reference Solvers, and Timing Utilities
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
};

static uint32_t a16_encode_data11(uint32_t data11) {
    static constexpr int kDataPos[11] = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15};
    static constexpr uint32_t kMasks[4] = {0xAAAAu, 0xCCCCu, 0xF0F0u, 0xFF00u};
    static constexpr uint32_t kPbits[4] = {1u, 2u, 4u, 8u};
    uint32_t odd16 = 0u;
    for (int i = 0; i < 11; ++i) {
        if ((data11 >> i) & 1u) odd16 |= (1u << kDataPos[i]);
    }
    for (int p = 0; p < 4; ++p) {
        if ((__builtin_popcount(odd16 & kMasks[p]) & 1) != 0) odd16 |= (1u << kPbits[p]);
    }
    if ((__builtin_popcount(odd16) & 1) != 0) odd16 |= 1u;
    return odd16;
}

static uint64_t pack_a16_codeword(uint32_t data11, SplitMix64& rng) {
    uint32_t odd16 = a16_encode_data11(data11 & 0x7FFu);
    uint64_t w64 = 0ULL;
    for (int j = 0; j < 16; ++j) {
        int lsb = static_cast<int>((odd16 >> j) & 1u);
        int k = static_cast<int>(rng.next_u64() % 7ULL) - 3;
        int v = 2 * k + lsb;
        if (v < -7) v += 2;
        if (v > 7) v -= 2;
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
        for (int t = 0; t < 4; ++t) out[size_t(i + t)] = static_cast<float>(o[t]);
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
    const std::vector<float>& a_orig,
    const std::vector<float>& b_mat,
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
            for (int c = 0; c < 9; ++c) std::swap(aug[col][c], aug[piv][c]);
        }
        double inv = 1.0 / aug[col][col];
        for (int c = col; c < 9; ++c) aug[col][c] *= inv;
        for (int r = 0; r < 8; ++r) {
            if (r != col) {
                double f = aug[r][col];
                for (int c = col; c < 9; ++c) aug[r][c] -= f * aug[col][c];
            }
        }
    }
    for (int r = 0; r < 8; ++r) x_sol[r] = aug[r][8];
    return true;
}

static void compute_woodbury_fp64_ref(
    int d_model,
    const std::vector<float>& x,
    const std::vector<float>& a_colmajor4,
    const std::vector<float>& b_colmajor4,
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
            v[k] = av; v[4 + k] = bv;
            u[k] = bv; u[4 + k] = -av;
        }
        double xi = static_cast<double>(x[size_t(i)]);
        double half_s = 0.5 * static_cast<double>(alpha_scale);
        for (int r = 0; r < 8; ++r) {
            for (int c = 0; c < 8; ++c) aug[r][c] -= half_s * v[r] * u[c];
            aug[r][8] += v[r] * xi;
        }
    }
    double c_sol[8];
    if (!solve_8x8_fp64(aug, c_sol)) {
        std::fprintf(stderr, "FP64 Woodbury solver failed!\n");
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
    return ((n & 1u) == 1u) ? vals[n / 2u] : 0.5 * (vals[n / 2u - 1u] + vals[n / 2u]);
}

static double p95_of(std::vector<double> vals) {
    if (vals.empty()) return 0.0;
    std::sort(vals.begin(), vals.end());
    return vals[(95u * (vals.size() - 1u)) / 100u];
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
    std::vector<float> h_a_orig;
    std::vector<float> h_a_rot;
    std::vector<float> h_b;

    void init_random(int m, int k, float alpha, SplitMix64& rng) {
        out_dim = m;
        in_dim = k;
        lora_alpha = alpha;
        const int n_grp32 = k >> 5;
        const int n_blk16 = n_grp32 * 2;
        h_w_u64.resize(size_t(m) * size_t(n_blk16));
        h_w_sc.resize(size_t(m) * size_t(n_grp32));
        for (int r = 0; r < m; ++r) {
            for (int g = 0; g < n_grp32; ++g) {
                float sc_f = 0.04f + 0.03f * std::fabs(rng.next_sym_f32());
                h_w_sc[size_t(r) * size_t(n_grp32) + size_t(g)] = __float2half(sc_f);
                for (int h = 0; h < 2; ++h) {
                    uint32_t code = static_cast<uint32_t>(rng.next_u64() & 0x7FFu);
                    h_w_u64[size_t(r) * size_t(n_blk16) + size_t(g * 2 + h)] = pack_a16_codeword(code, rng);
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
            for (int c = 0; c < k; ++c) h_a_rot[size_t(r) * size_t(k) + size_t(c)] = row_rot[size_t(c)];
        }
        h_b.resize(size_t(m) * 4u);
        for (size_t i = 0; i < h_b.size(); ++i) h_b[i] = 0.05f * rng.next_sym_f32();
    }

    // Fast tile-seeded init for large 28L model footprint (distinct device memory per layer)
    void init_from_pool(int m, int k, float alpha, const std::vector<uint64_t>& pool_u64, SplitMix64& rng) {
        out_dim = m;
        in_dim = k;
        lora_alpha = alpha;
        const int n_grp32 = k >> 5;
        const int n_blk16 = n_grp32 * 2;
        h_w_u64.resize(size_t(m) * size_t(n_blk16));
        h_w_sc.resize(size_t(m) * size_t(n_grp32));
        const size_t pool_n = pool_u64.size();
        size_t off = static_cast<size_t>(rng.next_u64() % pool_n);
        for (size_t idx = 0; idx < h_w_u64.size(); ++idx) {
            h_w_u64[idx] = pool_u64[(idx + off) % pool_n];
        }
        for (size_t idx = 0; idx < h_w_sc.size(); ++idx) {
            float sc_f = 0.03f + 0.02f * std::fabs(rng.next_sym_f32());
            h_w_sc[idx] = __float2half(sc_f);
        }
        h_a_orig.resize(size_t(4) * size_t(k));
        h_a_rot.resize(size_t(4) * size_t(k));
        for (int r = 0; r < 4; ++r) {
            std::vector<float> row_in(static_cast<size_t>(k)), row_rot;
            for (int c = 0; c < k; ++c) {
                row_in[size_t(c)] = 0.04f * rng.next_sym_f32();
                h_a_orig[size_t(r) * size_t(k) + size_t(c)] = row_in[size_t(c)];
            }
            h4_apply_f32_row(row_in, row_rot, k);
            for (int c = 0; c < k; ++c) h_a_rot[size_t(r) * size_t(k) + size_t(c)] = row_rot[size_t(c)];
        }
        h_b.resize(size_t(m) * 4u);
        for (size_t i = 0; i < h_b.size(); ++i) h_b[i] = 0.04f * rng.next_sym_f32();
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
        d_w_u64 = nullptr; d_w_sc = nullptr; d_a_rot = nullptr; d_a_orig = nullptr; d_b = nullptr;
    }
};

// ----------------------------------------------------------------------------
// KG-H1 Results & Runner: Hoisted Woodbury (256 B) + Split u[4] A_16
// ----------------------------------------------------------------------------

struct KgH1WoodburyCorner {
    std::string name;
    double norm2_drift = 0.0;
    double fp64_err = 0.0;
    bool pass = false;
};

struct KgH1WoodburyDimRes {
    int d_model = 0;
    double event_euclid_us = 0.0;
    double event_woodbury_unhoisted_us = 0.0;
    double event_woodbury_hoisted_us = 0.0;
    double event_hoisted_overhead_frac = 0.0;
    double graph_euclid_us = 0.0;
    double graph_woodbury_unhoisted_us = 0.0;
    double graph_woodbury_hoisted_us = 0.0;
    double graph_hoisted_overhead_frac = 0.0;
    double graph_batch16_euclid_us = 0.0;
    double graph_batch16_woodbury_hoisted_us = 0.0;
    double graph_batch16_hoisted_overhead_frac = 0.0;
    double precompute_inv8_us = 0.0;
};

struct KgH1ShapeRes {
    std::string family;
    int out_dim = 0;
    int in_dim = 0;
    double hoisted_fp32_max_err = 0.0;
    double hoisted_dp4a_max_err = 0.0;
    double graph_unfused_r8_us = 0.0;
    double graph_s180_fused_fp32_r8_us = 0.0;
    double graph_hoisted_u4_fp32_us = 0.0;
    double graph_hoisted_u4_dp4a_us = 0.0;
    double speedup_hoisted_fp32_vs_s180_fused = 0.0;
    double speedup_hoisted_fp32_vs_unfused = 0.0;
    double speedup_hoisted_dp4a_vs_unfused = 0.0;
};

struct KgH1Results {
    bool pass = false;
    int woodbury_constant_buffer_bytes = 256;
    int woodbury_random_vectors = 10000;
    double woodbury_random_max_norm2_drift = 0.0;
    double woodbury_random_max_fp64_err = 0.0;
    double precompute_max_err_vs_fp64 = 0.0;
    std::vector<KgH1WoodburyCorner> woodbury_corners;
    std::vector<KgH1WoodburyDimRes> woodbury_bench;
    std::vector<KgH1ShapeRes> a16_shapes;
};

static void precompute_woodbury_to_constant_256b(
    const float* d_a,
    const float* d_b,
    float* d_m_inv_tmp,
    float alpha_scale,
    int d_model,
    cudaStream_t stream
) {
    silinative_precompute_woodbury_inv8_sm86<<<1, 256, 0, stream>>>(
        reinterpret_cast<const float4*>(d_a),
        reinterpret_cast<const float4*>(d_b),
        d_m_inv_tmp,
        alpha_scale,
        d_model
    );
    CUDA_OK(cudaGetLastError());
    CUDA_OK(cudaMemcpyToSymbolAsync(c_wb_inv_256b, d_m_inv_tmp, 64 * sizeof(float), 0, cudaMemcpyDeviceToDevice, stream));
}

static KgH1Results run_kg_h1(SplitMix64& rng) {
    KgH1Results out;
    cudaStream_t stream = nullptr;
    CUDA_OK(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));

    silinative_sm86::HoloSphereRazorCanary64* host_canary = nullptr;
    silinative_sm86::HoloSphereRazorCanary64* dev_canary = nullptr;
    CUDA_OK(cudaHostAlloc(&host_canary, sizeof(silinative_sm86::HoloSphereRazorCanary64), cudaHostAllocMapped));
    CUDA_OK(cudaHostGetDevicePointer(&dev_canary, host_canary, 0));
    std::memset(host_canary, 0, sizeof(*host_canary));

    float* d_m_inv_tmp = nullptr;
    CUDA_OK(cudaMalloc(&d_m_inv_tmp, 64 * sizeof(float)));

    // 1. G-ALIGN-2 Hoisted Woodbury Parity: 10,000 random unit vectors + 4 singular corners
    {
        const int D = 512;
        const int N_VEC = 10000;
        const float alpha_s = 0.85f;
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

        // Precompute M^{-1} ONCE per parameter update into 256 B constant buffer!
        precompute_woodbury_to_constant_256b(d_a, d_b, d_m_inv_tmp, alpha_s, D, stream);
        CUDA_OK(cudaStreamSynchronize(stream));

        std::vector<float> h_x(static_cast<size_t>(D)), h_y(static_cast<size_t>(D));
        double max_norm2_drift = 0.0;
        double max_fp64_err = 0.0;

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
            silinative_cayley_woodbury_r4_hoisted_sm86<<<1, 128, 0, stream>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, alpha_s, D);
            CUDA_OK(cudaGetLastError());
            CUDA_OK(cudaStreamSynchronize(stream));
            CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(D) * sizeof(float), cudaMemcpyDeviceToHost));

            double nx2 = 0.0, ny2 = 0.0;
            for (int i = 0; i < D; ++i) {
                nx2 += double(h_x[size_t(i)]) * double(h_x[size_t(i)]);
                ny2 += double(h_y[size_t(i)]) * double(h_y[size_t(i)]);
            }
            max_norm2_drift = std::max(max_norm2_drift, std::fabs(ny2 - nx2));

            if (vi < 100 || (vi % 100) == 0) {
                std::vector<double> y_ref;
                compute_woodbury_fp64_ref(D, h_x, h_a, h_b, alpha_s, y_ref);
                for (int i = 0; i < D; ++i) {
                    max_fp64_err = std::max(max_fp64_err, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));
                }
            }
        }
        out.woodbury_random_max_norm2_drift = max_norm2_drift;
        out.woodbury_random_max_fp64_err = max_fp64_err;

        // 4 Singular Corner Cases (precomputing M^{-1} once per corner!)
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
            precompute_woodbury_to_constant_256b(d_a, d_b, d_m_inv_tmp, a_sc, D, stream);
            silinative_cayley_woodbury_r4_hoisted_sm86<<<1, 128, 0, stream>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, a_sc, D);
            CUDA_OK(cudaGetLastError());
            CUDA_OK(cudaStreamSynchronize(stream));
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

        {
            std::vector<float> ca(size_t(D) * 4u, 0.0f), cb(size_t(D) * 4u, 0.0f);
            for (int k = 0; k < 4; ++k) {
                ca[size_t(k) * 4u + size_t(k)] = 2.0f;
                cb[size_t(k) * 4u + size_t(k)] = 1.0f;
            }
            run_corner("top_left_4x4_zero", ca, cb, 1.0f);
        }
        {
            std::vector<float> ca(size_t(D) * 4u, 0.0f), cb(size_t(D) * 4u, 0.0f);
            run_corner("zero_a_b", ca, cb, 1.0f);
        }
        {
            std::vector<float> ca(size_t(D) * 4u, 0.0f);
            for (size_t i = 0; i < ca.size(); ++i) ca[i] = 0.5f * rng.next_sym_f32();
            run_corner("collinear_a_eq_b", ca, ca, 1.5f);
        }
        run_corner("high_alpha_scale_4p0", h_a, h_b, 4.0f);

        CUDA_OK(cudaFree(d_a)); CUDA_OK(cudaFree(d_b));
        CUDA_OK(cudaFree(d_x)); CUDA_OK(cudaFree(d_y));
    }

    // 2. G-ALIGN-2 Hoisted vs Unhoisted vs Euclidean Benchmark (D in {512, 1536})
    const int WARMUP = 100;
    const int TRIALS = 500;
    const int w_dims[2] = {512, 1536};
    bool all_wb_overhead_ok = true;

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
        precompute_woodbury_to_constant_256b(d_a, d_b, d_m_inv_tmp, 0.5f, D, stream);
        CUDA_OK(cudaStreamSynchronize(stream));

        auto fn_euclid = [&](cudaStream_t st) {
            euclidean_lora_r4_sm86<<<1, 256, 0, st>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, 0.5f, D);
        };
        auto fn_wb_unhoisted = [&](cudaStream_t st) {
            silinative_sm86::silinative_cayley_woodbury_r4_sm86<<<1, 256, 0, st>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, 0.5f, D);
        };
        auto fn_wb_hoisted = [&](cudaStream_t st) {
            silinative_cayley_woodbury_r4_hoisted_sm86<<<1, 128, 0, st>>>(
                d_x, reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_y, 0.5f, D);
        };
        auto fn_pre = [&](cudaStream_t st) {
            silinative_precompute_woodbury_inv8_sm86<<<1, 256, 0, st>>>(
                reinterpret_cast<const float4*>(d_a), reinterpret_cast<const float4*>(d_b), d_m_inv_tmp, 0.5f, D);
        };

        KgH1WoodburyDimRes wr;
        wr.d_model = D;
        double p95_tmp = 0.0, dummy_med = 0.0;
        measure_abba_pair_us(stream, fn_euclid, fn_wb_hoisted, WARMUP, TRIALS,
                             wr.event_euclid_us, p95_tmp, wr.event_woodbury_hoisted_us, p95_tmp);
        measure_abba_pair_us(stream, fn_wb_unhoisted, fn_pre, WARMUP, TRIALS,
                             wr.event_woodbury_unhoisted_us, p95_tmp, wr.precompute_inv8_us, p95_tmp);
        wr.event_hoisted_overhead_frac = (wr.event_woodbury_hoisted_us - wr.event_euclid_us) / wr.event_euclid_us;

        cudaGraph_t g_eu = nullptr, g_wu = nullptr, g_wh = nullptr;
        cudaGraphExec_t e_eu = capture_single_graph(stream, fn_euclid, g_eu);
        cudaGraphExec_t e_wu = capture_single_graph(stream, fn_wb_unhoisted, g_wu);
        cudaGraphExec_t e_wh = capture_single_graph(stream, fn_wb_hoisted, g_wh);

        measure_abba_pair_us(
            stream,
            [e_eu](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_eu, st)); },
            [e_wh](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_wh, st)); },
            WARMUP, TRIALS, wr.graph_euclid_us, p95_tmp, wr.graph_woodbury_hoisted_us, p95_tmp
        );
        measure_abba_pair_us(
            stream,
            [e_wu](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_wu, st)); },
            [e_wh](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_wh, st)); },
            WARMUP, TRIALS, wr.graph_woodbury_unhoisted_us, p95_tmp, dummy_med, p95_tmp
        );
        wr.graph_hoisted_overhead_frac = (wr.graph_woodbury_hoisted_us - wr.graph_euclid_us) / wr.graph_euclid_us;

        // Sub-microsecond 16x-batched CUDA Graph measurement (avoids 1.024 us event quantization)
        cudaGraph_t g_eb16 = nullptr, g_hb16 = nullptr;
        cudaGraphExec_t e_eb16 = capture_single_graph(stream, [&](cudaStream_t st) {
            for (int r = 0; r < 16; ++r) fn_euclid(st);
        }, g_eb16);
        cudaGraphExec_t e_hb16 = capture_single_graph(stream, [&](cudaStream_t st) {
            for (int r = 0; r < 16; ++r) fn_wb_hoisted(st);
        }, g_hb16);
        double eb16_us = 0.0, hb16_us = 0.0;
        measure_abba_pair_us(
            stream,
            [e_eb16](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_eb16, st)); },
            [e_hb16](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_hb16, st)); },
            WARMUP, TRIALS, eb16_us, p95_tmp, hb16_us, p95_tmp
        );
        wr.graph_batch16_euclid_us = eb16_us / 16.0;
        wr.graph_batch16_woodbury_hoisted_us = hb16_us / 16.0;
        wr.graph_batch16_hoisted_overhead_frac = (wr.graph_batch16_woodbury_hoisted_us - wr.graph_batch16_euclid_us) / wr.graph_batch16_euclid_us;
        CUDA_OK(cudaGraphExecDestroy(e_eb16)); CUDA_OK(cudaGraphDestroy(g_eb16));
        CUDA_OK(cudaGraphExecDestroy(e_hb16)); CUDA_OK(cudaGraphDestroy(g_hb16));

        if (wr.graph_batch16_hoisted_overhead_frac > 0.25 || wr.graph_hoisted_overhead_frac > 0.25) all_wb_overhead_ok = false;

        out.woodbury_bench.push_back(wr);

        CUDA_OK(cudaGraphExecDestroy(e_eu)); CUDA_OK(cudaGraphDestroy(g_eu));
        CUDA_OK(cudaGraphExecDestroy(e_wu)); CUDA_OK(cudaGraphDestroy(g_wu));
        CUDA_OK(cudaGraphExecDestroy(e_wh)); CUDA_OK(cudaGraphDestroy(g_wh));
        CUDA_OK(cudaFree(d_x)); CUDA_OK(cudaFree(d_y));
        CUDA_OK(cudaFree(d_a)); CUDA_OK(cudaFree(d_b));
    }

    // 3. Pre-Kernel u[4] + <= 48-reg A_16 Bulk+Epilogue Parity & CUDA Graph Speedup (7 shapes)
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
    float4* d_u4 = nullptr;
    CUDA_OK(cudaMalloc(&d_u4, sizeof(float4)));
    bool all_a16_parity_ok = true;

    for (int si = 0; si < 7; ++si) {
        int M = specs[si].m, K = specs[si].k;
        DeviceA16LoRA4 mat;
        mat.init_random(M, K, 0.25f, rng);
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

        int blk_r8 = (M + 7) / 8;
        int blk_lora = (M + 127) / 128;

        auto fn_hoisted_fp32 = [&](cudaStream_t st) {
            silinative_precompute_u4_h4_sm86<<<1, 256, 0, st>>>(d_x, mat.d_a_rot, d_u4, K);
            silinative_a16_h4_hoisted_u4_fp32_gemv_sm86<<<blk_r8, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, d_u4, mat.d_b, d_y, dev_canary, mat.lora_alpha, M, K);
        };
        auto fn_hoisted_dp4a = [&](cudaStream_t st) {
            silinative_precompute_u4_h4_sm86<<<1, 256, 0, st>>>(d_x, mat.d_a_rot, d_u4, K);
            silinative_a16_h4_hoisted_u4_dp4a_gemv_sm86<<<blk_r8, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, d_u4, mat.d_b, d_y, dev_canary, mat.lora_alpha, M, K);
        };
        auto fn_s180_fused = [&](cudaStream_t st) {
            silinative_sm86::silinative_a16_h4_lora4_fp32_gemv_sm86<<<blk_r8, 128, 0, st>>>(
                d_x, mat.d_w_u64, mat.d_w_sc, mat.d_a_rot, mat.d_b, d_y, dev_canary, mat.lora_alpha, M, K);
        };
        auto fn_unfused = [&](cudaStream_t st) {
            unfused_a16_h4_gemv_sm86<<<blk_r8, 128, 0, st>>>(d_x, mat.d_w_u64, mat.d_w_sc, d_y, dev_canary, M, K);
            unfused_lora4_add_sm86<<<blk_lora, 128, 0, st>>>(d_x, mat.d_a_orig, mat.d_b, d_y, mat.lora_alpha, M, K);
        };

        std::vector<float> h_y(static_cast<size_t>(M));
        std::memset(host_canary, 0, sizeof(*host_canary));

        fn_hoisted_fp32(stream);
        CUDA_OK(cudaStreamSynchronize(stream));
        CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
        double err_fp32 = 0.0;
        for (int i = 0; i < M; ++i) err_fp32 = std::max(err_fp32, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));

        fn_hoisted_dp4a(stream);
        CUDA_OK(cudaStreamSynchronize(stream));
        CUDA_OK(cudaMemcpy(h_y.data(), d_y, size_t(M) * sizeof(float), cudaMemcpyDeviceToHost));
        double err_dp4a = 0.0;
        for (int i = 0; i < M; ++i) err_dp4a = std::max(err_dp4a, std::fabs(double(h_y[size_t(i)]) - y_ref[size_t(i)]));

        if (host_canary->sec_count_u32 != 0u || host_canary->ded_count_u32 != 0u || err_fp32 >= 1.0e-5) {
            all_a16_parity_ok = false;
        }

        cudaGraph_t g_hf = nullptr, g_hd = nullptr, g_sf = nullptr, g_uf = nullptr;
        cudaGraphExec_t e_hf = capture_single_graph(stream, fn_hoisted_fp32, g_hf);
        cudaGraphExec_t e_hd = capture_single_graph(stream, fn_hoisted_dp4a, g_hd);
        cudaGraphExec_t e_sf = capture_single_graph(stream, fn_s180_fused, g_sf);
        cudaGraphExec_t e_uf = capture_single_graph(stream, fn_unfused, g_uf);

        KgH1ShapeRes sr;
        sr.family = specs[si].family;
        sr.out_dim = M;
        sr.in_dim = K;
        sr.hoisted_fp32_max_err = err_fp32;
        sr.hoisted_dp4a_max_err = err_dp4a;

        double p95_tmp = 0.0;
        measure_abba_pair_us(
            stream,
            [e_hf](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_hf, st)); },
            [e_sf](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_sf, st)); },
            WARMUP, TRIALS, sr.graph_hoisted_u4_fp32_us, p95_tmp, sr.graph_s180_fused_fp32_r8_us, p95_tmp
        );
        measure_abba_pair_us(
            stream,
            [e_hd](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_hd, st)); },
            [e_uf](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_uf, st)); },
            WARMUP, TRIALS, sr.graph_hoisted_u4_dp4a_us, p95_tmp, sr.graph_unfused_r8_us, p95_tmp
        );
        sr.speedup_hoisted_fp32_vs_s180_fused = sr.graph_s180_fused_fp32_r8_us / sr.graph_hoisted_u4_fp32_us;
        sr.speedup_hoisted_fp32_vs_unfused = sr.graph_unfused_r8_us / sr.graph_hoisted_u4_fp32_us;
        sr.speedup_hoisted_dp4a_vs_unfused = sr.graph_unfused_r8_us / sr.graph_hoisted_u4_dp4a_us;

        out.a16_shapes.push_back(sr);

        CUDA_OK(cudaGraphExecDestroy(e_hf)); CUDA_OK(cudaGraphDestroy(g_hf));
        CUDA_OK(cudaGraphExecDestroy(e_hd)); CUDA_OK(cudaGraphDestroy(g_hd));
        CUDA_OK(cudaGraphExecDestroy(e_sf)); CUDA_OK(cudaGraphDestroy(g_sf));
        CUDA_OK(cudaGraphExecDestroy(e_uf)); CUDA_OK(cudaGraphDestroy(g_uf));
        CUDA_OK(cudaFree(d_x)); CUDA_OK(cudaFree(d_y));
        mat.free_dev();
    }

    CUDA_OK(cudaFree(d_u4));
    CUDA_OK(cudaFree(d_m_inv_tmp));
    CUDA_OK(cudaFreeHost(host_canary));
    CUDA_OK(cudaStreamDestroy(stream));

    bool corners_ok = true;
    for (const auto& c : out.woodbury_corners) {
        if (!c.pass) corners_ok = false;
    }
    out.pass = (out.woodbury_random_max_norm2_drift < 1.0e-5) &&
               (out.woodbury_random_max_fp64_err < 1.0e-5) &&
               corners_ok && all_wb_overhead_ok && all_a16_parity_ok;
    return out;
}

// ----------------------------------------------------------------------------
// KG-H2: Hoisted HoloSphere-V5 6L dp4a CUDA Graph Decode (>= 1,800 tok/s)
// ----------------------------------------------------------------------------

struct V5LayerDev {
    DeviceA16LoRA4 w_q_ring, w_k_ring, w_ring_ctrl, w_mem_out, w_omega, w_cell_out;
    DeviceA16LoRA4 w_gate, w_up, w_down;
    float* d_wb_a = nullptr;
    float* d_wb_b = nullptr;
    float* d_omega_scale = nullptr;
    float* d_w_q_fast = nullptr;
};

struct KgH2Results {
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
    double decode_6l_unfused_dp4a_median_ms = 0.0;
    double decode_6l_unfused_dp4a_tok_per_s = 0.0;
    double speedup_vs_s180b = 0.0;
    size_t host_heap_delta_bytes = 0;
    size_t device_free_vram_delta_bytes = 0;
    int decode_clean_sec = -1;
    int decode_clean_ded = -1;
    bool plc_checks_ok = false;
};

static KgH2Results run_kg_h2(SplitMix64& rng) {
    KgH2Results out;
    const int L = 6, D = 512, H = 16, D_FF = 800, V_OUT = 256;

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

    float* d_m_inv_tmp = nullptr;
    int32_t* d_x_q8_buf = nullptr;
    float* d_x_sc_buf = nullptr;
    float4* d_u4_multi = nullptr;
    CUDA_OK(cudaMalloc(&d_m_inv_tmp, 64 * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_x_q8_buf, (D_FF / 4) * sizeof(int32_t)));
    CUDA_OK(cudaMalloc(&d_x_sc_buf, (D_FF / 32) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_u4_multi, 4 * sizeof(float4)));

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

        // Precompute M^{-1} ONCE per layer into c_wb_inv_6l[l] (256 B/layer)
        silinative_precompute_woodbury_inv8_sm86<<<1, 256>>>(
            reinterpret_cast<const float4*>(ly.d_wb_a),
            reinterpret_cast<const float4*>(ly.d_wb_b),
            d_m_inv_tmp, 0.35f, D);
        CUDA_OK(cudaGetLastError());
        CUDA_OK(cudaMemcpyToSymbol(c_wb_inv_6l, d_m_inv_tmp, 64 * sizeof(float), size_t(l) * 64u * sizeof(float), cudaMemcpyDeviceToDevice));

        std::vector<float> h_os(size_t(H) * 8u, 0.1f), h_wq(size_t(H) * 1024u);
        for (size_t i = 0; i < h_wq.size(); ++i) h_wq[i] = 0.05f * rng.next_sym_f32();
        CUDA_OK(cudaMalloc(&ly.d_omega_scale, h_os.size() * sizeof(float)));
        CUDA_OK(cudaMalloc(&ly.d_w_q_fast, h_wq.size() * sizeof(float)));
        CUDA_OK(cudaMemcpy(ly.d_omega_scale, h_os.data(), h_os.size() * sizeof(float), cudaMemcpyHostToDevice));
        CUDA_OK(cudaMemcpy(ly.d_w_q_fast, h_wq.data(), h_wq.size() * sizeof(float), cudaMemcpyHostToDevice));
    }
    out.total_a16_blocks = total_blocks;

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

    auto capture_6l_graph = [&](bool use_preq8_shared, cudaGraph_t& gr_out, cudaGraphExec_t& ex_out) {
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
            auto gemv_dp4a = [&](const DeviceA16LoRA4& w, const float* in_p, float* out_p) {
                int blks = (w.out_dim + 7) / 8;
                silinative_sm86::silinative_a16_h4_lora4_dp4a_gemv_sm86<<<blks, 128, 0, rt.stream>>>(
                    in_p, w.d_w_u64, w.d_w_sc, w.d_a_rot, w.d_b, out_p,
                    rt.dev_canary, w.lora_alpha, w.out_dim, w.in_dim);
            };

            if (use_preq8_shared) {
                silinative_precompute_xrot_q8_multi_u4_sm86<<<1, 256, 0, rt.stream>>>(
                    x_cur, ly.w_q_ring.d_a_rot, ly.w_k_ring.d_a_rot, ly.w_ring_ctrl.d_a_rot,
                    d_x_q8_buf, d_x_sc_buf, d_u4_multi, D, 3);
                int qkc_blks = ((ly.w_q_ring.out_dim + 7) / 8) + ((ly.w_k_ring.out_dim + 7) / 8) + ((ly.w_ring_ctrl.out_dim + 7) / 8);
                silinative_a16_h4_preq8_qkc_dp4a_sm86<<<qkc_blks, 128, 0, rt.stream>>>(
                    d_x_q8_buf, d_x_sc_buf,
                    ly.w_q_ring.d_w_u64, ly.w_q_ring.d_w_sc, ly.w_q_ring.d_b, ly.w_q_ring.lora_alpha, q_ring, ly.w_q_ring.out_dim,
                    ly.w_k_ring.d_w_u64, ly.w_k_ring.d_w_sc, ly.w_k_ring.d_b, ly.w_k_ring.lora_alpha, k_ring_raw, ly.w_k_ring.out_dim,
                    ly.w_ring_ctrl.d_w_u64, ly.w_ring_ctrl.d_w_sc, ly.w_ring_ctrl.d_b, ly.w_ring_ctrl.lora_alpha, ctrl_raw, ly.w_ring_ctrl.out_dim,
                    d_u4_multi, rt.dev_canary, D);
            } else {
                gemv_dp4a(ly.w_q_ring, x_cur, q_ring);
                gemv_dp4a(ly.w_k_ring, x_cur, k_ring_raw);
                gemv_dp4a(ly.w_ring_ctrl, x_cur, ctrl_raw);
            }

            float* k_ring_l = k_ring_all + l * H * 256;
            float* v_ring_l = v_ring_all + l * H * 256;
            silinative_vring_step_sm86<<<1, D, 0, rt.stream>>>(
                x_cur, q_ring, k_ring_raw, ctrl_raw, k_ring_l, v_ring_l, y_cell, conv_pos, H);
            gemv_dp4a(ly.w_mem_out, y_cell, x_tmp);
            silinative_vring_mix_sm86<<<1, D, 0, rt.stream>>>(x_cur, x_tmp, ctrl_raw, 0.25f, y_cell, D);

            // Hoisted G-ALIGN-2 Cayley-Woodbury using precomputed 256 B c_wb_inv_6l[l]
            silinative_cayley_woodbury_r4_hoisted_6l_sm86<<<1, 128, 0, rt.stream>>>(
                y_cell, reinterpret_cast<const float4*>(ly.d_wb_a),
                reinterpret_cast<const float4*>(ly.d_wb_b), x_cur, 0.35f, D, l);

            gemv_dp4a(ly.w_omega, x_cur, ffn_gate);
            silinative_sm86::silinative_cayley_su2_sfast_step_sm86<<<1, H * 32, 0, rt.stream>>>(
                x_cur, reinterpret_cast<const float3*>(ffn_gate), ly.d_omega_scale,
                ly.d_w_q_fast, s_fast_all + l * H * 1024, u_all + l * H * 8, y_cell,
                0.25f, 0.90f, 0.15f, 1.0e-6f, H);
            gemv_dp4a(ly.w_cell_out, y_cell, x_tmp);
            silinative_sphere_resid_sm86<<<1, D, 0, rt.stream>>>(x_cur, x_tmp, 0.25f, y_cell, D);

            if (use_preq8_shared) {
                silinative_precompute_xrot_q8_multi_u4_sm86<<<1, 256, 0, rt.stream>>>(
                    y_cell, ly.w_gate.d_a_rot, ly.w_up.d_a_rot, nullptr,
                    d_x_q8_buf, d_x_sc_buf, d_u4_multi, D, 2);
                silinative_a16_h4_preq8_gate_up_swiglu_dp4a_sm86<<<(D_FF + 7) / 8, 128, 0, rt.stream>>>(
                    d_x_q8_buf, d_x_sc_buf,
                    ly.w_gate.d_w_u64, ly.w_gate.d_w_sc, ly.w_gate.d_b, ly.w_gate.lora_alpha,
                    ly.w_up.d_w_u64, ly.w_up.d_w_sc, ly.w_up.d_b, ly.w_up.lora_alpha,
                    d_u4_multi, ffn_gate, rt.dev_canary, D_FF, D);
            } else {
                gemv_dp4a(ly.w_gate, y_cell, ffn_gate);
                gemv_dp4a(ly.w_up, y_cell, ffn_up);
                silinative_swiglu_mul_sm86<<<(D_FF + 255) / 256, 256, 0, rt.stream>>>(ffn_gate, ffn_up, D_FF);
            }
            gemv_dp4a(ly.w_down, ffn_gate, x_tmp);
            silinative_sphere_resid_sm86<<<1, D, 0, rt.stream>>>(y_cell, x_tmp, 0.25f, x_cur, D);
        }

        holosphere_v4_head_sm86::holosphere_v4_monarch2_bias_fwht_head_sm86<<<1, 512, 0, rt.stream>>>(
            x_cur, d_b1, d_b2, d_bias, logits);
        silinative_argmax_256_sm86<<<1, 256, 0, rt.stream>>>(logits, tok_out, score_out);

        CUDA_OK(cudaStreamEndCapture(rt.stream, &gr_out));
        CUDA_OK(cudaGraphInstantiate(&ex_out, gr_out, nullptr, nullptr, 0));
    };

    // Capture primary hoisted-M^{-1} + horizontally-fused preq8 dp4a graph into rt.graph / rt.graph_exec
    capture_6l_graph(true, rt.graph, rt.graph_exec);
    rt.graph_ready = true;

    if (silinative_decode_step_zero_malloc(&rt, 256, 10000u) != 0) {
        std::fprintf(stderr, "Boot step failed\n");
        std::exit(1);
    }
    auto t_cold1 = std::chrono::steady_clock::now();
    out.boot_cold_init_ms = std::chrono::duration<double, std::milli>(t_cold1 - t_cold0).count();

    // 50-trial boot contract (< 1 ms gate)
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
            std::fprintf(stderr, "Boot selftest failed rc=%d sec=%u ded=%u\n", rc, sec, ded);
            std::exit(1);
        }
        boot_ms.push_back(std::chrono::duration<double, std::milli>(b1 - b0).count());
    }
    out.boot_contract_median_ms = median_of(boot_ms);
    out.boot_contract_p95_ms = p95_of(boot_ms);

    // Measure 1,000 steps zero-malloc CUDA Graph decode (after 100 warmup)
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
        step_ms[size_t(ti)] = std::chrono::duration<double, std::milli>(s1 - s0).count();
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
    out.speedup_vs_s180b = out.decode_6l_tok_per_s / 1443.5482;

    // Also measure unfused hoisted-Woodbury + dp4a ablation
    {
        cudaGraph_t gr_pq = nullptr;
        cudaGraphExec_t ex_pq = nullptr;
        capture_6l_graph(false, gr_pq, ex_pq);
        cudaGraph_t old_g = rt.graph;
        cudaGraphExec_t old_ex = rt.graph_exec;
        rt.graph = gr_pq;
        rt.graph_exec = ex_pq;

        reset_u_state();
        for (int wi = 0; wi < 100; ++wi) silinative_decode_step_zero_malloc(&rt, wi & 127, 10000u);
        std::vector<double> pq_ms(500, 0.0);
        for (int ti = 0; ti < 500; ++ti) {
            auto s0 = std::chrono::steady_clock::now();
            silinative_decode_step_zero_malloc(&rt, 32 + (ti % 95), 10000u);
            auto s1 = std::chrono::steady_clock::now();
            pq_ms[size_t(ti)] = std::chrono::duration<double, std::milli>(s1 - s0).count();
        }
        out.decode_6l_unfused_dp4a_median_ms = median_of(pq_ms);
        out.decode_6l_unfused_dp4a_tok_per_s = 1000.0 / out.decode_6l_unfused_dp4a_median_ms;

        rt.graph = old_g;
        rt.graph_exec = old_ex;
        CUDA_OK(cudaGraphExecDestroy(ex_pq));
        CUDA_OK(cudaGraphDestroy(gr_pq));
    }

    // PLC & Live DED SafeHalt verification
    {
        uint64_t orig_w = layers[0].w_q_ring.h_w_u64[0];
        uint64_t ded_w = orig_w ^ (1ULL << 0) ^ (1ULL << 4);
        CUDA_OK(cudaMemcpy(layers[0].w_q_ring.d_w_u64, &ded_w, sizeof(uint64_t), cudaMemcpyHostToDevice));
        std::memset(rt.host_canary, 0, sizeof(*rt.host_canary));
        int rc0 = silinative_decode_step_zero_malloc(&rt, 42, 10000u);
        int rc1 = silinative_decode_step_zero_malloc(&rt, 43, 10000u);
        out.plc_checks_ok = (rc0 == 0 && rt.host_canary->ded_count_u32 >= 1u && rc1 == -2 && rt.governor.safe_halted);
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
    CUDA_OK(cudaFree(d_conv_w)); CUDA_OK(cudaFree(d_b1));
    CUDA_OK(cudaFree(d_b2)); CUDA_OK(cudaFree(d_bias));
    CUDA_OK(cudaFree(d_m_inv_tmp)); CUDA_OK(cudaFree(d_x_q8_buf));
    CUDA_OK(cudaFree(d_x_sc_buf)); CUDA_OK(cudaFree(d_u4_multi));

    out.pass = (out.arena_slab_bytes == 1240064u) &&
               (out.state_snapshot_bytes == 610308u) &&
               (out.decode_6l_tok_per_s >= 1800.0) &&
               (out.decode_6l_median_ms < 0.56) &&
               (out.boot_contract_median_ms < 1.0) &&
               (out.host_heap_delta_bytes == 0u) &&
               (out.device_free_vram_delta_bytes == 0u) &&
               (out.decode_clean_sec == 0) &&
               (out.decode_clean_ded == 0) &&
               out.plc_checks_ok;
    return out;
}

// ----------------------------------------------------------------------------
// KG-H3: Exact Frozen-Prefix L0..L9 Timescale Hoist Across 2P = 16
// Mid-Stack LoRA-ES Rollouts on 28L Qwen2.5-1.5B (D=1536, d_ff=8960, KV=256)
// ----------------------------------------------------------------------------

struct Qwen28LayerDev {
    DeviceA16LoRA4 w_q, w_k, w_v, w_o, w_gate, w_up, w_down;
};

struct KgH3CudaResults {
    bool pass = false;
    int n_layers = 28;
    int frozen_prefix_end = 9;
    int active_midstack_start = 10;
    int active_midstack_end = 23;
    int n_perturbations_2p = 16;
    double max_abs_err_across_2p = 0.0;
    double event_unhoisted_ms = 0.0;
    double event_hoisted_ms = 0.0;
    double event_speedup_x = 0.0;
    double graph_unhoisted_ms = 0.0;
    double graph_hoisted_ms = 0.0;
    double graph_speedup_x = 0.0;
};

static KgH3CudaResults run_kg_h3_cuda(SplitMix64& rng) {
    KgH3CudaResults out;
    const int L = 28, D = 1536, KV = 256, D_FF = 8960;
    const int P2 = 16;

    // Generate valid [16, 11, 4] codeword pool once on host (~16 MiB) for fast layer initialization
    std::vector<uint64_t> cw_pool(2097152u);
    for (size_t i = 0; i < cw_pool.size(); ++i) {
        cw_pool[i] = pack_a16_codeword(static_cast<uint32_t>(rng.next_u64() & 0x7FFu), rng);
    }

    std::vector<Qwen28LayerDev> layers(static_cast<size_t>(L));
    for (int l = 0; l < L; ++l) {
        auto& ly = layers[size_t(l)];
        float alpha = (l >= 10 && l <= 23) ? 0.125f : 0.0f;
        ly.w_q.init_from_pool(D, D, alpha, cw_pool, rng);        ly.w_q.upload();
        ly.w_k.init_from_pool(KV, D, alpha, cw_pool, rng);       ly.w_k.upload();
        ly.w_v.init_from_pool(KV, D, alpha, cw_pool, rng);       ly.w_v.upload();
        ly.w_o.init_from_pool(D, D, alpha, cw_pool, rng);        ly.w_o.upload();
        ly.w_gate.init_from_pool(D_FF, D, alpha, cw_pool, rng);  ly.w_gate.upload();
        ly.w_up.init_from_pool(D_FF, D, alpha, cw_pool, rng);    ly.w_up.upload();
        ly.w_down.init_from_pool(D, D_FF, alpha, cw_pool, rng);  ly.w_down.upload();
    }

    float *d_x0 = nullptr, *d_x = nullptr, *d_prefix = nullptr, *d_tmp = nullptr;
    float *d_q = nullptr, *d_k = nullptr, *d_v = nullptr, *d_gate = nullptr, *d_up = nullptr;
    float4 *d_u4 = nullptr;
    float *d_out_unhoisted = nullptr, *d_out_hoisted = nullptr;
    CUDA_OK(cudaMalloc(&d_x0, size_t(D) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_x, size_t(D) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_prefix, size_t(D) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_tmp, size_t(D) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_q, size_t(D) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_k, size_t(KV) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_v, size_t(KV) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_gate, size_t(D_FF) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_up, size_t(D_FF) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_u4, sizeof(float4)));
    CUDA_OK(cudaMalloc(&d_out_unhoisted, size_t(P2) * size_t(D) * sizeof(float)));
    CUDA_OK(cudaMalloc(&d_out_hoisted, size_t(P2) * size_t(D) * sizeof(float)));

    std::vector<float> h_x0(static_cast<size_t>(D));
    for (int i = 0; i < D; ++i) h_x0[size_t(i)] = 0.05f * rng.next_sym_f32();
    CUDA_OK(cudaMemcpy(d_x0, h_x0.data(), size_t(D) * sizeof(float), cudaMemcpyHostToDevice));

    silinative_sm86::HoloSphereRazorCanary64* host_canary = nullptr;
    silinative_sm86::HoloSphereRazorCanary64* dev_canary = nullptr;
    CUDA_OK(cudaHostAlloc(&host_canary, sizeof(silinative_sm86::HoloSphereRazorCanary64), cudaHostAllocMapped));
    CUDA_OK(cudaHostGetDevicePointer(&dev_canary, host_canary, 0));
    std::memset(host_canary, 0, sizeof(*host_canary));

    cudaStream_t stream = nullptr;
    CUDA_OK(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));

    auto run_layer_range = [&](cudaStream_t st, int l_start, int l_end, float sign_p) {
        for (int l = l_start; l <= l_end; ++l) {
            const auto& ly = layers[size_t(l)];
            float sc = (l >= 10 && l <= 23) ? (sign_p * ly.w_q.lora_alpha) : 0.0f;

            auto run_proj = [&](const DeviceA16LoRA4& w, const float* in_p, float* out_p) {
                int blks = (w.out_dim + 7) / 8;
                if (sc == 0.0f) {
                    unfused_a16_h4_gemv_sm86<<<blks, 128, 0, st>>>(
                        in_p, w.d_w_u64, w.d_w_sc, out_p, dev_canary, w.out_dim, w.in_dim);
                } else {
                    silinative_precompute_u4_h4_sm86<<<1, 256, 0, st>>>(in_p, w.d_a_rot, d_u4, w.in_dim);
                    silinative_a16_h4_hoisted_u4_fp32_gemv_sm86<<<blks, 128, 0, st>>>(
                        in_p, w.d_w_u64, w.d_w_sc, d_u4, w.d_b, out_p, dev_canary, sc, w.out_dim, w.in_dim);
                }
            };

            run_proj(ly.w_q, d_x, d_q);
            run_proj(ly.w_k, d_x, d_k);
            run_proj(ly.w_v, d_x, d_v);
            run_proj(ly.w_o, d_q, d_tmp);
            silinative_resid_rmsnorm_sm86<<<1, 512, 0, st>>>(d_x, d_tmp, D);

            run_proj(ly.w_gate, d_x, d_gate);
            run_proj(ly.w_up, d_x, d_up);
            silinative_swiglu_mul_sm86<<<(D_FF + 255) / 256, 256, 0, st>>>(d_gate, d_up, D_FF);
            run_proj(ly.w_down, d_gate, d_tmp);
            silinative_resid_rmsnorm_sm86<<<1, 512, 0, st>>>(d_x, d_tmp, D);
        }
    };

    auto fn_unhoisted_2p = [&](cudaStream_t st) {
        for (int k = 0; k < P2; ++k) {
            float sign_p = ((k & 1) == 0 ? 1.0f : -1.0f) * (1.0f + 0.05f * float(k >> 1));
            CUDA_OK(cudaMemcpyAsync(d_x, d_x0, size_t(D) * sizeof(float), cudaMemcpyDeviceToDevice, st));
            run_layer_range(st, 0, L - 1, sign_p);
            CUDA_OK(cudaMemcpyAsync(d_out_unhoisted + size_t(k) * size_t(D), d_x, size_t(D) * sizeof(float), cudaMemcpyDeviceToDevice, st));
        }
    };

    auto fn_hoisted_2p = [&](cudaStream_t st) {
        // Hoist frozen L0..L9 prefix ONCE per batch!
        CUDA_OK(cudaMemcpyAsync(d_x, d_x0, size_t(D) * sizeof(float), cudaMemcpyDeviceToDevice, st));
        run_layer_range(st, 0, 9, 0.0f);
        CUDA_OK(cudaMemcpyAsync(d_prefix, d_x, size_t(D) * sizeof(float), cudaMemcpyDeviceToDevice, st));

        // Reuse exact L9 prefix activation across all 2P = 16 antithetic mid-stack perturbations
        for (int k = 0; k < P2; ++k) {
            float sign_p = ((k & 1) == 0 ? 1.0f : -1.0f) * (1.0f + 0.05f * float(k >> 1));
            CUDA_OK(cudaMemcpyAsync(d_x, d_prefix, size_t(D) * sizeof(float), cudaMemcpyDeviceToDevice, st));
            run_layer_range(st, 10, L - 1, sign_p);
            CUDA_OK(cudaMemcpyAsync(d_out_hoisted + size_t(k) * size_t(D), d_x, size_t(D) * sizeof(float), cudaMemcpyDeviceToDevice, st));
        }
    };

    // Exact parity check across all 2P = 16 rollouts
    fn_unhoisted_2p(stream);
    fn_hoisted_2p(stream);
    CUDA_OK(cudaStreamSynchronize(stream));

    std::vector<float> h_u(size_t(P2) * size_t(D)), h_h(size_t(P2) * size_t(D));
    CUDA_OK(cudaMemcpy(h_u.data(), d_out_unhoisted, h_u.size() * sizeof(float), cudaMemcpyDeviceToHost));
    CUDA_OK(cudaMemcpy(h_h.data(), d_out_hoisted, h_h.size() * sizeof(float), cudaMemcpyDeviceToHost));
    double max_err = 0.0;
    for (size_t i = 0; i < h_u.size(); ++i) {
        max_err = std::max(max_err, std::fabs(double(h_u[i]) - double(h_h[i])));
    }
    out.max_abs_err_across_2p = max_err;

    // Live RTX 3080 AB/BA Speedup Measurement (direct + CUDA Graph)
    const int WARMUP = 2;
    const int TRIALS = 5; // ABBA = 10 rollouts of 2P=16 per arm!
    double p95_tmp = 0.0, u_us = 0.0, h_us = 0.0;
    measure_abba_pair_us(stream, fn_unhoisted_2p, fn_hoisted_2p, WARMUP, TRIALS, u_us, p95_tmp, h_us, p95_tmp);
    out.event_unhoisted_ms = u_us / 1000.0;
    out.event_hoisted_ms = h_us / 1000.0;
    out.event_speedup_x = out.event_unhoisted_ms / out.event_hoisted_ms;

    cudaGraph_t g_un = nullptr, g_ho = nullptr;
    cudaGraphExec_t e_un = capture_single_graph(stream, fn_unhoisted_2p, g_un);
    cudaGraphExec_t e_ho = capture_single_graph(stream, fn_hoisted_2p, g_ho);
    double gu_us = 0.0, gh_us = 0.0;
    measure_abba_pair_us(
        stream,
        [e_un](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_un, st)); },
        [e_ho](cudaStream_t st) { CUDA_OK(cudaGraphLaunch(e_ho, st)); },
        WARMUP, TRIALS, gu_us, p95_tmp, gh_us, p95_tmp
    );
    out.graph_unhoisted_ms = gu_us / 1000.0;
    out.graph_hoisted_ms = gh_us / 1000.0;
    out.graph_speedup_x = out.graph_unhoisted_ms / out.graph_hoisted_ms;

    CUDA_OK(cudaGraphExecDestroy(e_un)); CUDA_OK(cudaGraphDestroy(g_un));
    CUDA_OK(cudaGraphExecDestroy(e_ho)); CUDA_OK(cudaGraphDestroy(g_ho));
    CUDA_OK(cudaStreamDestroy(stream));
    CUDA_OK(cudaFreeHost(host_canary));

    CUDA_OK(cudaFree(d_x0)); CUDA_OK(cudaFree(d_x)); CUDA_OK(cudaFree(d_prefix));
    CUDA_OK(cudaFree(d_tmp)); CUDA_OK(cudaFree(d_q)); CUDA_OK(cudaFree(d_k));
    CUDA_OK(cudaFree(d_v)); CUDA_OK(cudaFree(d_gate)); CUDA_OK(cudaFree(d_up));
    CUDA_OK(cudaFree(d_u4)); CUDA_OK(cudaFree(d_out_unhoisted)); CUDA_OK(cudaFree(d_out_hoisted));

    for (int l = 0; l < L; ++l) {
        layers[size_t(l)].w_q.free_dev(); layers[size_t(l)].w_k.free_dev();
        layers[size_t(l)].w_v.free_dev(); layers[size_t(l)].w_o.free_dev();
        layers[size_t(l)].w_gate.free_dev(); layers[size_t(l)].w_up.free_dev();
        layers[size_t(l)].w_down.free_dev();
    }

    out.pass = (out.max_abs_err_across_2p <= 1.0e-5) &&
               (out.graph_speedup_x >= 1.35) &&
               (out.event_speedup_x >= 1.35);
    return out;
}

} // namespace s180c_gpu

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
    CUDA_OK(cudaFree(nullptr));

    auto t_wall0 = std::chrono::steady_clock::now();
    s180c_gpu::SplitMix64 rng(20261127ULL);

    auto h1 = s180c_gpu::run_kg_h1(rng);
    auto h2 = s180c_gpu::run_kg_h2(rng);
    auto h3 = s180c_gpu::run_kg_h3_cuda(rng);

    auto t_wall1 = std::chrono::steady_clock::now();
    double total_wall_s = std::chrono::duration<double>(t_wall1 - t_wall0).count();

    char buf[65536];
    int pos = 0;
    auto app = [&](const char* fmt, auto... args) {
        int n = std::snprintf(buf + pos, sizeof(buf) - size_t(pos), fmt, args...);
        if (n > 0) pos += n;
    };

    app("{\n");
    app("  \"schema\": \"aletheia.s180c.gpu_bench.v1\",\n");
    app("  \"device_name\": \"%s\",\n", prop.name);
    app("  \"compute_capability\": \"%d.%d\",\n", prop.major, prop.minor);
    app("  \"total_wall_s\": %.6f,\n", total_wall_s);
    app("  \"energy_power_status\": \"UNCONTROLLED_LAPTOP_NOT_CLAIMED\",\n");

    app("  \"kg_h1\": {\n");
    app("    \"pass\": %s,\n", h1.pass ? "true" : "false");
    app("    \"woodbury_constant_buffer_bytes\": %d,\n", h1.woodbury_constant_buffer_bytes);
    app("    \"woodbury_random_vectors\": %d,\n", h1.woodbury_random_vectors);
    app("    \"woodbury_random_max_norm2_drift\": %.12g,\n", h1.woodbury_random_max_norm2_drift);
    app("    \"woodbury_random_max_fp64_err\": %.12g,\n", h1.woodbury_random_max_fp64_err);
    app("    \"woodbury_corners\": [\n");
    for (size_t i = 0; i < h1.woodbury_corners.size(); ++i) {
        const auto& c = h1.woodbury_corners[i];
        app("      {\"name\": \"%s\", \"norm2_drift\": %.12g, \"fp64_err\": %.12g, \"pass\": %s}%s\n",
            c.name.c_str(), c.norm2_drift, c.fp64_err, c.pass ? "true" : "false",
            (i + 1 < h1.woodbury_corners.size()) ? "," : "");
    }
    app("    ],\n");
    app("    \"woodbury_bench\": [\n");
    for (size_t i = 0; i < h1.woodbury_bench.size(); ++i) {
        const auto& w = h1.woodbury_bench[i];
        app("      {\"d_model\": %d, \"event_euclid_us\": %.6f, \"event_woodbury_unhoisted_us\": %.6f, "
            "\"event_woodbury_hoisted_us\": %.6f, \"event_hoisted_overhead_frac\": %.6f, "
            "\"graph_euclid_us\": %.6f, \"graph_woodbury_unhoisted_us\": %.6f, "
            "\"graph_woodbury_hoisted_us\": %.6f, \"graph_hoisted_overhead_frac\": %.6f, "
            "\"graph_batch16_euclid_us\": %.6f, \"graph_batch16_woodbury_hoisted_us\": %.6f, \"graph_batch16_hoisted_overhead_frac\": %.6f, "
            "\"precompute_inv8_us\": %.6f}%s\n",
            w.d_model, w.event_euclid_us, w.event_woodbury_unhoisted_us,
            w.event_woodbury_hoisted_us, w.event_hoisted_overhead_frac,
            w.graph_euclid_us, w.graph_woodbury_unhoisted_us,
            w.graph_woodbury_hoisted_us, w.graph_hoisted_overhead_frac,
            w.graph_batch16_euclid_us, w.graph_batch16_woodbury_hoisted_us, w.graph_batch16_hoisted_overhead_frac,
            w.precompute_inv8_us, (i + 1 < h1.woodbury_bench.size()) ? "," : "");
    }
    app("    ],\n");
    app("    \"a16_shapes\": [\n");
    for (size_t i = 0; i < h1.a16_shapes.size(); ++i) {
        const auto& s = h1.a16_shapes[i];
        app("      {\"family\": \"%s\", \"out_dim\": %d, \"in_dim\": %d, "
            "\"hoisted_fp32_max_err\": %.12g, \"hoisted_dp4a_max_err\": %.12g, "
            "\"graph_unfused_r8_us\": %.6f, \"graph_s180_fused_fp32_r8_us\": %.6f, "
            "\"graph_hoisted_u4_fp32_us\": %.6f, \"graph_hoisted_u4_dp4a_us\": %.6f, "
            "\"speedup_hoisted_fp32_vs_s180_fused\": %.6f, \"speedup_hoisted_fp32_vs_unfused\": %.6f, "
            "\"speedup_hoisted_dp4a_vs_unfused\": %.6f}%s\n",
            s.family.c_str(), s.out_dim, s.in_dim,
            s.hoisted_fp32_max_err, s.hoisted_dp4a_max_err,
            s.graph_unfused_r8_us, s.graph_s180_fused_fp32_r8_us,
            s.graph_hoisted_u4_fp32_us, s.graph_hoisted_u4_dp4a_us,
            s.speedup_hoisted_fp32_vs_s180_fused, s.speedup_hoisted_fp32_vs_unfused,
            s.speedup_hoisted_dp4a_vs_unfused,
            (i + 1 < h1.a16_shapes.size()) ? "," : "");
    }
    app("    ]\n");
    app("  },\n");

    app("  \"kg_h2\": {\n");
    app("    \"pass\": %s,\n", h2.pass ? "true" : "false");
    app("    \"arena_slab_bytes\": %zu,\n", h2.arena_slab_bytes);
    app("    \"state_snapshot_bytes\": %zu,\n", h2.state_snapshot_bytes);
    app("    \"total_a16_blocks\": %d,\n", h2.total_a16_blocks);
    app("    \"boot_cold_init_ms\": %.6f,\n", h2.boot_cold_init_ms);
    app("    \"boot_contract_median_ms\": %.6f,\n", h2.boot_contract_median_ms);
    app("    \"boot_contract_p95_ms\": %.6f,\n", h2.boot_contract_p95_ms);
    app("    \"decode_6l_median_ms\": %.6f,\n", h2.decode_6l_median_ms);
    app("    \"decode_6l_p95_ms\": %.6f,\n", h2.decode_6l_p95_ms);
    app("    \"decode_6l_tok_per_s\": %.4f,\n", h2.decode_6l_tok_per_s);
    app("    \"decode_6l_unfused_dp4a_median_ms\": %.6f,\n", h2.decode_6l_unfused_dp4a_median_ms);
    app("    \"decode_6l_unfused_dp4a_tok_per_s\": %.4f,\n", h2.decode_6l_unfused_dp4a_tok_per_s);
    app("    \"speedup_vs_s180b\": %.6f,\n", h2.speedup_vs_s180b);
    app("    \"host_heap_delta_bytes\": %zu,\n", h2.host_heap_delta_bytes);
    app("    \"device_free_vram_delta_bytes\": %zu,\n", h2.device_free_vram_delta_bytes);
    app("    \"decode_clean_sec\": %d,\n", h2.decode_clean_sec);
    app("    \"decode_clean_ded\": %d,\n", h2.decode_clean_ded);
    app("    \"plc_checks_ok\": %s\n", h2.plc_checks_ok ? "true" : "false");
    app("  },\n");

    app("  \"kg_h3_cuda\": {\n");
    app("    \"pass\": %s,\n", h3.pass ? "true" : "false");
    app("    \"n_layers\": %d,\n", h3.n_layers);
    app("    \"frozen_prefix_end\": %d,\n", h3.frozen_prefix_end);
    app("    \"active_midstack_start\": %d,\n", h3.active_midstack_start);
    app("    \"active_midstack_end\": %d,\n", h3.active_midstack_end);
    app("    \"n_perturbations_2p\": %d,\n", h3.n_perturbations_2p);
    app("    \"max_abs_err_across_2p\": %.12g,\n", h3.max_abs_err_across_2p);
    app("    \"event_unhoisted_ms\": %.6f,\n", h3.event_unhoisted_ms);
    app("    \"event_hoisted_ms\": %.6f,\n", h3.event_hoisted_ms);
    app("    \"event_speedup_x\": %.6f,\n", h3.event_speedup_x);
    app("    \"graph_unhoisted_ms\": %.6f,\n", h3.graph_unhoisted_ms);
    app("    \"graph_hoisted_ms\": %.6f,\n", h3.graph_hoisted_ms);
    app("    \"graph_speedup_x\": %.6f\n", h3.graph_speedup_x);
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
