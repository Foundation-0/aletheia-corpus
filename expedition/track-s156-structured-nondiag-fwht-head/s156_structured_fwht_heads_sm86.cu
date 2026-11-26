// ============================================================================
// Track S156: Bare-Metal Ampere sm_86 Structured Non-Diagonal <= 8 KiB Mixing
// Ahead of 0 B HBM-Table FWHT_256 x bent4 Byte Head
//   Kernels (all 0 B stack/register spill under nvcc -O3 -arch=sm_86 -Werror):
//     1. s156_arm2b_scalar2b_fwht_sm86    : 2 B FP16 global scalar baseline
//     2. s156_arm5_walsh_conv_2kib_sm86   : 2 KiB FP16 dyadic Walsh conv + bent4
//     3. s156_arm7_monarch16_fwht_8kib_sm86: 8 KiB FP16 16x16 Monarch + FWHT_256 x bent4
// ============================================================================

#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <cstdint>

namespace s156_sm86 {

// Exact orthonormal plain Walsh-Hadamard transform H_256 (H_256^2 = I_256)
// Executed by warps 0..7 (256 threads); requires 256-float smem scratch [8][32].
__device__ __forceinline__ float fwht256_plain_8warp(
    float v, int warp_id, int lane, float (*smem)[32]
) {
    if (warp_id < 8) {
        #pragma unroll
        for (int mask = 1; mask <= 16; mask <<= 1) {
            float o = __shfl_xor_sync(0xFFFFFFFFu, v, mask);
            v = (lane & mask) ? (o - v) : (v + o);
        }
        smem[warp_id][lane] = v;
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem[warp_id ^ 1][lane];
        v = (warp_id & 1) ? (o - v) : (v + o);
        smem[8 + warp_id][lane] = v;
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem[8 + (warp_id ^ 2)][lane];
        v = (warp_id & 2) ? (o - v) : (v + o);
        smem[warp_id][lane] = v;
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem[warp_id ^ 4][lane];
        v = (warp_id & 4) ? (o - v) : (v + o);
        v *= 0.0625f; // 1 / sqrt(256) = 1/16 (exact orthonormal H_256)
    }
    return v;
}

// Exact FWHT_256 x bent4 output stage matching HoloSphere-V3 head (1/sqrt(32) scale)
// Reads input from smem_in[0..255] (flat 256 floats), uses smem_buf[16][32] scratch.
__device__ __forceinline__ float fwht256_bent4_from_smem_8warp(
    const float* smem_in, int warp_id, int lane, float (*smem_buf)[32]
) {
    float v = 0.0f;
    if (warp_id < 8) {
        int src_w   = warp_id ^ (lane & 7);
        int src_idx = (src_w << 5) | lane;
        float u_val = smem_in[src_idx];
        int b4      = __popc((lane & 3) & ((lane >> 2) & 3)) & 1;
        v = b4 ? -u_val : u_val;
        #pragma unroll
        for (int mask = 1; mask <= 16; mask <<= 1) {
            float o = __shfl_xor_sync(0xFFFFFFFFu, v, mask);
            v = (lane & mask) ? (o - v) : (v + o);
        }
        smem_buf[warp_id][lane] = v;
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_buf[warp_id ^ 1][lane];
        v = (warp_id & 1) ? (o - v) : (v + o);
        smem_buf[8 + warp_id][lane] = v;
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_buf[8 + (warp_id ^ 2)][lane];
        v = (warp_id & 2) ? (o - v) : (v + o);
        smem_buf[warp_id][lane] = v;
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_buf[warp_id ^ 4][lane];
        v = (warp_id & 4) ? (o - v) : (v + o);
        v *= 0.17677669529663688f; // 1 / sqrt(32)
    }
    return v;
}

// ============================================================================
// Kernel 1: Arm 2b Baseline — 2 B FP16 Global Scalar + FWHT_256 x bent4
//   Launch: <<<B, 256>>>
// ============================================================================
__global__ __launch_bounds__(256, 2)
void s156_arm2b_scalar2b_fwht_sm86(
    const float* __restrict__ x_in,         // [B, 512]
    const __half* __restrict__ scale_f16,   // [1] = 2 B
    float* __restrict__ logits_out          // [B, 256]
) {
    __shared__ float smem_u[256];
    __shared__ float smem_buf[16][32];

    int b_idx   = blockIdx.x;
    int tid     = threadIdx.x;
    int warp_id = tid >> 5;
    int lane    = tid & 31;

    float lo = __ldg(&x_in[b_idx * 512 + tid]);
    float hi = __ldg(&x_in[b_idx * 512 + 256 + tid]);
    smem_u[tid] = lo - hi;
    __syncthreads();

    float logit = fwht256_bent4_from_smem_8warp(smem_u, warp_id, lane, smem_buf);
    float s     = __half2float(__ldg(&scale_f16[0]));
    logits_out[b_idx * 256 + tid] = logit * s;
}

// ============================================================================
// Kernel 2: Arm 5 — 2 KiB FP16 Dyadic Walsh Convolution + FWHT_256 x bent4
//   u  = alpha * h[:256] + beta * h[256:]   (512 FP16 = 1 KiB)
//   z1 = H_256(u) * d_1                     (256 FP16 = 0.5 KiB)
//   z2 = H_256(z1) * d_2                    (256 FP16 = 0.5 KiB)
//   y  = FWHT_256_bent4(z2)                 (Total = 2,048 B = 2 KiB)
//   Launch: <<<B, 256>>>
// ============================================================================
__global__ __launch_bounds__(256, 2)
void s156_arm5_walsh_conv_2kib_sm86(
    const float* __restrict__ x_in,         // [B, 512]
    const __half2* __restrict__ ab_f16,     // [256] = 1,024 B (alpha, beta)
    const __half2* __restrict__ d12_f16,    // [256] = 1,024 B (d_1, d_2)
    float* __restrict__ logits_out          // [B, 256]
) {
    __shared__ float smem_z2[256];
    __shared__ float smem_buf[16][32];

    int b_idx   = blockIdx.x;
    int tid     = threadIdx.x;
    int warp_id = tid >> 5;
    int lane    = tid & 31;

    float lo   = __ldg(&x_in[b_idx * 512 + tid]);
    float hi   = __ldg(&x_in[b_idx * 512 + 256 + tid]);
    float2 ab  = __half22float2(__ldg(&ab_f16[tid]));
    float2 d12 = __half22float2(__ldg(&d12_f16[tid]));

    float u  = fmaf(ab.x, lo, ab.y * hi);
    float z1 = fwht256_plain_8warp(u, warp_id, lane, smem_buf) * d12.x;
    __syncthreads();
    float z2 = fwht256_plain_8warp(z1, warp_id, lane, smem_buf) * d12.y;
    smem_z2[tid] = z2;
    __syncthreads();

    float logit = fwht256_bent4_from_smem_8warp(smem_z2, warp_id, lane, smem_buf);
    logits_out[b_idx * 256 + tid] = logit;
}

// ============================================================================
// Kernel 3: Arm 7 — 8 KiB FP16 16x16 Monarch Butterfly + FWHT_256 x bent4
//   u  = h[:256] - h[256:]                  (0 B)
//   z1 = H_256(u)                           (0 B)
//   z2 = P_{16x16}(z1)                      (0 B transpose)
//   z3 = blockdiag(W_0..W_15) @ z2          (16 x 16x16 FP16 = 8,192 B = 8 KiB)
//   y  = FWHT_256_bent4(z3)                 (0 B)
//   Launch: <<<B, 512>>> (16 warps: 1 LDG.128/thread loads all 8 KiB; 1 warp/block!)
// ============================================================================
__global__ __launch_bounds__(512, 1)
void s156_arm7_monarch16_fwht_8kib_sm86(
    const float* __restrict__ x_in,         // [B, 512]
    const uint4* __restrict__ B1_u4,        // [512] uint4 = 8,192 B = 16 x 16 x 16 FP16
    float* __restrict__ logits_out          // [B, 256]
) {
    alignas(16) __shared__ __half2 smem_B1[16][16][8]; // 8,192 B = 8 KiB SMEM-resident
    __shared__ float smem_z1[256];                     // 1,024 B
    __shared__ float smem_z3[256];                     // 1,024 B
    __shared__ float smem_buf[16][32];                 // 2,048 B

    int b_idx   = blockIdx.x;
    int tid     = threadIdx.x;
    int warp_id = tid >> 5;
    int lane    = tid & 31;

    // 1 single coalesced LDG.128 per thread loads ALL 8 KiB of Monarch blocks into SMEM!
    uint4* smem_B1_u4 = reinterpret_cast<uint4*>(&smem_B1[0][0][0]);
    smem_B1_u4[tid] = __ldg(&B1_u4[tid]);

    float u = 0.0f;
    if (warp_id < 8) {
        float lo = __ldg(&x_in[b_idx * 512 + tid]);
        float hi = __ldg(&x_in[b_idx * 512 + 256 + tid]);
        u = lo - hi;
    }

    float z1 = fwht256_plain_8warp(u, warp_id, lane, smem_buf);
    if (warp_id < 8) {
        smem_z1[tid] = z1;
    }
    __syncthreads();

    // All 16 warps execute their 16x16 Monarch block matvec in parallel!
    // Block g = warp_id; row = lane & 15; half_k = lane >> 4 (0: c=0..7, 1: c=8..15).
    int g      = warp_id;
    int row    = lane & 15;
    int half_k = lane >> 4;
    int c0     = half_k << 3;
    float acc  = 0.0f;
    #pragma unroll
    for (int j = 0; j < 4; ++j) {
        float2 w2 = __half22float2(smem_B1[g][row][(half_k << 2) + j]);
        float  x0 = smem_z1[((c0 + (j << 1) + 0) << 4) + g];
        float  x1 = smem_z1[((c0 + (j << 1) + 1) << 4) + g];
        acc = fmaf(w2.x, x0, fmaf(w2.y, x1, acc));
    }
    acc += __shfl_xor_sync(0xFFFFFFFFu, acc, 16);
    if (half_k == 0) {
        smem_z3[(g << 4) + row] = acc;
    }
    __syncthreads();

    float logit = fwht256_bent4_from_smem_8warp(smem_z3, warp_id, lane, smem_buf);
    if (warp_id < 8) {
        logits_out[b_idx * 256 + tid] = logit;
    }
}

} // namespace s156_sm86
