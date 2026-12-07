// ============================================================================
// SPDX-License-Identifier: Apache-2.0
// Bare-Metal Ampere sm_86 CTA-SMEM 2-Stage Monarch-16x16 + 512 B Byte-Bias
// + FWHT_256 x bent4 Output Head Launcher for Flagship 15M HoloSphere-V4
//   - 0 B HBM output vocab table (16,896 B CTA-SMEM FP16 weights)
//   - Zero unions, zero reinterpret_cast, 0 B stack/register spills under
//     nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings
// ============================================================================

#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <cstdint>
#include <cstring>

namespace holosphere_v4_head_sm86 {

__device__ __forceinline__ void smem_put_f32(unsigned char* base, int idx, float val) {
    std::memcpy(base + idx * 4, &val, sizeof(float));
}

__device__ __forceinline__ float smem_get_f32(const unsigned char* base, int idx) {
    float val;
    std::memcpy(&val, base + idx * 4, sizeof(float));
    return val;
}

__device__ __forceinline__ float fwht256_plain_8warp_raw(
    float v, int warp_id, int lane, unsigned char* buf_raw
) {
    if (warp_id < 8) {
        #pragma unroll
        for (int mask = 1; mask <= 16; mask <<= 1) {
            float o = __shfl_xor_sync(0xFFFFFFFFu, v, mask);
            v = (lane & mask) ? (o - v) : (v + o);
        }
        smem_put_f32(buf_raw, warp_id * 32 + lane, v);
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_get_f32(buf_raw, (warp_id ^ 1) * 32 + lane);
        v = (warp_id & 1) ? (o - v) : (v + o);
        smem_put_f32(buf_raw, (8 + warp_id) * 32 + lane, v);
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_get_f32(buf_raw, (8 + (warp_id ^ 2)) * 32 + lane);
        v = (warp_id & 2) ? (o - v) : (v + o);
        smem_put_f32(buf_raw, warp_id * 32 + lane, v);
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_get_f32(buf_raw, (warp_id ^ 4) * 32 + lane);
        v = (warp_id & 4) ? (o - v) : (v + o);
        v *= 0.0625f;
    }
    return v;
}

__device__ __forceinline__ float fwht256_bent4_8warp_raw(
    const unsigned char* in_raw, int warp_id, int lane, unsigned char* buf_raw
) {
    float v = 0.0f;
    if (warp_id < 8) {
        int src_w   = warp_id ^ (lane & 7);
        int src_idx = (src_w << 5) | lane;
        float u_val = smem_get_f32(in_raw, src_idx);
        int b4      = __popc((lane & 3) & ((lane >> 2) & 3)) & 1;
        v = b4 ? -u_val : u_val;
        #pragma unroll
        for (int mask = 1; mask <= 16; mask <<= 1) {
            float o = __shfl_xor_sync(0xFFFFFFFFu, v, mask);
            v = (lane & mask) ? (o - v) : (v + o);
        }
        smem_put_f32(buf_raw, warp_id * 32 + lane, v);
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_get_f32(buf_raw, (warp_id ^ 1) * 32 + lane);
        v = (warp_id & 1) ? (o - v) : (v + o);
        smem_put_f32(buf_raw, (8 + warp_id) * 32 + lane, v);
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_get_f32(buf_raw, (8 + (warp_id ^ 2)) * 32 + lane);
        v = (warp_id & 2) ? (o - v) : (v + o);
        smem_put_f32(buf_raw, warp_id * 32 + lane, v);
    }
    __syncthreads();
    if (warp_id < 8) {
        float o = smem_get_f32(buf_raw, (warp_id ^ 4) * 32 + lane);
        v = (warp_id & 4) ? (o - v) : (v + o);
        v *= 0.17677669529663688f;
    }
    return v;
}

__device__ __forceinline__ void monarch16_transpose_matvec_16warp_raw(
    const unsigned char* B_raw,
    const unsigned char* z_in_raw,
    unsigned char* z_out_raw,
    int warp_id,
    int lane
) {
    int g      = warp_id;
    int row    = lane & 15;
    int half_k = lane >> 4;
    int c0     = half_k << 3;
    float acc  = 0.0f;
    #pragma unroll
    for (int j = 0; j < 4; ++j) {
        int h2_idx = ((g * 16 + row) * 8) + ((half_k << 2) + j);
        __half2 wh2;
        std::memcpy(&wh2, B_raw + (h2_idx * 4), sizeof(__half2));
        float2 w2 = __half22float2(wh2);
        float  x0 = smem_get_f32(z_in_raw, ((c0 + (j << 1) + 0) << 4) + g);
        float  x1 = smem_get_f32(z_in_raw, ((c0 + (j << 1) + 1) << 4) + g);
        acc = fmaf(w2.x, x0, fmaf(w2.y, x1, acc));
    }
    acc += __shfl_xor_sync(0xFFFFFFFFu, acc, 16);
    if (half_k == 0) {
        smem_put_f32(z_out_raw, (g << 4) + row, acc);
    }
}

__global__ __launch_bounds__(512, 1)
void holosphere_v4_monarch2_bias_fwht_head_sm86(
    const float* __restrict__ x_in,
    const uint4* __restrict__ B1_u4,
    const uint4* __restrict__ B2_u4,
    const __half* __restrict__ bias_f16,
    float* __restrict__ logits_out
) {
    __shared__ alignas(16) unsigned char smem_raw[20480];
    unsigned char* b1_raw  = &smem_raw[0];
    unsigned char* b2_raw  = &smem_raw[8192];
    unsigned char* z1_raw  = &smem_raw[16384];
    unsigned char* z3_raw  = &smem_raw[17408];
    unsigned char* buf_raw = &smem_raw[18432];

    int tid     = threadIdx.x;
    int warp_id = tid >> 5;
    int lane    = tid & 31;

    uint4 b1_v = __ldg(&B1_u4[tid]);
    uint4 b2_v = __ldg(&B2_u4[tid]);
    std::memcpy(b1_raw + tid * 16, &b1_v, sizeof(uint4));
    std::memcpy(b2_raw + tid * 16, &b2_v, sizeof(uint4));

    float u = 0.0f;
    float b = 0.0f;
    if (warp_id < 8) {
        u = __ldg(&x_in[tid]) - __ldg(&x_in[256 + tid]);
        b = __half2float(__ldg(&bias_f16[tid]));
    }
    __syncthreads();

    float z1 = fwht256_plain_8warp_raw(u, warp_id, lane, buf_raw);
    if (warp_id < 8) smem_put_f32(z1_raw, tid, z1);
    __syncthreads();

    monarch16_transpose_matvec_16warp_raw(b1_raw, z1_raw, z3_raw, warp_id, lane);
    __syncthreads();

    monarch16_transpose_matvec_16warp_raw(b2_raw, z3_raw, z1_raw, warp_id, lane);
    __syncthreads();

    float logit = fwht256_bent4_8warp_raw(z1_raw, warp_id, lane, buf_raw) + b;
    if (warp_id < 8) {
        logits_out[tid] = logit;
    }
}

} // namespace holosphere_v4_head_sm86

extern "C" int launch_v4_monarch2_bias_fwht_head_sm86(
    const void* x_in,
    const void* B1_u4,
    const void* B2_u4,
    const void* bias_f16,
    void* logits_out,
    void* stream
) {
    cudaStream_t st = static_cast<cudaStream_t>(stream);
    holosphere_v4_head_sm86::holosphere_v4_monarch2_bias_fwht_head_sm86<<<1, 512, 0, st>>>(
        static_cast<const float*>(x_in),
        static_cast<const uint4*>(B1_u4),
        static_cast<const uint4*>(B2_u4),
        static_cast<const __half*>(bias_f16),
        static_cast<float*>(logits_out)
    );
    return static_cast<int>(cudaGetLastError());
}
