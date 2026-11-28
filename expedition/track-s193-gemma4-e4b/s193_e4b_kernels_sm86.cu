#ifndef S193_E4B_KERNELS_SM86_CU
#define S193_E4B_KERNELS_SM86_CU
// Bare-metal Ampere sm_86 kernels for Track S193 (EXP-Q90: Gemma-4-E4B-it).
// Supports both Block-H4 (rot_mode=0) and Sloane Had.16.3 (rot_mode=1) with:
//   - <= 48 registers, 0 B stack frame, 0 B spill, 0 LDL/STL in SASS.
//   - Exact 22-bit radix-128 dp4a22 (B=1) + FP16-pair mma.sync.m16n8k16 (B=16).
//   - Inline Hamming(72,64) SECDED + IRIS telemetry canary + hoisted 256 B Woodbury Cayley.

#include "s193_e4b_arena.hpp"
#include <cuda_bf16.h>
#include <cuda_fp16.h>
#include <cuda_runtime.h>

namespace s193 {

__constant__ float c_wb_inv_256b[64];

__constant__ uint16_t d_had163_row_neg[16] = {
    0x0000u, 0xaaaau, 0xccccu, 0x6666u, 0xf0f0u, 0x5a5au, 0x3c3cu, 0x9696u,
    0xff00u, 0x17e8u, 0x8b74u, 0x639cu, 0x2dd2u, 0xc53au, 0x59a6u, 0xb14eu
};

__constant__ uint16_t d_had163_col_neg[16] = {
    0x0000u, 0xf0aau, 0xccccu, 0xaa66u, 0x3cf0u, 0x665au, 0x963cu, 0x5a96u,
    0xff00u, 0x0faau, 0x33ccu, 0x5566u, 0xc3f0u, 0x995au, 0x693cu, 0xa596u
};

__device__ __forceinline__ int32_t dp4a_s32(int32_t a, int32_t b, int32_t c) {
    int32_t d;
    asm("dp4a.s32.s32 %0, %1, %2, %3;" : "=r"(d) : "r"(a), "r"(b), "r"(c));
    return d;
}

template<int ROT_MODE, bool DEQUANT_COL = false>
__device__ __forceinline__ float apply_rot_warp(float xv, int lane) {
    if constexpr (ROT_MODE == 0) {
        const float v1 = __shfl_xor_sync(0xFFFFFFFFu, xv, 1); xv = ((lane & 1) == 0) ? (xv + v1) : (v1 - xv);
        const float v2 = __shfl_xor_sync(0xFFFFFFFFu, xv, 2); xv = ((lane & 2) == 0) ? (xv + v2) : (v2 - xv);
        return xv * 0.5f;
    } else {
        const int base = lane & 16;
        const uint16_t m = DEQUANT_COL ? d_had163_col_neg[lane & 15] : d_had163_row_neg[lane & 15];
        float acc = 0.0f;
        #pragma unroll
        for (int j = 0; j < 16; ++j) {
            const float v = __shfl_sync(0xFFFFFFFFu, xv, base | j);
            acc += ((m >> j) & 1u) ? -v : v;
        }
        return acc * 0.25f;
    }
}

__device__ __forceinline__ int secded72_check32_heal_dev(uint32_t& w0, uint32_t& w1, uint32_t ecc8, uint32_t& out_syn) {
    uint32_t syn = ecc8 & 0x7Fu;
    syn ^= (static_cast<uint32_t>(__popc((w0 & 0x56aaad5bu) ^ (w1 & 0xab555555u))) & 1u) << 0;
    syn ^= (static_cast<uint32_t>(__popc((w0 & 0x9b33366du) ^ (w1 & 0xcd999999u))) & 1u) << 1;
    syn ^= (static_cast<uint32_t>(__popc((w0 & 0xe3c3c78eu) ^ (w1 & 0xf1e1e1e1u))) & 1u) << 2;
    syn ^= (static_cast<uint32_t>(__popc((w0 & 0x03fc07f0u) ^ (w1 & 0x01fe01feu))) & 1u) << 3;
    syn ^= (static_cast<uint32_t>(__popc((w0 & 0x03fff800u) ^ (w1 & 0x01fffe00u))) & 1u) << 4;
    syn ^= (static_cast<uint32_t>(__popc((w0 & 0xfc000000u) ^ (w1 & 0x01ffffffu))) & 1u) << 5;
    syn ^= (static_cast<uint32_t>(__popc(w1 & 0xfe000000u)) & 1u) << 6;
    const uint32_t perr = static_cast<uint32_t>(__popc(w0 ^ w1 ^ (ecc8 & 0xFFu))) & 1u;
    out_syn = syn;
    if (__builtin_expect((syn | perr) == 0u, 1)) return 0;
    if (perr == 1u) {
        if (syn == 0u || (syn & (syn - 1u)) == 0u) return 1;
        if (syn > 71u) return 2;
        const uint32_t p2_le = 32u - static_cast<uint32_t>(__clz(syn));
        const uint32_t bit = syn - 1u - p2_le;
        if (bit < 32u) w0 ^= (1u << bit);
        else w1 ^= (1u << (bit - 32u));
        return 1;
    }
    return 2;
}

__device__ __forceinline__ void record_u4_secded72(uint4& w128, uint32_t ecc16, HoloSphereRazorCanary64* can) {
    uint32_t syn0 = 0u, syn1 = 0u;
    const int st0 = secded72_check32_heal_dev(w128.x, w128.y, ecc16 & 0xFFu, syn0);
    const int st1 = secded72_check32_heal_dev(w128.z, w128.w, (ecc16 >> 8) & 0xFFu, syn1);
    const int any = st0 | st1;
    if (__builtin_expect(__ballot_sync(0xFFFFFFFFu, any != 0) != 0u, 0)) {
        if (any != 0 && can != nullptr) {
            if (st0 == 1) atomicAdd(&can->sec_cnt, 1u);
            else if (st0 == 2) { atomicAdd(&can->ded_cnt, 1u); atomicOr(&can->poisoned, 1u); }
            if (st1 == 1) atomicAdd(&can->sec_cnt, 1u);
            else if (st1 == 2) { atomicAdd(&can->ded_cnt, 1u); atomicOr(&can->poisoned, 1u); }
            atomicExch(&can->last_syndrome_u32, (syn1 << 8) | syn0);
        }
    }
}

__device__ __forceinline__ float tree_reduce_128_sm86(float val, float* smem) {
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31;
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 1);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 2);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 4);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 8);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 16);
    if (lane == 0) smem[wid] = val;
    __syncthreads();
    if (wid == 0) {
        const float w = (lane < 4) ? smem[lane] : 0.0f;
        const float w0 = __shfl_sync(0xFFFFFFFFu, w, 0);
        const float w1 = __shfl_sync(0xFFFFFFFFu, w, 1);
        const float w2 = __shfl_sync(0xFFFFFFFFu, w, 2);
        const float w3 = __shfl_sync(0xFFFFFFFFu, w, 3);
        if (lane == 0) smem[0] = (w0 + w1) + (w2 + w3);
    }
    __syncthreads();
    return smem[0];
}

__device__ __forceinline__ float gelu_tanh_f32(float x) {
    return 0.5f * x * (1.0f + tanhf(0.7978845608028654f * (x + 0.044715f * x * x * x)));
}

__device__ __forceinline__ void warp_quant22_smem_write(
    float xv, int g, int wid, int lane, int8_t (*sm_b)[3][32],
    int4* hm_b, int2* lo_b, float* sc_b, int32_t* sq_b
) {
    float amax = fabsf(xv);
    #pragma unroll
    for (int m = 16; m >= 1; m >>= 1) amax = fmaxf(amax, __shfl_xor_sync(0xFFFFFFFFu, amax, m));
    const float sc = fmaxf(amax / 2064384.0f, 1e-12f);
    const int32_t q = __float2int_rn(xv / sc);
    const int32_t q_hi = (q >= 0) ? ((q + 8192) >> 14) : -((-q + 8192) >> 14);
    const int32_t r1 = q - (q_hi * 16384);
    const int32_t q_md = (r1 >= 0) ? ((r1 + 64) >> 7) : -((-r1 + 64) >> 7);
    const int32_t q_lo = r1 - (q_md * 128);
    int32_t qsum = q;
    #pragma unroll
    for (int m = 16; m >= 1; m >>= 1) qsum += __shfl_xor_sync(0xFFFFFFFFu, qsum, m);
    if (lane == 0) { sc_b[g] = sc; sq_b[g] = qsum; }
    const int dst_slot = (lane & ~7) | ((lane & 1) << 2) | ((lane >> 1) & 3);
    sm_b[wid][0][dst_slot] = static_cast<int8_t>(q_hi);
    sm_b[wid][1][dst_slot] = static_cast<int8_t>(q_md);
    sm_b[wid][2][dst_slot] = static_cast<int8_t>(q_lo);
    __syncwarp();
    if ((lane & 7) == 0) {
        const int j = lane >> 3;
        const int32_t* p0 = reinterpret_cast<const int32_t*>(&sm_b[wid][0][j * 8]);
        const int32_t* p1 = reinterpret_cast<const int32_t*>(&sm_b[wid][1][j * 8]);
        const int32_t* p2 = reinterpret_cast<const int32_t*>(&sm_b[wid][2][j * 8]);
        hm_b[g * 4 + j] = make_int4(p0[0], p0[1], p1[0], p1[1]);
        lo_b[g * 4 + j] = make_int2(p2[0], p2[1]);
    }
}

__global__ __launch_bounds__(128, 8)
void tree_reduce_probe_sm86(const float* __restrict__ in128, float* __restrict__ out1) {
    __shared__ float smem[4];
    const float s = tree_reduce_128_sm86(in128[threadIdx.x], smem);
    if (threadIdx.x == 0) out1[0] = s;
}

__global__ __launch_bounds__(128, 8)
void had163_probe_sm86(const float* __restrict__ in32, float* __restrict__ out_row, float* __restrict__ out_col) {
    const int lane = threadIdx.x & 31;
    const float xv = in32[lane];
    out_row[lane] = apply_rot_warp<1, false>(xv, lane);
    out_col[lane] = apply_rot_warp<1, true>(xv, lane);
}

__global__ __launch_bounds__(128, 10)
void embed_lookup_bf16_sm86(
    const uint16_t* __restrict__ table_bf16, const int32_t* __restrict__ token_ids,
    float* __restrict__ out, float scale, int B, int D
) {
    const int b = blockIdx.y, tid = threadIdx.x + blockIdx.x * 128;
    if (b >= B || tid >= D) return;
    const uint16_t bits = __ldg(&table_bf16[int64_t(token_ids[b]) * D + tid]);
    const __nv_bfloat16 bf = *reinterpret_cast<const __nv_bfloat16*>(&bits);
    out[int64_t(b) * D + tid] = __bfloat162float(bf) * scale;
}

template<int ROT_MODE>
__global__ __launch_bounds__(128, 10)
void embed_lookup_g32_sm86(
    const uint4* __restrict__ w_u4, const uint32_t* __restrict__ w_sc_ecc,
    const int32_t* __restrict__ token_ids, float* __restrict__ out,
    HoloSphereRazorCanary64* can, float scale, int B, int D
) {
    const int b = blockIdx.y, wid = threadIdx.x >> 5, lane = threadIdx.x & 31;
    const int g = blockIdx.x * 4 + wid, n_grp = D >> 5;
    const bool act = (b < B && g < n_grp);
    const int tok = act ? token_ids[b] : 0;
    uint4 wv = act ? __ldg(&w_u4[int64_t(tok) * n_grp + g]) : make_uint4(0u, 0u, 0u, 0u);
    const uint32_t sce = act ? __ldg(&w_sc_ecc[int64_t(tok) * n_grp + g]) : 0u;
    record_u4_secded72(wv, sce >> 16, can);
    if (!act) return;
    const uint16_t sc_u16 = static_cast<uint16_t>(sce & 0xFFFFu);
    const float sc = __half2float(*reinterpret_cast<const __half*>(&sc_u16));
    const uint32_t words[4] = {wv.x, wv.y, wv.z, wv.w};
    const int nib = static_cast<int>((words[lane >> 3] >> ((lane & 7) * 4)) & 0xFu);
    const float xv = float((nib ^ 8) - 8) * sc;
    out[int64_t(b) * D + g * 32 + lane] = apply_rot_warp<ROT_MODE, true>(xv, lane) * scale;
}

__device__ __forceinline__ float tree_reduce_256_sm86(float val, float* smem) {
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31;
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 1);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 2);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 4);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 8);
    val += __shfl_xor_sync(0xFFFFFFFFu, val, 16);
    if (lane == 0) smem[wid] = val;
    __syncthreads();
    if (wid == 0) {
        const float w = (lane < 8) ? smem[lane] : 0.0f;
        float s = w;
        s += __shfl_xor_sync(0xFFFFFFFFu, s, 1);
        s += __shfl_xor_sync(0xFFFFFFFFu, s, 2);
        s += __shfl_xor_sync(0xFFFFFFFFu, s, 4);
        if (lane == 0) smem[0] = s;
    }
    __syncthreads();
    return smem[0];
}

__global__ __launch_bounds__(256, 6)
void stageA_norm_res_v2_sm86(
    const float* __restrict__ val_part, int n_sp,
    const float* res_in, const float* __restrict__ nw_post, float scalar_post,
    const float* __restrict__ nw_pre, float* res_out,
    float* __restrict__ scr_out, int D, float eps
) {
    __shared__ float smem[8];
    const int tid = threadIdx.x;
    float ss_post = 0.0f;
    for (int d = tid; d < D; d += 256) {
        float v = 0.0f;
        for (int sp = 0; sp < n_sp; ++sp) v += __ldg(&val_part[int64_t(sp) * D + d]);
        scr_out[d] = v;
        if (nw_post) ss_post = fmaf(v, v, ss_post);
    }
    const float inv_post = nw_post ? float(1.0 / sqrt(double(tree_reduce_256_sm86(ss_post, smem)) / double(D) + double(eps))) : 1.0f;
    float ss_pre = 0.0f;
    for (int d = tid; d < D; d += 256) {
        const float v = nw_post ? (scr_out[d] * inv_post * __ldg(&nw_post[d])) : scr_out[d];
        const float h = (res_in ? (__ldg(&res_in[d]) + v) : v) * scalar_post;
        if (res_out) res_out[d] = h;
        scr_out[d] = h;
        if (nw_pre) ss_pre = fmaf(h, h, ss_pre);
    }
    if (nw_pre) {
        const float inv_pre = float(1.0 / sqrt(double(tree_reduce_256_sm86(ss_pre, smem)) / double(D) + double(eps)));
        for (int d = tid; d < D; d += 256) scr_out[d] = scr_out[d] * inv_pre * __ldg(&nw_pre[d]);
    }
}

template<int ROT_MODE>
__global__ __launch_bounds__(128, 10)
void stageB_parallel_rot_q22_sm86(
    const float* __restrict__ wb_in,
    int4* __restrict__ x_hm4, int2* __restrict__ x_lo2, float* __restrict__ x_sc, int32_t* __restrict__ x_sumq,
    int B, int D
) {
    __shared__ int8_t sm_b[4][3][32];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, b = blockIdx.y, g = blockIdx.x * 4 + wid, n_grp = D >> 5;
    if (g >= n_grp || b >= B) return;
    const float xv = apply_rot_warp<ROT_MODE, false>(__ldg(&wb_in[int64_t(b) * D + g * 32 + lane]), lane);
    warp_quant22_smem_write(
        xv, g, wid, lane, sm_b,
        x_hm4 + int64_t(b) * (D >> 3), x_lo2 + int64_t(b) * (D >> 3),
        x_sc + int64_t(b) * n_grp, x_sumq + int64_t(b) * n_grp);
}

__global__ __launch_bounds__(128, 10)
void ple_combine_tok_ctx_sm86(
    const float* __restrict__ ctx_raw, const float* __restrict__ ple_nw, const float* __restrict__ tok_ple,
    float* __restrict__ ple_out, float scale_ctx, int B, int L, int P, float eps
) {
    __shared__ float smem[4];
    const int l = blockIdx.x, b = blockIdx.y, tid = threadIdx.x;
    const int64_t off = (int64_t(b) * L + l) * P;
    float ss = 0.0f;
    for (int p = tid; p < P; p += 128) {
        const float v = ctx_raw[off + p] * scale_ctx;
        ss = fmaf(v, v, ss);
    }
    const float inv = float(1.0 / sqrt(double(tree_reduce_128_sm86(ss, smem)) / double(P) + double(eps)));
    const float inv_s2 = 0.7071067811865475244f;
    for (int p = tid; p < P; p += 128) {
        const float cn = (ctx_raw[off + p] * scale_ctx) * inv * ple_nw[p];
        ple_out[off + p] = (cn + tok_ple[off + p]) * inv_s2;
    }
}

template<int TPR, int SPLIT_K>
__global__ __launch_bounds__(128, 10)
void gemv_b1_dp4a22_sm86(
    const int4* __restrict__ x_hm4, const int2* __restrict__ x_lo2,
    const float* __restrict__ x_sc, const int32_t* __restrict__ x_sumq,
    const uint4* __restrict__ w_u4, const uint32_t* __restrict__ w_sc_ecc,
    float* __restrict__ y_part, HoloSphereRazorCanary64* can,
    float softcap, int M, int K
) {
    constexpr int RPC = 128 / TPR;
    const int tid = threadIdx.x, r_loc = tid / TPR, lane_r = tid & (TPR - 1), row = blockIdx.x * RPC + r_loc, sp = blockIdx.y;
    const bool act_row = (row < M);
    const int n_grp = K >> 5, g_per_sp = (n_grp + SPLIT_K - 1) / SPLIT_K;
    const int g_beg = sp * g_per_sp, g_end = min(n_grp, g_beg + g_per_sp);
    const uint4* rw = act_row ? (w_u4 + int64_t(row) * n_grp) : nullptr;
    const uint32_t* rs = act_row ? (w_sc_ecc + int64_t(row) * n_grp) : nullptr;
    float acc = 0.0f;
    #pragma unroll 1
    for (int g0 = g_beg; g0 < g_end; g0 += TPR) {
        const int g = g0 + lane_r;
        const bool act = act_row && (g < g_end);
        uint4 w128 = act ? __ldg(&rw[g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t sce = act ? __ldg(&rs[g]) : 0u;
        record_u4_secded72(w128, sce >> 16, can);
        if (act) {
            const uint16_t sc_u16 = static_cast<uint16_t>(sce & 0xFFFFu);
            const float sc = __half2float(*reinterpret_cast<const __half*>(&sc_u16)) * __ldg(&x_sc[g]);
            int32_t i_hi = 0, i_md = 0, i_lo = 0;
            const uint32_t ws[4] = {w128.x, w128.y, w128.z, w128.w};
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                const uint32_t wu = ws[j] ^ 0x88888888u;
                const int32_t w_ev = static_cast<int32_t>(wu & 0x0F0F0F0Fu);
                const int32_t w_od = static_cast<int32_t>((wu >> 4) & 0x0F0F0F0Fu);
                const int4 hm = __ldg(&x_hm4[g * 4 + j]);
                const int2 lo = __ldg(&x_lo2[g * 4 + j]);
                i_hi = dp4a_s32(w_ev, hm.x, i_hi); i_hi = dp4a_s32(w_od, hm.y, i_hi);
                i_md = dp4a_s32(w_ev, hm.z, i_md); i_md = dp4a_s32(w_od, hm.w, i_md);
                i_lo = dp4a_s32(w_ev, lo.x, i_lo); i_lo = dp4a_s32(w_od, lo.y, i_lo);
            }
            acc = fmaf(float(i_hi * 16384 + i_md * 128 + i_lo - 8 * __ldg(&x_sumq[g])), sc, acc);
        }
    }
    #pragma unroll
    for (int m = TPR >> 1; m >= 1; m >>= 1) acc += __shfl_xor_sync(0xFFFFFFFFu, acc, m);
    if (act_row && lane_r == 0) {
        if constexpr (SPLIT_K == 1) y_part[row] = (softcap > 0.0f) ? (softcap * tanhf(acc / softcap)) : acc;
        else y_part[int64_t(sp) * M + row] = acc;
    }
}

template<int TPR, int SPLIT_K, int MAX_GRP>
__global__ __launch_bounds__(128, 10)
void gemv_b1_dp4a22_2row_smem_sk_sm86(
    const int4* __restrict__ x_hm4, const int2* __restrict__ x_lo2,
    const float* __restrict__ x_sc, const int32_t* __restrict__ x_sumq,
    const uint4* __restrict__ w_u4, const uint32_t* __restrict__ w_sc_ecc,
    float* __restrict__ y_part, HoloSphereRazorCanary64* can, float softcap, int M, int K
) {
    __shared__ int4 sm_hm[MAX_GRP * 4];
    __shared__ int2 sm_lo[MAX_GRP * 4];
    __shared__ float sm_xsc[MAX_GRP];
    __shared__ int32_t sm_sq8[MAX_GRP];
    constexpr int RPC = (128 / TPR) * 2;
    const int tid = threadIdx.x, pair_id = tid / TPR, lane_r = tid & (TPR - 1);
    const int base_row = blockIdx.x * RPC + pair_id * 2, sp = blockIdx.y, n_grp = K >> 5;
    const int g_per_sp = (SPLIT_K == 1) ? n_grp : ((n_grp + SPLIT_K - 1) / SPLIT_K);
    const int g_beg = (SPLIT_K == 1) ? 0 : (sp * g_per_sp);
    const int g_end = (SPLIT_K == 1) ? n_grp : min(n_grp, g_beg + g_per_sp);
    const int g_cnt = (g_end > g_beg) ? (g_end - g_beg) : 0;
    if (g_cnt > MAX_GRP) {
        if (tid == 0 && can) { atomicAdd(&can->ded_cnt, 1u); atomicOr(&can->poisoned, 1u); }
        return;
    }
    for (int i = tid; i < g_cnt * 4; i += 128) {
        sm_hm[i] = __ldg(&x_hm4[g_beg * 4 + i]);
        sm_lo[i] = __ldg(&x_lo2[g_beg * 4 + i]);
    }
    if (tid < g_cnt) {
        sm_xsc[tid] = __ldg(&x_sc[g_beg + tid]);
        sm_sq8[tid] = 8 * __ldg(&x_sumq[g_beg + tid]);
    }
    __syncthreads();

    const bool act0 = (base_row < M), act1 = ((base_row + 1) < M);
    const uint4* rw0 = act0 ? (w_u4 + int64_t(base_row) * n_grp) : nullptr;
    const uint32_t* rs0 = act0 ? (w_sc_ecc + int64_t(base_row) * n_grp) : nullptr;
    float acc[2] = {0.0f, 0.0f};
    #pragma unroll 1
    for (int gl0 = 0; gl0 < g_cnt; gl0 += TPR) {
        const int gl = gl0 + lane_r;
        const bool in_g = (gl < g_cnt);
        const int g = g_beg + gl;
        uint4 w0 = (act0 && in_g) ? __ldg(&rw0[g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t se0 = (act0 && in_g) ? __ldg(&rs0[g]) : 0u;
        uint4 w1 = (act1 && in_g) ? __ldg(&rw0[int64_t(n_grp) + g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t se1 = (act1 && in_g) ? __ldg(&rs0[int64_t(n_grp) + g]) : 0u;
        record_u4_secded72(w0, se0 >> 16, can);
        record_u4_secded72(w1, se1 >> 16, can);
        if (in_g) {
            const uint32_t wwords[2][4] = {{w0.x, w0.y, w0.z, w0.w}, {w1.x, w1.y, w1.z, w1.w}};
            const uint32_t ses[2] = {se0, se1};
            const bool acts[2] = {act0, act1};
            int32_t ih[2] = {0, 0}, im[2] = {0, 0}, il[2] = {0, 0};
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                const int4 hm = sm_hm[gl * 4 + j];
                const int2 lo = sm_lo[gl * 4 + j];
                #pragma unroll
                for (int r = 0; r < 2; ++r) {
                    if (acts[r]) {
                        const uint32_t u = wwords[r][j] ^ 0x88888888u;
                        const int32_t we = static_cast<int32_t>(u & 0x0F0F0F0Fu);
                        const int32_t wo = static_cast<int32_t>((u >> 4) & 0x0F0F0F0Fu);
                        ih[r] = dp4a_s32(we, hm.x, ih[r]); ih[r] = dp4a_s32(wo, hm.y, ih[r]);
                        im[r] = dp4a_s32(we, hm.z, im[r]); im[r] = dp4a_s32(wo, hm.w, im[r]);
                        il[r] = dp4a_s32(we, lo.x, il[r]); il[r] = dp4a_s32(wo, lo.y, il[r]);
                    }
                }
            }
            const float xs = sm_xsc[gl];
            const int32_t xsq8 = sm_sq8[gl];
            #pragma unroll
            for (int r = 0; r < 2; ++r) {
                if (acts[r]) {
                    const uint16_t s_u16 = static_cast<uint16_t>(ses[r] & 0xFFFFu);
                    acc[r] = fmaf(float(ih[r] * 16384 + im[r] * 128 + il[r] - xsq8),
                                  __half2float(*reinterpret_cast<const __half*>(&s_u16)) * xs, acc[r]);
                }
            }
        }
    }
    #pragma unroll
    for (int r = 0; r < 2; ++r) {
        float a = acc[r];
        #pragma unroll
        for (int m = TPR >> 1; m >= 1; m >>= 1) a += __shfl_xor_sync(0xFFFFFFFFu, a, m);
        const int row = base_row + r;
        if (lane_r == 0 && row < M) {
            if constexpr (SPLIT_K == 1) y_part[row] = (softcap > 0.0f) ? (softcap * tanhf(a / softcap)) : a;
            else y_part[int64_t(sp) * M + row] = a;
        }
    }
}

__global__ __launch_bounds__(128, 10)
void gemv_b1_qkv_fused_2row_smem_sm86(
    const int4* __restrict__ x_hm4, const int2* __restrict__ x_lo2,
    const float* __restrict__ x_sc, const int32_t* __restrict__ x_sumq,
    const uint4* __restrict__ wq_u4, const uint32_t* __restrict__ wq_sc_ecc, int Mq, float* __restrict__ yq,
    const uint4* __restrict__ wk_u4, const uint32_t* __restrict__ wk_sc_ecc, int Mk, float* __restrict__ yk,
    const uint4* __restrict__ wv_u4, const uint32_t* __restrict__ wv_sc_ecc, int Mv, float* __restrict__ yv,
    HoloSphereRazorCanary64* can, int K
) {
    __shared__ int4 sm_hm[320];
    __shared__ int2 sm_lo[320];
    __shared__ float sm_xsc[80];
    __shared__ int32_t sm_sq8[80];
    const int tid = threadIdx.x, n_grp = K >> 5;
    if (n_grp > 80) {
        if (tid == 0 && can) { atomicAdd(&can->ded_cnt, 1u); atomicOr(&can->poisoned, 1u); }
        return;
    }
    for (int i = tid; i < n_grp * 4; i += 128) { sm_hm[i] = __ldg(&x_hm4[i]); sm_lo[i] = __ldg(&x_lo2[i]); }
    if (tid < n_grp) { sm_xsc[tid] = __ldg(&x_sc[tid]); sm_sq8[tid] = 8 * __ldg(&x_sumq[tid]); }
    __syncthreads();

    const int bq = (Mq + 31) / 32, bk = (Mk + 31) / 32;
    const uint4* w_u4 = nullptr; const uint32_t* w_sc_ecc = nullptr; float* y_out = nullptr; int M_loc = 0, cta_r0 = 0;
    if (blockIdx.x < bq) { w_u4 = wq_u4; w_sc_ecc = wq_sc_ecc; y_out = yq; M_loc = Mq; cta_r0 = blockIdx.x * 32; }
    else if (blockIdx.x < bq + bk) { w_u4 = wk_u4; w_sc_ecc = wk_sc_ecc; y_out = yk; M_loc = Mk; cta_r0 = (blockIdx.x - bq) * 32; }
    else { w_u4 = wv_u4; w_sc_ecc = wv_sc_ecc; y_out = yv; M_loc = Mv; cta_r0 = (blockIdx.x - bq - bk) * 32; }

    const int pair_id = tid >> 3, lane_r = tid & 7, base_row = cta_r0 + pair_id * 2;
    const bool act0 = (base_row < M_loc), act1 = ((base_row + 1) < M_loc);
    const uint4* rw0 = act0 ? (w_u4 + int64_t(base_row) * n_grp) : nullptr;
    const uint32_t* rs0 = act0 ? (w_sc_ecc + int64_t(base_row) * n_grp) : nullptr;
    float acc[2] = {0.0f, 0.0f};
    #pragma unroll 1
    for (int g0 = 0; g0 < n_grp; g0 += 8) {
        const int g = g0 + lane_r;
        const bool in_g = (g < n_grp);
        uint4 w0 = (act0 && in_g) ? __ldg(&rw0[g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t se0 = (act0 && in_g) ? __ldg(&rs0[g]) : 0u;
        uint4 w1 = (act1 && in_g) ? __ldg(&rw0[int64_t(n_grp) + g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t se1 = (act1 && in_g) ? __ldg(&rs0[int64_t(n_grp) + g]) : 0u;
        record_u4_secded72(w0, se0 >> 16, can);
        record_u4_secded72(w1, se1 >> 16, can);
        if (in_g) {
            const uint32_t wwords[2][4] = {{w0.x, w0.y, w0.z, w0.w}, {w1.x, w1.y, w1.z, w1.w}};
            const uint32_t ses[2] = {se0, se1};
            const bool acts[2] = {act0, act1};
            int32_t ih[2] = {0, 0}, im[2] = {0, 0}, il[2] = {0, 0};
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                const int4 hm = sm_hm[g * 4 + j];
                const int2 lo = sm_lo[g * 4 + j];
                #pragma unroll
                for (int r = 0; r < 2; ++r) {
                    if (acts[r]) {
                        const uint32_t u = wwords[r][j] ^ 0x88888888u;
                        const int32_t we = static_cast<int32_t>(u & 0x0F0F0F0Fu);
                        const int32_t wo = static_cast<int32_t>((u >> 4) & 0x0F0F0F0Fu);
                        ih[r] = dp4a_s32(we, hm.x, ih[r]); ih[r] = dp4a_s32(wo, hm.y, ih[r]);
                        im[r] = dp4a_s32(we, hm.z, im[r]); im[r] = dp4a_s32(wo, hm.w, im[r]);
                        il[r] = dp4a_s32(we, lo.x, il[r]); il[r] = dp4a_s32(wo, lo.y, il[r]);
                    }
                }
            }
            const float xs = sm_xsc[g];
            const int32_t xsq8 = sm_sq8[g];
            #pragma unroll
            for (int r = 0; r < 2; ++r) {
                if (acts[r]) {
                    const uint16_t s_u16 = static_cast<uint16_t>(ses[r] & 0xFFFFu);
                    acc[r] = fmaf(float(ih[r] * 16384 + im[r] * 128 + il[r] - xsq8),
                                  __half2float(*reinterpret_cast<const __half*>(&s_u16)) * xs, acc[r]);
                }
            }
        }
    }
    #pragma unroll
    for (int r = 0; r < 2; ++r) {
        float a = acc[r];
        #pragma unroll
        for (int m = 4; m >= 1; m >>= 1) a += __shfl_xor_sync(0xFFFFFFFFu, a, m);
        if (lane_r == 0 && (base_row + r) < M_loc) y_out[base_row + r] = a;
    }
}

__global__ __launch_bounds__(128, 11)
void qkv_norm_rope_kv_write_sm86(
    float* __restrict__ q_buf, const float* __restrict__ k_proj, const float* __restrict__ v_proj,
    const float* __restrict__ q_norm_w, const float* __restrict__ k_norm_w, const float* __restrict__ inv_freq,
    void* __restrict__ k_cache, void* __restrict__ v_cache, const int32_t* __restrict__ d_pos,
    int B, int n_heads, int n_kv_heads, int hd, int T_cap, float eps, int is_shared, int kv_is_bf16
) {
    __shared__ float smem[512 + 4];
    const int slot = blockIdx.x, b = blockIdx.y, tid = threadIdx.x, half_hd = hd >> 1, pos = d_pos[b];
    if (slot < n_heads) {
        float* qh = q_buf + (int64_t(b) * n_heads + slot) * hd;
        float ss = 0.0f;
        for (int d = tid; d < hd; d += 128) { const float v = qh[d]; smem[4 + d] = v; ss = fmaf(v, v, ss); }
        const float inv = float(1.0 / sqrt(double(tree_reduce_128_sm86(ss, smem)) / double(hd) + double(eps)));
        for (int i = tid; i < half_hd; i += 128) {
            const float x0 = smem[4 + i] * inv * q_norm_w[i], x1 = smem[4 + i + half_hd] * inv * q_norm_w[i + half_hd];
            float sn = 0.0f, cs = 1.0f;
            const float f = inv_freq[i];
            if (f != 0.0f) sincosf(float(pos) * f, &sn, &cs);
            qh[i] = fmaf(x0, cs, -x1 * sn);
            qh[i + half_hd] = fmaf(x1, cs, x0 * sn);
        }
    } else if (!is_shared && slot == n_heads) {
        const int ts = pos % T_cap;
        for (int kv = 0; kv < n_kv_heads; ++kv) {
            const float* kp = k_proj + (int64_t(b) * n_kv_heads + kv) * hd;
            const int64_t k_off = ((int64_t(b) * T_cap + ts) * n_kv_heads + kv) * hd;
            float ss = 0.0f;
            for (int d = tid; d < hd; d += 128) { const float v = kp[d]; smem[4 + d] = v; ss = fmaf(v, v, ss); }
            const float inv = float(1.0 / sqrt(double(tree_reduce_128_sm86(ss, smem)) / double(hd) + double(eps)));
            for (int i = tid; i < half_hd; i += 128) {
                const float x0 = smem[4 + i] * inv * k_norm_w[i], x1 = smem[4 + i + half_hd] * inv * k_norm_w[i + half_hd];
                float sn = 0.0f, cs = 1.0f;
                const float f = inv_freq[i];
                if (f != 0.0f) sincosf(float(pos) * f, &sn, &cs);
                const float k0 = fmaf(x0, cs, -x1 * sn), k1 = fmaf(x1, cs, x0 * sn);
                if (kv_is_bf16) {
                    uint16_t* kd = reinterpret_cast<uint16_t*>(k_cache) + k_off;
                    const __nv_bfloat16 b0 = __float2bfloat16(k0), b1 = __float2bfloat16(k1);
                    kd[i] = *reinterpret_cast<const uint16_t*>(&b0);
                    kd[i + half_hd] = *reinterpret_cast<const uint16_t*>(&b1);
                } else {
                    float* kd = reinterpret_cast<float*>(k_cache) + k_off;
                    kd[i] = k0; kd[i + half_hd] = k1;
                }
            }
        }
    } else if (!is_shared && slot == n_heads + 1) {
        const int ts = pos % T_cap;
        for (int kv = 0; kv < n_kv_heads; ++kv) {
            const float* vp = v_proj + (int64_t(b) * n_kv_heads + kv) * hd;
            const int64_t v_off = ((int64_t(b) * T_cap + ts) * n_kv_heads + kv) * hd;
            float ss = 0.0f;
            for (int d = tid; d < hd; d += 128) { const float v = vp[d]; smem[4 + d] = v; ss = fmaf(v, v, ss); }
            const float inv = float(1.0 / sqrt(double(tree_reduce_128_sm86(ss, smem)) / double(hd) + double(eps)));
            for (int d = tid; d < hd; d += 128) {
                const float vv = smem[4 + d] * inv;
                if (kv_is_bf16) {
                    const __nv_bfloat16 b0 = __float2bfloat16(vv);
                    reinterpret_cast<uint16_t*>(v_cache)[v_off + d] = *reinterpret_cast<const uint16_t*>(&b0);
                } else {
                    reinterpret_cast<float*>(v_cache)[v_off + d] = vv;
                }
            }
        }
    }
}

template<int SPLIT_T>
__global__ __launch_bounds__(128, 10)
void attention_kv_split_sm86(
    const float* __restrict__ q_buf, const void* __restrict__ k_cache, const void* __restrict__ v_cache,
    float* __restrict__ out_part, float* __restrict__ m_part, float* __restrict__ l_part,
    const int32_t* __restrict__ d_pos, int B, int n_heads, int n_kv_heads, int hd, int T_cap, int sliding_win, int kv_is_bf16
) {
    __shared__ float smem_q[512], smem_m[4], smem_l[4], smem_v[4][512];
    const int h = blockIdx.x, b = blockIdx.y % B, sp = blockIdx.y / B;
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31;
    const int kv_h = h / (n_heads / n_kv_heads), pos = d_pos[b];
    const int t0 = (sliding_win > 0 && pos + 1 > sliding_win) ? (pos + 1 - sliding_win) : 0;
    const int t_per = ((pos + 1 - t0) + SPLIT_T - 1) / SPLIT_T;
    const int t_beg = t0 + sp * t_per, t_end = min(pos + 1, t_beg + t_per);

    const float* qh = q_buf + (int64_t(b) * n_heads + h) * hd;
    for (int d = tid; d < hd; d += 128) smem_q[d] = __ldg(&qh[d]);
    __syncthreads();

    float ov[16];
    #pragma unroll
    for (int s = 0; s < 16; ++s) ov[s] = 0.0f;
    float wm = -1e30f, wl = 0.0f;
    const int t_stride = n_kv_heads * hd;

    for (int t = t_beg + wid; t < t_end; t += 4) {
        const int ts = t % T_cap;
        const int64_t kv_off = (int64_t(b) * T_cap + ts) * t_stride + int64_t(kv_h) * hd;
        float dot = 0.0f;
        #pragma unroll
        for (int s = 0; s < 16; ++s) {
            const int d = s * 32 + lane;
            if (d < hd) {
                float kv;
                if (kv_is_bf16) {
                    const uint16_t kb = __ldg(reinterpret_cast<const uint16_t*>(k_cache) + kv_off + d);
                    kv = __bfloat162float(*reinterpret_cast<const __nv_bfloat16*>(&kb));
                } else {
                    kv = __ldg(reinterpret_cast<const float*>(k_cache) + kv_off + d);
                }
                dot = fmaf(smem_q[d], kv, dot);
            }
        }
        #pragma unroll
        for (int m = 16; m >= 1; m >>= 1) dot += __shfl_xor_sync(0xFFFFFFFFu, dot, m);
        const float mn = fmaxf(wm, dot), al = (wl > 0.0f) ? expf(wm - mn) : 0.0f, p = expf(dot - mn);
        wl = wl * al + p; wm = mn;
        #pragma unroll
        for (int s = 0; s < 16; ++s) {
            const int d = s * 32 + lane;
            if (d < hd) {
                float vv;
                if (kv_is_bf16) {
                    const uint16_t vb = __ldg(reinterpret_cast<const uint16_t*>(v_cache) + kv_off + d);
                    vv = __bfloat162float(*reinterpret_cast<const __nv_bfloat16*>(&vb));
                } else {
                    vv = __ldg(reinterpret_cast<const float*>(v_cache) + kv_off + d);
                }
                ov[s] = fmaf(p, vv, ov[s] * al);
            }
        }
    }
    if (lane == 0) { smem_m[wid] = wm; smem_l[wid] = wl; }
    __syncthreads();
    float ma = smem_m[0];
    #pragma unroll
    for (int w = 1; w < 4; ++w) ma = fmaxf(ma, smem_m[w]);
    float la = 0.0f;
    #pragma unroll
    for (int w = 0; w < 4; ++w) if (smem_l[w] > 0.0f) la += smem_l[w] * expf(smem_m[w] - ma);
    const float ms = (wl > 0.0f) ? expf(wm - ma) : 0.0f;
    #pragma unroll
    for (int s = 0; s < 16; ++s) { const int d = s * 32 + lane; if (d < hd) smem_v[wid][d] = ov[s] * ms; }
    __syncthreads();

    if constexpr (SPLIT_T == 1) {
        float* oh = out_part + (int64_t(b) * n_heads + h) * hd;
        const float inv_l = (la > 0.0f) ? (1.0f / la) : 0.0f;
        for (int d = tid; d < hd; d += 128) oh[d] = ((smem_v[0][d] + smem_v[1][d]) + (smem_v[2][d] + smem_v[3][d])) * inv_l;
    } else {
        float* oh = out_part + ((int64_t(sp) * B + b) * n_heads + h) * hd;
        for (int d = tid; d < hd; d += 128) oh[d] = (smem_v[0][d] + smem_v[1][d]) + (smem_v[2][d] + smem_v[3][d]);
        if (tid == 0) { m_part[(sp * B + b) * n_heads + h] = ma; l_part[(sp * B + b) * n_heads + h] = la; }
    }
}

template<int SPLIT_T, int ROT_MODE>
__global__ __launch_bounds__(128, 10)
void attention_merge_rot_q22_fast_sm86(
    const float* __restrict__ out_part, const float* __restrict__ m_part, const float* __restrict__ l_part,
    int4* __restrict__ x_hm4, int2* __restrict__ x_lo2, float* __restrict__ x_sc, int32_t* __restrict__ x_sumq,
    int B, int n_heads, int hd
) {
    __shared__ int8_t sm_b[4][3][32];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, b = blockIdx.y, g = blockIdx.x * 4 + wid;
    const int D = n_heads * hd, n_grp = D >> 5;
    if (g >= n_grp || b >= B) return;
    const int idx = g * 32 + lane, h = idx / hd;
    float ma = -1e30f, ms[SPLIT_T], ls[SPLIT_T];
    #pragma unroll
    for (int sp = 0; sp < SPLIT_T; ++sp) {
        ms[sp] = m_part[(sp * B + b) * n_heads + h];
        ls[sp] = l_part[(sp * B + b) * n_heads + h];
        if (ls[sp] > 0.0f) ma = fmaxf(ma, ms[sp]);
    }
    float la = 0.0f, acc = 0.0f;
    #pragma unroll
    for (int sp = 0; sp < SPLIT_T; ++sp) {
        const float w = (ls[sp] > 0.0f) ? expf(ms[sp] - ma) : 0.0f;
        la += ls[sp] * w;
        acc = fmaf(w, out_part[(int64_t(sp) * B + b) * D + idx], acc);
    }
    const float xv = apply_rot_warp<ROT_MODE, false>((la > 0.0f) ? (acc / la) : 0.0f, lane);
    warp_quant22_smem_write(
        xv, g, wid, lane, sm_b,
        x_hm4 + int64_t(b) * (D >> 3), x_lo2 + int64_t(b) * (D >> 3),
        x_sc + int64_t(b) * n_grp, x_sumq + int64_t(b) * n_grp);
}

template<int ROT_MODE>
__global__ __launch_bounds__(256, 5)
void gemv_b1_geglu_rot_q22_smem_sm86(
    const int4* __restrict__ x_hm4, const int2* __restrict__ x_lo2,
    const float* __restrict__ x_sc, const int32_t* __restrict__ x_sumq,
    const uint4* __restrict__ wg_u4, const uint32_t* __restrict__ wg_sc_ecc,
    const uint4* __restrict__ wu_u4, const uint32_t* __restrict__ wu_sc_ecc,
    int4* __restrict__ out_hm4, int2* __restrict__ out_lo2,
    float* __restrict__ out_sc, int32_t* __restrict__ out_sumq,
    HoloSphereRazorCanary64* can, int M, int K
) {
    __shared__ int4 sm_hm[320];
    __shared__ int2 sm_lo[320];
    __shared__ float sm_xsc[80];
    __shared__ int32_t sm_sq8[80];
    __shared__ float smem_act[32];
    __shared__ int8_t sm_b[1][3][32];
    const int tid = threadIdx.x, r_loc = tid >> 3, lane_r = tid & 7, g_out = blockIdx.x;
    const int row = g_out * 32 + r_loc, n_grp = K >> 5;
    if (n_grp > 80) {
        if (tid == 0 && can) { atomicAdd(&can->ded_cnt, 1u); atomicOr(&can->poisoned, 1u); }
        return;
    }
    for (int i = tid; i < n_grp * 4; i += 256) { sm_hm[i] = __ldg(&x_hm4[i]); sm_lo[i] = __ldg(&x_lo2[i]); }
    if (tid < n_grp) { sm_xsc[tid] = __ldg(&x_sc[tid]); sm_sq8[tid] = 8 * __ldg(&x_sumq[tid]); }
    __syncthreads();
    const bool act_row = (row < M);
    const uint4* rwg = act_row ? (wg_u4 + int64_t(row) * n_grp) : nullptr;
    const uint32_t* rsg = act_row ? (wg_sc_ecc + int64_t(row) * n_grp) : nullptr;
    const uint4* rwu = act_row ? (wu_u4 + int64_t(row) * n_grp) : nullptr;
    const uint32_t* rsu = act_row ? (wu_sc_ecc + int64_t(row) * n_grp) : nullptr;

    float acc_g = 0.0f, acc_u = 0.0f;
    #pragma unroll 2
    for (int g0 = 0; g0 < n_grp; g0 += 8) {
        const int g = g0 + lane_r;
        const bool act = act_row && (g < n_grp);
        uint4 wg = act ? __ldg(&rwg[g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t sge = act ? __ldg(&rsg[g]) : 0u;
        uint4 wu = act ? __ldg(&rwu[g]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t sue = act ? __ldg(&rsu[g]) : 0u;
        record_u4_secded72(wg, sge >> 16, can);
        record_u4_secded72(wu, sue >> 16, can);
        if (act) {
            const float xs = sm_xsc[g];
            const int32_t xsq8 = sm_sq8[g];
            auto dot_acc = [&](const uint4& w, uint32_t se, float& acc) {
                const uint16_t su16 = static_cast<uint16_t>(se & 0xFFFFu);
                const float sc = __half2float(*reinterpret_cast<const __half*>(&su16)) * xs;
                int32_t i_hi = 0, i_md = 0, i_lo = 0;
                const uint32_t ws[4] = {w.x, w.y, w.z, w.w};
                #pragma unroll
                for (int j = 0; j < 4; ++j) {
                    const int4 hm = sm_hm[g * 4 + j];
                    const int2 lo = sm_lo[g * 4 + j];
                    const uint32_t u = ws[j] ^ 0x88888888u;
                    const int32_t we = static_cast<int32_t>(u & 0x0F0F0F0Fu);
                    const int32_t wo = static_cast<int32_t>((u >> 4) & 0x0F0F0F0Fu);
                    i_hi = dp4a_s32(we, hm.x, i_hi); i_hi = dp4a_s32(wo, hm.y, i_hi);
                    i_md = dp4a_s32(we, hm.z, i_md); i_md = dp4a_s32(wo, hm.w, i_md);
                    i_lo = dp4a_s32(we, lo.x, i_lo); i_lo = dp4a_s32(wo, lo.y, i_lo);
                }
                acc = fmaf(float(i_hi * 16384 + i_md * 128 + i_lo - xsq8), sc, acc);
            };
            dot_acc(wg, sge, acc_g);
            dot_acc(wu, sue, acc_u);
        }
    }
    #pragma unroll
    for (int m = 4; m >= 1; m >>= 1) {
        acc_g += __shfl_xor_sync(0xFFFFFFFFu, acc_g, m);
        acc_u += __shfl_xor_sync(0xFFFFFFFFu, acc_u, m);
    }
    if (lane_r == 0) smem_act[r_loc] = act_row ? (gelu_tanh_f32(acc_g) * acc_u) : 0.0f;
    __syncthreads();
    if (tid < 32 && (g_out * 32 + tid) < M) {
        const float xv = apply_rot_warp<ROT_MODE, false>(smem_act[tid], tid);
        warp_quant22_smem_write(xv, g_out, 0, tid, sm_b, out_hm4, out_lo2, out_sc, out_sumq);
    }
}

template<int ROT_MODE>
__global__ __launch_bounds__(256, 6)
void fused_ple_act_256_rot_q22_sm86(
    const float* __restrict__ pg, int n_sp, const float* __restrict__ ple_in,
    int4* __restrict__ x_hm4, int2* __restrict__ x_lo2, float* __restrict__ x_sc, int32_t* __restrict__ x_sumq,
    int B, int P
) {
    __shared__ int8_t sm_b[8][3][32];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, b = blockIdx.x, n_grp = P >> 5;
    if (wid >= n_grp || b >= B) return;
    const int idx = wid * 32 + lane;
    float psum = 0.0f;
    for (int sp = 0; sp < n_sp; ++sp) psum += pg[(int64_t(sp) * B + b) * P + idx];
    const float xv = apply_rot_warp<ROT_MODE, false>(gelu_tanh_f32(psum) * ple_in[int64_t(b) * P + idx], lane);
    warp_quant22_smem_write(
        xv, wid, wid, lane, sm_b,
        x_hm4 + int64_t(b) * (P >> 3), x_lo2 + int64_t(b) * (P >> 3),
        x_sc + int64_t(b) * n_grp, x_sumq + int64_t(b) * n_grp);
}

// B=16 Tensor Core primitives + exact FP16-pair / BF16-pair MMA GEMM kernels
__device__ __forceinline__ void mma_m16n8k16_f16(float* d, const uint32_t* a, const uint32_t* b, const float* c) {
    asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
                 : "=f"(d[0]), "=f"(d[1]), "=f"(d[2]), "=f"(d[3])
                 : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]), "f"(c[0]), "f"(c[1]), "f"(c[2]), "f"(c[3]));
}
__device__ __forceinline__ void mma_m16n8k16_bf16(float* d, const uint32_t* a, const uint32_t* b, const float* c) {
    asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%10, %11, %12, %13};\n"
                 : "=f"(d[0]), "=f"(d[1]), "=f"(d[2]), "=f"(d[3])
                 : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]), "f"(c[0]), "f"(c[1]), "f"(c[2]), "f"(c[3]));
}
__device__ __forceinline__ void ldmatrix_x4(uint32_t* reg, uint32_t smem_addr) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0, %1, %2, %3}, [%4];\n"
                 : "=r"(reg[0]), "=r"(reg[1]), "=r"(reg[2]), "=r"(reg[3]) : "r"(smem_addr));
}
__device__ __forceinline__ void ldmatrix_x2_trans(uint32_t* reg, uint32_t smem_addr) {
    asm volatile("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16 {%0, %1}, [%2];\n"
                 : "=r"(reg[0]), "=r"(reg[1]) : "r"(smem_addr));
}
__device__ __forceinline__ void decode8_to_h2(uint32_t w32, uint32_t* out_u32_4) {
    const uint32_t u = w32 ^ 0x88888888u;
    const __half2 bias = __halves2half2(__ushort_as_half(0x6408u), __ushort_as_half(0x6408u));
    #pragma unroll
    for (int p = 0; p < 4; ++p) {
        const uint32_t s = u >> (8 * p);
        const uint32_t packed = ((s & 0x0Fu) | ((s & 0xF0u) << 12)) | 0x64006400u;
        const __half2 h2 = __hsub2(*reinterpret_cast<const __half2*>(&packed), bias);
        out_u32_4[p] = *reinterpret_cast<const uint32_t*>(&h2);
    }
}

__global__ __launch_bounds__(128, 10)
void norm_b16_smem_stageA_sm86(
    const float* __restrict__ val_part, int n_sp,
    const float* __restrict__ res_in, const float* __restrict__ nw_post, float scalar_post,
    const float* __restrict__ nw_pre, float* __restrict__ res_out,
    float* __restrict__ norm_out, int B, int D, float eps
) {
    __shared__ float sm_h[2560];
    __shared__ float smem[4];
    const int b = blockIdx.x, tid = threadIdx.x;
    const float* rb = res_in ? (res_in + int64_t(b) * D) : nullptr;
    float* ro = res_out ? (res_out + int64_t(b) * D) : nullptr;
    float* no = norm_out + int64_t(b) * D;
    float inv_post = 1.0f;
    if (nw_post) {
        float ss = 0.0f;
        for (int d = tid; d < D; d += 128) {
            float v = 0.0f;
            for (int sp = 0; sp < n_sp; ++sp) v += val_part[(int64_t(sp) * B + b) * D + d];
            sm_h[d] = v; ss = fmaf(v, v, ss);
        }
        inv_post = float(1.0 / sqrt(double(tree_reduce_128_sm86(ss, smem)) / double(D) + double(eps)));
    }
    float ss_pre = 0.0f;
    for (int d = tid; d < D; d += 128) {
        float v;
        if (nw_post) v = sm_h[d] * inv_post * nw_post[d];
        else { v = 0.0f; for (int sp = 0; sp < n_sp; ++sp) v += val_part[(int64_t(sp) * B + b) * D + d]; }
        const float h = (rb ? (rb[d] + v) : v) * scalar_post;
        if (ro) ro[d] = h;
        sm_h[d] = h;
        if (nw_pre) ss_pre = fmaf(h, h, ss_pre);
    }
    const float inv_pre = nw_pre ? float(1.0 / sqrt(double(tree_reduce_128_sm86(ss_pre, smem)) / double(D) + double(eps))) : 1.0f;
    for (int d = tid; d < D; d += 128) no[d] = nw_pre ? (sm_h[d] * inv_pre * nw_pre[d]) : sm_h[d];
}

template<int ROT_MODE>
__global__ __launch_bounds__(128, 10)
void rot_fp16split_b16_coalesced_sm86(
    const float* __restrict__ norm_in, __half* __restrict__ x_hi_T, __half* __restrict__ x_lo_T, int B, int D
) {
    __shared__ uint16_t sm_hi[32][16];
    __shared__ uint16_t sm_lo[32][16];
    const int g = blockIdx.x, tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, idx = g * 32 + lane;
    for (int b = wid; b < 16; b += 4) {
        uint16_t u_hi = 0u, u_lo = 0u;
        if (b < B) {
            const float xv = apply_rot_warp<ROT_MODE, false>(__ldg(&norm_in[int64_t(b) * D + idx]), lane);
            const __half h0 = __float2half(xv);
            const __half h1 = __float2half(xv - __half2float(h0));
            u_hi = *reinterpret_cast<const uint16_t*>(&h0); u_lo = *reinterpret_cast<const uint16_t*>(&h1);
        }
        sm_hi[lane][b] = u_hi; sm_lo[lane][b] = u_lo;
    }
    __syncthreads();
    if (tid < 64) {
        const int r = tid >> 1, c8 = (tid & 1) * 8, k = g * 32 + r;
        *reinterpret_cast<uint4*>(x_hi_T + int64_t(k) * 16 + c8) = *reinterpret_cast<const uint4*>(&sm_hi[r][c8]);
        *reinterpret_cast<uint4*>(x_lo_T + int64_t(k) * 16 + c8) = *reinterpret_cast<const uint4*>(&sm_lo[r][c8]);
    }
}

template<int ROT_MODE>
__global__ __launch_bounds__(128, 10)
void fused_geglu_or_ple_b16_rot_fp16split_v2_sm86(
    const float* __restrict__ a_in, int n_sp, const float* __restrict__ b_in,
    __half* __restrict__ x_hi_T, __half* __restrict__ x_lo_T, int B, int D, int b_stride, int b_offset
) {
    __shared__ uint16_t sm_hi[32][16];
    __shared__ uint16_t sm_lo[32][16];
    const int g = blockIdx.x, tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, idx = g * 32 + lane;
    for (int b = wid; b < 16; b += 4) {
        uint16_t u_hi = 0u, u_lo = 0u;
        if (b < B) {
            float av = 0.0f;
            for (int sp = 0; sp < n_sp; ++sp) av += __ldg(&a_in[(int64_t(sp) * B + b) * D + idx]);
            const float bv = __ldg(&b_in[int64_t(b) * b_stride + b_offset + idx]);
            const float xv = apply_rot_warp<ROT_MODE, false>(gelu_tanh_f32(av) * bv, lane);
            const __half h0 = __float2half(xv);
            const __half h1 = __float2half(xv - __half2float(h0));
            u_hi = *reinterpret_cast<const uint16_t*>(&h0); u_lo = *reinterpret_cast<const uint16_t*>(&h1);
        }
        sm_hi[lane][b] = u_hi; sm_lo[lane][b] = u_lo;
    }
    __syncthreads();
    if (tid < 64) {
        const int r = tid >> 1, c8 = (tid & 1) * 8, k = g * 32 + r;
        *reinterpret_cast<uint4*>(x_hi_T + int64_t(k) * 16 + c8) = *reinterpret_cast<const uint4*>(&sm_hi[r][c8]);
        *reinterpret_cast<uint4*>(x_lo_T + int64_t(k) * 16 + c8) = *reinterpret_cast<const uint4*>(&sm_lo[r][c8]);
    }
}

__global__ __launch_bounds__(128, 10)
void bf16split_b16_coalesced_sm86(
    const float* __restrict__ norm_in, uint16_t* __restrict__ xb_hi_T, uint16_t* __restrict__ xb_lo_T, int B, int D
) {
    __shared__ uint16_t sm_hi[32][16];
    __shared__ uint16_t sm_lo[32][16];
    const int g = blockIdx.x, tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, idx = g * 32 + lane;
    for (int b = wid; b < 16; b += 4) {
        uint16_t u_hi = 0u, u_lo = 0u;
        if (b < B) {
            const float xv = __ldg(&norm_in[int64_t(b) * D + idx]);
            const __nv_bfloat16 b0 = __float2bfloat16(xv);
            const __nv_bfloat16 b1 = __float2bfloat16(xv - __bfloat162float(b0));
            u_hi = *reinterpret_cast<const uint16_t*>(&b0); u_lo = *reinterpret_cast<const uint16_t*>(&b1);
        }
        sm_hi[lane][b] = u_hi; sm_lo[lane][b] = u_lo;
    }
    __syncthreads();
    if (tid < 64) {
        const int r = tid >> 1, c8 = (tid & 1) * 8, k = g * 32 + r;
        *reinterpret_cast<uint4*>(xb_hi_T + int64_t(k) * 16 + c8) = *reinterpret_cast<const uint4*>(&sm_hi[r][c8]);
        *reinterpret_cast<uint4*>(xb_lo_T + int64_t(k) * 16 + c8) = *reinterpret_cast<const uint4*>(&sm_lo[r][c8]);
    }
}

template<int SPLIT_K>
__global__ __launch_bounds__(128, 10)
void gemm_b16_hmma_64x16_k64_sk_sm86(
    const __half* __restrict__ x_hi_T, const __half* __restrict__ x_lo_T,
    const uint4* __restrict__ w_u4, const uint32_t* __restrict__ w_sc_ecc,
    float* __restrict__ y_part, HoloSphereRazorCanary64* can, float softcap, int B, int M, int K
) {
    __shared__ __half smem_wf16[64][72];
    __shared__ float smem_sc[64][2];
    __shared__ __half smem_x_hi[64][24];
    __shared__ __half smem_x_lo[64][24];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, wm = wid >> 1, wn = wid & 1;
    const int cta_row0 = blockIdx.x * 64, n_grp = K >> 5, sp = blockIdx.y;
    const int g_per_sp = ((n_grp + SPLIT_K - 1) / SPLIT_K + 1) & ~1;
    const int g_beg = sp * g_per_sp, g_end = min(n_grp, g_beg + g_per_sp);
    float acc0[4] = {0,0,0,0}, acc1[4] = {0,0,0,0};
    #pragma unroll 1
    for (int g0 = g_beg; g0 < g_end; g0 += 2) {
        const int r_loc = tid >> 1, g_loc = tid & 1, r_glob = cta_row0 + r_loc, g_glob = g0 + g_loc;
        const bool act = (r_glob < M) && (g_glob < g_end);
        uint4 wv = act ? __ldg(&w_u4[int64_t(r_glob) * n_grp + g_glob]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t sce = act ? __ldg(&w_sc_ecc[int64_t(r_glob) * n_grp + g_glob]) : 0u;
        record_u4_secded72(wv, sce >> 16, can);
        const uint16_t sc_u16 = static_cast<uint16_t>(sce & 0xFFFFu);
        smem_sc[r_loc][g_loc] = act ? __half2float(*reinterpret_cast<const __half*>(&sc_u16)) : 0.0f;
        uint32_t h0[4], h1[4], h2[4], h3[4];
        decode8_to_h2(wv.x, h0); decode8_to_h2(wv.y, h1); decode8_to_h2(wv.z, h2); decode8_to_h2(wv.w, h3);
        uint32_t* dst = reinterpret_cast<uint32_t*>(&smem_wf16[r_loc][g_loc * 32]);
        dst[0]=h0[0]; dst[1]=h0[1]; dst[2]=h0[2]; dst[3]=h0[3];
        dst[4]=h1[0]; dst[5]=h1[1]; dst[6]=h1[2]; dst[7]=h1[3];
        dst[8]=h2[0]; dst[9]=h2[1]; dst[10]=h2[2]; dst[11]=h2[3];
        dst[12]=h3[0]; dst[13]=h3[1]; dst[14]=h3[2]; dst[15]=h3[3];
        const int kl = tid >> 1, b8 = (tid & 1) * 8, k_glob = g0 * 32 + kl;
        if (k_glob < min(K, g_end * 32)) {
            *reinterpret_cast<uint4*>(&smem_x_hi[kl][b8]) = __ldg(reinterpret_cast<const uint4*>(x_hi_T + int64_t(k_glob) * 16 + b8));
            *reinterpret_cast<uint4*>(&smem_x_lo[kl][b8]) = __ldg(reinterpret_cast<const uint4*>(x_lo_T + int64_t(k_glob) * 16 + b8));
        }
        __syncthreads();
        #pragma unroll
        for (int gl = 0; gl < 2; ++gl) {
            if (g0 + gl >= g_end) break;
            float ga0[4] = {0,0,0,0}, ga1[4] = {0,0,0,0};
            #pragma unroll
            for (int ks = 0; ks < 2; ++ks) {
                const int ko = gl * 32 + ks * 16;
                uint32_t ra0[4], ra1[4], rbh[2], rbl[2];
                ldmatrix_x4(ra0, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_wf16[wm * 32 +  0 + (lane & 15)][ko + ((lane >> 4) * 8)])));
                ldmatrix_x4(ra1, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_wf16[wm * 32 + 16 + (lane & 15)][ko + ((lane >> 4) * 8)])));
                const int br = ko + (lane & 15);
                ldmatrix_x2_trans(rbh, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_x_hi[br][wn * 8])));
                ldmatrix_x2_trans(rbl, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_x_lo[br][wn * 8])));
                mma_m16n8k16_f16(ga0, ra0, rbh, ga0); mma_m16n8k16_f16(ga0, ra0, rbl, ga0);
                mma_m16n8k16_f16(ga1, ra1, rbh, ga1); mma_m16n8k16_f16(ga1, ra1, rbl, ga1);
            }
            const int mr = wm * 32 + (lane >> 2);
            const float s0 = smem_sc[mr + 0][gl], s1 = smem_sc[mr + 8][gl], s2 = smem_sc[mr + 16][gl], s3 = smem_sc[mr + 24][gl];
            acc0[0] = fmaf(ga0[0], s0, acc0[0]); acc0[1] = fmaf(ga0[1], s0, acc0[1]);
            acc0[2] = fmaf(ga0[2], s1, acc0[2]); acc0[3] = fmaf(ga0[3], s1, acc0[3]);
            acc1[0] = fmaf(ga1[0], s2, acc1[0]); acc1[1] = fmaf(ga1[1], s2, acc1[1]);
            acc1[2] = fmaf(ga1[2], s3, acc1[2]); acc1[3] = fmaf(ga1[3], s3, acc1[3]);
        }
        __syncthreads();
    }
    const int r0 = cta_row0 + wm * 32 + (lane >> 2), c0 = wn * 8 + (lane & 3) * 2;
    const int64_t sp_off = int64_t(sp) * B * M;
    auto st2 = [&](int r, float v0, float v1) {
        if (r < M) {
            if constexpr (SPLIT_K == 1) {
                if (c0 + 0 < B) y_part[sp_off + int64_t(c0 + 0) * M + r] = (softcap > 0.0f) ? (softcap * tanhf(v0 / softcap)) : v0;
                if (c0 + 1 < B) y_part[sp_off + int64_t(c0 + 1) * M + r] = (softcap > 0.0f) ? (softcap * tanhf(v1 / softcap)) : v1;
            } else {
                if (c0 + 0 < B) y_part[sp_off + int64_t(c0 + 0) * M + r] = v0;
                if (c0 + 1 < B) y_part[sp_off + int64_t(c0 + 1) * M + r] = v1;
            }
        }
    };
    st2(r0 + 0, acc0[0], acc0[1]); st2(r0 + 8, acc0[2], acc0[3]);
    st2(r0 + 16, acc1[0], acc1[1]); st2(r0 + 24, acc1[2], acc1[3]);
}

__global__ __launch_bounds__(128, 10)
void gemm_b16_hmma_64x16_k64_pair_sm86(
    const __half* __restrict__ x_hi_T, const __half* __restrict__ x_lo_T,
    const uint4* __restrict__ w0_u4, const uint32_t* __restrict__ w0_sc_ecc, float* __restrict__ y0,
    const uint4* __restrict__ w1_u4, const uint32_t* __restrict__ w1_sc_ecc, float* __restrict__ y1,
    HoloSphereRazorCanary64* can, int B, int M_each, int K
) {
    __shared__ __half smem_wf16[64][72];
    __shared__ float smem_sc[64][2];
    __shared__ __half smem_x_hi[64][24];
    __shared__ __half smem_x_lo[64][24];
    const int blk_each = (M_each + 63) / 64, is1 = (blockIdx.x >= blk_each);
    const uint4* w_u4 = is1 ? w1_u4 : w0_u4; const uint32_t* w_sc_ecc = is1 ? w1_sc_ecc : w0_sc_ecc;
    float* y_out = is1 ? y1 : y0;
    const int cta_row0 = (is1 ? (blockIdx.x - blk_each) : blockIdx.x) * 64;
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, wm = wid >> 1, wn = wid & 1, n_grp = K >> 5;
    float acc0[4] = {0,0,0,0}, acc1[4] = {0,0,0,0};
    #pragma unroll 1
    for (int g0 = 0; g0 < n_grp; g0 += 2) {
        const int r_loc = tid >> 1, g_loc = tid & 1, r_glob = cta_row0 + r_loc, g_glob = g0 + g_loc;
        const bool act = (r_glob < M_each) && (g_glob < n_grp);
        uint4 wv = act ? __ldg(&w_u4[int64_t(r_glob) * n_grp + g_glob]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t sce = act ? __ldg(&w_sc_ecc[int64_t(r_glob) * n_grp + g_glob]) : 0u;
        record_u4_secded72(wv, sce >> 16, can);
        const uint16_t sc_u16 = static_cast<uint16_t>(sce & 0xFFFFu);
        smem_sc[r_loc][g_loc] = act ? __half2float(*reinterpret_cast<const __half*>(&sc_u16)) : 0.0f;
        uint32_t h0[4], h1[4], h2[4], h3[4];
        decode8_to_h2(wv.x, h0); decode8_to_h2(wv.y, h1); decode8_to_h2(wv.z, h2); decode8_to_h2(wv.w, h3);
        uint32_t* dst = reinterpret_cast<uint32_t*>(&smem_wf16[r_loc][g_loc * 32]);
        dst[0]=h0[0]; dst[1]=h0[1]; dst[2]=h0[2]; dst[3]=h0[3];
        dst[4]=h1[0]; dst[5]=h1[1]; dst[6]=h1[2]; dst[7]=h1[3];
        dst[8]=h2[0]; dst[9]=h2[1]; dst[10]=h2[2]; dst[11]=h2[3];
        dst[12]=h3[0]; dst[13]=h3[1]; dst[14]=h3[2]; dst[15]=h3[3];
        const int kl = tid >> 1, b8 = (tid & 1) * 8, k_glob = g0 * 32 + kl;
        if (k_glob < K) {
            *reinterpret_cast<uint4*>(&smem_x_hi[kl][b8]) = __ldg(reinterpret_cast<const uint4*>(x_hi_T + int64_t(k_glob) * 16 + b8));
            *reinterpret_cast<uint4*>(&smem_x_lo[kl][b8]) = __ldg(reinterpret_cast<const uint4*>(x_lo_T + int64_t(k_glob) * 16 + b8));
        }
        __syncthreads();
        #pragma unroll
        for (int gl = 0; gl < 2; ++gl) {
            if (g0 + gl >= n_grp) break;
            float ga0[4] = {0,0,0,0}, ga1[4] = {0,0,0,0};
            #pragma unroll
            for (int ks = 0; ks < 2; ++ks) {
                const int ko = gl * 32 + ks * 16;
                uint32_t ra0[4], ra1[4], rbh[2], rbl[2];
                ldmatrix_x4(ra0, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_wf16[wm * 32 +  0 + (lane & 15)][ko + ((lane >> 4) * 8)])));
                ldmatrix_x4(ra1, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_wf16[wm * 32 + 16 + (lane & 15)][ko + ((lane >> 4) * 8)])));
                const int br = ko + (lane & 15);
                ldmatrix_x2_trans(rbh, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_x_hi[br][wn * 8])));
                ldmatrix_x2_trans(rbl, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_x_lo[br][wn * 8])));
                mma_m16n8k16_f16(ga0, ra0, rbh, ga0); mma_m16n8k16_f16(ga0, ra0, rbl, ga0);
                mma_m16n8k16_f16(ga1, ra1, rbh, ga1); mma_m16n8k16_f16(ga1, ra1, rbl, ga1);
            }
            const int mr = wm * 32 + (lane >> 2);
            const float s0 = smem_sc[mr + 0][gl], s1 = smem_sc[mr + 8][gl], s2 = smem_sc[mr + 16][gl], s3 = smem_sc[mr + 24][gl];
            acc0[0] = fmaf(ga0[0], s0, acc0[0]); acc0[1] = fmaf(ga0[1], s0, acc0[1]);
            acc0[2] = fmaf(ga0[2], s1, acc0[2]); acc0[3] = fmaf(ga0[3], s1, acc0[3]);
            acc1[0] = fmaf(ga1[0], s2, acc1[0]); acc1[1] = fmaf(ga1[1], s2, acc1[1]);
            acc1[2] = fmaf(ga1[2], s3, acc1[2]); acc1[3] = fmaf(ga1[3], s3, acc1[3]);
        }
        __syncthreads();
    }
    const int r0 = cta_row0 + wm * 32 + (lane >> 2), c0 = wn * 8 + (lane & 3) * 2;
    auto st2 = [&](int r, float v0, float v1) {
        if (r < M_each) {
            if (c0 + 0 < B) y_out[int64_t(c0 + 0) * M_each + r] = v0;
            if (c0 + 1 < B) y_out[int64_t(c0 + 1) * M_each + r] = v1;
        }
    };
    st2(r0 + 0, acc0[0], acc0[1]); st2(r0 + 8, acc0[2], acc0[3]);
    st2(r0 + 16, acc1[0], acc1[1]); st2(r0 + 24, acc1[2], acc1[3]);
}

__global__ __launch_bounds__(128, 10)
void gemm_b16_hmma_64x16_k64_qkv_sm86(
    const __half* __restrict__ x_hi_T, const __half* __restrict__ x_lo_T,
    const uint4* __restrict__ wq_u4, const uint32_t* __restrict__ wq_sc_ecc, int Mq, float* __restrict__ yq,
    const uint4* __restrict__ wk_u4, const uint32_t* __restrict__ wk_sc_ecc, int Mk, float* __restrict__ yk,
    const uint4* __restrict__ wv_u4, const uint32_t* __restrict__ wv_sc_ecc, int Mv, float* __restrict__ yv,
    HoloSphereRazorCanary64* can, int B, int K
) {
    __shared__ __half smem_wf16[64][72];
    __shared__ float smem_sc[64][2];
    __shared__ __half smem_x_hi[64][24];
    __shared__ __half smem_x_lo[64][24];
    const int bq = (Mq + 63) / 64, bk = (Mk + 63) / 64;
    const uint4* w_u4; const uint32_t* w_sc_ecc; float* y_out; int M_loc; int cta_row0;
    if (blockIdx.x < bq) { w_u4=wq_u4; w_sc_ecc=wq_sc_ecc; y_out=yq; M_loc=Mq; cta_row0=blockIdx.x*64; }
    else if (blockIdx.x < bq + bk) { w_u4=wk_u4; w_sc_ecc=wk_sc_ecc; y_out=yk; M_loc=Mk; cta_row0=(blockIdx.x-bq)*64; }
    else { w_u4=wv_u4; w_sc_ecc=wv_sc_ecc; y_out=yv; M_loc=Mv; cta_row0=(blockIdx.x-bq-bk)*64; }
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, wm = wid >> 1, wn = wid & 1, n_grp = K >> 5;
    float acc0[4] = {0,0,0,0}, acc1[4] = {0,0,0,0};
    #pragma unroll 1
    for (int g0 = 0; g0 < n_grp; g0 += 2) {
        const int r_loc = tid >> 1, g_loc = tid & 1, r_glob = cta_row0 + r_loc, g_glob = g0 + g_loc;
        const bool act = (r_glob < M_loc) && (g_glob < n_grp);
        uint4 wv = act ? __ldg(&w_u4[int64_t(r_glob) * n_grp + g_glob]) : make_uint4(0u, 0u, 0u, 0u);
        const uint32_t sce = act ? __ldg(&w_sc_ecc[int64_t(r_glob) * n_grp + g_glob]) : 0u;
        record_u4_secded72(wv, sce >> 16, can);
        const uint16_t sc_u16 = static_cast<uint16_t>(sce & 0xFFFFu);
        smem_sc[r_loc][g_loc] = act ? __half2float(*reinterpret_cast<const __half*>(&sc_u16)) : 0.0f;
        uint32_t h0[4], h1[4], h2[4], h3[4];
        decode8_to_h2(wv.x, h0); decode8_to_h2(wv.y, h1); decode8_to_h2(wv.z, h2); decode8_to_h2(wv.w, h3);
        uint32_t* dst = reinterpret_cast<uint32_t*>(&smem_wf16[r_loc][g_loc * 32]);
        dst[0]=h0[0]; dst[1]=h0[1]; dst[2]=h0[2]; dst[3]=h0[3];
        dst[4]=h1[0]; dst[5]=h1[1]; dst[6]=h1[2]; dst[7]=h1[3];
        dst[8]=h2[0]; dst[9]=h2[1]; dst[10]=h2[2]; dst[11]=h2[3];
        dst[12]=h3[0]; dst[13]=h3[1]; dst[14]=h3[2]; dst[15]=h3[3];
        const int kl = tid >> 1, b8 = (tid & 1) * 8, k_glob = g0 * 32 + kl;
        if (k_glob < K) {
            *reinterpret_cast<uint4*>(&smem_x_hi[kl][b8]) = __ldg(reinterpret_cast<const uint4*>(x_hi_T + int64_t(k_glob) * 16 + b8));
            *reinterpret_cast<uint4*>(&smem_x_lo[kl][b8]) = __ldg(reinterpret_cast<const uint4*>(x_lo_T + int64_t(k_glob) * 16 + b8));
        }
        __syncthreads();
        #pragma unroll
        for (int gl = 0; gl < 2; ++gl) {
            if (g0 + gl >= n_grp) break;
            float ga0[4] = {0,0,0,0}, ga1[4] = {0,0,0,0};
            #pragma unroll
            for (int ks = 0; ks < 2; ++ks) {
                const int ko = gl * 32 + ks * 16;
                uint32_t ra0[4], ra1[4], rbh[2], rbl[2];
                ldmatrix_x4(ra0, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_wf16[wm * 32 +  0 + (lane & 15)][ko + ((lane >> 4) * 8)])));
                ldmatrix_x4(ra1, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_wf16[wm * 32 + 16 + (lane & 15)][ko + ((lane >> 4) * 8)])));
                const int br = ko + (lane & 15);
                ldmatrix_x2_trans(rbh, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_x_hi[br][wn * 8])));
                ldmatrix_x2_trans(rbl, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_x_lo[br][wn * 8])));
                mma_m16n8k16_f16(ga0, ra0, rbh, ga0); mma_m16n8k16_f16(ga0, ra0, rbl, ga0);
                mma_m16n8k16_f16(ga1, ra1, rbh, ga1); mma_m16n8k16_f16(ga1, ra1, rbl, ga1);
            }
            const int mr = wm * 32 + (lane >> 2);
            const float s0 = smem_sc[mr + 0][gl], s1 = smem_sc[mr + 8][gl], s2 = smem_sc[mr + 16][gl], s3 = smem_sc[mr + 24][gl];
            acc0[0] = fmaf(ga0[0], s0, acc0[0]); acc0[1] = fmaf(ga0[1], s0, acc0[1]);
            acc0[2] = fmaf(ga0[2], s1, acc0[2]); acc0[3] = fmaf(ga0[3], s1, acc0[3]);
            acc1[0] = fmaf(ga1[0], s2, acc1[0]); acc1[1] = fmaf(ga1[1], s2, acc1[1]);
            acc1[2] = fmaf(ga1[2], s3, acc1[2]); acc1[3] = fmaf(ga1[3], s3, acc1[3]);
        }
        __syncthreads();
    }
    const int r0 = cta_row0 + wm * 32 + (lane >> 2), c0 = wn * 8 + (lane & 3) * 2;
    auto st2 = [&](int r, float v0, float v1) {
        if (r < M_loc) {
            if (c0 + 0 < B) y_out[int64_t(c0 + 0) * M_loc + r] = v0;
            if (c0 + 1 < B) y_out[int64_t(c0 + 1) * M_loc + r] = v1;
        }
    };
    st2(r0 + 0, acc0[0], acc0[1]); st2(r0 + 8, acc0[2], acc0[3]);
    st2(r0 + 16, acc1[0], acc1[1]); st2(r0 + 24, acc1[2], acc1[3]);
}

__global__ __launch_bounds__(128, 11)
void lm_head_b1_bf16_uint4_sm86(
    const float* __restrict__ x_in, const uint4* __restrict__ w_bf16,
    float* __restrict__ logits, float softcap, int V, int H
) {
    const int tid = threadIdx.x, r_loc = tid >> 3, lane_r = tid & 7;
    const int row0 = blockIdx.x * 32 + r_loc, row1 = row0 + 16;
    const bool act0 = (row0 < V), act1 = (row1 < V);
    const int n_u4 = H >> 3;
    const uint4* rw0 = act0 ? (w_bf16 + int64_t(row0) * n_u4) : nullptr;
    const uint4* rw1 = act1 ? (w_bf16 + int64_t(row1) * n_u4) : nullptr;
    const float4* xf = reinterpret_cast<const float4*>(x_in);
    float acc0 = 0.0f, acc1 = 0.0f;
    if (act0) {
        #pragma unroll 1
        for (int g = lane_r; g < n_u4; g += 8) {
            const uint4 wv0 = __ldg(&rw0[g]);
            const uint4 wv1 = act1 ? __ldg(&rw1[g]) : make_uint4(0u, 0u, 0u, 0u);
            const float4 x0 = __ldg(&xf[g * 2 + 0]), x1 = __ldg(&xf[g * 2 + 1]);
            auto step4 = [&](const uint4& wv, float& acc) {
                const uint32_t ws[4] = {wv.x, wv.y, wv.z, wv.w};
                const __nv_bfloat162* b2 = reinterpret_cast<const __nv_bfloat162*>(ws);
                const float2 f0 = __bfloat1622float2(b2[0]), f1 = __bfloat1622float2(b2[1]);
                const float2 f2 = __bfloat1622float2(b2[2]), f3 = __bfloat1622float2(b2[3]);
                acc = fmaf(f0.x, x0.x, acc); acc = fmaf(f0.y, x0.y, acc);
                acc = fmaf(f1.x, x0.z, acc); acc = fmaf(f1.y, x0.w, acc);
                acc = fmaf(f2.x, x1.x, acc); acc = fmaf(f2.y, x1.y, acc);
                acc = fmaf(f3.x, x1.z, acc); acc = fmaf(f3.y, x1.w, acc);
            };
            step4(wv0, acc0);
            if (act1) step4(wv1, acc1);
        }
    }
    #pragma unroll
    for (int m = 4; m >= 1; m >>= 1) { acc0 += __shfl_xor_sync(0xFFFFFFFFu, acc0, m); acc1 += __shfl_xor_sync(0xFFFFFFFFu, acc1, m); }
    if (lane_r == 0) {
        if (act0) logits[row0] = (softcap > 0.0f) ? (softcap * tanhf(acc0 / softcap)) : acc0;
        if (act1) logits[row1] = (softcap > 0.0f) ? (softcap * tanhf(acc1 / softcap)) : acc1;
    }
}

__global__ __launch_bounds__(128, 11)
void lm_head_b16_bf16_mma_sm86(
    const uint16_t* __restrict__ x_hi_T, const uint16_t* __restrict__ x_lo_T,
    const uint4* __restrict__ w_bf16, float* __restrict__ logits, float softcap, int B, int V, int K
) {
    __shared__ uint16_t smem_w[32][40], smem_xh[32][24], smem_xl[32][24];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, wm = wid >> 1, wn = wid & 1;
    const int cta_row0 = blockIdx.x * 32, n_u4 = K >> 3;
    float acc[4] = {0.0f, 0.0f, 0.0f, 0.0f};
    #pragma unroll 1
    for (int k0 = 0; k0 < K; k0 += 32) {
        const int r_loc = tid >> 2, u_loc = tid & 3, r_glob = cta_row0 + r_loc;
        *reinterpret_cast<uint4*>(&smem_w[r_loc][u_loc * 8]) = (r_glob < V) ? __ldg(&w_bf16[int64_t(r_glob) * n_u4 + (k0 >> 3) + u_loc]) : make_uint4(0u,0u,0u,0u);
        const int is_lo = tid >> 6, t64 = tid & 63, kl = t64 >> 1, b8 = (t64 & 1) * 8;
        *reinterpret_cast<uint4*>(is_lo ? &smem_xl[kl][b8] : &smem_xh[kl][b8]) = __ldg(reinterpret_cast<const uint4*>((is_lo ? x_lo_T : x_hi_T) + int64_t(k0 + kl) * 16 + b8));
        __syncthreads();
        #pragma unroll
        for (int ks = 0; ks < 2; ++ks) {
            const int ko = ks * 16; uint32_t ra[4], rbh[2], rbl[2];
            ldmatrix_x4(ra, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_w[wm * 16 + (lane & 15)][ko + ((lane >> 4) * 8)])));
            const int br = ko + (lane & 15);
            ldmatrix_x2_trans(rbh, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_xh[br][wn * 8])));
            ldmatrix_x2_trans(rbl, static_cast<uint32_t>(__cvta_generic_to_shared(&smem_xl[br][wn * 8])));
            mma_m16n8k16_bf16(acc, ra, rbh, acc);
            mma_m16n8k16_bf16(acc, ra, rbl, acc);
        }
        __syncthreads();
    }
    const int r0 = cta_row0 + wm * 16 + (lane >> 2), r1 = r0 + 8, c0 = wn * 8 + (lane & 3) * 2;
    auto put = [&](int r, int c, float v) {
        if (r < V && c < B) logits[int64_t(c) * V + r] = (softcap > 0.0f) ? (softcap * tanhf(v / softcap)) : v;
    };
    put(r0, c0, acc[0]); put(r0, c0 + 1, acc[1]);
    put(r1, c0, acc[2]); put(r1, c0 + 1, acc[3]);
}

__global__ __launch_bounds__(128, 10)
void parallel_argmax_stage1_sm86(const float* __restrict__ logits, float* __restrict__ blk_val, int32_t* __restrict__ blk_idx, int V) {
    __shared__ float sv[4];
    __shared__ int32_t si[4];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31, start = blockIdx.x * 1024 + tid;
    float mv = -1e38f;
    int32_t mi = 0;
    for (int i = start; i < V; i += gridDim.x * 1024) {
        for (int u = 0; u < 8; ++u) {
            const int j = i + u * 128;
            if (j < V) { const float v = logits[j]; if (v > mv) { mv = v; mi = j; } }
        }
    }
    #pragma unroll
    for (int m = 16; m >= 1; m >>= 1) {
        const float ov = __shfl_xor_sync(0xFFFFFFFFu, mv, m);
        const int32_t oi = __shfl_xor_sync(0xFFFFFFFFu, mi, m);
        if (ov > mv) { mv = ov; mi = oi; }
    }
    if (lane == 0) { sv[wid] = mv; si[wid] = mi; }
    __syncthreads();
    if (wid == 0 && lane < 4) {
        mv = sv[lane]; mi = si[lane];
        for (int m = 2; m >= 1; m >>= 1) {
            const float ov = __shfl_xor_sync(0xFu, mv, m);
            const int32_t oi = __shfl_xor_sync(0xFu, mi, m);
            if (ov > mv) { mv = ov; mi = oi; }
        }
        if (lane == 0) { blk_val[blockIdx.x] = mv; blk_idx[blockIdx.x] = mi; }
    }
}

__global__ __launch_bounds__(128, 10)
void parallel_argmax_stage2_sm86(const float* __restrict__ bv, const int32_t* __restrict__ bi, int32_t* __restrict__ out, int N) {
    __shared__ float sv[4];
    __shared__ int32_t si[4];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31;
    float mv = (tid < N) ? bv[tid] : -1e38f;
    int32_t mi = (tid < N) ? bi[tid] : 0;
    #pragma unroll
    for (int m = 16; m >= 1; m >>= 1) {
        const float ov = __shfl_xor_sync(0xFFFFFFFFu, mv, m);
        const int32_t oi = __shfl_xor_sync(0xFFFFFFFFu, mi, m);
        if (ov > mv) { mv = ov; mi = oi; }
    }
    if (lane == 0) { sv[wid] = mv; si[wid] = mi; }
    __syncthreads();
    if (wid == 0 && lane < 4) {
        mv = sv[lane]; mi = si[lane];
        for (int m = 2; m >= 1; m >>= 1) {
            const float ov = __shfl_xor_sync(0xFu, mv, m);
            const int32_t oi = __shfl_xor_sync(0xFu, mi, m);
            if (ov > mv) { mv = ov; mi = oi; }
        }
        if (lane == 0) out[0] = mi;
    }
}

__global__ __launch_bounds__(128, 8)
void woodbury_inv8_sm86(const float* __restrict__ M_in, float* __restrict__ inv_out) {
    __shared__ float sm[8][16];
    const int tid = threadIdx.x;
    if (tid < 64) {
        const int r = tid >> 3, c = tid & 7;
        sm[r][c] = M_in[tid];
        sm[r][c + 8] = (r == c) ? 1.0f : 0.0f;
    }
    __syncthreads();
    for (int col = 0; col < 8; ++col) {
        if (tid == 0) {
            int piv = col;
            float best = fabsf(sm[col][col]);
            for (int r = col + 1; r < 8; ++r) {
                const float v = fabsf(sm[r][col]);
                if (v > best) { best = v; piv = r; }
            }
            if (piv != col) {
                for (int c = 0; c < 16; ++c) {
                    const float tmp = sm[col][c]; sm[col][c] = sm[piv][c]; sm[piv][c] = tmp;
                }
            }
            const float inv_d = 1.0f / sm[col][col];
            for (int c = 0; c < 16; ++c) sm[col][c] *= inv_d;
        }
        __syncthreads();
        if (tid < 128) {
            const int r = tid >> 4, c = tid & 15;
            if (r < 8 && r != col) { const float f = sm[r][col]; sm[r][c] -= f * sm[col][c]; }
        }
        __syncthreads();
    }
    if (tid < 64) { const int r = tid >> 3, c = tid & 7; inv_out[tid] = sm[r][c + 8]; }
}

__global__ __launch_bounds__(128, 10)
void cayley_woodbury_apply_sm86(
    float* __restrict__ h_io, const float* __restrict__ U8, const float* __restrict__ V8, float alpha, int B, int D
) {
    __shared__ float sm_z[8], sm_y[8], sm_red[4];
    const int b = blockIdx.x, tid = threadIdx.x;
    float* hb = h_io + int64_t(b) * D;
    for (int r = 0; r < 8; ++r) {
        float acc = 0.0f;
        for (int d = tid; d < D; d += 128) acc = fmaf(V8[int64_t(r) * D + d], hb[d], acc);
        const float sum_r = tree_reduce_128_sm86(acc, sm_red);
        if (tid == 0) sm_z[r] = sum_r;
        __syncthreads();
    }
    if (tid < 8) {
        float acc = 0.0f;
        for (int c = 0; c < 8; ++c) acc = fmaf(c_wb_inv_256b[tid * 8 + c], sm_z[c], acc);
        sm_y[tid] = acc;
    }
    __syncthreads();
    for (int d = tid; d < D; d += 128) {
        float delta = 0.0f;
        for (int r = 0; r < 8; ++r) delta = fmaf(U8[int64_t(r) * D + d], sm_y[r], delta);
        hb[d] = fmaf(alpha, delta, hb[d]);
    }
}

__global__ __launch_bounds__(128, 10)
void loopcd_hidden_extrap_f32_sm86(
    float* __restrict__ h_r_io, const float* __restrict__ h_b, float w,
    int g0, int g1, int g2, int g3, int B, int D
) {
    const int b = blockIdx.y, d = blockIdx.x * 128 + threadIdx.x;
    if (b >= B || d >= D) return;
    if (d == g0 || d == g1 || d == g2 || d == g3) return;
    const int64_t idx = int64_t(b) * D + d;
    h_r_io[idx] = fmaf(w, h_r_io[idx] - __ldg(&h_b[idx]), h_r_io[idx]);
}

__global__ __launch_bounds__(128, 10)
void p233c_outlier_safe_halt_sm86(
    const float* __restrict__ h_1, const float* __restrict__ h_2,
    float tau_sr, float tau_cos, int g0, int g1, int g2, int g3,
    float* __restrict__ sr_out, float* __restrict__ cos_out, int32_t* __restrict__ halt_out,
    int B, int D
) {
    __shared__ float smem[4];
    const int b = blockIdx.x, tid = threadIdx.x;
    const int64_t off = int64_t(b) * D;
    float s1 = 0.0f, s2 = 0.0f, sd = 0.0f, sdot = 0.0f;
    for (int d = tid; d < D; d += 128) {
        if (d == g0 || d == g1 || d == g2 || d == g3) continue;
        const float a = __ldg(&h_1[off + d]), c = __ldg(&h_2[off + d]), diff = c - a;
        s1 = fmaf(a, a, s1); s2 = fmaf(c, c, s2); sd = fmaf(diff, diff, sd); sdot = fmaf(a, c, sdot);
    }
    const float n1 = tree_reduce_128_sm86(s1, smem), n2 = tree_reduce_128_sm86(s2, smem);
    const float nd = tree_reduce_128_sm86(sd, smem), dt = tree_reduce_128_sm86(sdot, smem);
    if (tid == 0) {
        const float sr = sqrtf(nd / fmaxf(n1, 1.0e-12f));
        const float cs = dt / sqrtf(fmaxf(n1 * n2, 1.0e-24f));
        sr_out[b] = sr; cos_out[b] = cs;
        halt_out[b] = (sr <= tau_sr && cs >= tau_cos) ? 1 : 0;
    }
}

__global__ __launch_bounds__(128, 8)
void iris_canary_finalize_sm86(const float* __restrict__ h_in, HoloSphereRazorCanary64* can, int B, int D) {
    __shared__ uint64_t sm_h[4];
    const int tid = threadIdx.x, wid = tid >> 5, lane = tid & 31;
    uint64_t acc = 0ULL;
    for (int i = tid; i < B * D; i += 128) {
        const float v = h_in[i];
        uint32_t u; memcpy(&u, &v, 4);
        acc ^= uint64_t(u) * 0x9E3779B97F4A7C15ULL + uint64_t(i);
    }
    for (int m = 16; m >= 1; m >>= 1) acc ^= __shfl_xor_sync(0xFFFFFFFFu, acc, m);
    if (lane == 0) sm_h[wid] = acc;
    __syncthreads();
    if (tid == 0) {
        const uint64_t h = sm_h[0] ^ sm_h[1] ^ sm_h[2] ^ sm_h[3];
        uint64_t st = can->iris_state;
        auto mix = [](uint64_t s, uint64_t val) {
            s ^= val + 0x9E3779B97F4A7C15ULL + (s << 6) + (s >> 2);
            s *= 0xBF58476D1CE4E5B9ULL;
            s ^= (s >> 31);
            return s;
        };
        st = mix(st, h);
        st = mix(st, uint64_t(can->ded_cnt));
        st = mix(st, (uint64_t(can->step_ctr) << 32) | uint64_t(can->u4_passes));
        if (can->ded_cnt != 0u || can->iris_mismatch_count_u32 != 0u) can->poisoned = 1u;
        can->iris_state = st;
        can->iris_runtime_crc_u32 = static_cast<uint32_t>(st ^ (st >> 32));
        can->checksum = st ^ uint64_t(can->poisoned);
    }
}

__global__ __launch_bounds__(128, 8)
void ple_async_dma_touch_sm86(const float* __restrict__ ple_buf, float* __restrict__ acc_out, int N) {
    const int i = blockIdx.x * 128 + threadIdx.x;
    if (i < N) acc_out[i] = ple_buf[i] * 0.70710678f;
}

__global__ __launch_bounds__(128, 10)
void fill_kv_pattern_bf16_sm86(uint16_t* __restrict__ dst_u16, uint64_t n_elems) {
    const uint64_t idx = static_cast<uint64_t>(blockIdx.x) * 128ULL + static_cast<uint64_t>(threadIdx.x);
    const uint64_t stride = static_cast<uint64_t>(gridDim.x) * 128ULL;
    for (uint64_t i = idx; i < n_elems; i += stride) {
        dst_u16[i] = ((i & 1ULL) == 0ULL) ? 0x3A80u : 0xBA00u;
    }
}

}  // namespace s193

#endif  // S193_E4B_KERNELS_SM86_CU
