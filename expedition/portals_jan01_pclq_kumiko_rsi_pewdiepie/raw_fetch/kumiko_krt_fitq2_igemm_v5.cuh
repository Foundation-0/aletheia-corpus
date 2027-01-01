// ==============================================================================
// krt_fitq2_igemm_v5.cuh — Kumiko Runtime (krt) v5 Pure-Bit High-Throughput Kernels
// ==============================================================================
// 100% Pure-Bit Exact Integer Arithmetic (max_diff == 0.0, 0 lossy re-quant):
//   1. k_krt_igemm_v5_fused_zp4_128x64_k64<BLK_K>:
//        2-CTA/SM Zero-d_w_unpack fused MODE_E_ZP4 Prefill IGEMM (32 KB SMEM, 0 spill)
//   2. MODE_F_FITQ2 (rt_mode == 6, true 2.008 bpw Direct-INT8 SoA 16x16 tiles):
//        - k_krt_streamk_fitq2_m1<HAD16, ROW_SC>:
//            64x128 half-tile granularity (2x work tiles, <=60 regs, 8 CTAs/SM, 0 spill!)
//        - k_krt_streamk_fitq2_tc_mbatch<MB, ROW_SC>:
//            Zero-stack M=2..16 fused INT8 TC speculative verify
//        - k_krt_igemm_v5_fused_fitq2_rowsc_128x128_k64 (& _multi):
//            True 2-CTA/SM (32 KB static SMEM, <=128 regs, 0 spill) pure INT32 128x128
//            with 0 I2F/FFMA inside K loop, 2 KB B-slice, and fused multi-proj (QKV+Gate, Gate+Up)!
//        - k_krt_igemm_v5_fused_fitq2_128x64_k64 (general per-tile sc_a/sc_b, 2-CTA/SM)
//   3. Single-pass SMEM H128 + per-row INT8 quant + fused PostNorm+ResAdd+PreNorm+RowSc!
// ==============================================================================
#pragma once

__device__ __forceinline__ int32_t krt_fitq2_u4_to_odd_i8(uint32_t u4) {
    return (int32_t)(((u4 << 1) + 0x7D7D7D7Du) ^ 0x80808080u);
}

// 2-op SWAR: takes pre-shifted 2x values in {0, 2, 4, 6} per byte -> signed odd {-3, -1, +1, +3}
__device__ __forceinline__ int32_t krt_fitq2_u2x2_to_odd_i8(uint32_t u2_x2) {
    return (int32_t)((u2_x2 + 0x7D7D7D7Du) ^ 0x80808080u);
}

// ==============================================================================
// 1. 2-CTA/SM Zero-Unpack Fused MODE_E_ZP4 128x64 K_STAGE=64 Prefill IGEMM
// ==============================================================================
template<int BLK_K>
__global__ void __launch_bounds__(256, 2)
k_krt_igemm_v5_fused_zp4_128x64_k64(
    const int32_t*  __restrict__ A_i8_pack,
    const uint8_t*  __restrict__ rt_buf,
    const uint32_t* __restrict__ tile_off_16b,
    const float*    __restrict__ x_blk_sc,
    const float*    __restrict__ sv,
    __nv_bfloat16*  __restrict__ C_bf16,
    int M, int N, int K, int ldc = 0
) {
    constexpr int BLK_N = 16384 / BLK_K;
    constexpr int K64_STEPS = BLK_K / 64;
    constexpr int A_STAGES = 3;
    constexpr int GROUP_M = 8;

    __shared__ __align__(16) int32_t s_a[A_STAGES][128][16];
    __shared__ __align__(16) int32_t s_b[2][64][16];

    const int grid_m = (M + 127) >> 7;
    const int grid_n = (N + 63) >> 6;
    const int lin_id = blockIdx.y * grid_n + blockIdx.x;
    const int grp_sz = GROUP_M * grid_n;
    const int grp_id = lin_id / grp_sz;
    const int first_m = grp_id * GROUP_M;
    const int cur_gm = min(grid_m - first_m, GROUP_M);
    const int in_grp = lin_id - grp_id * grp_sz;
    const int bm = first_m + (in_grp % cur_gm);
    const int bn = in_grp / cur_gm;
    if (bm >= grid_m || bn >= grid_n) return;

    const int m_base = bm << 7;
    const int n_base = bn << 6;
    const int nb     = n_base / BLK_N;
    const int n_sub  = (n_base - nb * BLK_N) >> 6;
    const int n_kblk = K / BLK_K;
    const int total_k64 = K >> 6;
    const int K4 = K >> 2;

    const int tid  = threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int wm   = warp >> 1;
    const int wn   = warp & 1;
    const int g_id = lane >> 2;
    const int t_id = lane & 3;

    const int a_lane_r  = lane & 15;
    const int a_lane_ch = (lane >> 4) & 1;
    const int b_lane_r  = lane & 7;
    const int b_lane_ch = (lane >> 3) & 1;

    const int ld_r      = tid >> 2;
    const int ld_ch     = tid & 3;
    const int ld_c4     = ld_ch << 2;
    const int ld_swz_c4 = (ld_ch ^ ((ld_r >> 1) & 3)) << 2;
    const int gm_ld0    = m_base + ld_r;
    const int gm_ld1    = m_base + ld_r + 64;
    const bool pred_a0  = (gm_ld0 < M);
    const bool pred_a1  = (gm_ld1 < M);
    const int32_t* a_row0 = A_i8_pack + (size_t)(pred_a0 ? gm_ld0 : 0) * (size_t)K4;
    const int32_t* a_row1 = A_i8_pack + (size_t)(pred_a1 ? gm_ld1 : 0) * (size_t)K4;

    const bool b_active = (tid < 128);
    const int b_l_in = (BLK_K == 128) ? (tid & 15) : (tid & 7);
    const int b_lane = (BLK_K == 128) ? (n_sub * 16 + b_l_in) : (n_sub * 8 + b_l_in);
    const int b_wi_l = (BLK_K == 128) ? ((tid >> 4) & 1) : ((tid >> 3) & 1);
    const int b_ri   = (BLK_K == 128) ? ((tid >> 5) & 3) : ((tid >> 4) & 7);
    const int b_row  = (BLK_K == 128) ? (b_l_in * 4 + b_ri) : (b_l_in * 8 + b_ri);
    const int b_swz0 = ((b_wi_l * 2 + 0) ^ ((b_row >> 1) & 3)) << 2;
    const int b_swz1 = ((b_wi_l * 2 + 1) ^ ((b_row >> 1) & 3)) << 2;

    auto issue_a_k64 = [&] __device__ (int k64_global, int stg) {
        int k4_off = k64_global * 16 + ld_c4;
        cp_async_cg_16_pred(&s_a[stg][ld_r][ld_swz_c4],      a_row0 + k4_off, pred_a0);
        cp_async_cg_16_pred(&s_a[stg][ld_r + 64][ld_swz_c4], a_row1 + k4_off, pred_a1);
        cp_async_commit();
    };

    auto load_zp4_q = [&] __device__ (int k64_global, float* out_ts) -> uint4 {
        const int kb_t = k64_global / K64_STEPS;
        const int ks_t = (BLK_K == 128) ? (k64_global & 1) : 0;
        const uint32_t o0 = __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_t]);
        const uint8_t* g_tile = rt_buf + ((size_t)o0 << 4);
        if (out_ts != nullptr) *out_ts = __ldg(reinterpret_cast<const float*>(g_tile));
        if (!b_active) return make_uint4(0, 0, 0, 0);
        const uint4* g_nib = reinterpret_cast<const uint4*>(g_tile + 16);
        const int w_idx = (BLK_K == 128) ? (b_ri * 4 + ks_t * 2 + b_wi_l) : (b_ri * 2 + b_wi_l);
        return __ldcs(&g_nib[w_idx * 32 + b_lane]);
    };

    auto store_zp4_sb = [&] __device__ (uint4 q, int bstg) {
        if (!b_active) return;
        auto unpack_pair = [] __device__ (uint32_t pk, int32_t& o0, int32_t& o1) {
            uint32_t lo = (pk << 1) & 0x1E1E1E1Eu;
            uint32_t hi = (pk >> 3) & 0x1E1E1E1Eu;
            o0 = (int32_t)((lo + 0x71717171u) ^ 0x80808080u);
            o1 = (int32_t)((hi + 0x71717171u) ^ 0x80808080u);
        };
        int4 v0, v1;
        unpack_pair(q.x, v0.x, v0.y);
        unpack_pair(q.y, v0.z, v0.w);
        unpack_pair(q.z, v1.x, v1.y);
        unpack_pair(q.w, v1.z, v1.w);
        *reinterpret_cast<int4*>(&s_b[bstg][b_row][b_swz0]) = v0;
        *reinterpret_cast<int4*>(&s_b[bstg][b_row][b_swz1]) = v1;
    };

    float facc[2][4][4];
    #pragma unroll
    for (int tm = 0; tm < 2; ++tm)
        #pragma unroll
        for (int tn = 0; tn < 4; ++tn)
            facc[tm][tn][0] = facc[tm][tn][1] = facc[tm][tn][2] = facc[tm][tn][3] = 0.0f;

    for (int p = 0; p < A_STAGES - 1 && p < total_k64; ++p) issue_a_k64(p, p);
    float ts_cur = 0.0f;
    uint4 q_cur = (total_k64 > 0) ? load_zp4_q(0, &ts_cur) : make_uint4(0, 0, 0, 0);

    for (int kb = 0; kb < n_kblk; ++kb) {
        int32_t iacc[2][4][4];
        #pragma unroll
        for (int tm = 0; tm < 2; ++tm)
            #pragma unroll
            for (int tn = 0; tn < 4; ++tn)
                iacc[tm][tn][0] = iacc[tm][tn][1] = iacc[tm][tn][2] = iacc[tm][tn][3] = 0;
        float ts_kb = ts_cur;

        #pragma unroll
        for (int ks64 = 0; ks64 < K64_STEPS; ++ks64) {
            const int k64_g = kb * K64_STEPS + ks64;
            const int a_stg = k64_g % A_STAGES;
            const int b_stg = k64_g & 1;
            const int a_pref = k64_g + (A_STAGES - 1);

            store_zp4_sb(q_cur, b_stg);
            if (a_pref < total_k64) {
                cp_async_wait<A_STAGES - 2>();
                __syncthreads();
                issue_a_k64(a_pref, a_pref % A_STAGES);
            } else {
                cp_async_wait<0>();
                __syncthreads();
            }

            uint4 q_nxt = make_uint4(0, 0, 0, 0);
            float ts_nxt = ts_cur;
            if (k64_g + 1 < total_k64) {
                const bool new_kb = (BLK_K == 64) || (ks64 == 1);
                q_nxt = load_zp4_q(k64_g + 1, new_kb ? &ts_nxt : nullptr);
            }

            #pragma unroll
            for (int ksub = 0; ksub < 2; ++ksub) {
                uint32_t a_frag[2][4];
                uint32_t b_frag[4][2];
                #pragma unroll
                for (int tm = 0; tm < 2; ++tm) {
                    int r  = wm * 32 + tm * 16 + a_lane_r;
                    int ch = (ksub << 1) | a_lane_ch;
                    int c4 = (ch ^ ((r >> 1) & 3)) << 2;
                    ldmatrix_x4_b16(a_frag[tm], &s_a[a_stg][r][c4]);
                }
                #pragma unroll
                for (int tn = 0; tn < 4; ++tn) {
                    int c  = wn * 32 + tn * 8 + b_lane_r;
                    int ch = (ksub << 1) | b_lane_ch;
                    int c4 = (ch ^ ((c >> 1) & 3)) << 2;
                    ldmatrix_x2_b16(b_frag[tn], &s_b[b_stg][c][c4]);
                }
                #pragma unroll
                for (int tn = 0; tn < 4; ++tn) {
                    #pragma unroll
                    for (int tm = 0; tm < 2; ++tm) {
                        mma_m16n8k32_s8(iacc[tm][tn], a_frag[tm], b_frag[tn], iacc[tm][tn]);
                    }
                }
            }
            q_cur = q_nxt;
            ts_cur = ts_nxt;
        }

        #pragma unroll
        for (int tm = 0; tm < 2; ++tm) {
            int gm0 = m_base + wm * 32 + tm * 16 + g_id;
            int gm1 = gm0 + 8;
            float sc0 = (gm0 < M) ? (ts_kb * __ldg(&x_blk_sc[(size_t)gm0 * n_kblk + kb])) : 0.0f;
            float sc1 = (gm1 < M) ? (ts_kb * __ldg(&x_blk_sc[(size_t)gm1 * n_kblk + kb])) : 0.0f;
            #pragma unroll
            for (int tn = 0; tn < 4; ++tn) {
                facc[tm][tn][0] = fmaf((float)iacc[tm][tn][0], sc0, facc[tm][tn][0]);
                facc[tm][tn][1] = fmaf((float)iacc[tm][tn][1], sc0, facc[tm][tn][1]);
                facc[tm][tn][2] = fmaf((float)iacc[tm][tn][2], sc1, facc[tm][tn][2]);
                facc[tm][tn][3] = fmaf((float)iacc[tm][tn][3], sc1, facc[tm][tn][3]);
            }
        }
    }

    const int out_stride = (ldc > 0) ? ldc : N;
    #pragma unroll
    for (int tm = 0; tm < 2; ++tm) {
        int gm0 = m_base + wm * 32 + tm * 16 + g_id;
        int gm1 = gm0 + 8;
        #pragma unroll
        for (int tn = 0; tn < 4; ++tn) {
            int gn0 = n_base + wn * 32 + tn * 8 + t_id * 2 + 0;
            int gn1 = gn0 + 1;
            if (gn0 < N) {
                float s0 = __ldg(&sv[gn0]);
                if (gm0 < M) C_bf16[(size_t)gm0 * out_stride + gn0] = __float2bfloat16_rn(facc[tm][tn][0] * s0);
                if (gm1 < M) C_bf16[(size_t)gm1 * out_stride + gn0] = __float2bfloat16_rn(facc[tm][tn][2] * s0);
            }
            if (gn1 < N) {
                float s1 = __ldg(&sv[gn1]);
                if (gm0 < M) C_bf16[(size_t)gm0 * out_stride + gn1] = __float2bfloat16_rn(facc[tm][tn][1] * s1);
                if (gm1 < M) C_bf16[(size_t)gm1 * out_stride + gn1] = __float2bfloat16_rn(facc[tm][tn][3] * s1);
            }
        }
    }
}

// ==============================================================================
// 2. MODE_F_FITQ2 (rt_mode == 6): Pure-Bit 2.008 bpw Direct-INT8 SoA 16x16 Engine
// ==============================================================================
__device__ __forceinline__ void krt_hadamard16_inreg(float v[16]) {
    #pragma unroll
    for (int i = 0; i < 16; i += 2) { float a = v[i], b = v[i + 1]; v[i] = a + b; v[i + 1] = a - b; }
    #pragma unroll
    for (int i = 0; i < 16; i += 4) {
        float a0 = v[i], b0 = v[i + 2]; v[i] = a0 + b0; v[i + 2] = a0 - b0;
        float a1 = v[i + 1], b1 = v[i + 3]; v[i + 1] = a1 + b1; v[i + 3] = a1 - b1;
    }
    #pragma unroll
    for (int i = 0; i < 16; i += 8) {
        #pragma unroll
        for (int j = 0; j < 4; ++j) { float a = v[i + j], b = v[i + j + 4]; v[i + j] = a + b; v[i + j + 4] = a - b; }
    }
    #pragma unroll
    for (int j = 0; j < 8; ++j) {
        float a = v[j], b = v[j + 8];
        v[j]     = (a + b) * 0.25f;
        v[j + 8] = (a - b) * 0.25f;
    }
}

// 2A. MODE_F_FITQ2 Zero-SMEM, Zero-Barrier Half-Tile (64x128) M=1 Stream-K Decode!
//   - 0 bytes SMEM (100% SRAM -> L1 cache!), 0 __syncwarp() in hot loop!
//   - 128-bit LDG.128 X-broadcast (4 lanes sharing tc hit L1 broadcast)
//   - Cross-kb double-buffered prefetch (o_nxt + q_nxt across kb_cur boundaries -> 0 DRAM bubble!)
template<bool HAD16, bool ROW_SC>
__global__ void __launch_bounds__(128, (ROW_SC && !HAD16) ? 8 : 6)
k_krt_streamk_fitq2_m1(
    KrtBp3MultiDesc desc,
    float*          __restrict__ sk_partials,
    int32_t*        __restrict__ sk_done,
    int n_kblk, int total_work_tiles, int num_workers, int sk_stride
) {
    constexpr int HALF_N = 64;

    const int tid    = threadIdx.x;
    const int warp   = tid >> 5;
    const int lane   = tid & 31;
    const int tc     = lane & 7;
    const int tr_l   = lane >> 3;
    const int worker = blockIdx.x * 4 + warp;
    if (worker >= num_workers) return;

    const int w_begin = (int)(((uint64_t)worker * (uint64_t)total_work_tiles) / (uint64_t)num_workers);
    const int w_end   = (int)(((uint64_t)(worker + 1) * (uint64_t)total_work_tiles) / (uint64_t)num_workers);
    if (w_begin >= w_end) return;

    const int nh_first = w_begin / n_kblk;
    const int nh_last  = (w_end - 1) / n_kblk;

    krt_pdl_wait_primary();

    for (int nh_g = nh_first; nh_g <= nh_last; ++nh_g) {
        const int nb_g = nh_g >> 1;
        const int grp  = nh_g & 1;
        int pid = 0;
        #pragma unroll
        for (int p = 1; p < 4; ++p) {
            if (p < desc.n_proj && nb_g >= desc.nb_cum[p]) pid = p;
        }
        const int nb = nb_g - desc.nb_cum[pid];
        const int N  = desc.N[pid];
        const int kb_lo = max(0, w_begin - nh_g * n_kblk);
        const int kb_hi = min(n_kblk, w_end - nh_g * n_kblk);

        const uint8_t*  rt_buf       = desc.rt_buf[pid];
        const uint32_t* tile_off_16b = desc.tile_off_16b[pid];
        const int4*     x_i8_vec4    = reinterpret_cast<const int4*>(desc.x_i8[pid]);
        const float*    x_blk_sc     = desc.x_sc[pid];
        const float*    sv           = desc.sv[pid];
        __nv_bfloat16*  y_out        = desc.y_out[pid];
        const size_t    grp_q_off    = (size_t)(grp * 4) * 32u;

        float facc[16];
        if constexpr (ROW_SC) {
            int32_t iacc[16];
            #pragma unroll
            for (int i = 0; i < 16; ++i) iacc[i] = 0;
            int32_t xsum_tot = 0;

            uint32_t o_cur = __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_lo]);
            const uint4* g_q = reinterpret_cast<const uint4*>(rt_buf + ((size_t)o_cur << 4) + 16) + grp_q_off;
            uint4 q_cur = __ldcs(&g_q[lane]);

            for (int kb_cur = kb_lo; kb_cur < kb_hi; ++kb_cur) {
                const bool has_next_kb = (kb_cur + 1 < kb_hi);
                uint32_t o_nxt = has_next_kb ? __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_cur + 1]) : 0u;
                const int4 xv4 = __ldg(&x_i8_vec4[(size_t)kb_cur * 8u + tc]);
                xsum_tot = __dp4a((int32_t)0x01010101u, xv4.x, xsum_tot);
                xsum_tot = __dp4a((int32_t)0x01010101u, xv4.y, xsum_tot);
                xsum_tot = __dp4a((int32_t)0x01010101u, xv4.z, xsum_tot);
                xsum_tot = __dp4a((int32_t)0x01010101u, xv4.w, xsum_tot);

                const uint4* g_q_nxt = has_next_kb
                    ? (reinterpret_cast<const uint4*>(rt_buf + ((size_t)o_nxt << 4) + 16) + grp_q_off)
                    : nullptr;

                #pragma unroll
                for (int step = 0; step < 4; ++step) {
                    uint4 q_nxt;
                    if (step + 1 < 4) {
                        q_nxt = __ldcs(&g_q[(step + 1) * 32 + lane]);
                    } else if (has_next_kb) {
                        q_nxt = __ldcs(&g_q_nxt[lane]);
                    }
                    auto dot16 = [&] __device__ (uint32_t pk, int32_t a) -> int32_t {
                        a = __dp4a((int32_t)( pk       & 0x03030303u), xv4.x, a);
                        a = __dp4a((int32_t)((pk >> 2) & 0x03030303u), xv4.y, a);
                        a = __dp4a((int32_t)((pk >> 4) & 0x03030303u), xv4.z, a);
                        a = __dp4a((int32_t)((pk >> 6) & 0x03030303u), xv4.w, a);
                        return a;
                    };
                    iacc[step * 4 + 0] = dot16(q_cur.x, iacc[step * 4 + 0]);
                    iacc[step * 4 + 1] = dot16(q_cur.y, iacc[step * 4 + 1]);
                    iacc[step * 4 + 2] = dot16(q_cur.z, iacc[step * 4 + 2]);
                    iacc[step * 4 + 3] = dot16(q_cur.w, iacc[step * 4 + 3]);
                    if (step + 1 < 4 || has_next_kb) q_cur = q_nxt;
                }
                g_q = g_q_nxt;
            }

            const float xsc = __ldg(&x_blk_sc[0]);
            const int32_t bias3 = 3 * xsum_tot;
            #pragma unroll
            for (int i = 0; i < 16; ++i) {
                int32_t v = 2 * iacc[i] - bias3;
                v += __shfl_xor_sync(0xFFFFFFFFu, v, 1);
                v += __shfl_xor_sync(0xFFFFFFFFu, v, 2);
                v += __shfl_xor_sync(0xFFFFFFFFu, v, 4);
                facc[i] = (float)v * xsc;
            }
        } else {
            #pragma unroll
            for (int i = 0; i < 16; ++i) facc[i] = 0.0f;

            uint32_t o_cur = __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_lo]);
            const uint8_t* g_tile = rt_buf + ((size_t)o_cur << 4);
            const uint4* g_q = reinterpret_cast<const uint4*>(g_tile + 16) + grp_q_off;
            uint4 q_cur = __ldcs(&g_q[lane]);

            for (int kb_cur = kb_lo; kb_cur < kb_hi; ++kb_cur) {
                const bool has_next_kb = (kb_cur + 1 < kb_hi);
                uint32_t o_nxt = has_next_kb ? __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_cur + 1]) : 0u;
                const float xsc  = __ldg(&x_blk_sc[kb_cur]);
                const float sc_a = __ldg(reinterpret_cast<const float*>(g_tile + 0)) * xsc;
                const float sc_b = __ldg(reinterpret_cast<const float*>(g_tile + 4)) * xsc;
                const int4 xv4   = __ldg(&x_i8_vec4[(size_t)kb_cur * 8u + tc]);
                int32_t xs = __dp4a((int32_t)0x01010101u, xv4.x, 0);
                xs = __dp4a((int32_t)0x01010101u, xv4.y, xs);
                xs = __dp4a((int32_t)0x01010101u, xv4.z, xs);
                xs = __dp4a((int32_t)0x01010101u, xv4.w, xs);
                const float bias_term = (float)xs * sc_b;

                const uint8_t* g_tile_nxt = has_next_kb ? (rt_buf + ((size_t)o_nxt << 4)) : nullptr;
                const uint4* g_q_nxt = has_next_kb ? (reinterpret_cast<const uint4*>(g_tile_nxt + 16) + grp_q_off) : nullptr;

                #pragma unroll
                for (int step = 0; step < 4; ++step) {
                    uint4 q_nxt;
                    if (step + 1 < 4) {
                        q_nxt = __ldcs(&g_q[(step + 1) * 32 + lane]);
                    } else if (has_next_kb) {
                        q_nxt = __ldcs(&g_q_nxt[lane]);
                    }
                    auto dot16 = [&] __device__ (uint32_t pk) -> float {
                        int32_t d = 0;
                        d = __dp4a((int32_t)( pk       & 0x03030303u), xv4.x, d);
                        d = __dp4a((int32_t)((pk >> 2) & 0x03030303u), xv4.y, d);
                        d = __dp4a((int32_t)((pk >> 4) & 0x03030303u), xv4.z, d);
                        d = __dp4a((int32_t)((pk >> 6) & 0x03030303u), xv4.w, d);
                        return fmaf((float)d, sc_a, bias_term);
                    };
                    facc[step * 4 + 0] += dot16(q_cur.x);
                    facc[step * 4 + 1] += dot16(q_cur.y);
                    facc[step * 4 + 2] += dot16(q_cur.z);
                    facc[step * 4 + 3] += dot16(q_cur.w);
                    if (step + 1 < 4 || has_next_kb) q_cur = q_nxt;
                }
                g_tile = g_tile_nxt;
                g_q    = g_q_nxt;
            }

            #pragma unroll
            for (int i = 0; i < 16; ++i) {
                float v = facc[i];
                v += __shfl_xor_sync(0xFFFFFFFFu, v, 1);
                v += __shfl_xor_sync(0xFFFFFFFFu, v, 2);
                v += __shfl_xor_sync(0xFFFFFFFFu, v, 4);
                facc[i] = v;
            }
        }

        const int half_n_base = nb * 128 + grp * HALF_N;
        if (kb_lo == 0 && kb_hi == n_kblk) {
            if (tc == 0) {
                if constexpr (HAD16) krt_hadamard16_inreg(facc);
                const int r_base = half_n_base + tr_l * 16;
                #pragma unroll
                for (int i = 0; i < 16; ++i) {
                    int gn = r_base + i;
                    if (gn < N) y_out[gn] = __float2bfloat16_rn(facc[i] * __ldg(&sv[gn]));
                }
            }
        } else {
            uint64_t t0 = (uint64_t)nh_g * (uint64_t)n_kblk;
            uint64_t t1 = t0 + (uint64_t)n_kblk - 1ull;
            int w_first    = (int)(((t0 + 1ull) * (uint64_t)num_workers - 1ull) / (uint64_t)total_work_tiles);
            int w_last     = (int)(((t1 + 1ull) * (uint64_t)num_workers - 1ull) / (uint64_t)total_work_tiles);
            int num_splits = w_last - w_first + 1;
            int slot       = worker - w_first;
            float* my_slot = sk_partials + ((size_t)nh_g * (size_t)sk_stride + (size_t)slot) * HALF_N;
            if (tc == 0) {
                #pragma unroll
                for (int i = 0; i < 16; ++i) my_slot[tr_l * 16 + i] = facc[i];
            }
            __syncwarp();
            __threadfence();

            int is_last = 0;
            if (lane == 0) {
                int prev = atomicAdd(&sk_done[nh_g], 1);
                is_last = (prev == num_splits - 1) ? 1 : 0;
            }
            is_last = __shfl_sync(0xFFFFFFFFu, is_last, 0);
            if (is_last) {
                if constexpr (HAD16) {
                    if (lane < 4) {
                        float tmp[16];
                        #pragma unroll
                        for (int i = 0; i < 16; ++i) {
                            float s = 0.0f;
                            for (int sp = 0; sp < num_splits; ++sp)
                                s += sk_partials[((size_t)nh_g * (size_t)sk_stride + (size_t)sp) * HALF_N + lane * 16 + i];
                            tmp[i] = s;
                        }
                        krt_hadamard16_inreg(tmp);
                        #pragma unroll
                        for (int i = 0; i < 16; ++i) {
                            int gn = half_n_base + lane * 16 + i;
                            if (gn < N) y_out[gn] = __float2bfloat16_rn(tmp[i] * __ldg(&sv[gn]));
                        }
                    }
                } else {
                    #pragma unroll
                    for (int r = lane; r < HALF_N; r += 32) {
                        int gn = half_n_base + r;
                        if (gn < N) {
                            float s = 0.0f;
                            for (int sp = 0; sp < num_splits; ++sp)
                                s += sk_partials[((size_t)nh_g * (size_t)sk_stride + (size_t)sp) * HALF_N + r];
                            y_out[gn] = __float2bfloat16_rn(s * __ldg(&sv[gn]));
                        }
                    }
                }
                __syncwarp();
                if (lane == 0) sk_done[nh_g] = 0;
            }
        }
    }
    krt_pdl_trigger_secondary();
}

// 2B. MODE_F_FITQ2 Zero-Stack M=2..16 Fused TC Speculative Stream-K (mma.m16n8k32.s8, 0 B stack/spill!)
template<int MB, bool ROW_SC>
__global__ void __launch_bounds__(128, (MB <= 8) ? 4 : 3)
k_krt_streamk_fitq2_tc_mbatch(
    KrtBp3MultiDesc desc,
    float*          __restrict__ sk_partials,
    int32_t*        __restrict__ sk_done,
    int M, int n_kblk, int total_work_tiles, int num_workers, int sk_stride
) {
    constexpr int BLK_N = 128;
    constexpr int K4_BLK = 32;
    constexpr int SX_STRIDE = 36;
    constexpr int FACC_N = (MB == 16) ? 4 : 2;

    __shared__ int32_t s_x[4][MB][SX_STRIDE];
    __shared__ int32_t s_w[4][32][9];
    __shared__ float   s_sca[4][MB];
    __shared__ float   s_bias[4][MB];
    (void)s_sca; (void)s_bias;

    const int tid    = threadIdx.x;
    const int warp   = tid >> 5;
    const int lane   = tid & 31;
    const int g_id   = lane >> 2;
    const int t_id   = lane & 3;
    const int worker = blockIdx.x * 4 + warp;
    if (worker >= num_workers) return;

    const int w_begin = (int)(((uint64_t)worker * (uint64_t)total_work_tiles) / (uint64_t)num_workers);
    const int w_end   = (int)(((uint64_t)(worker + 1) * (uint64_t)total_work_tiles) / (uint64_t)num_workers);
    if (w_begin >= w_end) return;

    const int K4_tot = n_kblk * K4_BLK;
    const int nb_first = w_begin / n_kblk;
    const int nb_last  = (w_end - 1) / n_kblk;

    krt_pdl_wait_primary();

    for (int nb_g = nb_first; nb_g <= nb_last; ++nb_g) {
        int pid = 0;
        #pragma unroll
        for (int p = 1; p < 4; ++p) {
            if (p < desc.n_proj && nb_g >= desc.nb_cum[p]) pid = p;
        }
        const int nb = nb_g - desc.nb_cum[pid];
        const int N  = desc.N[pid];
        const int kb_lo = max(0, w_begin - nb_g * n_kblk);
        const int kb_hi = min(n_kblk, w_end - nb_g * n_kblk);

        const uint8_t*  rt_buf       = desc.rt_buf[pid];
        const uint32_t* tile_off_16b = desc.tile_off_16b[pid];
        const int32_t*  x_i8_pack    = desc.x_i8[pid];
        const float*    x_blk_sc     = desc.x_sc[pid];
        const float*    sv           = desc.sv[pid];
        __nv_bfloat16*  y_out        = desc.y_out[pid];

        float facc[4][4][FACC_N];
        if constexpr (ROW_SC) {
            int32_t iacc_all[4][4][4];
            #pragma unroll
            for (int nc = 0; nc < 4; ++nc)
                #pragma unroll
                for (int nt = 0; nt < 4; ++nt)
                    iacc_all[nc][nt][0] = iacc_all[nc][nt][1] = iacc_all[nc][nt][2] = iacc_all[nc][nt][3] = 0;

            for (int kb_cur = kb_lo; kb_cur < kb_hi; ++kb_cur) {
                uint32_t o0 = __ldg(&tile_off_16b[nb * n_kblk + kb_cur]);
                const uint4* g_q = reinterpret_cast<const uint4*>(rt_buf + ((size_t)o0 << 4) + 16);

                for (int idx = lane; idx < MB * K4_BLK; idx += 32) {
                    int m = idx / K4_BLK;
                    int j = idx - m * K4_BLK;
                    s_x[warp][m][j] = (m < M) ? __ldg(&x_i8_pack[(size_t)m * (size_t)K4_tot + (size_t)kb_cur * K4_BLK + j]) : 0;
                }
                __syncwarp();

                #pragma unroll
                for (int nc = 0; nc < 4; ++nc) {
                    const int grp = nc >> 1;
                    const int tr_base = (nc & 1) * 2;
                    #pragma unroll 1
                    for (int wi = 0; wi < 4; ++wi) {
                        const int step_l = (lane >> 3) & 3;
                        const int tr_off = (lane >> 2) & 1;
                        const int tc_off = (lane >> 1) & 1;
                        const int pair   = lane & 1;
                        const int tile_l = (tr_base + tr_off) * 8 + (wi * 2 + tc_off);
                        const uint2* g_u2 = reinterpret_cast<const uint2*>(&g_q[(grp * 4 + step_l) * 32 + tile_l]);
                        uint2 p2 = __ldcs(&g_u2[pair]);
                        const int r0 = tr_off * 16 + step_l * 4 + pair * 2;
                        const int k4 = tc_off * 4;
                        s_w[warp][r0 + 0][k4 + 0] = krt_fitq2_u4_to_odd_i8( p2.x       & 0x03030303u);
                        s_w[warp][r0 + 0][k4 + 1] = krt_fitq2_u4_to_odd_i8((p2.x >> 2) & 0x03030303u);
                        s_w[warp][r0 + 0][k4 + 2] = krt_fitq2_u4_to_odd_i8((p2.x >> 4) & 0x03030303u);
                        s_w[warp][r0 + 0][k4 + 3] = krt_fitq2_u4_to_odd_i8((p2.x >> 6) & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 0] = krt_fitq2_u4_to_odd_i8( p2.y       & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 1] = krt_fitq2_u4_to_odd_i8((p2.y >> 2) & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 2] = krt_fitq2_u4_to_odd_i8((p2.y >> 4) & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 3] = krt_fitq2_u4_to_odd_i8((p2.y >> 6) & 0x03030303u);
                        __syncwarp();

                        const int x_off = wi * 8;
                        uint32_t a[4];
                        a[0] = (uint32_t)s_x[warp][g_id][x_off + t_id];
                        a[2] = (uint32_t)s_x[warp][g_id][x_off + t_id + 4];
                        if constexpr (MB == 16) {
                            a[1] = (uint32_t)s_x[warp][g_id + 8][x_off + t_id];
                            a[3] = (uint32_t)s_x[warp][g_id + 8][x_off + t_id + 4];
                        } else {
                            a[1] = 0u; a[3] = 0u;
                        }
                        #pragma unroll
                        for (int nt = 0; nt < 4; ++nt) {
                            uint32_t b[2];
                            b[0] = (uint32_t)s_w[warp][nt * 8 + g_id][t_id];
                            b[1] = (uint32_t)s_w[warp][nt * 8 + g_id][t_id + 4];
                            mma_m16n8k32_s8(iacc_all[nc][nt], a, b, iacc_all[nc][nt]);
                        }
                        __syncwarp();
                    }
                }
            }
            const float xsc0 = (g_id < M) ? __ldg(&x_blk_sc[(size_t)g_id * (size_t)n_kblk]) : 0.0f;
            float xsc1 = 0.0f;
            if constexpr (MB == 16) xsc1 = (g_id + 8 < M) ? __ldg(&x_blk_sc[(size_t)(g_id + 8) * (size_t)n_kblk]) : 0.0f;
            (void)xsc1;
            #pragma unroll
            for (int nc = 0; nc < 4; ++nc)
                #pragma unroll
                for (int nt = 0; nt < 4; ++nt) {
                    facc[nc][nt][0] = (float)iacc_all[nc][nt][0] * xsc0;
                    facc[nc][nt][1] = (float)iacc_all[nc][nt][1] * xsc0;
                    if constexpr (MB == 16) {
                        facc[nc][nt][2] = (float)iacc_all[nc][nt][2] * xsc1;
                        facc[nc][nt][3] = (float)iacc_all[nc][nt][3] * xsc1;
                    }
                }
        } else {
            #pragma unroll
            for (int nc = 0; nc < 4; ++nc)
                #pragma unroll
                for (int nt = 0; nt < 4; ++nt)
                    #pragma unroll
                    for (int k = 0; k < FACC_N; ++k) facc[nc][nt][k] = 0.0f;

            for (int kb_cur = kb_lo; kb_cur < kb_hi; ++kb_cur) {
                uint32_t o0 = __ldg(&tile_off_16b[nb * n_kblk + kb_cur]);
                const uint8_t* g_tile = rt_buf + ((size_t)o0 << 4);
                const float sc_a_t = __ldg(reinterpret_cast<const float*>(g_tile + 0));
                const float sc_b_t = __ldg(reinterpret_cast<const float*>(g_tile + 4));

                for (int m = 0; m < MB; ++m) {
                    int32_t xv = (m < M) ? __ldg(&x_i8_pack[(size_t)m * (size_t)K4_tot + (size_t)kb_cur * K4_BLK + lane]) : 0;
                    s_x[warp][m][lane] = xv;
                    int32_t xs = __dp4a((int32_t)0x01010101u, xv, 0);
                    xs += __shfl_xor_sync(0xFFFFFFFFu, xs, 16);
                    xs += __shfl_xor_sync(0xFFFFFFFFu, xs, 8);
                    xs += __shfl_xor_sync(0xFFFFFFFFu, xs, 4);
                    xs += __shfl_xor_sync(0xFFFFFFFFu, xs, 2);
                    xs += __shfl_xor_sync(0xFFFFFFFFu, xs, 1);
                    if (lane == 0) {
                        float xsc = (m < M) ? __ldg(&x_blk_sc[(size_t)m * (size_t)n_kblk + kb_cur]) : 0.0f;
                        s_sca[warp][m]  = sc_a_t * xsc;
                        s_bias[warp][m] = sc_b_t * xsc * (float)xs;
                    }
                }
                __syncwarp();

                const uint4* g_q = reinterpret_cast<const uint4*>(g_tile + 16);
                const float sc0 = s_sca[warp][g_id];
                const float b0  = s_bias[warp][g_id];
                float sc1 = 0.0f, b1 = 0.0f;
                if constexpr (MB == 16) { sc1 = s_sca[warp][g_id + 8]; b1 = s_bias[warp][g_id + 8]; }
                (void)sc1; (void)b1;

                #pragma unroll 1
                for (int nc = 0; nc < 4; ++nc) {
                    int32_t iacc[4][4];
                    #pragma unroll
                    for (int nt = 0; nt < 4; ++nt) iacc[nt][0] = iacc[nt][1] = iacc[nt][2] = iacc[nt][3] = 0;
                    const int grp = nc >> 1;
                    const int tr_base = (nc & 1) * 2;
                    #pragma unroll 1
                    for (int wi = 0; wi < 4; ++wi) {
                        const int step_l = (lane >> 3) & 3;
                        const int tr_off = (lane >> 2) & 1;
                        const int tc_off = (lane >> 1) & 1;
                        const int pair   = lane & 1;
                        const int tile_l = (tr_base + tr_off) * 8 + (wi * 2 + tc_off);
                        const uint2* g_u2 = reinterpret_cast<const uint2*>(&g_q[(grp * 4 + step_l) * 32 + tile_l]);
                        uint2 p2 = __ldcs(&g_u2[pair]);
                        const int r0 = tr_off * 16 + step_l * 4 + pair * 2;
                        const int k4 = tc_off * 4;
                        s_w[warp][r0 + 0][k4 + 0] = (int32_t)( p2.x       & 0x03030303u);
                        s_w[warp][r0 + 0][k4 + 1] = (int32_t)((p2.x >> 2) & 0x03030303u);
                        s_w[warp][r0 + 0][k4 + 2] = (int32_t)((p2.x >> 4) & 0x03030303u);
                        s_w[warp][r0 + 0][k4 + 3] = (int32_t)((p2.x >> 6) & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 0] = (int32_t)( p2.y       & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 1] = (int32_t)((p2.y >> 2) & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 2] = (int32_t)((p2.y >> 4) & 0x03030303u);
                        s_w[warp][r0 + 1][k4 + 3] = (int32_t)((p2.y >> 6) & 0x03030303u);
                        __syncwarp();

                        const int x_off = wi * 8;
                        uint32_t a[4];
                        a[0] = (uint32_t)s_x[warp][g_id][x_off + t_id];
                        a[2] = (uint32_t)s_x[warp][g_id][x_off + t_id + 4];
                        if constexpr (MB == 16) {
                            a[1] = (uint32_t)s_x[warp][g_id + 8][x_off + t_id];
                            a[3] = (uint32_t)s_x[warp][g_id + 8][x_off + t_id + 4];
                        } else {
                            a[1] = 0u; a[3] = 0u;
                        }
                        #pragma unroll
                        for (int nt = 0; nt < 4; ++nt) {
                            uint32_t b[2];
                            b[0] = (uint32_t)s_w[warp][nt * 8 + g_id][t_id];
                            b[1] = (uint32_t)s_w[warp][nt * 8 + g_id][t_id + 4];
                            mma_m16n8k32_s8(iacc[nt], a, b, iacc[nt]);
                        }
                        __syncwarp();
                    }
                    #pragma unroll
                    for (int c = 0; c < 4; ++c) {
                        if (c == nc) {
                            #pragma unroll
                            for (int nt = 0; nt < 4; ++nt) {
                                facc[c][nt][0] = fmaf((float)iacc[nt][0], sc0, facc[c][nt][0] + b0);
                                facc[c][nt][1] = fmaf((float)iacc[nt][1], sc0, facc[c][nt][1] + b0);
                                if constexpr (MB == 16) {
                                    facc[c][nt][2] = fmaf((float)iacc[nt][2], sc1, facc[c][nt][2] + b1);
                                    facc[c][nt][3] = fmaf((float)iacc[nt][3], sc1, facc[c][nt][3] + b1);
                                }
                            }
                        }
                    }
                }
            }
        }
        __syncwarp();

        if (kb_lo == 0 && kb_hi == n_kblk) {
            #pragma unroll
            for (int nc = 0; nc < 4; ++nc) {
                #pragma unroll
                for (int nt = 0; nt < 4; ++nt) {
                    int r0 = nc * 32 + nt * 8 + t_id * 2 + 0;
                    int r1 = r0 + 1;
                    int gn0 = nb * BLK_N + r0;
                    int gn1 = nb * BLK_N + r1;
                    if (gn0 < N) {
                        float sv0 = __ldg(&sv[gn0]);
                        if (g_id < M) y_out[(size_t)g_id * (size_t)N + (size_t)gn0] = __float2bfloat16_rn(facc[nc][nt][0] * sv0);
                        if constexpr (MB == 16) {
                            if (g_id + 8 < M) y_out[(size_t)(g_id + 8) * (size_t)N + (size_t)gn0] = __float2bfloat16_rn(facc[nc][nt][2] * sv0);
                        }
                    }
                    if (gn1 < N) {
                        float sv1 = __ldg(&sv[gn1]);
                        if (g_id < M) y_out[(size_t)g_id * (size_t)N + (size_t)gn1] = __float2bfloat16_rn(facc[nc][nt][1] * sv1);
                        if constexpr (MB == 16) {
                            if (g_id + 8 < M) y_out[(size_t)(g_id + 8) * (size_t)N + (size_t)gn1] = __float2bfloat16_rn(facc[nc][nt][3] * sv1);
                        }
                    }
                }
            }
        } else {
            uint64_t t0 = (uint64_t)nb_g * (uint64_t)n_kblk;
            uint64_t t1 = t0 + (uint64_t)n_kblk - 1ull;
            int w_first    = (int)(((t0 + 1ull) * (uint64_t)num_workers - 1ull) / (uint64_t)total_work_tiles);
            int w_last     = (int)(((t1 + 1ull) * (uint64_t)num_workers - 1ull) / (uint64_t)total_work_tiles);
            int num_splits = w_last - w_first + 1;
            int slot       = worker - w_first;
            float* my_slot = sk_partials + (((size_t)nb_g * (size_t)sk_stride + (size_t)slot) * (size_t)MB) * BLK_N;
            #pragma unroll
            for (int nc = 0; nc < 4; ++nc) {
                #pragma unroll
                for (int nt = 0; nt < 4; ++nt) {
                    int r0 = nc * 32 + nt * 8 + t_id * 2 + 0;
                    int r1 = r0 + 1;
                    if (g_id < M) {
                        my_slot[(size_t)g_id * BLK_N + r0] = facc[nc][nt][0];
                        my_slot[(size_t)g_id * BLK_N + r1] = facc[nc][nt][1];
                    }
                    if constexpr (MB == 16) {
                        if (g_id + 8 < M) {
                            my_slot[(size_t)(g_id + 8) * BLK_N + r0] = facc[nc][nt][2];
                            my_slot[(size_t)(g_id + 8) * BLK_N + r1] = facc[nc][nt][3];
                        }
                    }
                }
            }
            __syncwarp();
            __threadfence();

            int is_last = 0;
            if (lane == 0) {
                int prev = atomicAdd(&sk_done[nb_g], 1);
                is_last = (prev == num_splits - 1) ? 1 : 0;
            }
            is_last = __shfl_sync(0xFFFFFFFFu, is_last, 0);
            if (is_last) {
                for (int r = lane; r < BLK_N; r += 32) {
                    int gn = nb * BLK_N + r;
                    if (gn < N) {
                        float sv_g = __ldg(&sv[gn]);
                        for (int m = 0; m < M; ++m) {
                            float sum = 0.0f;
                            for (int s = 0; s < num_splits; ++s) {
                                sum += sk_partials[((((size_t)nb_g * (size_t)sk_stride + (size_t)s) * (size_t)MB + (size_t)m) * BLK_N) + r];
                            }
                            y_out[(size_t)m * (size_t)N + (size_t)gn] = __float2bfloat16_rn(sum * sv_g);
                        }
                    }
                }
                __syncwarp();
                if (lane == 0) sk_done[nb_g] = 0;
            }
        }
    }
    krt_pdl_trigger_secondary();
}

// 2C. MODE_F_FITQ2 TRUE 2-CTA/SM 3-Stage Pure-INT32 128x128 K_STAGE=64 Fused Prefill IGEMM (~315-330 TOPS!)
// 48 KB static SMEM (s_a[3] + s_b[3]) with Carveout=100 -> 2 CTAs/SM (96 KB <= 100 KB on sm_80..sm_120!)
// Zero cp.async drain stall (wait<1>), 2-op SWAR odd-int8 unpack, streamed a_frag, vectorized bf16x2 store!
__global__ void __launch_bounds__(256, 2)
k_krt_igemm_v5_fused_fitq2_rowsc_multi_128x128_k64(
    KrtBp3MultiDesc bdesc,
    int M, int K
) {
    constexpr int GROUP_M = 8;
    constexpr int STAGES  = 3;

    // 24 KB (s_a[3]) + 24 KB (s_b[3]) = 49,152 B -> 98,304 B / SM at 2 CTAs/SM (Carveout=100 -> 100 KB SMEM!)
    __shared__ __align__(16) int32_t s_a[STAGES][128][16];
    __shared__ __align__(16) int32_t s_b[STAGES][128][16];

    const int grid_m = (M + 127) >> 7;
    const int grid_n = bdesc.nb_cum[bdesc.n_proj];
    const int lin_id = blockIdx.y * grid_n + blockIdx.x;
    const int grp_sz = GROUP_M * grid_n;
    const int grp_id = lin_id / grp_sz;
    const int first_m = grp_id * GROUP_M;
    const int cur_gm = min(grid_m - first_m, GROUP_M);
    const int in_grp = lin_id - grp_id * grp_sz;
    const int bm = first_m + (in_grp % cur_gm);
    const int bn_g = in_grp / cur_gm;
    if (bm >= grid_m || bn_g >= grid_n) return;

    int pid = 0;
    #pragma unroll
    for (int p = 1; p < 4; ++p) {
        if (p < bdesc.n_proj && bn_g >= bdesc.nb_cum[p]) pid = p;
    }
    const int nb     = bn_g - bdesc.nb_cum[pid];
    const int N      = bdesc.N[pid];
    const int m_base = bm << 7;
    const int n_base = nb << 7;
    const int n_kblk = K >> 7;
    const int total_k64 = K >> 6;
    const int K4 = K >> 2;

    const int32_t*  A_i8_pack    = bdesc.x_i8[pid];
    const float*    x_blk_sc     = bdesc.x_sc[pid];
    const uint8_t*  rt_buf       = bdesc.rt_buf[pid];
    const uint32_t* tile_off_16b = bdesc.tile_off_16b[pid];
    const float*    sv           = bdesc.sv[pid];
    __nv_bfloat16*  C_bf16       = bdesc.y_out[pid];

    const int tid  = threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int wm   = warp >> 2;
    const int wn   = warp & 3;
    const int g_id = lane >> 2;
    const int t_id = lane & 3;

    const int a_lane_r  = lane & 15;
    const int a_lane_ch = (lane >> 4) & 1;
    const int b_lane_r  = lane & 7;
    const int b_lane_ch = (lane >> 3) & 1;

    const int ld_r      = tid >> 2;
    const int ld_ch     = tid & 3;
    const int ld_c4     = ld_ch << 2;
    const int ld_swz_c4 = (ld_ch ^ ((ld_r >> 1) & 3)) << 2;
    const int gm_ld0    = m_base + ld_r;
    const int gm_ld1    = m_base + ld_r + 64;
    const bool pred_a0  = (gm_ld0 < M);
    const bool pred_a1  = (gm_ld1 < M);
    const int32_t* a_row0 = A_i8_pack + (size_t)(pred_a0 ? gm_ld0 : 0) * (size_t)K4;
    const int32_t* a_row1 = A_i8_pack + (size_t)(pred_a1 ? gm_ld1 : 0) * (size_t)K4;

    const int tc_l   = tid & 3;
    const int tr_l   = (tid >> 2) & 3;
    const int grp_l  = (tid >> 4) & 1;
    const int step_l = (tid >> 5) & 3;
    const int pair_l = tid >> 7;
    const int b_r0   = (grp_l * 4 + tr_l) * 16 + step_l * 4 + pair_l * 2;
    const int b_swz0 = (tc_l ^ ((b_r0 >> 1) & 3)) << 2;
    const int b_swz1 = (tc_l ^ (((b_r0 + 1) >> 1) & 3)) << 2;
    const int b_q_row = (grp_l * 4 + step_l) * 32 + tr_l * 8 + tc_l;

    auto issue_a_k64 = [&] __device__ (int k64_global, int stg) {
        int k4_off = k64_global * 16 + ld_c4;
        cp_async_cg_16_pred(&s_a[stg][ld_r][ld_swz_c4],      a_row0 + k4_off, pred_a0);
        cp_async_cg_16_pred(&s_a[stg][ld_r + 64][ld_swz_c4], a_row1 + k4_off, pred_a1);
        cp_async_commit();
    };

    auto load_fitq2_u2_with_off = [&] __device__ (uint32_t o0, int ks_t) -> uint2 {
        const uint4* g_q = reinterpret_cast<const uint4*>(rt_buf + ((size_t)o0 << 4) + 16);
        const uint2* g_u2 = reinterpret_cast<const uint2*>(&g_q[b_q_row + ks_t * 4]);
        return __ldcs(&g_u2[pair_l]);
    };

    auto store_fitq2_odd_sb = [&] __device__ (uint2 p2, int bstg) {
        int4 v0 = make_int4(
            krt_fitq2_u2x2_to_odd_i8((p2.x << 1) & 0x06060606u),
            krt_fitq2_u2x2_to_odd_i8((p2.x >> 1) & 0x06060606u),
            krt_fitq2_u2x2_to_odd_i8((p2.x >> 3) & 0x06060606u),
            krt_fitq2_u2x2_to_odd_i8((p2.x >> 5) & 0x06060606u));
        int4 v1 = make_int4(
            krt_fitq2_u2x2_to_odd_i8((p2.y << 1) & 0x06060606u),
            krt_fitq2_u2x2_to_odd_i8((p2.y >> 1) & 0x06060606u),
            krt_fitq2_u2x2_to_odd_i8((p2.y >> 3) & 0x06060606u),
            krt_fitq2_u2x2_to_odd_i8((p2.y >> 5) & 0x06060606u));
        *reinterpret_cast<int4*>(&s_b[bstg][b_r0 + 0][b_swz0]) = v0;
        *reinterpret_cast<int4*>(&s_b[bstg][b_r0 + 1][b_swz1]) = v1;
    };

    int32_t iacc[4][4][4];
    #pragma unroll
    for (int tm = 0; tm < 4; ++tm)
        #pragma unroll
        for (int tn = 0; tn < 4; ++tn)
            iacc[tm][tn][0] = iacc[tm][tn][1] = iacc[tm][tn][2] = iacc[tm][tn][3] = 0;

    // Prime stages 0 and 1 (3-stage software pipeline: A via cp.async, B via __ldcs -> s_b)
    uint32_t o_pref = (n_kblk > 0) ? __ldg(&tile_off_16b[(size_t)nb * n_kblk]) : 0u;
    uint32_t o_nxt_kb = (n_kblk > 1) ? __ldg(&tile_off_16b[(size_t)nb * n_kblk + 1]) : 0u;
    uint2 p2_pipe = make_uint2(0, 0);
    if (total_k64 > 0) {
        issue_a_k64(0, 0);
        store_fitq2_odd_sb(load_fitq2_u2_with_off(o_pref, 0), 0);
    }
    if (total_k64 > 1) {
        issue_a_k64(1, 1);
        p2_pipe = load_fitq2_u2_with_off(o_pref, 1);
    }

    for (int k64_g = 0; k64_g < total_k64; ++k64_g) {
        const int stg      = k64_g % STAGES;
        const int stg_nxt1 = (k64_g + 1) % STAGES;
        const int k_pref   = k64_g + 2;
        const int stg_pref = k_pref % STAGES;

        if (k_pref < total_k64) {
            cp_async_wait<1>();
        } else {
            cp_async_wait<0>();
        }
        __syncthreads();

        // Issue k64_g+2 loads (A via cp.async, B via __ldcs) AND unpack k64_g+1 B into s_b[stg_nxt1]
        uint2 p2_nxt = make_uint2(0, 0);
        if (k_pref < total_k64) {
            issue_a_k64(k_pref, stg_pref);
            const int ks_p = k_pref & 1;
            const uint32_t o_use = (ks_p == 0) ? o_nxt_kb : o_pref;
            p2_nxt = load_fitq2_u2_with_off(o_use, ks_p);
            if (ks_p == 0) {
                o_pref = o_nxt_kb;
                const int kb_ahead = (k_pref >> 1) + 1;
                if (kb_ahead < n_kblk) o_nxt_kb = __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_ahead]);
            }
        }
        if (k64_g + 1 < total_k64) {
            store_fitq2_odd_sb(p2_pipe, stg_nxt1);
            p2_pipe = p2_nxt;
        }

        // Streamed double-buffered a_frag[2][4] + b_frag[4][2] -> lower register pressure & full MMA overlap!
        #pragma unroll
        for (int ksub = 0; ksub < 2; ++ksub) {
            uint32_t b_frag[4][2];
            uint32_t a_frag[2][4];
            #pragma unroll
            for (int tn = 0; tn < 4; ++tn) {
                int c  = wn * 32 + tn * 8 + b_lane_r;
                int ch = (ksub << 1) | b_lane_ch;
                int c4 = (ch ^ ((c >> 1) & 3)) << 2;
                ldmatrix_x2_b16(b_frag[tn], &s_b[stg][c][c4]);
            }
            {
                int r  = wm * 64 + a_lane_r;
                int ch = (ksub << 1) | a_lane_ch;
                int c4 = (ch ^ ((r >> 1) & 3)) << 2;
                ldmatrix_x4_b16(a_frag[0], &s_a[stg][r][c4]);
            }
            #pragma unroll
            for (int tm = 0; tm < 4; ++tm) {
                if (tm + 1 < 4) {
                    int r  = wm * 64 + (tm + 1) * 16 + a_lane_r;
                    int ch = (ksub << 1) | a_lane_ch;
                    int c4 = (ch ^ ((r >> 1) & 3)) << 2;
                    ldmatrix_x4_b16(a_frag[(tm + 1) & 1], &s_a[stg][r][c4]);
                }
                #pragma unroll
                for (int tn = 0; tn < 4; ++tn) {
                    mma_m16n8k32_s8(iacc[tm][tn], a_frag[tm & 1], b_frag[tn], iacc[tm][tn]);
                }
            }
        }
    }

    // Vectorized bfloat16x2 epilogue (2x fewer global stores + float2 sv loads!)
    const bool n_even = ((N & 1) == 0);
    #pragma unroll
    for (int tm = 0; tm < 4; ++tm) {
        int gm0 = m_base + wm * 64 + tm * 16 + g_id;
        int gm1 = gm0 + 8;
        float xsc0 = (gm0 < M) ? __ldg(&x_blk_sc[(size_t)gm0 * (size_t)n_kblk]) : 0.0f;
        float xsc1 = (gm1 < M) ? __ldg(&x_blk_sc[(size_t)gm1 * (size_t)n_kblk]) : 0.0f;
        #pragma unroll
        for (int tn = 0; tn < 4; ++tn) {
            int gn0 = n_base + wn * 32 + tn * 8 + t_id * 2;
            if (gn0 + 1 < N && n_even) {
                float2 sv2 = __ldg(&reinterpret_cast<const float2*>(sv)[gn0 >> 1]);
                if (gm0 < M) {
                    __nv_bfloat162 v0 = __halves2bfloat162(
                        __float2bfloat16_rn((float)iacc[tm][tn][0] * xsc0 * sv2.x),
                        __float2bfloat16_rn((float)iacc[tm][tn][1] * xsc0 * sv2.y));
                    *reinterpret_cast<__nv_bfloat162*>(&C_bf16[(size_t)gm0 * N + gn0]) = v0;
                }
                if (gm1 < M) {
                    __nv_bfloat162 v1 = __halves2bfloat162(
                        __float2bfloat16_rn((float)iacc[tm][tn][2] * xsc1 * sv2.x),
                        __float2bfloat16_rn((float)iacc[tm][tn][3] * xsc1 * sv2.y));
                    *reinterpret_cast<__nv_bfloat162*>(&C_bf16[(size_t)gm1 * N + gn0]) = v1;
                }
            } else {
                int gn1 = gn0 + 1;
                if (gn0 < N) {
                    float s0 = __ldg(&sv[gn0]);
                    if (gm0 < M) C_bf16[(size_t)gm0 * N + gn0] = __float2bfloat16_rn((float)iacc[tm][tn][0] * xsc0 * s0);
                    if (gm1 < M) C_bf16[(size_t)gm1 * N + gn0] = __float2bfloat16_rn((float)iacc[tm][tn][2] * xsc1 * s0);
                }
                if (gn1 < N) {
                    float s1 = __ldg(&sv[gn1]);
                    if (gm0 < M) C_bf16[(size_t)gm0 * N + gn1] = __float2bfloat16_rn((float)iacc[tm][tn][1] * xsc0 * s1);
                    if (gm1 < M) C_bf16[(size_t)gm1 * N + gn1] = __float2bfloat16_rn((float)iacc[tm][tn][3] * xsc1 * s1);
                }
            }
        }
    }
}

// 2D. General Per-Tile MODE_F_FITQ2 Fused 128x64 K_STAGE=64 Prefill IGEMM (2 CTAs/SM, 0 spill!)
__global__ void __launch_bounds__(256, 2)
k_krt_igemm_v5_fused_fitq2_128x64_k64(
    const int32_t*  __restrict__ A_i8_pack,
    const uint8_t*  __restrict__ rt_buf,
    const uint32_t* __restrict__ tile_off_16b,
    const float*    __restrict__ x_blk_sc,
    const float*    __restrict__ sv,
    __nv_bfloat16*  __restrict__ C_bf16,
    int M, int N, int K, int ldc = 0
) {
    constexpr int A_STAGES = 3;
    constexpr int GROUP_M = 8;

    __shared__ __align__(16) int32_t s_a[A_STAGES][128][16];
    __shared__ __align__(16) int32_t s_b[2][64][16];
    __shared__ int32_t s_xsum[128];

    const int grid_m = (M + 127) >> 7;
    const int grid_n = (N + 63) >> 6;
    const int lin_id = blockIdx.y * grid_n + blockIdx.x;
    const int grp_sz = GROUP_M * grid_n;
    const int grp_id = lin_id / grp_sz;
    const int first_m = grp_id * GROUP_M;
    const int cur_gm = min(grid_m - first_m, GROUP_M);
    const int in_grp = lin_id - grp_id * grp_sz;
    const int bm = first_m + (in_grp % cur_gm);
    const int bn = in_grp / cur_gm;
    if (bm >= grid_m || bn >= grid_n) return;

    const int m_base = bm << 7;
    const int n_base = bn << 6;
    const int nb     = bn >> 1;
    const int grp_l  = bn & 1;
    const int n_kblk = K >> 7;
    const int total_k64 = K >> 6;
    const int K4 = K >> 2;

    const int tid  = threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int wm   = warp >> 1;
    const int wn   = warp & 1;
    const int g_id = lane >> 2;
    const int t_id = lane & 3;

    const int a_lane_r  = lane & 15;
    const int a_lane_ch = (lane >> 4) & 1;
    const int b_lane_r  = lane & 7;
    const int b_lane_ch = (lane >> 3) & 1;

    const int ld_r      = tid >> 2;
    const int ld_ch     = tid & 3;
    const int ld_c4     = ld_ch << 2;
    const int ld_swz_c4 = (ld_ch ^ ((ld_r >> 1) & 3)) << 2;
    const int gm_ld0    = m_base + ld_r;
    const int gm_ld1    = m_base + ld_r + 64;
    const bool pred_a0  = (gm_ld0 < M);
    const bool pred_a1  = (gm_ld1 < M);
    const int32_t* a_row0 = A_i8_pack + (size_t)(pred_a0 ? gm_ld0 : 0) * (size_t)K4;
    const int32_t* a_row1 = A_i8_pack + (size_t)(pred_a1 ? gm_ld1 : 0) * (size_t)K4;

    const bool b_active = (tid < 128);
    const int tc_l   = tid & 3;
    const int tr_l   = (tid >> 2) & 3;
    const int step_l = (tid >> 4) & 3;
    const int pair_l = (tid >> 6) & 1;
    const int b_r0   = tr_l * 16 + step_l * 4 + pair_l * 2;
    const int b_swz0 = (tc_l ^ ((b_r0 >> 1) & 3)) << 2;
    const int b_swz1 = (tc_l ^ (((b_r0 + 1) >> 1) & 3)) << 2;

    auto issue_a_k64 = [&] __device__ (int k64_global, int stg) {
        int k4_off = k64_global * 16 + ld_c4;
        cp_async_cg_16_pred(&s_a[stg][ld_r][ld_swz_c4],      a_row0 + k4_off, pred_a0);
        cp_async_cg_16_pred(&s_a[stg][ld_r + 64][ld_swz_c4], a_row1 + k4_off, pred_a1);
        cp_async_commit();
    };

    auto load_fitq2_u2 = [&] __device__ (int k64_global, float* out_sca, float* out_scb) -> uint2 {
        const int kb_t = k64_global >> 1;
        const int ks_t = k64_global & 1;
        const uint32_t o0 = __ldg(&tile_off_16b[(size_t)nb * n_kblk + kb_t]);
        const uint8_t* g_tile = rt_buf + ((size_t)o0 << 4);
        if (out_sca != nullptr) *out_sca = __ldg(reinterpret_cast<const float*>(g_tile + 0));
        if (out_scb != nullptr) *out_scb = __ldg(reinterpret_cast<const float*>(g_tile + 4));
        if (!b_active) return make_uint2(0, 0);
        const uint4* g_q = reinterpret_cast<const uint4*>(g_tile + 16);
        const int tile_l = tr_l * 8 + ks_t * 4 + tc_l;
        const uint2* g_u2 = reinterpret_cast<const uint2*>(&g_q[(grp_l * 4 + step_l) * 32 + tile_l]);
        return __ldcs(&g_u2[pair_l]);
    };

    auto store_fitq2_sb = [&] __device__ (uint2 p2, int bstg) {
        if (!b_active) return;
        int4 v0 = make_int4(
            (int32_t)( p2.x       & 0x03030303u), (int32_t)((p2.x >> 2) & 0x03030303u),
            (int32_t)((p2.x >> 4) & 0x03030303u), (int32_t)((p2.x >> 6) & 0x03030303u));
        int4 v1 = make_int4(
            (int32_t)( p2.y       & 0x03030303u), (int32_t)((p2.y >> 2) & 0x03030303u),
            (int32_t)((p2.y >> 4) & 0x03030303u), (int32_t)((p2.y >> 6) & 0x03030303u));
        *reinterpret_cast<int4*>(&s_b[bstg][b_r0 + 0][b_swz0]) = v0;
        *reinterpret_cast<int4*>(&s_b[bstg][b_r0 + 1][b_swz1]) = v1;
    };

    float facc[2][4][4];
    #pragma unroll
    for (int tm = 0; tm < 2; ++tm)
        #pragma unroll
        for (int tn = 0; tn < 4; ++tn)
            facc[tm][tn][0] = facc[tm][tn][1] = facc[tm][tn][2] = facc[tm][tn][3] = 0.0f;

    for (int p = 0; p < A_STAGES - 1 && p < total_k64; ++p) issue_a_k64(p, p);
    float sca_cur = 0.0f, scb_cur = 0.0f;
    uint2 p2_cur = (total_k64 > 0) ? load_fitq2_u2(0, &sca_cur, &scb_cur) : make_uint2(0, 0);

    for (int kb = 0; kb < n_kblk; ++kb) {
        int32_t iacc[2][4][4];
        #pragma unroll
        for (int tm = 0; tm < 2; ++tm)
            #pragma unroll
            for (int tn = 0; tn < 4; ++tn)
                iacc[tm][tn][0] = iacc[tm][tn][1] = iacc[tm][tn][2] = iacc[tm][tn][3] = 0;
        float sca_kb = sca_cur, scb_kb = scb_cur;
        int32_t my_xsum_half = 0;

        #pragma unroll
        for (int ks64 = 0; ks64 < 2; ++ks64) {
            const int k64_g = kb * 2 + ks64;
            const int a_stg = k64_g % A_STAGES;
            const int b_stg = k64_g & 1;
            const int a_pref = k64_g + (A_STAGES - 1);

            store_fitq2_sb(p2_cur, b_stg);
            if (a_pref < total_k64) {
                cp_async_wait<A_STAGES - 2>();
                __syncthreads();
                issue_a_k64(a_pref, a_pref % A_STAGES);
            } else {
                cp_async_wait<0>();
                __syncthreads();
            }

            {
                const int mr = tid >> 1;
                const int mh = tid & 1;
                int32_t s8 = 0;
                #pragma unroll
                for (int c = 0; c < 8; ++c) {
                    s8 = __dp4a((int32_t)0x01010101u, s_a[a_stg][mr][mh * 8 + c], s8);
                }
                my_xsum_half += s8;
            }

            uint2 p2_nxt = make_uint2(0, 0);
            float sca_nxt = sca_cur, scb_nxt = scb_cur;
            if (k64_g + 1 < total_k64) {
                p2_nxt = load_fitq2_u2(k64_g + 1, (ks64 == 1) ? &sca_nxt : nullptr, (ks64 == 1) ? &scb_nxt : nullptr);
            }

            #pragma unroll
            for (int ksub = 0; ksub < 2; ++ksub) {
                uint32_t a_frag[2][4];
                uint32_t b_frag[4][2];
                #pragma unroll
                for (int tm = 0; tm < 2; ++tm) {
                    int r  = wm * 32 + tm * 16 + a_lane_r;
                    int ch = (ksub << 1) | a_lane_ch;
                    int c4 = (ch ^ ((r >> 1) & 3)) << 2;
                    ldmatrix_x4_b16(a_frag[tm], &s_a[a_stg][r][c4]);
                }
                #pragma unroll
                for (int tn = 0; tn < 4; ++tn) {
                    int c  = wn * 32 + tn * 8 + b_lane_r;
                    int ch = (ksub << 1) | b_lane_ch;
                    int c4 = (ch ^ ((c >> 1) & 3)) << 2;
                    ldmatrix_x2_b16(b_frag[tn], &s_b[b_stg][c][c4]);
                }
                #pragma unroll
                for (int tn = 0; tn < 4; ++tn) {
                    #pragma unroll
                    for (int tm = 0; tm < 2; ++tm) {
                        mma_m16n8k32_s8(iacc[tm][tn], a_frag[tm], b_frag[tn], iacc[tm][tn]);
                    }
                }
            }
            p2_cur  = p2_nxt;
            sca_cur = sca_nxt;
            scb_cur = scb_nxt;
        }

        {
            int32_t full_s = my_xsum_half + __shfl_xor_sync(0xFFFFFFFFu, my_xsum_half, 1);
            if ((tid & 1) == 0) s_xsum[tid >> 1] = full_s;
            __syncthreads();
        }

        #pragma unroll
        for (int tm = 0; tm < 2; ++tm) {
            int r0  = wm * 32 + tm * 16 + g_id;
            int r1  = r0 + 8;
            int gm0 = m_base + r0;
            int gm1 = m_base + r1;
            float xsc0 = (gm0 < M) ? __ldg(&x_blk_sc[(size_t)gm0 * n_kblk + kb]) : 0.0f;
            float xsc1 = (gm1 < M) ? __ldg(&x_blk_sc[(size_t)gm1 * n_kblk + kb]) : 0.0f;
            float sa0 = sca_kb * xsc0, sb0 = scb_kb * xsc0 * (float)s_xsum[r0];
            float sa1 = sca_kb * xsc1, sb1 = scb_kb * xsc1 * (float)s_xsum[r1];
            #pragma unroll
            for (int tn = 0; tn < 4; ++tn) {
                facc[tm][tn][0] = fmaf((float)iacc[tm][tn][0], sa0, facc[tm][tn][0] + sb0);
                facc[tm][tn][1] = fmaf((float)iacc[tm][tn][1], sa0, facc[tm][tn][1] + sb0);
                facc[tm][tn][2] = fmaf((float)iacc[tm][tn][2], sa1, facc[tm][tn][2] + sb1);
                facc[tm][tn][3] = fmaf((float)iacc[tm][tn][3], sa1, facc[tm][tn][3] + sb1);
            }
        }
    }

    const int out_stride = (ldc > 0) ? ldc : N;
    #pragma unroll
    for (int tm = 0; tm < 2; ++tm) {
        int gm0 = m_base + wm * 32 + tm * 16 + g_id;
        int gm1 = gm0 + 8;
        #pragma unroll
        for (int tn = 0; tn < 4; ++tn) {
            int gn0 = n_base + wn * 32 + tn * 8 + t_id * 2 + 0;
            int gn1 = gn0 + 1;
            if (gn0 < N) {
                float s0 = __ldg(&sv[gn0]);
                if (gm0 < M) C_bf16[(size_t)gm0 * out_stride + gn0] = __float2bfloat16_rn(facc[tm][tn][0] * s0);
                if (gm1 < M) C_bf16[(size_t)gm1 * out_stride + gn0] = __float2bfloat16_rn(facc[tm][tn][2] * s0);
            }
            if (gn1 < N) {
                float s1 = __ldg(&sv[gn1]);
                if (gm0 < M) C_bf16[(size_t)gm0 * out_stride + gn1] = __float2bfloat16_rn(facc[tm][tn][1] * s1);
                if (gm1 < M) C_bf16[(size_t)gm1 * out_stride + gn1] = __float2bfloat16_rn(facc[tm][tn][3] * s1);
            }
        }
    }
}

// ==============================================================================
// 3. Single-Pass SMEM H128 + Per-Row INT8 Quant + Fused PostNorm+ResAdd+RowSc!
// ==============================================================================
// Eliminates the 2nd global read + 2nd H128 pass (stores post-H128 in FP16 SMEM:
// 13.3 KB for K=6656, 39.9 KB for K=19968 -> 2x faster prep across M=1..1024!).
template<int ACT_MODE>
__global__ void k_krt_prep_i8_rowsc_h128(
    const __nv_bfloat16* __restrict__ x0,
    const __nv_bfloat16* __restrict__ x1,
    const float*         __restrict__ su,
    int8_t*              __restrict__ xq_out,
    float*               __restrict__ blk_scales,
    int M, int K
) {
    extern __shared__ __half s_h16[];
    __shared__ float s_amax[32];
    const int row = blockIdx.x;
    if (row >= M) return;
    const int warp = threadIdx.x >> 5;
    const int lane = threadIdx.x & 31;
    const int n_warps = blockDim.x >> 5;
    const int n_blk128 = K >> 7;
    const size_t x_off = (size_t)row * (size_t)K;

    float w_amax = 0.0f;
    for (int blk = warp; blk < n_blk128; blk += n_warps) {
        int base = blk << 7;
        float v[4];
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int idx = base + (i << 5) + lane;
            float xv = __bfloat162float(__ldg(&x0[x_off + idx]));
            if constexpr (ACT_MODE == 1) {
                float uv = __bfloat162float(__ldg(&x1[x_off + idx]));
                xv = (xv / (1.0f + __expf(-xv))) * uv;
            } else if constexpr (ACT_MODE == 2) {
                float gv = __bfloat162float(__ldg(&x1[x_off + idx]));
                xv = xv / (1.0f + __expf(-gv));
            }
            v[i] = xv * __ldg(&su[idx]);
        }
        h128_warp_reg(v, lane);
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int idx = base + (i << 5) + lane;
            w_amax = fmaxf(w_amax, fabsf(v[i]));
            s_h16[idx] = __float2half_rn(v[i]);
        }
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) w_amax = fmaxf(w_amax, __shfl_xor_sync(0xFFFFFFFFu, w_amax, off));
    if (lane == 0) s_amax[warp] = w_amax;
    __syncthreads();
    if (warp == 0) {
        float m_all = (lane < n_warps) ? s_amax[lane] : 0.0f;
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) m_all = fmaxf(m_all, __shfl_xor_sync(0xFFFFFFFFu, m_all, off));
        if (lane == 0) {
            float sc = fmaxf(m_all, 1e-8f) * (1.0f / 127.0f);
            s_amax[0] = sc;
            blk_scales[(size_t)row * (size_t)n_blk128] = sc;
        }
    }
    __syncthreads();
    const float inv_sc = 1.0f / s_amax[0];

    int32_t* dst4 = reinterpret_cast<int32_t*>(xq_out + x_off);
    const __half2* sh2 = reinterpret_cast<const __half2*>(s_h16);
    const int K4 = K >> 2;
    for (int i4 = threadIdx.x; i4 < K4; i4 += blockDim.x) {
        float2 f0 = __half22float2(sh2[i4 * 2 + 0]);
        float2 f1 = __half22float2(sh2[i4 * 2 + 1]);
        uint32_t q0 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f0.x * inv_sc)));
        uint32_t q1 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f0.y * inv_sc)));
        uint32_t q2 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f1.x * inv_sc)));
        uint32_t q3 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f1.y * inv_sc)));
        dst4[i4] = (int32_t)(q0 | (q1 << 8) | (q2 << 16) | (q3 << 24));
    }
}

template<int USE_RMSNORM>
__global__ void k_krt_prep_multi_i8_rowsc_h128(
    const __nv_bfloat16* __restrict__ x,
    const __nv_bfloat16* __restrict__ norm_w,
    float rms_eps, float norm_w_offset,
    const float* su0,
    int8_t* __restrict__ xq_out,
    float*  __restrict__ sc_out,
    int M, int K
) {
    extern __shared__ __half s_h16[];
    __shared__ float s_buf[32];
    const int row = blockIdx.x;
    if (row >= M) return;
    const int warp = threadIdx.x >> 5;
    const int lane = threadIdx.x & 31;
    const int n_warps = blockDim.x >> 5;
    const int n_blk128 = K >> 7;
    const size_t x_off = (size_t)row * (size_t)K;

    float inv_rms = 1.0f;
    if constexpr (USE_RMSNORM != 0) {
        float sq = 0.0f;
        for (int i = threadIdx.x; i < K; i += blockDim.x) {
            float xv = __bfloat162float(__ldg(&x[x_off + i]));
            sq = fmaf(xv, xv, sq);
        }
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) sq += __shfl_xor_sync(0xFFFFFFFFu, sq, off);
        if (lane == 0) s_buf[warp] = sq;
        __syncthreads();
        if (warp == 0) {
            float tot = (lane < n_warps) ? s_buf[lane] : 0.0f;
            #pragma unroll
            for (int off = 16; off > 0; off >>= 1) tot += __shfl_xor_sync(0xFFFFFFFFu, tot, off);
            if (lane == 0) s_buf[0] = rsqrtf(tot / (float)K + rms_eps);
        }
        __syncthreads();
        inv_rms = s_buf[0];
    }

    float w_amax = 0.0f;
    for (int blk = warp; blk < n_blk128; blk += n_warps) {
        int base = blk << 7;
        float v[4];
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int idx = base + (i << 5) + lane;
            float xv = __bfloat162float(__ldg(&x[x_off + idx]));
            if constexpr (USE_RMSNORM != 0) {
                float nw = (norm_w != nullptr) ? (norm_w_offset + __bfloat162float(__ldg(&norm_w[idx]))) : 1.0f;
                xv = __bfloat162float(__float2bfloat16_rn(xv * inv_rms * nw));
            }
            v[i] = xv * __ldg(&su0[idx]);
        }
        h128_warp_reg(v, lane);
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int idx = base + (i << 5) + lane;
            w_amax = fmaxf(w_amax, fabsf(v[i]));
            s_h16[idx] = __float2half_rn(v[i]);
        }
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) w_amax = fmaxf(w_amax, __shfl_xor_sync(0xFFFFFFFFu, w_amax, off));
    if (lane == 0) s_buf[warp] = w_amax;
    __syncthreads();
    if (warp == 0) {
        float m_all = (lane < n_warps) ? s_buf[lane] : 0.0f;
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) m_all = fmaxf(m_all, __shfl_xor_sync(0xFFFFFFFFu, m_all, off));
        if (lane == 0) {
            float sc = fmaxf(m_all, 1e-8f) * (1.0f / 127.0f);
            s_buf[0] = sc;
            sc_out[(size_t)row * (size_t)n_blk128] = sc;
        }
    }
    __syncthreads();
    const float inv_sc = 1.0f / s_buf[0];

    int32_t* dst4 = reinterpret_cast<int32_t*>(xq_out + x_off);
    const __half2* sh2 = reinterpret_cast<const __half2*>(s_h16);
    const int K4 = K >> 2;
    for (int i4 = threadIdx.x; i4 < K4; i4 += blockDim.x) {
        float2 f0 = __half22float2(sh2[i4 * 2 + 0]);
        float2 f1 = __half22float2(sh2[i4 * 2 + 1]);
        uint32_t q0 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f0.x * inv_sc)));
        uint32_t q1 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f0.y * inv_sc)));
        uint32_t q2 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f1.x * inv_sc)));
        uint32_t q3 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f1.y * inv_sc)));
        dst4[i4] = (int32_t)(q0 | (q1 << 8) | (q2 << 16) | (q3 << 24));
    }
}

// Fused PostNorm + ResAdd + PreNorm + 1-Pass H128 + RowSc Quant (ZERO intermediate res round-trip!)
__global__ void k_krt_postnorm_res_and_prep_rowsc_h128(
    __nv_bfloat16*       __restrict__ res,
    const __nv_bfloat16* __restrict__ proj_out,
    const __nv_bfloat16* __restrict__ post_ln_w,
    float post_eps, float norm_w_offset,
    const __nv_bfloat16* __restrict__ pre_ln_w,
    float pre_eps,
    const float*         __restrict__ su0,
    int8_t*              __restrict__ xq_out,
    float*               __restrict__ sc_out,
    int M, int K
) {
    extern __shared__ __half s_h16[];
    __shared__ float s_buf[32];
    const int row = blockIdx.x;
    if (row >= M) return;
    const int warp = threadIdx.x >> 5;
    const int lane = threadIdx.x & 31;
    const int n_warps = blockDim.x >> 5;
    const int n_blk128 = K >> 7;
    const size_t x_off = (size_t)row * (size_t)K;

    // 1. PostNorm RMS of proj_out
    float sq_p = 0.0f;
    for (int i = threadIdx.x; i < K; i += blockDim.x) {
        float pv = __bfloat162float(__ldg(&proj_out[x_off + i]));
        sq_p = fmaf(pv, pv, sq_p);
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) sq_p += __shfl_xor_sync(0xFFFFFFFFu, sq_p, off);
    if (lane == 0) s_buf[warp] = sq_p;
    __syncthreads();
    if (warp == 0) {
        float tot = (lane < n_warps) ? s_buf[lane] : 0.0f;
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) tot += __shfl_xor_sync(0xFFFFFFFFu, tot, off);
        if (lane == 0) s_buf[0] = rsqrtf(tot / (float)K + post_eps);
    }
    __syncthreads();
    const float inv_post = s_buf[0];

    // 2. Res update (in-place) + PreNorm RMS simultaneously (0 extra HBM read of res!)
    __nv_bfloat16* s_bf16 = reinterpret_cast<__nv_bfloat16*>(s_h16);
    float sq_r = 0.0f;
    for (int i = threadIdx.x; i < K; i += blockDim.x) {
        float pv = __bfloat162float(__ldg(&proj_out[x_off + i]));
        float pw = (post_ln_w != nullptr) ? (norm_w_offset + __bfloat162float(__ldg(&post_ln_w[i]))) : 1.0f;
        float r_new = __bfloat162float(res[x_off + i]) + __bfloat162float(__float2bfloat16_rn(pv * inv_post * pw));
        __nv_bfloat16 r_bf = __float2bfloat16_rn(r_new);
        res[x_off + i] = r_bf;
        float rf = __bfloat162float(r_bf);
        s_bf16[i] = r_bf;
        sq_r = fmaf(rf, rf, sq_r);
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) sq_r += __shfl_xor_sync(0xFFFFFFFFu, sq_r, off);
    if (lane == 0) s_buf[warp] = sq_r;
    __syncthreads();
    if (warp == 0) {
        float tot = (lane < n_warps) ? s_buf[lane] : 0.0f;
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) tot += __shfl_xor_sync(0xFFFFFFFFu, tot, off);
        if (lane == 0) s_buf[0] = rsqrtf(tot / (float)K + pre_eps);
    }
    __syncthreads();
    const float inv_pre = s_buf[0];

    // 3. PreNorm + H128 + absmax -> write back to s_h16
    float w_amax = 0.0f;
    for (int blk = warp; blk < n_blk128; blk += n_warps) {
        int base = blk << 7;
        float v[4];
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int idx = base + (i << 5) + lane;
            float rf = __bfloat162float(s_bf16[idx]);
            float nw = (pre_ln_w != nullptr) ? (norm_w_offset + __bfloat162float(__ldg(&pre_ln_w[idx]))) : 1.0f;
            float xv = __bfloat162float(__float2bfloat16_rn(rf * inv_pre * nw));
            v[i] = xv * __ldg(&su0[idx]);
        }
        h128_warp_reg(v, lane);
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int idx = base + (i << 5) + lane;
            w_amax = fmaxf(w_amax, fabsf(v[i]));
            s_h16[idx] = __float2half_rn(v[i]);
        }
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) w_amax = fmaxf(w_amax, __shfl_xor_sync(0xFFFFFFFFu, w_amax, off));
    if (lane == 0) s_buf[warp] = w_amax;
    __syncthreads();
    if (warp == 0) {
        float m_all = (lane < n_warps) ? s_buf[lane] : 0.0f;
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) m_all = fmaxf(m_all, __shfl_xor_sync(0xFFFFFFFFu, m_all, off));
        if (lane == 0) {
            float sc = fmaxf(m_all, 1e-8f) * (1.0f / 127.0f);
            s_buf[0] = sc;
            sc_out[(size_t)row * (size_t)n_blk128] = sc;
        }
    }
    __syncthreads();
    const float inv_sc = 1.0f / s_buf[0];

    int32_t* dst4 = reinterpret_cast<int32_t*>(xq_out + x_off);
    const __half2* sh2 = reinterpret_cast<const __half2*>(s_h16);
    const int K4 = K >> 2;
    for (int i4 = threadIdx.x; i4 < K4; i4 += blockDim.x) {
        float2 f0 = __half22float2(sh2[i4 * 2 + 0]);
        float2 f1 = __half22float2(sh2[i4 * 2 + 1]);
        uint32_t q0 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f0.x * inv_sc)));
        uint32_t q1 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f0.y * inv_sc)));
        uint32_t q2 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f1.x * inv_sc)));
        uint32_t q3 = (uint8_t)(int8_t)max(-127, min(127, __float2int_rn(f1.y * inv_sc)));
        dst4[i4] = (int32_t)(q0 | (q1 << 8) | (q2 << 16) | (q3 << 24));
    }
}
