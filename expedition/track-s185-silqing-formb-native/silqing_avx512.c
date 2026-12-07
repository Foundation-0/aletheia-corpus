/*
 * Silqing (Track S185 / EXP-Q83): Bare-Metal C11 Intel i9-11900H AVX-512 Cold-Expert Kernel.
 *
 * Implements:
 *   - Exact A_16 Block-H4 3.125 bpw (50 B / 128 w: 48 B 3-bit bit-planed + 2 B FP16 scale)
 *     and 4.500 bpw (18 B / 32 w: 16 B uint4 nibbles + 2 B FP16 scale) unpack + GEMV
 *   - Vectorized [16, 11, 4] Extended Hamming SECDED syndrome verification & SEC repair / DED trap
 *   - 22-bit radix-128 3-limb (dpbusd22) activation quantizer matching CUDA sm_86 dp4a22 bit-for-bit
 *   - 0-ULP canonical 128-lane binary tree reduction matching CUDA tree_reduce_canonical128_sm86
 *   - Exact scalar FP64 & scalar C11 reference engines + SoftcappedSwiGLU(4.0, 25.0)
 *   - Deterministic row-partitioned pthread cold-expert pool (B < B* = 2 for L0..19, B < 3 for L20..23)
 *
 * Compile standalone test:
 *   gcc -O3 -march=native -mavx512f -mavx512bw -mavx512dq -std=c11 -Wall -Wextra -Werror -pthread \
 *       silqing_avx512.c -lm -o /tmp/s185_build/silqing_avx512_test
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#define _GNU_SOURCE
#include <immintrin.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SILQ_HIDDEN_SIZE    2304
#define SILQ_MOE_INTER      1152
#define SILQ_N_GRP32_MAX    (SILQ_HIDDEN_SIZE / 32)   /* 72 */
#define SILQ_N_GRP128_MAX   (SILQ_HIDDEN_SIZE / 128)  /* 18 */
#define SILQ_N_PHYS_CORES   8

typedef struct {
    int8_t  x_hi[SILQ_HIDDEN_SIZE];
    int8_t  x_md[SILQ_HIDDEN_SIZE];
    int8_t  x_lo[SILQ_HIDDEN_SIZE];
    float   x_sc[SILQ_N_GRP32_MAX];
    int32_t x_sumq[SILQ_N_GRP32_MAX];
    int     in_dim;
} SilqingActQ22;

typedef struct {
    uint32_t sec_repaired;
    uint32_t ded_trapped;
    int      safe_halt;
} SilqingSecdedStats;

static inline float silq_fp16_to_f32(uint16_t h) {
    const uint32_t sign = ((uint32_t)h & 0x8000u) << 16;
    const uint32_t exp  = (h >> 10) & 0x1Fu;
    uint32_t mant = h & 0x03FFu;
    uint32_t u = 0u;
    if (exp == 0u) {
        if (mant == 0u) {
            u = sign;
        } else {
            int32_t e = -14;
            while ((mant & 0x0400u) == 0u) { mant <<= 1u; --e; }
            mant &= 0x03FFu;
            u = sign | ((uint32_t)(e + 127) << 23) | (mant << 13);
        }
    } else if (exp == 31u) {
        u = sign | 0x7F800000u | (mant << 13);
    } else {
        u = sign | ((exp + 112u) << 23) | (mant << 13);
    }
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline uint16_t silq_f32_to_fp16(float value) {
    uint32_t bits = 0u;
    memcpy(&bits, &value, sizeof(bits));
    const uint32_t sign = (bits >> 16) & 0x8000u;
    uint32_t mant = bits & 0x007FFFFFu;
    const int32_t exp = (int32_t)((bits >> 23) & 0xFFu);
    if (exp == 255) {
        return (uint16_t)(sign | (mant != 0u ? (0x7E00u | (mant >> 13)) : 0x7C00u));
    }
    int32_t ne = exp - 127 + 15;
    if (ne >= 31) return (uint16_t)(sign | 0x7C00u);
    if (ne <= 0) {
        if (ne < -10) return (uint16_t)sign;
        mant |= 0x00800000u;
        const uint32_t sh = (uint32_t)(14 - ne);
        uint32_t hm = mant >> sh;
        const uint32_t rem = mant & ((1u << sh) - 1u);
        const uint32_t mid = 1u << (sh - 1u);
        if (rem > mid || (rem == mid && (hm & 1u))) ++hm;
        return (uint16_t)(sign | hm);
    }
    uint32_t hm = mant >> 13;
    const uint32_t rem = mant & 0x1FFFu;
    if (rem > 0x1000u || (rem == 0x1000u && (hm & 1u))) {
        ++hm;
        if (hm == 0x0400u) {
            hm = 0u;
            ++ne;
            if (ne >= 31) return (uint16_t)(sign | 0x7C00u);
        }
    }
    return (uint16_t)(sign | ((uint32_t)ne << 10) | hm);
}

static inline uint32_t silq_secded_syn_u16(uint16_t odd16) {
    const uint32_t x = (uint32_t)odd16;
    const uint32_t p0 = (uint32_t)__builtin_popcount(x & 0xFFFFu) & 1u;
    const uint32_t s0 = (uint32_t)__builtin_popcount(x & 0xAAAAu) & 1u;
    const uint32_t s1 = (uint32_t)__builtin_popcount(x & 0xCCCCu) & 1u;
    const uint32_t s2 = (uint32_t)__builtin_popcount(x & 0xF0F0u) & 1u;
    const uint32_t s3 = (uint32_t)__builtin_popcount(x & 0xFF00u) & 1u;
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4);
}

static inline uint32_t silq_secded_syn_w64(uint64_t w64) {
    const uint32_t w0 = (uint32_t)w64;
    const uint32_t w1 = (uint32_t)(w64 >> 32);
    const uint32_t px = (w0 ^ w1) & 0x11111111u;
    const uint32_t p0 = (uint32_t)__builtin_popcount(px) & 1u;
    const uint32_t s0 = (uint32_t)__builtin_popcount(px & 0x10101010u) & 1u;
    const uint32_t s1 = (uint32_t)__builtin_popcount(px & 0x11001100u) & 1u;
    const uint32_t s2 = (uint32_t)__builtin_popcount(px & 0x11110000u) & 1u;
    const uint32_t s3 = (uint32_t)__builtin_popcount(w1 & 0x11111111u) & 1u;
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4);
}

/* Canonical 128-lane binary tree reduction matching CUDA tree_reduce_128_sm86 to 0-ULP! */
float silqing_canonical_tree_reduce_128_c(const float* xs) {
    float warps[4];
    for (int w = 0; w < 4; ++w) {
        float lane[32];
        for (int i = 0; i < 32; ++i) lane[i] = xs[w * 32 + i];
        for (int stride = 1; stride <= 16; stride <<= 1) {
            float nxt[32];
            for (int i = 0; i < 32; ++i) nxt[i] = lane[i] + lane[i ^ stride];
            for (int i = 0; i < 32; ++i) lane[i] = nxt[i];
        }
        warps[w] = lane[0];
    }
    return (warps[0] + warps[1]) + (warps[2] + warps[3]);
}

/* Exact H_4 + 22-bit radix-128 3-limb activation quantizer matching GPU warp_quant22_smem_write */
void silqing_quant_act22_h4_c(const float* x, int in_dim, SilqingActQ22* out) {
    out->in_dim = in_dim;
    const int n_grp32 = in_dim >> 5;
    for (int g = 0; g < n_grp32; ++g) {
        float h4x[32];
        float amax = 0.0f;
        const float* xg = x + g * 32;
        for (int b = 0; b < 32; b += 4) {
            const float a0 = xg[b + 0], a1 = xg[b + 1], a2 = xg[b + 2], a3 = xg[b + 3];
            const float s01 = a0 + a1, d01 = a0 - a1, s23 = a2 + a3, d23 = a2 - a3;
            const float t0 = 0.5f * (s01 + s23);
            const float t1 = 0.5f * (d01 + d23);
            const float t2 = 0.5f * (s01 - s23);
            const float t3 = 0.5f * (d01 - d23);
            h4x[b + 0] = t0; h4x[b + 1] = t1; h4x[b + 2] = t2; h4x[b + 3] = t3;
            const float m0 = fabsf(t0), m1 = fabsf(t1), m2 = fabsf(t2), m3 = fabsf(t3);
            if (m0 > amax) amax = m0;
            if (m1 > amax) amax = m1;
            if (m2 > amax) amax = m2;
            if (m3 > amax) amax = m3;
        }
        const float sc = fmaxf(amax / 2064384.0f, 1.0e-12f);
        out->x_sc[g] = sc;
        int32_t qsum = 0;
        for (int k = 0; k < 32; ++k) {
            const int32_t q = (int32_t)lrintf(h4x[k] / sc);
            const int32_t q_hi = (q >= 0) ? ((q + 8192) >> 14) : -((-q + 8192) >> 14);
            const int32_t r1 = q - (q_hi * 16384);
            const int32_t q_md = (r1 >= 0) ? ((r1 + 64) >> 7) : -((-r1 + 64) >> 7);
            const int32_t q_lo = r1 - (q_md * 128);
            const int idx = g * 32 + k;
            out->x_hi[idx] = (int8_t)q_hi;
            out->x_md[idx] = (int8_t)q_md;
            out->x_lo[idx] = (int8_t)q_lo;
            qsum += q;
        }
        out->x_sumq[g] = qsum;
    }
}

static inline void silq_heal_p0_128(
    uint8_t p0[16],
    SilqingSecdedStats* stats
) {
    for (int b = 0; b < 8; ++b) {
        uint16_t w16 = 0u;
        memcpy(&w16, p0 + b * 2, sizeof(w16));
        const uint32_t syn = silq_secded_syn_u16(w16);
        if (syn != 0u) {
            if ((syn & 1u) != 0u) {
                const uint32_t pos = (syn >> 1) & 15u;
                w16 ^= (uint16_t)(1u << pos);
                memcpy(p0 + b * 2, &w16, sizeof(w16));
                if (stats) stats->sec_repaired += 1u;
            } else {
                if (stats) {
                    stats->ded_trapped += 1u;
                    stats->safe_halt = 1;
                }
            }
        }
    }
}

static inline void silq_heal_w64_pair(
    uint64_t w64[2],
    SilqingSecdedStats* stats
) {
    for (int b = 0; b < 2; ++b) {
        const uint32_t syn = silq_secded_syn_w64(w64[b]);
        if (syn != 0u) {
            if ((syn & 1u) != 0u) {
                const uint32_t pos = (syn >> 1) & 15u;
                w64[b] ^= (1ULL << (pos * 4u));
                if (stats) stats->sec_repaired += 1u;
            } else {
                if (stats) {
                    stats->ded_trapped += 1u;
                    stats->safe_halt = 1;
                }
            }
        }
    }
}

static inline int32_t silq_hsum_epi32_256(__m256i v) {
    const __m128i lo = _mm256_castsi256_si128(v);
    const __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s = _mm_add_epi32(lo, hi);
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, 0x4E));
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, 0xB1));
    return _mm_cvtsi128_si32(s);
}

static inline __m512i silq_dpbusd_u8_s8(__m512i acc, __m512i u_u8, __m512i x_s8) {
#ifdef __AVX512VNNI__
    return _mm512_dpbusd_epi32(acc, u_u8, x_s8);
#else
    const __m512i prod = _mm512_maddubs_epi16(u_u8, x_s8);
    return _mm512_add_epi32(acc, _mm512_madd_epi16(prod, _mm512_set1_epi16(1)));
#endif
}

/* Vectorized 8-block [16,11,4] SECDED check across 16 bytes of p0 (bit-0 plane of 128 weights) */
static inline uint32_t silq_check_p0_avx512(const uint8_t* p0_16) {
#ifdef __AVX512VPOPCNTDQ__
    const __m128i raw16 = _mm_loadu_si128((const __m128i*)(const void*)p0_16);
    const __m512i blk8  = _mm512_cvtepu16_epi64(raw16);
    const __m512i one64 = _mm512_set1_epi64(1LL);
    const __m512i c0 = _mm512_and_si512(_mm512_popcnt_epi64(blk8), one64);
    const __m512i c1 = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(blk8, _mm512_set1_epi64(0xAAAAu))), one64);
    const __m512i c2 = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(blk8, _mm512_set1_epi64(0xCCCCu))), one64);
    const __m512i c3 = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(blk8, _mm512_set1_epi64(0xF0F0u))), one64);
    const __m512i c4 = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(blk8, _mm512_set1_epi64(0xFF00u))), one64);
    const __m512i any = _mm512_or_si512(_mm512_or_si512(_mm512_or_si512(c0, c1), _mm512_or_si512(c2, c3)), c4);
    return (uint32_t)_mm512_test_epi64_mask(any, one64);
#else
    uint32_t m = 0u;
    for (int b = 0; b < 8; ++b) {
        uint16_t w16 = 0u;
        memcpy(&w16, p0_16 + b * 2, sizeof(w16));
        if (silq_secded_syn_u16(w16) != 0u) m |= (1u << b);
    }
    return m;
#endif
}

/* Vectorized 8-codeword [16,11,4] SECDED check across 8 uint64_t (4 groups of 32 weights = 4.5 bpw) */
static inline uint32_t silq_check_w64x8_avx512(__m512i raw) {
#ifdef __AVX512VPOPCNTDQ__
    const __m512i m_lsb = _mm512_set1_epi64((long long)0x1111111111111111ULL);
    const __m512i one64 = _mm512_set1_epi64(1LL);
    const __m512i lsb = _mm512_and_si512(raw, m_lsb);
    const __m512i c0  = _mm512_and_si512(_mm512_popcnt_epi64(lsb), one64);
    const __m512i c1  = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(lsb, _mm512_set1_epi64((long long)0x1010101010101010ULL))), one64);
    const __m512i c2  = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(lsb, _mm512_set1_epi64((long long)0x1100110011001100ULL))), one64);
    const __m512i c3  = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(lsb, _mm512_set1_epi64((long long)0x1111000011110000ULL))), one64);
    const __m512i c4  = _mm512_and_si512(_mm512_popcnt_epi64(_mm512_and_si512(lsb, _mm512_set1_epi64((long long)0x1111111100000000ULL))), one64);
    const __m512i any = _mm512_or_si512(_mm512_or_si512(_mm512_or_si512(c0, c1), _mm512_or_si512(c2, c3)), c4);
    return (uint32_t)_mm512_test_epi64_mask(any, one64);
#else
    uint64_t tmp[8];
    _mm512_storeu_si512((void*)tmp, raw);
    uint32_t m = 0u;
    for (int i = 0; i < 8; ++i) {
        if (silq_secded_syn_w64(tmp[i]) != 0u) m |= (1u << i);
    }
    return m;
#endif
}

/*
 * AVX-512 Cold-Expert 3.125 bpw g=128 (50 B/128w SoA) GEMV:
 *   - w_planes: [M, K/128, 48] uint8_t ([p0(16B), p1(16B), p2(16B)] per 128-w group)
 *   - w_sc_f16: [M, K/128] uint16_t FP16 scales
 *   - Exact 0-ULP match with scalar C11 dpbusd22 & canonical 128-lane binary tree!
 */
void silqing_avx512_gemv_3125bpw_rows(
    const SilqingActQ22* act,
    const uint8_t* w_planes,
    const uint16_t* w_sc_f16,
    float* y_out,
    int row_start,
    int row_end,
    SilqingSecdedStats* stats
) {
    const int n_grp128 = act->in_dim >> 7;
    const __m512i zero512 = _mm512_setzero_si512();
    const __m512i one_b   = _mm512_set1_epi8(1);
    const __m512i two_b   = _mm512_set1_epi8(2);
    const __m512i four_b  = _mm512_set1_epi8(4);

    for (int r = row_start; r < row_end; ++r) {
        const uint8_t* rp  = w_planes + (size_t)r * (size_t)n_grp128 * 48u;
        const uint16_t* rs = w_sc_f16 + (size_t)r * (size_t)n_grp128;
        float lanes128[128];
        memset(lanes128, 0, sizeof(lanes128));

        for (int g = 0; g < n_grp128; ++g) {
            const uint8_t* gp = rp + (size_t)g * 48u;
            uint8_t p0_local[16];
            const uint8_t* p0_ptr = gp;
            const uint32_t syn_mask = silq_check_p0_avx512(gp);
            if (__builtin_expect(syn_mask != 0u, 0)) {
                memcpy(p0_local, gp, 16u);
                silq_heal_p0_128(p0_local, stats);
                p0_ptr = p0_local;
            }
            uint64_t p0_lo = 0ULL, p0_hi = 0ULL;
            uint64_t p1_lo = 0ULL, p1_hi = 0ULL;
            uint64_t p2_lo = 0ULL, p2_hi = 0ULL;
            memcpy(&p0_lo, p0_ptr + 0u, 8u);  memcpy(&p0_hi, p0_ptr + 8u, 8u);
            memcpy(&p1_lo, gp + 16u, 8u);     memcpy(&p1_hi, gp + 24u, 8u);
            memcpy(&p2_lo, gp + 32u, 8u);     memcpy(&p2_hi, gp + 40u, 8u);

            const __m512i u0_lo = _mm512_maskz_mov_epi8((__mmask64)p0_lo, one_b);
            const __m512i u1_lo = _mm512_maskz_mov_epi8((__mmask64)p1_lo, two_b);
            const __m512i u2_lo = _mm512_maskz_mov_epi8((__mmask64)(~p2_lo), four_b);
            const __m512i u_lo  = _mm512_ternarylogic_epi32(u0_lo, u1_lo, u2_lo, 0xFE);

            const __m512i u0_hi = _mm512_maskz_mov_epi8((__mmask64)p0_hi, one_b);
            const __m512i u1_hi = _mm512_maskz_mov_epi8((__mmask64)p1_hi, two_b);
            const __m512i u2_hi = _mm512_maskz_mov_epi8((__mmask64)(~p2_hi), four_b);
            const __m512i u_hi  = _mm512_ternarylogic_epi32(u0_hi, u1_hi, u2_hi, 0xFE);

            const int base32 = g * 4;
            const __m512i xh0 = _mm512_loadu_si512((const void*)(act->x_hi + (base32 + 0) * 32));
            const __m512i xm0 = _mm512_loadu_si512((const void*)(act->x_md + (base32 + 0) * 32));
            const __m512i xl0 = _mm512_loadu_si512((const void*)(act->x_lo + (base32 + 0) * 32));

            const __m512i dh0 = silq_dpbusd_u8_s8(zero512, u_lo, xh0);
            const __m512i dm0 = silq_dpbusd_u8_s8(zero512, u_lo, xm0);
            const __m512i dl0 = silq_dpbusd_u8_s8(zero512, u_lo, xl0);

            const __m512i xh1 = _mm512_loadu_si512((const void*)(act->x_hi + (base32 + 2) * 32));
            const __m512i xm1 = _mm512_loadu_si512((const void*)(act->x_md + (base32 + 2) * 32));
            const __m512i xl1 = _mm512_loadu_si512((const void*)(act->x_lo + (base32 + 2) * 32));

            const __m512i dh1 = silq_dpbusd_u8_s8(zero512, u_hi, xh1);
            const __m512i dm1 = silq_dpbusd_u8_s8(zero512, u_hi, xm1);
            const __m512i dl1 = silq_dpbusd_u8_s8(zero512, u_hi, xl1);

            const float wsc = silq_fp16_to_f32(rs[g]);
            const int32_t ih[4] = {
                silq_hsum_epi32_256(_mm512_castsi512_si256(dh0)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dh0, 1)),
                silq_hsum_epi32_256(_mm512_castsi512_si256(dh1)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dh1, 1)),
            };
            const int32_t im[4] = {
                silq_hsum_epi32_256(_mm512_castsi512_si256(dm0)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dm0, 1)),
                silq_hsum_epi32_256(_mm512_castsi512_si256(dm1)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dm1, 1)),
            };
            const int32_t il[4] = {
                silq_hsum_epi32_256(_mm512_castsi512_si256(dl0)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dl0, 1)),
                silq_hsum_epi32_256(_mm512_castsi512_si256(dl1)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dl1, 1)),
            };
            for (int s = 0; s < 4; ++s) {
                const int sg = base32 + s;
                const int64_t tot = ((int64_t)ih[s] << 14) + ((int64_t)im[s] << 7) + (int64_t)il[s] - 4LL * (int64_t)act->x_sumq[sg];
                lanes128[sg & 127] += (float)tot * (wsc * act->x_sc[sg]);
            }
        }
        y_out[r] = silqing_canonical_tree_reduce_128_c(lanes128);
    }
}

/* Exact scalar C11 3.125 bpw g=128 reference matching AVX-512 to 0 ULPs */
void silqing_scalar_gemv_3125bpw_rows(
    const SilqingActQ22* act,
    const uint8_t* w_planes,
    const uint16_t* w_sc_f16,
    float* y_out,
    int row_start,
    int row_end,
    SilqingSecdedStats* stats
) {
    const int n_grp128 = act->in_dim >> 7;
    for (int r = row_start; r < row_end; ++r) {
        const uint8_t* rp  = w_planes + (size_t)r * (size_t)n_grp128 * 48u;
        const uint16_t* rs = w_sc_f16 + (size_t)r * (size_t)n_grp128;
        float lanes128[128];
        memset(lanes128, 0, sizeof(lanes128));

        for (int g = 0; g < n_grp128; ++g) {
            const uint8_t* gp = rp + (size_t)g * 48u;
            uint8_t p0[16], p1[16], p2[16];
            memcpy(p0, gp + 0u, 16u);
            memcpy(p1, gp + 16u, 16u);
            memcpy(p2, gp + 32u, 16u);
            silq_heal_p0_128(p0, stats);
            const float wsc = silq_fp16_to_f32(rs[g]);
            const int base32 = g * 4;
            for (int s = 0; s < 4; ++s) {
                const int sg = base32 + s;
                int32_t ih = 0, im = 0, il = 0;
                for (int k = 0; k < 32; ++k) {
                    const int i = s * 32 + k;
                    const int bi = i >> 3;
                    const int bt = i & 7;
                    const int b0 = (p0[bi] >> bt) & 1;
                    const int b1 = (p1[bi] >> bt) & 1;
                    const int b2 = ((p2[bi] >> bt) & 1) ^ 1;
                    const int32_t u = b0 | (b1 << 1) | (b2 << 2);
                    const int idx = sg * 32 + k;
                    ih += u * (int32_t)act->x_hi[idx];
                    im += u * (int32_t)act->x_md[idx];
                    il += u * (int32_t)act->x_lo[idx];
                }
                const int64_t tot = ((int64_t)ih << 14) + ((int64_t)im << 7) + (int64_t)il - 4LL * (int64_t)act->x_sumq[sg];
                lanes128[sg & 127] += (float)tot * (wsc * act->x_sc[sg]);
            }
        }
        y_out[r] = silqing_canonical_tree_reduce_128_c(lanes128);
    }
}

/*
 * AVX-512 Cold-Expert 4.500 bpw g=32 (18 B/32w: L20..23) GEMV:
 *   - w_u64: [M, K/16] uint64_t (2 codewords per 32-w group, matching sm_86 uint4 layout)
 *   - w_sc_f16: [M, K/32] uint16_t FP16 scales
 */
void silqing_avx512_gemv_45bpw_rows(
    const SilqingActQ22* act,
    const uint64_t* w_u64,
    const uint16_t* w_sc_f16,
    float* y_out,
    int row_start,
    int row_end,
    SilqingSecdedStats* stats
) {
    const int n_grp32 = act->in_dim >> 5;
    const __m512i zero512 = _mm512_setzero_si512();
    const __m512i mask0f  = _mm512_set1_epi8(0x0F);
    const __m512i bias88  = _mm512_set1_epi8((char)0x88);
    const __m512i perm01  = _mm512_setr_epi32(0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23);
    const __m512i perm23  = _mm512_setr_epi32(8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31);

    for (int r = row_start; r < row_end; ++r) {
        const uint64_t* rw = w_u64 + (size_t)r * (size_t)(n_grp32 * 2);
        const uint16_t* rs = w_sc_f16 + (size_t)r * (size_t)n_grp32;
        float lanes128[128];
        memset(lanes128, 0, sizeof(lanes128));

        int g = 0;
        for (; g + 3 < n_grp32; g += 4) {
            __m512i raw = _mm512_loadu_si512((const void*)(rw + 2 * g));
            const uint32_t syn_mask = silq_check_w64x8_avx512(raw);
            if (__builtin_expect(syn_mask != 0u, 0)) {
                uint64_t fixed[8];
                memcpy(fixed, rw + 2 * g, sizeof(fixed));
                for (int b = 0; b < 4; ++b) silq_heal_w64_pair(&fixed[2 * b], stats);
                raw = _mm512_loadu_si512((const void*)fixed);
            }
            const __m512i biased = _mm512_xor_si512(raw, bias88);
            const __m512i lo_nib = _mm512_and_si512(biased, mask0f);
            const __m512i hi_nib = _mm512_and_si512(_mm512_srli_epi16(biased, 4), mask0f);
            const __m512i zip_lo = _mm512_unpacklo_epi8(lo_nib, hi_nib);
            const __m512i zip_hi = _mm512_unpackhi_epi8(lo_nib, hi_nib);
            const __m512i u01 = _mm512_permutex2var_epi32(zip_lo, perm01, zip_hi);
            const __m512i u23 = _mm512_permutex2var_epi32(zip_lo, perm23, zip_hi);

            const __m512i dh01 = silq_dpbusd_u8_s8(zero512, u01, _mm512_loadu_si512((const void*)(act->x_hi + g * 32)));
            const __m512i dm01 = silq_dpbusd_u8_s8(zero512, u01, _mm512_loadu_si512((const void*)(act->x_md + g * 32)));
            const __m512i dl01 = silq_dpbusd_u8_s8(zero512, u01, _mm512_loadu_si512((const void*)(act->x_lo + g * 32)));
            const __m512i dh23 = silq_dpbusd_u8_s8(zero512, u23, _mm512_loadu_si512((const void*)(act->x_hi + (g + 2) * 32)));
            const __m512i dm23 = silq_dpbusd_u8_s8(zero512, u23, _mm512_loadu_si512((const void*)(act->x_md + (g + 2) * 32)));
            const __m512i dl23 = silq_dpbusd_u8_s8(zero512, u23, _mm512_loadu_si512((const void*)(act->x_lo + (g + 2) * 32)));

            const int32_t ih[4] = {
                silq_hsum_epi32_256(_mm512_castsi512_si256(dh01)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dh01, 1)),
                silq_hsum_epi32_256(_mm512_castsi512_si256(dh23)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dh23, 1)),
            };
            const int32_t im[4] = {
                silq_hsum_epi32_256(_mm512_castsi512_si256(dm01)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dm01, 1)),
                silq_hsum_epi32_256(_mm512_castsi512_si256(dm23)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dm23, 1)),
            };
            const int32_t il[4] = {
                silq_hsum_epi32_256(_mm512_castsi512_si256(dl01)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dl01, 1)),
                silq_hsum_epi32_256(_mm512_castsi512_si256(dl23)),
                silq_hsum_epi32_256(_mm512_extracti64x4_epi64(dl23, 1)),
            };
            for (int s = 0; s < 4; ++s) {
                const int sg = g + s;
                const int64_t tot = ((int64_t)ih[s] << 14) + ((int64_t)im[s] << 7) + (int64_t)il[s] - 8LL * (int64_t)act->x_sumq[sg];
                lanes128[sg & 127] += (float)tot * (silq_fp16_to_f32(rs[sg]) * act->x_sc[sg]);
            }
        }
        for (; g < n_grp32; ++g) {
            uint64_t pair[2] = { rw[2 * g], rw[2 * g + 1] };
            silq_heal_w64_pair(pair, stats);
            const uint64_t u0 = pair[0] ^ 0x8888888888888888ULL;
            const uint64_t u1 = pair[1] ^ 0x8888888888888888ULL;
            int32_t ih = 0, im = 0, il = 0;
            for (int j = 0; j < 16; ++j) {
                const int32_t n0 = (int32_t)((u0 >> (j * 4)) & 0xFULL);
                const int32_t n1 = (int32_t)((u1 >> (j * 4)) & 0xFULL);
                const int i0 = g * 32 + j, i1 = g * 32 + 16 + j;
                ih += n0 * (int32_t)act->x_hi[i0] + n1 * (int32_t)act->x_hi[i1];
                im += n0 * (int32_t)act->x_md[i0] + n1 * (int32_t)act->x_md[i1];
                il += n0 * (int32_t)act->x_lo[i0] + n1 * (int32_t)act->x_lo[i1];
            }
            const int64_t tot = ((int64_t)ih << 14) + ((int64_t)im << 7) + (int64_t)il - 8LL * (int64_t)act->x_sumq[g];
            lanes128[g & 127] += (float)tot * (silq_fp16_to_f32(rs[g]) * act->x_sc[g]);
        }
        y_out[r] = silqing_canonical_tree_reduce_128_c(lanes128);
    }
}

/* Exact scalar C11 4.5 bpw g=32 reference matching AVX-512 to 0 ULPs */
void silqing_scalar_gemv_45bpw_rows(
    const SilqingActQ22* act,
    const uint64_t* w_u64,
    const uint16_t* w_sc_f16,
    float* y_out,
    int row_start,
    int row_end,
    SilqingSecdedStats* stats
) {
    const int n_grp32 = act->in_dim >> 5;
    for (int r = row_start; r < row_end; ++r) {
        const uint64_t* rw = w_u64 + (size_t)r * (size_t)(n_grp32 * 2);
        const uint16_t* rs = w_sc_f16 + (size_t)r * (size_t)n_grp32;
        float lanes128[128];
        memset(lanes128, 0, sizeof(lanes128));
        for (int g = 0; g < n_grp32; ++g) {
            uint64_t pair[2] = { rw[2 * g], rw[2 * g + 1] };
            silq_heal_w64_pair(pair, stats);
            const uint64_t u0 = pair[0] ^ 0x8888888888888888ULL;
            const uint64_t u1 = pair[1] ^ 0x8888888888888888ULL;
            int32_t ih = 0, im = 0, il = 0;
            for (int j = 0; j < 16; ++j) {
                const int32_t n0 = (int32_t)((u0 >> (j * 4)) & 0xFULL);
                const int32_t n1 = (int32_t)((u1 >> (j * 4)) & 0xFULL);
                const int i0 = g * 32 + j, i1 = g * 32 + 16 + j;
                ih += n0 * (int32_t)act->x_hi[i0] + n1 * (int32_t)act->x_hi[i1];
                im += n0 * (int32_t)act->x_md[i0] + n1 * (int32_t)act->x_md[i1];
                il += n0 * (int32_t)act->x_lo[i0] + n1 * (int32_t)act->x_lo[i1];
            }
            const int64_t tot = ((int64_t)ih << 14) + ((int64_t)im << 7) + (int64_t)il - 8LL * (int64_t)act->x_sumq[g];
            lanes128[g & 127] += (float)tot * (silq_fp16_to_f32(rs[g]) * act->x_sc[g]);
        }
        y_out[r] = silqing_canonical_tree_reduce_128_c(lanes128);
    }
}

/* Exact FP64 unpacked W_q @ x reference (direct A_16 + H_4 inversion in double precision) */
void silqing_fp64_ref_gemv_3125bpw(
    const float* x_in,
    const uint8_t* w_planes,
    const uint16_t* w_sc_f16,
    double* y_fp64_out,
    int out_dim,
    int in_dim
) {
    const int n_grp128 = in_dim >> 7;
    for (int r = 0; r < out_dim; ++r) {
        const uint8_t* rp  = w_planes + (size_t)r * (size_t)n_grp128 * 48u;
        const uint16_t* rs = w_sc_f16 + (size_t)r * (size_t)n_grp128;
        double acc = 0.0;
        for (int g = 0; g < n_grp128; ++g) {
            const uint8_t* gp = rp + (size_t)g * 48u;
            const double wsc = (double)silq_fp16_to_f32(rs[g]);
            for (int q = 0; q < 32; ++q) {
                double y4[4];
                for (int t = 0; t < 4; ++t) {
                    const int i = q * 4 + t;
                    const int bi = i >> 3;
                    const int bt = i & 7;
                    const int b0 = (gp[0u + bi] >> bt) & 1;
                    const int b1 = (gp[16u + bi] >> bt) & 1;
                    const int b2 = (gp[32u + bi] >> bt) & 1;
                    const int yi = (b2 ? -4 : 0) + (b1 << 1) + b0;
                    y4[t] = (double)yi * wsc;
                }
                const double s01 = y4[0] + y4[1], d01 = y4[0] - y4[1];
                const double s23 = y4[2] + y4[3], d23 = y4[2] - y4[3];
                const double w0 = 0.5 * (s01 + s23);
                const double w1 = 0.5 * (d01 + d23);
                const double w2 = 0.5 * (s01 - s23);
                const double w3 = 0.5 * (d01 - d23);
                const float* xq = x_in + g * 128 + q * 4;
                acc += w0 * (double)xq[0] + w1 * (double)xq[1] + w2 * (double)xq[2] + w3 * (double)xq[3];
            }
        }
        y_fp64_out[r] = acc;
    }
}

void silqing_fp64_ref_gemv_45bpw(
    const float* x_in,
    const uint64_t* w_u64,
    const uint16_t* w_sc_f16,
    double* y_fp64_out,
    int out_dim,
    int in_dim
) {
    const int n_grp32 = in_dim >> 5;
    for (int r = 0; r < out_dim; ++r) {
        const uint64_t* rw = w_u64 + (size_t)r * (size_t)(n_grp32 * 2);
        const uint16_t* rs = w_sc_f16 + (size_t)r * (size_t)n_grp32;
        double acc = 0.0;
        for (int g = 0; g < n_grp32; ++g) {
            const double wsc = (double)silq_fp16_to_f32(rs[g]);
            for (int half = 0; half < 2; ++half) {
                const uint64_t w64 = rw[2 * g + half];
                for (int q = 0; q < 4; ++q) {
                    double y4[4];
                    for (int t = 0; t < 4; ++t) {
                        const uint32_t nib = (uint32_t)((w64 >> ((q * 4 + t) * 4)) & 0xFULL);
                        const int32_t sv = ((int32_t)nib << 28) >> 28;
                        y4[t] = (double)sv * wsc;
                    }
                    const double s01 = y4[0] + y4[1], d01 = y4[0] - y4[1];
                    const double s23 = y4[2] + y4[3], d23 = y4[2] - y4[3];
                    const float* xq = x_in + g * 32 + half * 16 + q * 4;
                    acc += 0.5 * (s01 + s23) * (double)xq[0] +
                           0.5 * (d01 + d23) * (double)xq[1] +
                           0.5 * (s01 - s23) * (double)xq[2] +
                           0.5 * (d01 - d23) * (double)xq[3];
                }
            }
        }
        y_fp64_out[r] = acc;
    }
}

/* Multi-threaded AVX-512 cold-expert MoE FFN execution (w13 -> SoftcappedSwiGLU(4,25) -> w2) */
typedef struct {
    const SilqingActQ22* act;
    const void*   w_ptr;
    const uint16_t* w_sc;
    float*        y_out;
    int           out_dim;
    int           is_45bpw;
    int           tid;
    int           n_threads;
    SilqingSecdedStats stats;
} SilqMtJob;

static void* silq_mt_worker(void* arg) {
    SilqMtJob* j = (SilqMtJob*)arg;
    const int per = (j->out_dim + j->n_threads - 1) / j->n_threads;
    const int r0 = j->tid * per;
    int r1 = r0 + per;
    if (r0 >= j->out_dim) return NULL;
    if (r1 > j->out_dim) r1 = j->out_dim;
    if (j->is_45bpw) {
        silqing_avx512_gemv_45bpw_rows(j->act, (const uint64_t*)j->w_ptr, j->w_sc, j->y_out, r0, r1, &j->stats);
    } else {
        silqing_avx512_gemv_3125bpw_rows(j->act, (const uint8_t*)j->w_ptr, j->w_sc, j->y_out, r0, r1, &j->stats);
    }
    return NULL;
}

/* Persistent 8-thread deterministic pool (0 pthread_create/join overhead per cold expert) */
typedef struct {
    SilqMtJob jobs[SILQ_N_PHYS_CORES];
    int n_threads;
    int active;
    uint64_t gen;
    int done_cnt;
    int initialized;
    pthread_mutex_t mu;
    pthread_cond_t cv_work;
    pthread_cond_t cv_done;
    pthread_t workers[SILQ_N_PHYS_CORES - 1];
} SilqThreadPool;

static SilqThreadPool g_silq_pool = {
    .n_threads = 1,
    .active = 0,
    .gen = 0ULL,
    .done_cnt = 0,
    .initialized = 0,
    .mu = PTHREAD_MUTEX_INITIALIZER,
    .cv_work = PTHREAD_COND_INITIALIZER,
    .cv_done = PTHREAD_COND_INITIALIZER,
};

static void* silq_pool_worker_loop(void* arg) {
    const int tid = (int)(intptr_t)arg;
    uint64_t seen_gen = 0ULL;
    for (;;) {
        pthread_mutex_lock(&g_silq_pool.mu);
        while (g_silq_pool.gen == seen_gen) {
            pthread_cond_wait(&g_silq_pool.cv_work, &g_silq_pool.mu);
        }
        seen_gen = g_silq_pool.gen;
        const int n_t = g_silq_pool.n_threads;
        pthread_mutex_unlock(&g_silq_pool.mu);

        if (tid < n_t) {
            silq_mt_worker(&g_silq_pool.jobs[tid]);
            pthread_mutex_lock(&g_silq_pool.mu);
            g_silq_pool.done_cnt += 1;
            if (g_silq_pool.done_cnt >= n_t - 1) {
                pthread_cond_signal(&g_silq_pool.cv_done);
            }
            pthread_mutex_unlock(&g_silq_pool.mu);
        }
    }
    return NULL;
}

static void silq_pool_ensure_init(void) {
    pthread_mutex_lock(&g_silq_pool.mu);
    if (!g_silq_pool.initialized) {
        for (int t = 1; t < SILQ_N_PHYS_CORES; ++t) {
            pthread_t th = (pthread_t)0;
            if (pthread_create(&th, NULL, silq_pool_worker_loop, (void*)(intptr_t)t) == 0) {
                pthread_detach(th);
                g_silq_pool.workers[t - 1] = th;
            }
        }
        g_silq_pool.initialized = 1;
    }
    pthread_mutex_unlock(&g_silq_pool.mu);
}

static void silq_dispatch_gemv(
    const SilqingActQ22* act,
    const void* w_ptr,
    const uint16_t* w_sc,
    float* y_out,
    int out_dim,
    int is_45bpw,
    int n_threads,
    SilqingSecdedStats* tot
) {
    if (n_threads <= 1) {
        SilqingSecdedStats st = {0u, 0u, 0};
        if (is_45bpw) {
            silqing_avx512_gemv_45bpw_rows(act, (const uint64_t*)w_ptr, w_sc, y_out, 0, out_dim, &st);
        } else {
            silqing_avx512_gemv_3125bpw_rows(act, (const uint8_t*)w_ptr, w_sc, y_out, 0, out_dim, &st);
        }
        tot->sec_repaired += st.sec_repaired;
        tot->ded_trapped += st.ded_trapped;
        if (st.safe_halt) tot->safe_halt = 1;
        return;
    }
    silq_pool_ensure_init();
    pthread_mutex_lock(&g_silq_pool.mu);
    for (int t = 0; t < n_threads; ++t) {
        g_silq_pool.jobs[t].act = act;
        g_silq_pool.jobs[t].w_ptr = w_ptr;
        g_silq_pool.jobs[t].w_sc = w_sc;
        g_silq_pool.jobs[t].y_out = y_out;
        g_silq_pool.jobs[t].out_dim = out_dim;
        g_silq_pool.jobs[t].is_45bpw = is_45bpw;
        g_silq_pool.jobs[t].tid = t;
        g_silq_pool.jobs[t].n_threads = n_threads;
        g_silq_pool.jobs[t].stats.sec_repaired = 0u;
        g_silq_pool.jobs[t].stats.ded_trapped = 0u;
        g_silq_pool.jobs[t].stats.safe_halt = 0;
    }
    g_silq_pool.n_threads = n_threads;
    g_silq_pool.done_cnt = 0;
    g_silq_pool.gen += 1ULL;
    pthread_cond_broadcast(&g_silq_pool.cv_work);
    pthread_mutex_unlock(&g_silq_pool.mu);

    silq_mt_worker(&g_silq_pool.jobs[0]);

    pthread_mutex_lock(&g_silq_pool.mu);
    while (g_silq_pool.done_cnt < n_threads - 1) {
        pthread_cond_wait(&g_silq_pool.cv_done, &g_silq_pool.mu);
    }
    for (int t = 0; t < n_threads; ++t) {
        tot->sec_repaired += g_silq_pool.jobs[t].stats.sec_repaired;
        tot->ded_trapped += g_silq_pool.jobs[t].stats.ded_trapped;
        if (g_silq_pool.jobs[t].stats.safe_halt) tot->safe_halt = 1;
    }
    pthread_mutex_unlock(&g_silq_pool.mu);
}

int silqing_avx512_run_cold_expert_ffn(
    const float* x_in,
    const void* w13_ptr,
    const uint16_t* w13_sc,
    const void* w2_ptr,
    const uint16_t* w2_sc,
    float* y_out,
    int is_45bpw,
    int n_threads,
    SilqingSecdedStats* out_stats
) {
    SilqingSecdedStats tot = {0u, 0u, 0};
    if (!x_in || !w13_ptr || !w13_sc || !w2_ptr || !w2_sc || !y_out) {
        tot.safe_halt = 1;
        if (out_stats) *out_stats = tot;
        if (y_out) memset(y_out, 0, sizeof(float) * (size_t)SILQ_HIDDEN_SIZE);
        return -1;
    }
    if (n_threads < 1) n_threads = 1;
    if (n_threads > SILQ_N_PHYS_CORES) n_threads = SILQ_N_PHYS_CORES;

    SilqingActQ22 act1;
    silqing_quant_act22_h4_c(x_in, SILQ_HIDDEN_SIZE, &act1);

    float gu_buf[2 * SILQ_MOE_INTER];
    float mid_buf[SILQ_MOE_INTER];
    silq_dispatch_gemv(&act1, w13_ptr, w13_sc, gu_buf, 2 * SILQ_MOE_INTER, is_45bpw, n_threads, &tot);
    if (tot.safe_halt != 0) {
        memset(y_out, 0, sizeof(float) * (size_t)SILQ_HIDDEN_SIZE);
        if (out_stats) *out_stats = tot;
        return -1;
    }

    for (int i = 0; i < SILQ_MOE_INTER; ++i) {
        const float g = gu_buf[i];
        const float u = gu_buf[SILQ_MOE_INTER + i];
        const float sg = 4.0f * tanhf(g * 0.25f);
        const float sig = 1.0f / (1.0f + expf(-g));
        const float su = 25.0f * tanhf(u * 0.04f);
        mid_buf[i] = sg * sig * su;
    }

    SilqingActQ22 act2;
    silqing_quant_act22_h4_c(mid_buf, SILQ_MOE_INTER, &act2);
    silq_dispatch_gemv(&act2, w2_ptr, w2_sc, y_out, SILQ_HIDDEN_SIZE, is_45bpw, n_threads, &tot);
    if (out_stats) *out_stats = tot;
    if (tot.safe_halt != 0) {
        memset(y_out, 0, sizeof(float) * (size_t)SILQ_HIDDEN_SIZE);
        return -1;
    }
    return 0;
}

static uint64_t silq_splitmix64(uint64_t* state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static float silq_rand_f32(uint64_t* state, float amp) {
    const uint64_t r = silq_splitmix64(state);
    const double u = (double)(r >> 11) * (1.0 / 9007199254740992.0);
    return (float)((u * 2.0 - 1.0) * (double)amp);
}

static uint64_t silq_max_ulp_diff(const float* a, const float* b, int n) {
    uint64_t mx = 0ULL;
    for (int i = 0; i < n; ++i) {
        uint32_t ua = 0u, ub = 0u;
        memcpy(&ua, &a[i], sizeof(ua));
        memcpy(&ub, &b[i], sizeof(ub));
        if (ua == ub) continue;
        if ((ua & 0x7FFFFFFFu) == 0u && (ub & 0x7FFFFFFFu) == 0u) continue;
        const int64_t ia = (ua & 0x80000000u) ? (int64_t)(0x80000000u - (int64_t)ua) : (int64_t)ua;
        const int64_t ib = (ub & 0x80000000u) ? (int64_t)(0x80000000u - (int64_t)ub) : (int64_t)ub;
        const int64_t d = (ia >= ib) ? (ia - ib) : (ib - ia);
        if ((uint64_t)d > mx) mx = (uint64_t)d;
    }
    return mx;
}

static void silq_encode_secded_i3_16(int8_t y16[16]) {
    static const int kPPos[4] = {1, 2, 4, 8};
    static const int kPIdx[4][7] = {
        {3, 5, 7, 9, 11, 13, 15},
        {3, 6, 7, 10, 11, 14, 15},
        {5, 6, 7, 12, 13, 14, 15},
        {9, 10, 11, 12, 13, 14, 15},
    };
    for (int p = 0; p < 4; ++p) {
        int req = 0;
        for (int k = 0; k < 7; ++k) req ^= (y16[kPIdx[p][k]] & 1);
        const int idx = kPPos[p];
        if ((y16[idx] & 1) != req) {
            y16[idx] = (int8_t)((y16[idx] < 3) ? (y16[idx] + 1) : (y16[idx] - 1));
        }
    }
    int req0 = 0;
    for (int j = 1; j < 16; ++j) req0 ^= (y16[j] & 1);
    if ((y16[0] & 1) != req0) {
        y16[0] = (int8_t)((y16[0] < 3) ? (y16[0] + 1) : (y16[0] - 1));
    }
}

static void silq_pack_3bit_128(const int8_t y128[128], uint8_t out48[48]) {
    memset(out48, 0, 48u);
    for (int i = 0; i < 128; ++i) {
        const uint32_t bits = (uint32_t)y128[i] & 0x7u;
        const int bi = i >> 3;
        const int bt = i & 7;
        out48[0 + bi]  |= (uint8_t)((bits & 1u) << bt);
        out48[16 + bi] |= (uint8_t)(((bits >> 1) & 1u) << bt);
        out48[32 + bi] |= (uint8_t)(((bits >> 2) & 1u) << bt);
    }
}

static uint64_t silq_encode_secded_w64(uint64_t w64) {
    uint32_t w0 = (uint32_t)w64;
    uint32_t w1 = (uint32_t)(w64 >> 32);
    static const uint32_t kP4_3 = 0x11111111u;
    (void)kP4_3;
    /* Match silq_secded_syn_w64 parity equations across nibbles 0..15 */
    int nib_lsbs[16];
    for (int i = 0; i < 8; ++i) nib_lsbs[i] = (int)((w0 >> (4 * i)) & 1u);
    for (int i = 0; i < 8; ++i) nib_lsbs[8 + i] = (int)((w1 >> (4 * i)) & 1u);
    static const int kPPos[4] = {1, 2, 4, 8};
    static const int kPIdx[4][7] = {
        {3, 5, 7, 9, 11, 13, 15},
        {3, 6, 7, 10, 11, 14, 15},
        {5, 6, 7, 12, 13, 14, 15},
        {9, 10, 11, 12, 13, 14, 15},
    };
    for (int p = 0; p < 4; ++p) {
        int req = 0;
        for (int k = 0; k < 7; ++k) req ^= nib_lsbs[kPIdx[p][k]];
        const int idx = kPPos[p];
        if (nib_lsbs[idx] != req) {
            nib_lsbs[idx] ^= 1;
            if (idx < 8) w0 ^= (1u << (4 * idx));
            else w1 ^= (1u << (4 * (idx - 8)));
        }
    }
    int req0 = 0;
    for (int j = 1; j < 16; ++j) req0 ^= nib_lsbs[j];
    if (nib_lsbs[0] != req0) w0 ^= 1u;
    return (uint64_t)w0 | ((uint64_t)w1 << 32);
}

static void silq_fill_3125_matrix(
    uint64_t* rng, int rows, int in_dim, uint8_t* w_planes, uint16_t* w_sc
) {
    const int n_grp128 = in_dim >> 7;
    for (int r = 0; r < rows; ++r) {
        for (int g = 0; g < n_grp128; ++g) {
            int8_t y128[128];
            for (int b = 0; b < 8; ++b) {
                for (int k = 0; k < 16; ++k) {
                    y128[b * 16 + k] = (int8_t)(((int)(silq_splitmix64(rng) % 8ULL)) - 4);
                }
                silq_encode_secded_i3_16(&y128[b * 16]);
            }
            silq_pack_3bit_128(y128, w_planes + ((size_t)r * (size_t)n_grp128 + (size_t)g) * 48u);
            w_sc[(size_t)r * (size_t)n_grp128 + (size_t)g] =
                silq_f32_to_fp16(0.015f + 0.015f * fabsf(silq_rand_f32(rng, 1.0f)));
        }
    }
}

static void silq_fill_45_matrix(
    uint64_t* rng, int rows, int in_dim, uint64_t* w_u64, uint16_t* w_sc
) {
    const int n_grp32 = in_dim >> 5;
    for (int r = 0; r < rows; ++r) {
        for (int g = 0; g < n_grp32; ++g) {
            for (int h = 0; h < 2; ++h) {
                uint64_t raw = 0ULL;
                for (int k = 0; k < 16; ++k) {
                    const int32_t sv = (int32_t)(silq_splitmix64(rng) % 15ULL) - 7;
                    raw |= ((uint64_t)(sv & 0xF) << (k * 4));
                }
                w_u64[((size_t)r * (size_t)n_grp32 + (size_t)g) * 2u + (size_t)h] = silq_encode_secded_w64(raw);
            }
            w_sc[(size_t)r * (size_t)n_grp32 + (size_t)g] =
                silq_f32_to_fp16(0.010f + 0.010f * fabsf(silq_rand_f32(rng, 1.0f)));
        }
    }
}

int silqing_avx512_run_selftest(int verbose) {
    uint64_t rng = 0x5185FEEDCAFEBEEFULL;
    int fail = 0;

    /* 1. Verify 3.125 bpw & 4.500 bpw GEMV (0-ULP vs scalar, <= 1e-4 vs FP64, SEC 3/3, DED 3/3) */
    const int gemv_rows = 64;
    const int n_grp128 = SILQ_HIDDEN_SIZE / 128; /* 18 */
    const int n_grp32  = SILQ_HIDDEN_SIZE / 32;  /* 72 */
    float* x_test = (float*)calloc((size_t)SILQ_HIDDEN_SIZE, sizeof(float));
    uint8_t* w3_planes = (uint8_t*)calloc((size_t)gemv_rows * (size_t)n_grp128 * 48u, 1u);
    uint16_t* w3_sc = (uint16_t*)calloc((size_t)gemv_rows * (size_t)n_grp128, sizeof(uint16_t));
    uint64_t* w45_u64 = (uint64_t*)calloc((size_t)gemv_rows * (size_t)n_grp32 * 2u, sizeof(uint64_t));
    uint16_t* w45_sc = (uint16_t*)calloc((size_t)gemv_rows * (size_t)n_grp32, sizeof(uint16_t));
    float* y_avx = (float*)calloc((size_t)gemv_rows, sizeof(float));
    float* y_sca = (float*)calloc((size_t)gemv_rows, sizeof(float));
    float* y_sec = (float*)calloc((size_t)gemv_rows, sizeof(float));
    double* y_fp64 = (double*)calloc((size_t)gemv_rows, sizeof(double));

    /* Full cold-expert FFN buffers (w13: 2304 x 2304, w2: 2304 x 1152) */
    const int ffn_w13_rows = 2 * SILQ_MOE_INTER;
    const int ffn_w2_cols = SILQ_MOE_INTER;
    const int ffn_w2_grp128 = ffn_w2_cols / 128; /* 9 */
    const int ffn_w2_grp32  = ffn_w2_cols / 32;  /* 36 */
    uint8_t*  ffn3_w13 = (uint8_t*)calloc((size_t)ffn_w13_rows * (size_t)n_grp128 * 48u, 1u);
    uint16_t* ffn3_s13 = (uint16_t*)calloc((size_t)ffn_w13_rows * (size_t)n_grp128, sizeof(uint16_t));
    uint8_t*  ffn3_w2  = (uint8_t*)calloc((size_t)SILQ_HIDDEN_SIZE * (size_t)ffn_w2_grp128 * 48u, 1u);
    uint16_t* ffn3_s2  = (uint16_t*)calloc((size_t)SILQ_HIDDEN_SIZE * (size_t)ffn_w2_grp128, sizeof(uint16_t));
    uint64_t* ffn4_w13 = (uint64_t*)calloc((size_t)ffn_w13_rows * (size_t)n_grp32 * 2u, sizeof(uint64_t));
    uint16_t* ffn4_s13 = (uint16_t*)calloc((size_t)ffn_w13_rows * (size_t)n_grp32, sizeof(uint16_t));
    uint64_t* ffn4_w2  = (uint64_t*)calloc((size_t)SILQ_HIDDEN_SIZE * (size_t)ffn_w2_grp32 * 2u, sizeof(uint64_t));
    uint16_t* ffn4_s2  = (uint16_t*)calloc((size_t)SILQ_HIDDEN_SIZE * (size_t)ffn_w2_grp32, sizeof(uint16_t));
    float* y_ffn_1t = (float*)calloc((size_t)SILQ_HIDDEN_SIZE, sizeof(float));
    float* y_ffn_8t = (float*)calloc((size_t)SILQ_HIDDEN_SIZE, sizeof(float));
    float* y_ffn_sec = (float*)calloc((size_t)SILQ_HIDDEN_SIZE, sizeof(float));
    float* y_ffn_ded = (float*)calloc((size_t)SILQ_HIDDEN_SIZE, sizeof(float));

    uint64_t ulp_3125 = 0ULL, ulp_45 = 0ULL, ulp_sec3 = 0ULL, ulp_sec45 = 0ULL;
    uint64_t ulp_ffn3 = 0ULL, ulp_ffn45 = 0ULL, ulp_ffn_sec = 0ULL;
    double fp64_diff_3125 = 0.0, fp64_diff_45 = 0.0;
    SilqingSecdedStats st3 = {0u, 0u, 0}, st45 = {0u, 0u, 0};
    SilqingSecdedStats st3_sec = {0u, 0u, 0}, st3_ded = {0u, 0u, 0};
    SilqingSecdedStats st45_sec = {0u, 0u, 0}, st45_ded = {0u, 0u, 0};
    SilqingSecdedStats st_ffn_sec = {0u, 0u, 0}, st_ffn_ded = {0u, 0u, 0};
    int ded_rc = 0;

    if (!x_test || !w3_planes || !w3_sc || !w45_u64 || !w45_sc ||
        !y_avx || !y_sca || !y_sec || !y_fp64 ||
        !ffn3_w13 || !ffn3_s13 || !ffn3_w2 || !ffn3_s2 ||
        !ffn4_w13 || !ffn4_s13 || !ffn4_w2 || !ffn4_s2 ||
        !y_ffn_1t || !y_ffn_8t || !y_ffn_sec || !y_ffn_ded) {
        fail = 1;
        goto cleanup;
    }

    for (int i = 0; i < SILQ_HIDDEN_SIZE; ++i) x_test[i] = silq_rand_f32(&rng, 0.8f);
    silq_fill_3125_matrix(&rng, gemv_rows, SILQ_HIDDEN_SIZE, w3_planes, w3_sc);
    silq_fill_45_matrix(&rng, gemv_rows, SILQ_HIDDEN_SIZE, w45_u64, w45_sc);

    SilqingActQ22 act;
    silqing_quant_act22_h4_c(x_test, SILQ_HIDDEN_SIZE, &act);

    silqing_avx512_gemv_3125bpw_rows(&act, w3_planes, w3_sc, y_avx, 0, gemv_rows, &st3);
    silqing_scalar_gemv_3125bpw_rows(&act, w3_planes, w3_sc, y_sca, 0, gemv_rows, &st3);
    silqing_fp64_ref_gemv_3125bpw(x_test, w3_planes, w3_sc, y_fp64, gemv_rows, SILQ_HIDDEN_SIZE);
    ulp_3125 = silq_max_ulp_diff(y_avx, y_sca, gemv_rows);
    for (int r = 0; r < gemv_rows; ++r) {
        const double d = fabs((double)y_avx[r] - y_fp64[r]);
        if (d > fp64_diff_3125) fp64_diff_3125 = d;
    }
    if (ulp_3125 != 0ULL || fp64_diff_3125 > 1.0e-4 || st3.sec_repaired != 0u || st3.ded_trapped != 0u) fail = 1;

    /* 3.125 bpw 3/3 SEC + 3/3 DED */
    w3_planes[(size_t)1 * (size_t)n_grp128 * 48u + 0u] ^= (1u << 3);
    w3_planes[(size_t)17 * (size_t)n_grp128 * 48u + 48u + 5u] ^= (1u << 5);
    w3_planes[(size_t)41 * (size_t)n_grp128 * 48u + 2u * 48u + 12u] ^= (1u << 7);
    silqing_avx512_gemv_3125bpw_rows(&act, w3_planes, w3_sc, y_sec, 0, gemv_rows, &st3_sec);
    ulp_sec3 = silq_max_ulp_diff(y_avx, y_sec, gemv_rows);
    if (st3_sec.sec_repaired != 3u || st3_sec.ded_trapped != 0u || st3_sec.safe_halt != 0 || ulp_sec3 != 0ULL) fail = 1;

    /* Flip back the 3 repaired sites in caller's copy or inject 2-bit DED at 3 distinct blocks */
    w3_planes[(size_t)2 * (size_t)n_grp128 * 48u + 0u] ^= 0x05u;
    w3_planes[(size_t)19 * (size_t)n_grp128 * 48u + 48u + 4u] ^= 0x12u;
    w3_planes[(size_t)55 * (size_t)n_grp128 * 48u + 3u * 48u + 8u] ^= 0x28u;
    silqing_avx512_gemv_3125bpw_rows(&act, w3_planes, w3_sc, y_sec, 0, gemv_rows, &st3_ded);
    if (st3_ded.ded_trapped != 3u || st3_ded.safe_halt != 1) fail = 1;

    /* 4.500 bpw GEMV parity + SEC/DED */
    silqing_avx512_gemv_45bpw_rows(&act, w45_u64, w45_sc, y_avx, 0, gemv_rows, &st45);
    silqing_scalar_gemv_45bpw_rows(&act, w45_u64, w45_sc, y_sca, 0, gemv_rows, &st45);
    silqing_fp64_ref_gemv_45bpw(x_test, w45_u64, w45_sc, y_fp64, gemv_rows, SILQ_HIDDEN_SIZE);
    ulp_45 = silq_max_ulp_diff(y_avx, y_sca, gemv_rows);
    for (int r = 0; r < gemv_rows; ++r) {
        const double d = fabs((double)y_avx[r] - y_fp64[r]);
        if (d > fp64_diff_45) fp64_diff_45 = d;
    }
    if (ulp_45 != 0ULL || fp64_diff_45 > 1.0e-4 || st45.sec_repaired != 0u || st45.ded_trapped != 0u) fail = 1;

    w45_u64[(size_t)0 * (size_t)n_grp32 * 2u + 0u] ^= (1ULL << 12);
    w45_u64[(size_t)23 * (size_t)n_grp32 * 2u + 5u] ^= (1ULL << 28);
    w45_u64[(size_t)59 * (size_t)n_grp32 * 2u + 11u] ^= (1ULL << 44);
    silqing_avx512_gemv_45bpw_rows(&act, w45_u64, w45_sc, y_sec, 0, gemv_rows, &st45_sec);
    ulp_sec45 = silq_max_ulp_diff(y_avx, y_sec, gemv_rows);
    if (st45_sec.sec_repaired != 3u || st45_sec.ded_trapped != 0u || st45_sec.safe_halt != 0 || ulp_sec45 != 0ULL) fail = 1;

    w45_u64[(size_t)3 * (size_t)n_grp32 * 2u + 0u] ^= ((1ULL << 4) | (1ULL << 20));
    w45_u64[(size_t)29 * (size_t)n_grp32 * 2u + 7u] ^= ((1ULL << 8) | (1ULL << 36));
    w45_u64[(size_t)61 * (size_t)n_grp32 * 2u + 14u] ^= ((1ULL << 16) | (1ULL << 52));
    silqing_avx512_gemv_45bpw_rows(&act, w45_u64, w45_sc, y_sec, 0, gemv_rows, &st45_ded);
    if (st45_ded.ded_trapped != 3u || st45_ded.safe_halt != 1) fail = 1;

    /* 2. Full cold-expert FFN 1T vs 8T 0-ULP parity (3.125 bpw + 4.5 bpw) + SEC + DED SafeHalt */
    silq_fill_3125_matrix(&rng, ffn_w13_rows, SILQ_HIDDEN_SIZE, ffn3_w13, ffn3_s13);
    silq_fill_3125_matrix(&rng, SILQ_HIDDEN_SIZE, ffn_w2_cols, ffn3_w2, ffn3_s2);
    silq_fill_45_matrix(&rng, ffn_w13_rows, SILQ_HIDDEN_SIZE, ffn4_w13, ffn4_s13);
    silq_fill_45_matrix(&rng, SILQ_HIDDEN_SIZE, ffn_w2_cols, ffn4_w2, ffn4_s2);

    SilqingSecdedStats s1 = {0u, 0u, 0}, s8 = {0u, 0u, 0};
    if (silqing_avx512_run_cold_expert_ffn(x_test, ffn3_w13, ffn3_s13, ffn3_w2, ffn3_s2, y_ffn_1t, 0, 1, &s1) != 0) fail = 1;
    if (silqing_avx512_run_cold_expert_ffn(x_test, ffn3_w13, ffn3_s13, ffn3_w2, ffn3_s2, y_ffn_8t, 0, 8, &s8) != 0) fail = 1;
    ulp_ffn3 = silq_max_ulp_diff(y_ffn_1t, y_ffn_8t, SILQ_HIDDEN_SIZE);
    if (ulp_ffn3 != 0ULL || s1.sec_repaired != 0u || s8.sec_repaired != 0u) fail = 1;

    ffn3_w13[12u] ^= (1u << 2);
    ffn3_w2[(size_t)100 * (size_t)ffn_w2_grp128 * 48u + 4u] ^= (1u << 6);
    if (silqing_avx512_run_cold_expert_ffn(x_test, ffn3_w13, ffn3_s13, ffn3_w2, ffn3_s2, y_ffn_sec, 0, 4, &st_ffn_sec) != 0) fail = 1;
    ulp_ffn_sec = silq_max_ulp_diff(y_ffn_1t, y_ffn_sec, SILQ_HIDDEN_SIZE);
    if (st_ffn_sec.sec_repaired != 2u || st_ffn_sec.ded_trapped != 0u || ulp_ffn_sec != 0ULL) fail = 1;

    ffn3_w13[(size_t)5 * (size_t)n_grp128 * 48u + 2u] ^= 0x09u;
    ded_rc = silqing_avx512_run_cold_expert_ffn(x_test, ffn3_w13, ffn3_s13, ffn3_w2, ffn3_s2, y_ffn_ded, 0, 4, &st_ffn_ded);
    if (ded_rc == 0 || st_ffn_ded.safe_halt != 1) fail = 1;

    if (silqing_avx512_run_cold_expert_ffn(x_test, ffn4_w13, ffn4_s13, ffn4_w2, ffn4_s2, y_ffn_1t, 1, 1, &s1) != 0) fail = 1;
    if (silqing_avx512_run_cold_expert_ffn(x_test, ffn4_w13, ffn4_s13, ffn4_w2, ffn4_s2, y_ffn_8t, 1, 8, &s8) != 0) fail = 1;
    ulp_ffn45 = silq_max_ulp_diff(y_ffn_1t, y_ffn_8t, SILQ_HIDDEN_SIZE);
    if (ulp_ffn45 != 0ULL || s1.sec_repaired != 0u || s8.sec_repaired != 0u) fail = 1;

    if (verbose) {
        printf("{\"status\":\"%s\",\"ulp_3125\":%llu,\"fp64_diff_3125\":%.3e,"
               "\"ulp_45\":%llu,\"fp64_diff_45\":%.3e,"
               "\"sec3_repaired\":%u,\"sec3_ulp\":%llu,\"ded3_trapped\":%u,"
               "\"sec45_repaired\":%u,\"sec45_ulp\":%llu,\"ded45_trapped\":%u,"
               "\"ffn_1t_8t_ulp_3125\":%llu,\"ffn_1t_8t_ulp_45\":%llu,"
               "\"ffn_sec_ulp\":%llu,\"ffn_ded_rc\":%d}\n",
               fail == 0 ? "PASS" : "FAIL",
               (unsigned long long)ulp_3125, fp64_diff_3125,
               (unsigned long long)ulp_45, fp64_diff_45,
               st3_sec.sec_repaired, (unsigned long long)ulp_sec3, st3_ded.ded_trapped,
               st45_sec.sec_repaired, (unsigned long long)ulp_sec45, st45_ded.ded_trapped,
               (unsigned long long)ulp_ffn3, (unsigned long long)ulp_ffn45,
               (unsigned long long)ulp_ffn_sec, ded_rc);
    }

cleanup:
    free(x_test); free(w3_planes); free(w3_sc); free(w45_u64); free(w45_sc);
    free(y_avx); free(y_sca); free(y_sec); free(y_fp64);
    free(ffn3_w13); free(ffn3_s13); free(ffn3_w2); free(ffn3_s2);
    free(ffn4_w13); free(ffn4_s13); free(ffn4_w2); free(ffn4_s2);
    free(y_ffn_1t); free(y_ffn_8t); free(y_ffn_sec); free(y_ffn_ded);
    return fail;
}

#ifdef __cplusplus
}
#endif

#ifndef SILQING_AVX512_LIB
int main(int argc, char** argv) {
    int self_test = 0;
    int verbose = 1;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--self-test") == 0) {
            self_test = 1;
        } else if (strcmp(argv[i], "--quiet") == 0) {
            verbose = 0;
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }
    if (!self_test && argc == 1) self_test = 1;
    return silqing_avx512_run_selftest(verbose) == 0 ? 0 : 1;
}
#endif
