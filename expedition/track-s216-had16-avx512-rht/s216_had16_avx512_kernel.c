/*
 * s216_had16_avx512_kernel.c -- Track S216 (EXP-Q99b) Portable C11 + Runtime SIMD Kernel
 *
 * Strictly CPU-only, zero external dependencies, C11 standard compliant.
 * Compiles cleanly under:
 *   gcc -O2 -std=c11 -Wall -Wextra -Werror
 *   gcc -O1 -g -std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined
 *
 * Implements:
 *   1. Exact-16 Sloane Had.16.3 & Sylvester H_16 + 2-stage D*H_16 transforms (16D & 256D)
 *      across Scalar C11, AVX2, AVX-512BW, and AVX-512VNNI (runtime __builtin_cpu_supports).
 *   2. Exact 8x8 in-register AVX2 transpose (llm.asm #18 pattern) vs Scalar C11.
 *   3. Split-Scale Exact-16 [K bytes | K/16 int16 scales] U8S8 dot-product & GEMV
 *      with fail-closed u <= 128 VPMADDUBSW saturation guard (S216_ERR_U8_SAT_OVERFLOW).
 *   4. SWAR127 domain guard (Moissanite-Labs/silikernels parity) + GF(2^61-1) 2-round Freivalds.
 *   5. Optional --bench throughput micro-benchmark (non-deterministic timing, excluded by default).
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__) || defined(_M_X64)
#include <immintrin.h>
#define S216_X86_64 1
#else
#define S216_X86_64 0
#endif

#define S216_OK 0
#define S216_ERR_BAD_ARG -1
#define S216_ERR_U8_SAT_OVERFLOW -2
#define S216_ERR_SWAR127_DOMAIN -3
#define S216_MADDUBS_SAFE_U_MAX 128

/* Exact Sloane Had.16.3 (+1/-1 int8_t rows, 16x16) */
static const int8_t SLOANE_HAD_16_3[16][16] = {
    { 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    { 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1},
    { 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1},
    { 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1},
    { 1, 1, 1, 1,-1,-1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1},
    { 1,-1, 1,-1,-1, 1,-1, 1, 1,-1, 1,-1,-1, 1,-1, 1},
    { 1, 1,-1,-1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1, 1, 1},
    { 1,-1,-1, 1,-1, 1, 1,-1, 1,-1,-1, 1,-1, 1, 1,-1},
    { 1, 1, 1, 1, 1, 1, 1, 1,-1,-1,-1,-1,-1,-1,-1,-1},
    { 1, 1, 1,-1, 1,-1,-1,-1,-1,-1,-1, 1,-1, 1, 1, 1},
    { 1, 1,-1, 1,-1,-1,-1, 1,-1,-1, 1,-1, 1, 1, 1,-1},
    { 1, 1,-1,-1,-1, 1, 1,-1,-1,-1, 1, 1, 1,-1,-1, 1},
    { 1,-1, 1, 1,-1, 1,-1,-1,-1, 1,-1,-1, 1,-1, 1, 1},
    { 1,-1, 1,-1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1,-1,-1},
    { 1,-1,-1, 1, 1,-1, 1,-1,-1, 1, 1,-1,-1, 1,-1, 1},
    { 1,-1,-1,-1, 1, 1,-1, 1,-1, 1, 1, 1,-1,-1, 1,-1}
};

/* Exact Sylvester H_16 (+1/-1 int8_t rows, 16x16) */
static const int8_t SYLVESTER_H16[16][16] = {
    { 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
    { 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1, 1,-1},
    { 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1},
    { 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1, 1,-1,-1, 1},
    { 1, 1, 1, 1,-1,-1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1},
    { 1,-1, 1,-1,-1, 1,-1, 1, 1,-1, 1,-1,-1, 1,-1, 1},
    { 1, 1,-1,-1,-1,-1, 1, 1, 1, 1,-1,-1,-1,-1, 1, 1},
    { 1,-1,-1, 1,-1, 1, 1,-1, 1,-1,-1, 1,-1, 1, 1,-1},
    { 1, 1, 1, 1, 1, 1, 1, 1,-1,-1,-1,-1,-1,-1,-1,-1},
    { 1,-1, 1,-1, 1,-1, 1,-1,-1, 1,-1, 1,-1, 1,-1, 1},
    { 1, 1,-1,-1, 1, 1,-1,-1,-1,-1, 1, 1,-1,-1, 1, 1},
    { 1,-1,-1, 1, 1,-1,-1, 1,-1, 1, 1,-1,-1, 1, 1,-1},
    { 1, 1, 1, 1,-1,-1,-1,-1,-1,-1,-1,-1, 1, 1, 1, 1},
    { 1,-1, 1,-1,-1, 1,-1, 1,-1, 1,-1, 1, 1,-1, 1,-1},
    { 1, 1,-1,-1,-1,-1, 1, 1,-1,-1, 1, 1, 1, 1,-1,-1},
    { 1,-1,-1, 1,-1, 1, 1,-1,-1, 1, 1,-1, 1,-1,-1, 1}
};

typedef struct {
    int has_avx2;
    int has_avx512f;
    int has_avx512bw;
    int has_avx512vl;
    int has_avx512vnni;
} CpuFeatures;

static CpuFeatures detect_cpu_features(void) {
    CpuFeatures f;
    memset(&f, 0, sizeof(f));
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
    __builtin_cpu_init();
    f.has_avx2 = __builtin_cpu_supports("avx2") ? 1 : 0;
    f.has_avx512f = __builtin_cpu_supports("avx512f") ? 1 : 0;
    f.has_avx512bw = __builtin_cpu_supports("avx512bw") ? 1 : 0;
    f.has_avx512vl = __builtin_cpu_supports("avx512vl") ? 1 : 0;
    f.has_avx512vnni = __builtin_cpu_supports("avx512vnni") ? 1 : 0;
#endif
    return f;
}

static inline uint64_t splitmix64_next(uint64_t* state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline int64_t now_ns_i64(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

/* ---------------- 1. Exact-16 Had.16.3 / H_16 Transforms ---------------- */

static void had16_matvec_scalar_i32(const int8_t mat[16][16], const int16_t x[16], int32_t y[16]) {
    for (int r = 0; r < 16; ++r) {
        int32_t acc = 0;
        for (int c = 0; c < 16; ++c) {
            acc += (int32_t)mat[r][c] * (int32_t)x[c];
        }
        y[r] = acc;
    }
}

#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
__attribute__((target("avx2")))
static void had16_matvec_avx2_i32(const int8_t mat[16][16], const int16_t x[16], int32_t y[16]) {
    const __m128i vx_lo = _mm_loadu_si128((const __m128i_u*)(const void*)(x + 0));
    const __m128i vx_hi = _mm_loadu_si128((const __m128i_u*)(const void*)(x + 8));
    const __m256i vx256 = _mm256_set_m128i(vx_hi, vx_lo);
    for (int r = 0; r < 16; ++r) {
        const __m128i row8 = _mm_loadu_si128((const __m128i_u*)(const void*)mat[r]);
        const __m256i row16 = _mm256_cvtepi8_epi16(row8);
        const __m256i prod32 = _mm256_madd_epi16(row16, vx256);
        const __m128i p_lo = _mm256_castsi256_si128(prod32);
        const __m128i p_hi = _mm256_extracti128_si256(prod32, 1);
        __m128i s = _mm_add_epi32(p_lo, p_hi);
        s = _mm_add_epi32(s, _mm_shuffle_epi32(s, 0x4E));
        s = _mm_add_epi32(s, _mm_shuffle_epi32(s, 0xB1));
        y[r] = _mm_cvtsi128_si32(s);
    }
}

__attribute__((target("avx512f,avx512bw,avx512vl")))
static void had16_matvec_avx512_i32(const int8_t mat[16][16], const int16_t x[16], int32_t y[16]) {
    /* Load 16 int16 inputs into 256-bit lane, broadcast to both 256-bit halves of two 512-bit regs */
    const __m256i vx = _mm256_loadu_si256((const __m256i_u*)(const void*)x);
    const __m512i vx2 = _mm512_broadcast_i64x4(vx);
    for (int r = 0; r < 16; r += 2) {
        const __m256i r01_8 = _mm256_loadu_si256((const __m256i_u*)(const void*)mat[r]);
        const __m512i r01_16 = _mm512_cvtepi8_epi16(r01_8);
        const __m512i prod = _mm512_madd_epi16(r01_16, vx2);
        const __m256i lo256 = _mm512_castsi512_si256(prod);
        const __m256i hi256 = _mm512_extracti64x4_epi64(prod, 1);
        __m128i s0 = _mm_add_epi32(_mm256_castsi256_si128(lo256), _mm256_extracti128_si256(lo256, 1));
        s0 = _mm_add_epi32(s0, _mm_shuffle_epi32(s0, 0x4E));
        s0 = _mm_add_epi32(s0, _mm_shuffle_epi32(s0, 0xB1));
        __m128i s1 = _mm_add_epi32(_mm256_castsi256_si128(hi256), _mm256_extracti128_si256(hi256, 1));
        s1 = _mm_add_epi32(s1, _mm_shuffle_epi32(s1, 0x4E));
        s1 = _mm_add_epi32(s1, _mm_shuffle_epi32(s1, 0xB1));
        y[r + 0] = _mm_cvtsi128_si32(s0);
        y[r + 1] = _mm_cvtsi128_si32(s1);
    }
}

__attribute__((target("avx2")))
static void transpose_8x8_i32_avx2(const int32_t* src, int src_stride, int32_t* dst, int dst_stride) {
    __m256i r0 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 0 * src_stride));
    __m256i r1 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 1 * src_stride));
    __m256i r2 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 2 * src_stride));
    __m256i r3 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 3 * src_stride));
    __m256i r4 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 4 * src_stride));
    __m256i r5 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 5 * src_stride));
    __m256i r6 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 6 * src_stride));
    __m256i r7 = _mm256_loadu_si256((const __m256i_u*)(const void*)(src + 7 * src_stride));

    __m256i t0 = _mm256_unpacklo_epi32(r0, r1);
    __m256i t1 = _mm256_unpackhi_epi32(r0, r1);
    __m256i t2 = _mm256_unpacklo_epi32(r2, r3);
    __m256i t3 = _mm256_unpackhi_epi32(r2, r3);
    __m256i t4 = _mm256_unpacklo_epi32(r4, r5);
    __m256i t5 = _mm256_unpackhi_epi32(r4, r5);
    __m256i t6 = _mm256_unpacklo_epi32(r6, r7);
    __m256i t7 = _mm256_unpackhi_epi32(r6, r7);

    __m256i u0 = _mm256_unpacklo_epi64(t0, t2);
    __m256i u1 = _mm256_unpackhi_epi64(t0, t2);
    __m256i u2 = _mm256_unpacklo_epi64(t1, t3);
    __m256i u3 = _mm256_unpackhi_epi64(t1, t3);
    __m256i u4 = _mm256_unpacklo_epi64(t4, t6);
    __m256i u5 = _mm256_unpackhi_epi64(t4, t6);
    __m256i u6 = _mm256_unpacklo_epi64(t5, t7);
    __m256i u7 = _mm256_unpackhi_epi64(t5, t7);

    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 0 * dst_stride), _mm256_permute2x128_si256(u0, u4, 0x20));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 1 * dst_stride), _mm256_permute2x128_si256(u1, u5, 0x20));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 2 * dst_stride), _mm256_permute2x128_si256(u2, u6, 0x20));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 3 * dst_stride), _mm256_permute2x128_si256(u3, u7, 0x20));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 4 * dst_stride), _mm256_permute2x128_si256(u0, u4, 0x31));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 5 * dst_stride), _mm256_permute2x128_si256(u1, u5, 0x31));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 6 * dst_stride), _mm256_permute2x128_si256(u2, u6, 0x31));
    _mm256_storeu_si256((__m256i_u*)(void*)(dst + 7 * dst_stride), _mm256_permute2x128_si256(u3, u7, 0x31));
}
#endif

static void transpose_8x8_i32_scalar(const int32_t* src, int src_stride, int32_t* dst, int dst_stride) {
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            dst[j * dst_stride + i] = src[i * src_stride + j];
        }
    }
}

static void transpose_16x16_i32_dispatch(const CpuFeatures* f, const int32_t src[256], int32_t dst[256]) {
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
    if (f->has_avx2) {
        transpose_8x8_i32_avx2(src + 0 * 16 + 0, 16, dst + 0 * 16 + 0, 16);
        transpose_8x8_i32_avx2(src + 0 * 16 + 8, 16, dst + 8 * 16 + 0, 16);
        transpose_8x8_i32_avx2(src + 8 * 16 + 0, 16, dst + 0 * 16 + 8, 16);
        transpose_8x8_i32_avx2(src + 8 * 16 + 8, 16, dst + 8 * 16 + 8, 16);
        return;
    }
#else
    (void)f;
#endif
    transpose_8x8_i32_scalar(src + 0 * 16 + 0, 16, dst + 0 * 16 + 0, 16);
    transpose_8x8_i32_scalar(src + 0 * 16 + 8, 16, dst + 8 * 16 + 0, 16);
    transpose_8x8_i32_scalar(src + 8 * 16 + 0, 16, dst + 0 * 16 + 8, 16);
    transpose_8x8_i32_scalar(src + 8 * 16 + 8, 16, dst + 8 * 16 + 8, 16);
}

/* 256-D 2-stage factorized transform: y = (M_outer (x) M_outer) * diag(d256) * (I_16 (x) M_inner) * x */
static void had256_2stage_scalar_i64(
    const int8_t m_outer[16][16],
    const int8_t d256[256],
    const int8_t m_inner[16][16],
    const int16_t x[256],
    int64_t y[256]
) {
    int64_t u[256];
    int64_t tmp[256];
    for (int blk = 0; blk < 16; ++blk) {
        int off = blk * 16;
        for (int i = 0; i < 16; ++i) {
            int64_t acc = 0;
            for (int j = 0; j < 16; ++j) {
                acc += (int64_t)m_inner[i][j] * (int64_t)x[off + j];
            }
            u[off + i] = (int64_t)d256[off + i] * acc;
        }
    }
    for (int r = 0; r < 16; ++r) {
        int off = r * 16;
        for (int c = 0; c < 16; ++c) {
            int64_t acc = 0;
            for (int k = 0; k < 16; ++k) {
                acc += (int64_t)m_outer[c][k] * u[off + k];
            }
            tmp[off + c] = acc;
        }
    }
    for (int r = 0; r < 16; ++r) {
        for (int c = 0; c < 16; ++c) {
            int64_t acc = 0;
            for (int k = 0; k < 16; ++k) {
                acc += (int64_t)m_outer[r][k] * tmp[k * 16 + c];
            }
            y[r * 16 + c] = acc;
        }
    }
}

/* ---------------- 2. Split-Scale Exact-16 U8S8 Dot-Product & u<=128 Guard ---------------- */

static int s216_guard_u8_maddubs_domain(const uint8_t* u, int n) {
    if (!u || n <= 0 || (n % 16) != 0) return S216_ERR_BAD_ARG;
    for (int i = 0; i < n; ++i) {
        if (u[i] > (uint8_t)S216_MADDUBS_SAFE_U_MAX) {
            return S216_ERR_U8_SAT_OVERFLOW;
        }
    }
    return S216_OK;
}

/* Split-scale contiguous row: [K bytes uint8/int8 weights | (K/16) int16_t group scales] */
static int64_t split_scale16_u8s8_scalar_i64(
    const uint8_t* u,
    const int16_t* u_sc,
    const int8_t* s,
    const int16_t* s_sc,
    int n
) {
    int64_t total = 0;
    const int n_grp = n / 16;
    for (int g = 0; g < n_grp; ++g) {
        int32_t gdot = 0;
        const int off = g * 16;
        for (int j = 0; j < 16; ++j) {
            gdot += (int32_t)u[off + j] * (int32_t)s[off + j];
        }
        total += (int64_t)gdot * (int64_t)u_sc[g] * (int64_t)s_sc[g];
    }
    return total;
}

/* Unguarded raw VPMADDUBSW helper (used only to demonstrate u=129 saturation drift vs guarded path) */
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
__attribute__((target("avx2")))
static int32_t dot_u8s8_avx2_maddubs_raw(const uint8_t* u, const int8_t* s, int n) {
    __m256i acc = _mm256_setzero_si256();
    const __m256i ones = _mm256_set1_epi16(1);
    for (int i = 0; i < n; i += 32) {
        const __m256i vu = _mm256_loadu_si256((const __m256i_u*)(const void*)(u + i));
        const __m256i vs = _mm256_loadu_si256((const __m256i_u*)(const void*)(s + i));
        const __m256i p16 = _mm256_maddubs_epi16(vu, vs);
        acc = _mm256_add_epi32(acc, _mm256_madd_epi16(p16, ones));
    }
    const __m128i lo = _mm256_castsi256_si128(acc);
    const __m128i hi = _mm256_extracti128_si256(acc, 1);
    __m128i sum = _mm_add_epi32(lo, hi);
    sum = _mm_add_epi32(sum, _mm_shuffle_epi32(sum, 0x4E));
    sum = _mm_add_epi32(sum, _mm_shuffle_epi32(sum, 0xB1));
    return _mm_cvtsi128_si32(sum);
}

__attribute__((target("avx512f,avx512bw,avx512vl")))
static int32_t dot_u8s8_avx512bw_maddubs_raw(const uint8_t* u, const int8_t* s, int n) {
    __m512i acc = _mm512_setzero_si512();
    const __m512i ones = _mm512_set1_epi16(1);
    for (int i = 0; i < n; i += 64) {
        const __m512i vu = _mm512_loadu_si512((const void*)(u + i));
        const __m512i vs = _mm512_loadu_si512((const void*)(s + i));
        const __m512i p16 = _mm512_maddubs_epi16(vu, vs);
        acc = _mm512_add_epi32(acc, _mm512_madd_epi16(p16, ones));
    }
    return _mm512_reduce_add_epi32(acc);
}

__attribute__((target("avx512f,avx512bw,avx512vl,avx512vnni")))
static int32_t dot_u8s8_avx512vnni_raw(const uint8_t* u, const int8_t* s, int n) {
    __m512i acc = _mm512_setzero_si512();
    for (int i = 0; i < n; i += 64) {
        const __m512i vu = _mm512_loadu_si512((const void*)(u + i));
        const __m512i vs = _mm512_loadu_si512((const void*)(s + i));
        acc = _mm512_dpbusd_epi32(acc, vu, vs);
    }
    return _mm512_reduce_add_epi32(acc);
}

/* Sum 4 int32 lanes inside a 128-bit vector */
__attribute__((target("avx2")))
static inline int32_t hsum_epi32_128(__m128i v) {
    v = _mm_add_epi32(v, _mm_shuffle_epi32(v, 0x4E));
    v = _mm_add_epi32(v, _mm_shuffle_epi32(v, 0xB1));
    return _mm_cvtsi128_si32(v);
}

/* Guarded split-scale exact-16 AVX2 kernel (n multiple of 64 or 32) */
__attribute__((target("avx2")))
static int split_scale16_u8s8_avx2_guarded(
    const uint8_t* u,
    const int16_t* u_sc,
    const int8_t* s,
    const int16_t* s_sc,
    int n,
    int64_t* out_val
) {
    if (!out_val || (n % 32) != 0) return S216_ERR_BAD_ARG;
    const int rc = s216_guard_u8_maddubs_domain(u, n);
    if (rc != S216_OK) return rc;
    int64_t total = 0;
    const __m256i ones = _mm256_set1_epi16(1);
    for (int i = 0; i < n; i += 32) {
        const int g = i / 16;
        const __m256i vu = _mm256_loadu_si256((const __m256i_u*)(const void*)(u + i));
        const __m256i vs = _mm256_loadu_si256((const __m256i_u*)(const void*)(s + i));
        const __m256i p16 = _mm256_maddubs_epi16(vu, vs);
        const __m256i p32 = _mm256_madd_epi16(p16, ones);
        const int32_t d0 = hsum_epi32_128(_mm256_castsi256_si128(p32));
        const int32_t d1 = hsum_epi32_128(_mm256_extracti128_si256(p32, 1));
        total += (int64_t)d0 * (int64_t)u_sc[g + 0] * (int64_t)s_sc[g + 0];
        total += (int64_t)d1 * (int64_t)u_sc[g + 1] * (int64_t)s_sc[g + 1];
    }
    *out_val = total;
    return S216_OK;
}

/* Guarded split-scale exact-16 AVX-512BW kernel (4 x 16-elem groups per 512-bit reg) */
__attribute__((target("avx512f,avx512bw,avx512vl")))
static int split_scale16_u8s8_avx512bw_guarded(
    const uint8_t* u,
    const int16_t* u_sc,
    const int8_t* s,
    const int16_t* s_sc,
    int n,
    int64_t* out_val
) {
    if (!out_val || (n % 64) != 0) return S216_ERR_BAD_ARG;
    const int rc = s216_guard_u8_maddubs_domain(u, n);
    if (rc != S216_OK) return rc;
    int64_t total = 0;
    const __m512i ones = _mm512_set1_epi16(1);
    for (int i = 0; i < n; i += 64) {
        const int g = i / 16;
        const __m512i vu = _mm512_loadu_si512((const void*)(u + i));
        const __m512i vs = _mm512_loadu_si512((const void*)(s + i));
        const __m512i p16 = _mm512_maddubs_epi16(vu, vs);
        const __m512i p32 = _mm512_madd_epi16(p16, ones);
        const int32_t d0 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 0));
        const int32_t d1 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 1));
        const int32_t d2 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 2));
        const int32_t d3 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 3));
        total += (int64_t)d0 * (int64_t)u_sc[g + 0] * (int64_t)s_sc[g + 0];
        total += (int64_t)d1 * (int64_t)u_sc[g + 1] * (int64_t)s_sc[g + 1];
        total += (int64_t)d2 * (int64_t)u_sc[g + 2] * (int64_t)s_sc[g + 2];
        total += (int64_t)d3 * (int64_t)u_sc[g + 3] * (int64_t)s_sc[g + 3];
    }
    *out_val = total;
    return S216_OK;
}

/* Full-range [0..255] split-scale exact-16 AVX-512VNNI kernel */
__attribute__((target("avx512f,avx512bw,avx512vl,avx512vnni")))
static int split_scale16_u8s8_avx512vnni(
    const uint8_t* u,
    const int16_t* u_sc,
    const int8_t* s,
    const int16_t* s_sc,
    int n,
    int64_t* out_val
) {
    if (!out_val || (n % 64) != 0) return S216_ERR_BAD_ARG;
    int64_t total = 0;
    const __m512i zero = _mm512_setzero_si512();
    for (int i = 0; i < n; i += 64) {
        const int g = i / 16;
        const __m512i vu = _mm512_loadu_si512((const void*)(u + i));
        const __m512i vs = _mm512_loadu_si512((const void*)(s + i));
        const __m512i p32 = _mm512_dpbusd_epi32(zero, vu, vs);
        const int32_t d0 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 0));
        const int32_t d1 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 1));
        const int32_t d2 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 2));
        const int32_t d3 = hsum_epi32_128(_mm512_extracti32x4_epi32(p32, 3));
        total += (int64_t)d0 * (int64_t)u_sc[g + 0] * (int64_t)s_sc[g + 0];
        total += (int64_t)d1 * (int64_t)u_sc[g + 1] * (int64_t)s_sc[g + 1];
        total += (int64_t)d2 * (int64_t)u_sc[g + 2] * (int64_t)s_sc[g + 2];
        total += (int64_t)d3 * (int64_t)u_sc[g + 3] * (int64_t)s_sc[g + 3];
    }
    *out_val = total;
    return S216_OK;
}
#endif

/* ---------------- 3. SWAR127 + GF(2^61 - 1) Freivalds ---------------- */

static inline int swar127_in_domain_u64(uint64_t x) {
    return (((x & 0x8080808080808080ULL) == 0ULL) &&
            (((x - 0x0101010101010101ULL) & (~x) & 0x8080808080808080ULL) == 0ULL))
        ? 1
        : 0;
}

static inline int swar127_negate_u64_checked(uint64_t x, uint64_t* out) {
    if (!out) return S216_ERR_BAD_ARG;
    if (!swar127_in_domain_u64(x)) {
        *out = 0ULL;
        return S216_ERR_SWAR127_DOMAIN;
    }
    *out = (~x) + 0x0101010101010101ULL;
    return S216_OK;
}

static const uint64_t GF_P = (1ULL << 61) - 1ULL;

static inline uint64_t gf_add(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return (s >= GF_P) ? (s - GF_P) : s;
}

static inline uint64_t gf_mul(uint64_t a, uint64_t b) {
    __uint128_t prod = (__uint128_t)a * (__uint128_t)b;
    uint64_t lo = (uint64_t)prod & GF_P;
    uint64_t hi = (uint64_t)(prod >> 61);
    uint64_t s = lo + hi;
    return (s >= GF_P) ? (s - GF_P) : s;
}

static inline uint64_t gf_from_i64(int64_t v) {
    int64_t rem = v % (int64_t)GF_P;
    if (rem < 0) rem += (int64_t)GF_P;
    return (uint64_t)rem;
}

static int run_freivalds_split_scale_gemv_test(const CpuFeatures* feat) {
    enum { M = 64, K = 128, B = 16, G = K / 16 };
    _Alignas(64) int8_t W[M * K];
    _Alignas(64) int16_t W_sc[M * G];
    _Alignas(64) uint8_t X[B * K];
    _Alignas(64) int16_t X_sc[B * G];
    int64_t Y[M * B];
    int64_t Y_work[M * B];

    uint64_t rng = 0x5216F61BULL;
    for (int m = 0; m < M; ++m) {
        for (int k = 0; k < K; ++k) {
            W[m * K + k] = (int8_t)((int)(splitmix64_next(&rng) % 255u) - 127);
        }
        for (int g = 0; g < G; ++g) {
            W_sc[m * G + g] = (int16_t)((int)(splitmix64_next(&rng) % 15u) + 1);
        }
    }
    for (int b = 0; b < B; ++b) {
        for (int k = 0; k < K; ++k) {
            X[b * K + k] = (uint8_t)(splitmix64_next(&rng) % 129u); /* strictly <= 128 */
        }
        for (int g = 0; g < G; ++g) {
            X_sc[b * G + g] = (int16_t)((int)(splitmix64_next(&rng) % 15u) + 1);
        }
    }

    for (int m = 0; m < M; ++m) {
        for (int b = 0; b < B; ++b) {
            int64_t ref = split_scale16_u8s8_scalar_i64(X + b * K, X_sc + b * G, W + m * K, W_sc + m * G, K);
            int64_t simd_val = ref;
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
            if (feat->has_avx512vnni && feat->has_avx512bw && feat->has_avx512vl) {
                if (split_scale16_u8s8_avx512vnni(X + b * K, X_sc + b * G, W + m * K, W_sc + m * G, K, &simd_val) != S216_OK) {
                    return -1;
                }
            } else if (feat->has_avx512bw && feat->has_avx512vl) {
                if (split_scale16_u8s8_avx512bw_guarded(X + b * K, X_sc + b * G, W + m * K, W_sc + m * G, K, &simd_val) != S216_OK) {
                    return -1;
                }
            } else if (feat->has_avx2) {
                if (split_scale16_u8s8_avx2_guarded(X + b * K, X_sc + b * G, W + m * K, W_sc + m * G, K, &simd_val) != S216_OK) {
                    return -1;
                }
            }
#else
            (void)feat;
#endif
            if (simd_val != ref) return -2;
            Y[m * B + b] = ref;
        }
    }

    /* 2-round GF(2^61-1) Freivalds check on Y = W_eff * X_eff */
    uint64_t r1[M], r2[M];
    uint64_t rw1[K], rw2[K];
    uint64_t lhs1[B], lhs2[B], rhs1[B], rhs2[B];
    for (int m = 0; m < M; ++m) {
        r1[m] = (splitmix64_next(&rng) % (GF_P - 1ULL)) + 1ULL;
        r2[m] = (splitmix64_next(&rng) % (GF_P - 1ULL)) + 1ULL;
    }
    for (int k = 0; k < K; ++k) {
        const int g = k / 16;
        uint64_t a1 = 0, a2 = 0;
        for (int m = 0; m < M; ++m) {
            uint64_t w_eff = gf_from_i64((int64_t)W[m * K + k] * (int64_t)W_sc[m * G + g]);
            a1 = gf_add(a1, gf_mul(r1[m], w_eff));
            a2 = gf_add(a2, gf_mul(r2[m], w_eff));
        }
        rw1[k] = a1;
        rw2[k] = a2;
    }
    for (int b = 0; b < B; ++b) {
        uint64_t x1 = 0, x2 = 0;
        for (int k = 0; k < K; ++k) {
            const int g = k / 16;
            uint64_t x_eff = gf_from_i64((int64_t)X[b * K + k] * (int64_t)X_sc[b * G + g]);
            x1 = gf_add(x1, gf_mul(rw1[k], x_eff));
            x2 = gf_add(x2, gf_mul(rw2[k], x_eff));
        }
        rhs1[b] = x1;
        rhs2[b] = x2;
    }

    int clean_ok = 1;
    for (int b = 0; b < B; ++b) {
        uint64_t l1 = 0, l2 = 0;
        for (int m = 0; m < M; ++m) {
            uint64_t yv = gf_from_i64(Y[m * B + b]);
            l1 = gf_add(l1, gf_mul(r1[m], yv));
            l2 = gf_add(l2, gf_mul(r2[m], yv));
        }
        lhs1[b] = l1;
        lhs2[b] = l2;
        if (lhs1[b] != rhs1[b] || lhs2[b] != rhs2[b]) clean_ok = 0;
    }
    if (!clean_ok) return -3;

    /* Inject 64 deterministic faults and verify 64/64 detected */
    int detected = 0;
    for (int t = 0; t < 64; ++t) {
        memcpy(Y_work, Y, sizeof(Y));
        int mr = (int)(splitmix64_next(&rng) % (uint64_t)M);
        int mb = (int)(splitmix64_next(&rng) % (uint64_t)B);
        int64_t delta = (int64_t)((splitmix64_next(&rng) & 0xFFFFULL) + 1ULL);
        Y_work[mr * B + mb] += (t & 1) ? delta : -delta;

        int bad = 0;
        for (int b = 0; b < B; ++b) {
            uint64_t l1 = 0, l2 = 0;
            for (int m = 0; m < M; ++m) {
                uint64_t yv = gf_from_i64(Y_work[m * B + b]);
                l1 = gf_add(l1, gf_mul(r1[m], yv));
                l2 = gf_add(l2, gf_mul(r2[m], yv));
            }
            if (l1 != rhs1[b] || l2 != rhs2[b]) {
                bad = 1;
                break;
            }
        }
        if (bad) ++detected;
    }
    return detected;
}

int main(int argc, char** argv) {
    int do_bench = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bench") == 0) {
            do_bench = 1;
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    const CpuFeatures feat = detect_cpu_features();

    /* 1. Exact orthogonality of SLOANE_HAD_16_3 and SYLVESTER_H16 */
    int had3_orth_err = 0;
    int sylv_orth_err = 0;
    for (int i = 0; i < 16; ++i) {
        for (int j = 0; j < 16; ++j) {
            int d3_r = 0, d3_c = 0, ds_r = 0, ds_c = 0;
            for (int k = 0; k < 16; ++k) {
                d3_r += (int)SLOANE_HAD_16_3[i][k] * (int)SLOANE_HAD_16_3[j][k];
                d3_c += (int)SLOANE_HAD_16_3[k][i] * (int)SLOANE_HAD_16_3[k][j];
                ds_r += (int)SYLVESTER_H16[i][k] * (int)SYLVESTER_H16[j][k];
                ds_c += (int)SYLVESTER_H16[k][i] * (int)SYLVESTER_H16[k][j];
            }
            int tgt = (i == j) ? 16 : 0;
            if (d3_r != tgt || d3_c != tgt) ++had3_orth_err;
            if (ds_r != tgt || ds_c != tgt) ++sylv_orth_err;
        }
    }

    /* 2. Had16.3 & Sylvester matvec parity (Scalar vs AVX2 vs AVX-512BW) across 64 deterministic vectors */
    int had_avx2_err = 0;
    int had_avx512_err = 0;
    uint64_t rng = 0x21616001ULL;
    uint64_t had16_3_probe_checksum = 0;
    for (int t = 0; t < 64; ++t) {
        _Alignas(64) int16_t x[16];
        _Alignas(64) int32_t y_ref[16], y_avx2[16], y_512[16];
        for (int j = 0; j < 16; ++j) {
            x[j] = (int16_t)((int)(splitmix64_next(&rng) % 1025u) - 512);
        }
        had16_matvec_scalar_i32(SLOANE_HAD_16_3, x, y_ref);
        for (int j = 0; j < 16; ++j) {
            had16_3_probe_checksum = had16_3_probe_checksum * 1315423911ULL + (uint64_t)(uint32_t)y_ref[j];
        }
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
        if (feat.has_avx2) {
            had16_matvec_avx2_i32(SLOANE_HAD_16_3, x, y_avx2);
            for (int j = 0; j < 16; ++j) {
                int32_t d = y_ref[j] - y_avx2[j];
                if (d < 0) d = -d;
                if (d > had_avx2_err) had_avx2_err = d;
            }
        }
        if (feat.has_avx512f && feat.has_avx512bw && feat.has_avx512vl) {
            had16_matvec_avx512_i32(SLOANE_HAD_16_3, x, y_512);
            for (int j = 0; j < 16; ++j) {
                int32_t d = y_ref[j] - y_512[j];
                if (d < 0) d = -d;
                if (d > had_avx512_err) had_avx512_err = d;
            }
        }
#endif
    }

    /* 3. 16x16 Transpose (4x 8x8 AVX2 in-register vs Scalar) parity */
    int transpose_max_err = 0;
    _Alignas(64) int32_t m_src[256], m_ref[256], m_simd[256];
    for (int i = 0; i < 256; ++i) {
        m_src[i] = (int32_t)((int)(splitmix64_next(&rng) % 20001u) - 10000);
    }
    transpose_8x8_i32_scalar(m_src + 0 * 16 + 0, 16, m_ref + 0 * 16 + 0, 16);
    transpose_8x8_i32_scalar(m_src + 0 * 16 + 8, 16, m_ref + 8 * 16 + 0, 16);
    transpose_8x8_i32_scalar(m_src + 8 * 16 + 0, 16, m_ref + 0 * 16 + 8, 16);
    transpose_8x8_i32_scalar(m_src + 8 * 16 + 8, 16, m_ref + 8 * 16 + 8, 16);
    transpose_16x16_i32_dispatch(&feat, m_src, m_simd);
    for (int i = 0; i < 256; ++i) {
        int d = m_ref[i] - m_simd[i];
        if (d < 0) d = -d;
        if (d > transpose_max_err) transpose_max_err = d;
    }

    /* 4. 256-D 2-stage collapse check in C11: unsigned H256 o H16 vs Had3_256 * D * H16 */
    _Alignas(64) int8_t d256[256];
    _Alignas(64) int16_t strided_walsh[256];
    for (int i = 0; i < 256; ++i) {
        d256[i] = ((splitmix64_next(&rng) & 1ULL) == 0ULL) ? 1 : -1;
        strided_walsh[i] = ((i % 16) == 0) ? (int16_t)SYLVESTER_H16[1][i / 16] : 0;
    }
    int64_t y_uns_256[256], y_anti_256[256];
    int8_t ones256[256];
    memset(ones256, 1, sizeof(ones256));
    had256_2stage_scalar_i64(SYLVESTER_H16, ones256, SYLVESTER_H16, strided_walsh, y_uns_256);
    had256_2stage_scalar_i64(SLOANE_HAD_16_3, d256, SYLVESTER_H16, strided_walsh, y_anti_256);
    int uns_256_nz = 0, anti_256_nz = 0;
    int64_t uns_256_max = 0, anti_256_max = 0;
    for (int i = 0; i < 256; ++i) {
        int64_t a1 = (y_uns_256[i] < 0) ? -y_uns_256[i] : y_uns_256[i];
        int64_t a2 = (y_anti_256[i] < 0) ? -y_anti_256[i] : y_anti_256[i];
        if (a1 != 0) ++uns_256_nz;
        if (a2 != 0) ++anti_256_nz;
        if (a1 > uns_256_max) uns_256_max = a1;
        if (a2 > anti_256_max) anti_256_max = a2;
    }

    /* 5. Split-scale Exact-16 dot-product parity & u <= 128 vs u = 129 guard */
    enum { K_TEST = 256, N_VECS = 256 };
    _Alignas(64) uint8_t u_buf[K_TEST];
    _Alignas(64) int8_t s_buf[K_TEST];
    _Alignas(64) int16_t u_sc[K_TEST / 16];
    _Alignas(64) int16_t s_sc[K_TEST / 16];

    int64_t split_avx2_max_err = 0;
    int64_t split_512bw_max_err = 0;
    int64_t split_512vnni_max_err = 0;
    uint64_t split_checksum = 0;

    for (int v = 0; v < N_VECS; ++v) {
        for (int i = 0; i < K_TEST; ++i) {
            uint64_t r = splitmix64_next(&rng);
            u_buf[i] = (uint8_t)(r % 129u); /* strictly [0..128] */
            s_buf[i] = (int8_t)((int)((r >> 8) & 0xFFu) - 128);
        }
        for (int g = 0; g < K_TEST / 16; ++g) {
            uint64_t r = splitmix64_next(&rng);
            u_sc[g] = (int16_t)((int)(r % 31u) - 15);
            s_sc[g] = (int16_t)((int)((r >> 8) % 31u) - 15);
        }
        int64_t ref = split_scale16_u8s8_scalar_i64(u_buf, u_sc, s_buf, s_sc, K_TEST);
        split_checksum ^= (uint64_t)ref + 0x9e3779b97f4a7c15ULL + (split_checksum << 6) + (split_checksum >> 2);
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
        if (feat.has_avx2) {
            int64_t val = 0;
            if (split_scale16_u8s8_avx2_guarded(u_buf, u_sc, s_buf, s_sc, K_TEST, &val) != S216_OK) return 10;
            int64_t d = ref - val;
            if (d < 0) d = -d;
            if (d > split_avx2_max_err) split_avx2_max_err = d;
        }
        if (feat.has_avx512f && feat.has_avx512bw && feat.has_avx512vl) {
            int64_t val = 0;
            if (split_scale16_u8s8_avx512bw_guarded(u_buf, u_sc, s_buf, s_sc, K_TEST, &val) != S216_OK) return 11;
            int64_t d = ref - val;
            if (d < 0) d = -d;
            if (d > split_512bw_max_err) split_512bw_max_err = d;
        }
        if (feat.has_avx512f && feat.has_avx512bw && feat.has_avx512vl && feat.has_avx512vnni) {
            int64_t val = 0;
            if (split_scale16_u8s8_avx512vnni(u_buf, u_sc, s_buf, s_sc, K_TEST, &val) != S216_OK) return 12;
            int64_t d = ref - val;
            if (d < 0) d = -d;
            if (d > split_512vnni_max_err) split_512vnni_max_err = d;
        }
#endif
    }

    /* Exact boundary: u=128 accepted (0 drift), u=129 rejected by guard (and raw VPMADDUBSW drifts +256) */
    _Alignas(64) uint8_t b_u[64];
    _Alignas(64) int8_t b_s[64];
    _Alignas(64) int16_t b_sc[4] = {1, 1, 1, 1};
    memset(b_u, 0, sizeof(b_u));
    memset(b_s, 0, sizeof(b_s));
    b_u[0] = 128u; b_u[1] = 128u;
    b_s[0] = -128; b_s[1] = -128;
    int guard_u128_rc = s216_guard_u8_maddubs_domain(b_u, 64);
    int64_t u128_scalar = split_scale16_u8s8_scalar_i64(b_u, b_sc, b_s, b_sc, 64);
    int64_t u128_bw_val = u128_scalar;
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
    if (feat.has_avx512bw && feat.has_avx512vl) {
        if (split_scale16_u8s8_avx512bw_guarded(b_u, b_sc, b_s, b_sc, 64, &u128_bw_val) != S216_OK) return 13;
    }
#endif

    b_u[0] = 129u; b_u[1] = 129u;
    int guard_u129_rc = s216_guard_u8_maddubs_domain(b_u, 64);
    int64_t u129_dummy = 0;
    int u129_bw_guarded_rc = S216_ERR_U8_SAT_OVERFLOW;
    int64_t u129_scalar = split_scale16_u8s8_scalar_i64(b_u, b_sc, b_s, b_sc, 64);
    int64_t u129_raw_maddubs = -32768;
    int64_t u129_vnni = u129_scalar;
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
    if (feat.has_avx512bw && feat.has_avx512vl) {
        u129_bw_guarded_rc = split_scale16_u8s8_avx512bw_guarded(b_u, b_sc, b_s, b_sc, 64, &u129_dummy);
        u129_raw_maddubs = (int64_t)dot_u8s8_avx512bw_maddubs_raw(b_u, b_s, 64);
    } else if (feat.has_avx2) {
        u129_bw_guarded_rc = split_scale16_u8s8_avx2_guarded(b_u, b_sc, b_s, b_sc, 64, &u129_dummy);
        u129_raw_maddubs = (int64_t)dot_u8s8_avx2_maddubs_raw(b_u, b_s, 64);
    }
    if (feat.has_avx512vnni && feat.has_avx512bw && feat.has_avx512vl) {
        u129_vnni = (int64_t)dot_u8s8_avx512vnni_raw(b_u, b_s, 64);
    }
#endif

    /* Full [0..255] drift demo on non-VNNI vs VNNI (256 vectors, K=256) */
    int full_u8_bw_drift_vecs = 0;
    int full_u8_vnni_drift_vecs = 0;
    for (int v = 0; v < 256; ++v) {
        for (int i = 0; i < K_TEST; ++i) {
            uint64_t r = splitmix64_next(&rng);
            u_buf[i] = (uint8_t)(r & 0xFFu);
            s_buf[i] = (int8_t)((int)((r >> 8) & 0xFFu) - 128);
        }
        int64_t exact_d = 0;
        for (int i = 0; i < K_TEST; ++i) exact_d += (int64_t)u_buf[i] * (int64_t)s_buf[i];
#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
        if (feat.has_avx512bw && feat.has_avx512vl) {
            if ((int64_t)dot_u8s8_avx512bw_maddubs_raw(u_buf, s_buf, K_TEST) != exact_d) ++full_u8_bw_drift_vecs;
        } else if (feat.has_avx2) {
            if ((int64_t)dot_u8s8_avx2_maddubs_raw(u_buf, s_buf, K_TEST) != exact_d) ++full_u8_bw_drift_vecs;
        }
        if (feat.has_avx512vnni && feat.has_avx512bw && feat.has_avx512vl) {
            if ((int64_t)dot_u8s8_avx512vnni_raw(u_buf, s_buf, K_TEST) != exact_d) ++full_u8_vnni_drift_vecs;
        }
#else
        (void)exact_d;
#endif
    }

    /* 6. SWAR127 domain guard check */
    uint64_t swar_valid = 0x7F01402010080402ULL; /* all bytes in [1..127] */
    uint64_t swar_zero  = 0x7F01402010000402ULL; /* byte 2 is 0 */
    uint64_t swar_128   = 0x7F01402010800402ULL; /* byte 2 is 128 */
    uint64_t swar_out_valid = 0;
    uint64_t swar_out_zero = 0;
    uint64_t swar_out_128 = 0;
    int swar_ok_rc = swar127_negate_u64_checked(swar_valid, &swar_out_valid);
    int swar_zero_rc = swar127_negate_u64_checked(swar_zero, &swar_out_zero);
    int swar_128_rc = swar127_negate_u64_checked(swar_128, &swar_out_128);

    /* 7. GF(2^61-1) Freivalds split-scale GEMV test (64 faults injected) */
    int freivalds_detected = run_freivalds_split_scale_gemv_test(&feat);

    /* Optional uncontrolled laptop throughput micro-benchmark (integer picoseconds/op) */
    int64_t ps_had16_scalar = 0, ps_had16_avx2 = 0, ps_had16_avx512 = 0;
    int64_t ps_dot4096_scalar = 0, ps_dot4096_avx2 = 0, ps_dot4096_avx512bw = 0, ps_dot4096_avx512vnni = 0;
    int64_t ps_tr16_scalar = 0, ps_tr16_avx2 = 0;
    uint64_t bench_sink = 0;
    if (do_bench) {
        enum { ITERS_HAD = 100000, ITERS_DOT = 50000, ITERS_TR = 50000, K_BENCH = 4096 };
        _Alignas(64) int16_t bx[16];
        _Alignas(64) int32_t by[16];
        _Alignas(64) uint8_t bu[K_BENCH];
        _Alignas(64) int8_t bs[K_BENCH];
        _Alignas(64) int16_t busc[K_BENCH / 16];
        _Alignas(64) int16_t bssc[K_BENCH / 16];
        _Alignas(64) int32_t btr_src[256];
        _Alignas(64) int32_t btr_dst[256];
        for (int i = 0; i < 16; ++i) bx[i] = (int16_t)(i - 8);
        for (int i = 0; i < K_BENCH; ++i) {
            bu[i] = (uint8_t)(i % 129);
            bs[i] = (int8_t)((i % 255) - 127);
        }
        for (int g = 0; g < K_BENCH / 16; ++g) {
            busc[g] = (int16_t)((g % 16) + 1);
            bssc[g] = (int16_t)(16 - (g % 16));
        }
        for (int i = 0; i < 256; ++i) btr_src[i] = i - 128;

        int64_t t0 = now_ns_i64();
        for (int it = 0; it < ITERS_HAD; ++it) {
            bx[0] = (int16_t)(it & 31);
            had16_matvec_scalar_i32(SLOANE_HAD_16_3, bx, by);
            bench_sink += (uint64_t)(uint32_t)by[it & 15];
        }
        ps_had16_scalar = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_HAD;

#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
        if (feat.has_avx2) {
            t0 = now_ns_i64();
            for (int it = 0; it < ITERS_HAD; ++it) {
                bx[0] = (int16_t)(it & 31);
                had16_matvec_avx2_i32(SLOANE_HAD_16_3, bx, by);
                bench_sink += (uint64_t)(uint32_t)by[it & 15];
            }
            ps_had16_avx2 = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_HAD;
        }
        if (feat.has_avx512f && feat.has_avx512bw && feat.has_avx512vl) {
            t0 = now_ns_i64();
            for (int it = 0; it < ITERS_HAD; ++it) {
                bx[0] = (int16_t)(it & 31);
                had16_matvec_avx512_i32(SLOANE_HAD_16_3, bx, by);
                bench_sink += (uint64_t)(uint32_t)by[it & 15];
            }
            ps_had16_avx512 = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_HAD;
        }
#endif
        t0 = now_ns_i64();
        for (int it = 0; it < ITERS_DOT; ++it) {
            bu[it & 63] = (uint8_t)(it & 127);
            int64_t v = split_scale16_u8s8_scalar_i64(bu, busc, bs, bssc, K_BENCH);
            bench_sink += (uint64_t)v;
        }
        ps_dot4096_scalar = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_DOT;

#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
        if (feat.has_avx2) {
            t0 = now_ns_i64();
            for (int it = 0; it < ITERS_DOT; ++it) {
                bu[it & 63] = (uint8_t)(it & 127);
                int64_t v = 0;
                (void)split_scale16_u8s8_avx2_guarded(bu, busc, bs, bssc, K_BENCH, &v);
                bench_sink += (uint64_t)v;
            }
            ps_dot4096_avx2 = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_DOT;
        }
        if (feat.has_avx512f && feat.has_avx512bw && feat.has_avx512vl) {
            t0 = now_ns_i64();
            for (int it = 0; it < ITERS_DOT; ++it) {
                bu[it & 63] = (uint8_t)(it & 127);
                int64_t v = 0;
                (void)split_scale16_u8s8_avx512bw_guarded(bu, busc, bs, bssc, K_BENCH, &v);
                bench_sink += (uint64_t)v;
            }
            ps_dot4096_avx512bw = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_DOT;
        }
        if (feat.has_avx512f && feat.has_avx512bw && feat.has_avx512vl && feat.has_avx512vnni) {
            t0 = now_ns_i64();
            for (int it = 0; it < ITERS_DOT; ++it) {
                bu[it & 63] = (uint8_t)(it & 127);
                int64_t v = 0;
                (void)split_scale16_u8s8_avx512vnni(bu, busc, bs, bssc, K_BENCH, &v);
                bench_sink += (uint64_t)v;
            }
            ps_dot4096_avx512vnni = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_DOT;
        }
#endif
        t0 = now_ns_i64();
        for (int it = 0; it < ITERS_TR; ++it) {
            btr_src[0] = it;
            transpose_8x8_i32_scalar(btr_src + 0 * 16 + 0, 16, btr_dst + 0 * 16 + 0, 16);
            transpose_8x8_i32_scalar(btr_src + 0 * 16 + 8, 16, btr_dst + 8 * 16 + 0, 16);
            transpose_8x8_i32_scalar(btr_src + 8 * 16 + 0, 16, btr_dst + 0 * 16 + 8, 16);
            transpose_8x8_i32_scalar(btr_src + 8 * 16 + 8, 16, btr_dst + 8 * 16 + 8, 16);
            bench_sink += (uint64_t)(uint32_t)btr_dst[it & 255];
        }
        ps_tr16_scalar = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_TR;

#if S216_X86_64 && (defined(__GNUC__) || defined(__clang__))
        if (feat.has_avx2) {
            t0 = now_ns_i64();
            for (int it = 0; it < ITERS_TR; ++it) {
                btr_src[0] = it;
                transpose_8x8_i32_avx2(btr_src + 0 * 16 + 0, 16, btr_dst + 0 * 16 + 0, 16);
                transpose_8x8_i32_avx2(btr_src + 0 * 16 + 8, 16, btr_dst + 8 * 16 + 0, 16);
                transpose_8x8_i32_avx2(btr_src + 8 * 16 + 0, 16, btr_dst + 0 * 16 + 8, 16);
                transpose_8x8_i32_avx2(btr_src + 8 * 16 + 8, 16, btr_dst + 8 * 16 + 8, 16);
                bench_sink += (uint64_t)(uint32_t)btr_dst[it & 255];
            }
            ps_tr16_avx2 = ((now_ns_i64() - t0) * 1000LL) / (int64_t)ITERS_TR;
        }
#endif
    }

    printf("{\n");
    printf("  \"cpu_features\": {\"avx2\": %d, \"avx512f\": %d, \"avx512bw\": %d, \"avx512vl\": %d, \"avx512vnni\": %d},\n",
           feat.has_avx2, feat.has_avx512f, feat.has_avx512bw, feat.has_avx512vl, feat.has_avx512vnni);
    printf("  \"orthogonality\": {\"had16_3_err\": %d, \"sylvester_err\": %d},\n", had3_orth_err, sylv_orth_err);
    printf("  \"had16_3_matvec_parity\": {\"avx2_max_abs_err\": %d, \"avx512_max_abs_err\": %d, \"checksum\": \"0x%016" PRIx64 "\"},\n",
           had_avx2_err, had_avx512_err, had16_3_probe_checksum);
    printf("  \"transpose_16x16_parity\": {\"max_abs_err\": %d},\n", transpose_max_err);
    printf("  \"rht256_strided_walsh\": {\"unsigned_nz\": %d, \"unsigned_max_abs\": %" PRId64 ", \"anticollapse_nz\": %d, \"anticollapse_max_abs\": %" PRId64 "},\n",
           uns_256_nz, uns_256_max, anti_256_nz, anti_256_max);
    printf("  \"split_scale16_parity\": {\"k\": %d, \"n_vecs\": %d, \"avx2_max_abs_err\": %" PRId64 ", \"avx512bw_max_abs_err\": %" PRId64 ", \"avx512vnni_max_abs_err\": %" PRId64 ", \"checksum\": \"0x%016" PRIx64 "\"},\n",
           K_TEST, N_VECS, split_avx2_max_err, split_512bw_max_err, split_512vnni_max_err, split_checksum);
    printf("  \"u128_maddubs_guard\": {\"u128_rc\": %d, \"u128_scalar\": %" PRId64 ", \"u128_avx512bw\": %" PRId64 ", \"u129_guard_rc\": %d, \"u129_bw_guarded_rc\": %d, \"u129_scalar\": %" PRId64 ", \"u129_raw_maddubs\": %" PRId64 ", \"u129_vnni\": %" PRId64 ", \"full_u8_bw_drift_vecs\": %d, \"full_u8_vnni_drift_vecs\": %d},\n",
           guard_u128_rc, u128_scalar, u128_bw_val, guard_u129_rc, u129_bw_guarded_rc, u129_scalar, u129_raw_maddubs, u129_vnni, full_u8_bw_drift_vecs, full_u8_vnni_drift_vecs);
    printf("  \"swar127_guard\": {\"valid_rc\": %d, \"valid_neg_hex\": \"0x%016" PRIx64 "\", \"zero_rc\": %d, \"val128_rc\": %d},\n",
           swar_ok_rc, swar_out_valid, swar_zero_rc, swar_128_rc);
    printf("  \"freivalds_gf61\": {\"detected_faults\": %d, \"injected_faults\": 64}", freivalds_detected);
    if (do_bench) {
        printf(",\n  \"uncontrolled_bench_ps\": {\"had16_scalar\": %" PRId64 ", \"had16_avx2\": %" PRId64 ", \"had16_avx512\": %" PRId64 ", \"split_dot4096_scalar\": %" PRId64 ", \"split_dot4096_avx2\": %" PRId64 ", \"split_dot4096_avx512bw\": %" PRId64 ", \"split_dot4096_avx512vnni\": %" PRId64 ", \"transpose16_scalar\": %" PRId64 ", \"transpose16_avx2\": %" PRId64 ", \"sink\": \"0x%016" PRIx64 "\"}\n",
               ps_had16_scalar, ps_had16_avx2, ps_had16_avx512, ps_dot4096_scalar, ps_dot4096_avx2, ps_dot4096_avx512bw, ps_dot4096_avx512vnni, ps_tr16_scalar, ps_tr16_avx2, bench_sink);
    } else {
        printf("\n");
    }
    printf("}\n");
    return 0;
}
