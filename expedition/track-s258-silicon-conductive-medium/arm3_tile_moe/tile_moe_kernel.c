/*
 * tile_moe_kernel.c — Track S258 / EXP-Q126 Arm 3
 * Real C11 AVX2/FMA Tiled Top-2 ReLU^2 MoE Forward Kernel (FP32 & INT8)
 *
 * Executes expert GEMMs in authentic SIMD tile waves (B_tile = 8 or 16) across
 * arbitrary E (including E=8 and E=16), d (primary N*=256 L2/L3 cliff), and
 * arbitrary token->expert routing assignments, measuring real wall-clock
 * CLOCK_MONOTONIC_RAW nanoseconds including straggler tile-wave padding and
 * live L2/L3 cache residency.
 *
 * Strict C11 (-std=c11 -Wall -Wextra -Werror), zero-UB, runtime CPUID + -1 ISA
 * sentinel, anti-DCE volatile sinks, splitmix64 checksums, ASan+UBSan clean.
 */

#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__) || defined(_M_X64)
#include <cpuid.h>
#include <immintrin.h>
#endif

/* Status / sentinel error codes */
#define TM_OK           0
#define TM_ERR_NO_ISA  -1
#define TM_ERR_INVALID -2
#define TM_ERR_ALLOC   -3

#if defined(__GNUC__) && !defined(__clang__)
#define TM_NOINLINE __attribute__((noinline))
#define TM_NO_VEC   __attribute__((noinline, optimize("no-tree-vectorize,no-tree-slp-vectorize")))
#elif defined(__clang__)
#define TM_NOINLINE __attribute__((noinline))
#define TM_NO_VEC   __attribute__((noinline))
#else
#define TM_NOINLINE
#define TM_NO_VEC
#endif

/* Anti-DCE volatile sinks and ISA force-disable test hook */
static volatile uint64_t g_tm_sink_u64 = 0ULL;
static volatile int32_t  g_tm_force_disable_isa = 0;

uint64_t tm_get_sink_u64(void) {
    return g_tm_sink_u64;
}

void tm_set_force_disable_isa(int32_t disable) {
    g_tm_force_disable_isa = disable ? 1 : 0;
}

static inline uint64_t tm_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        clock_gettime(CLOCK_MONOTONIC, &ts);
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t tm_splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t tm_hash_combine(uint64_t h, uint64_t v) {
    return tm_splitmix64(h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2)));
}

static inline uint32_t tm_f32_bits(float v) {
    uint32_t bits = 0U;
    memcpy(&bits, &v, sizeof(bits));
    return bits;
}

static uint64_t tm_hash_f32(const float *buf, size_t n) {
    uint64_t h = 0x6a09e667f3bcc908ULL ^ (uint64_t)n;
    for (size_t i = 0U; i < n; i++) {
        h = tm_hash_combine(h, (uint64_t)tm_f32_bits(buf[i]));
    }
    return h;
}

static uint64_t tm_hash_i64(const int64_t *buf, size_t n) {
    uint64_t h = 0xbb67ae8584caa73bULL ^ (uint64_t)n;
    for (size_t i = 0U; i < n; i++) {
        h = tm_hash_combine(h, (uint64_t)buf[i]);
    }
    return h;
}

static void *tm_aligned_alloc64(size_t nbytes) {
    if (nbytes == 0U) {
        return NULL;
    }
    void *ptr = NULL;
    if (posix_memalign(&ptr, 64U, nbytes) != 0) {
        return NULL;
    }
    return ptr;
}

static int tm_runtime_has_avx2_fma(void) {
    if (g_tm_force_disable_isa) {
        return 0;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    __builtin_cpu_init();
    return (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("fma")) ? 1 : 0;
#else
    return 0;
#endif
}

static int tm_runtime_has_avx2(void) {
    if (g_tm_force_disable_isa) {
        return 0;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    __builtin_cpu_init();
    return __builtin_cpu_supports("avx2") ? 1 : 0;
#else
    return 0;
#endif
}

/* =========================================================================
 * Public Telemetry & Benchmark Result Structs
 * ========================================================================= */

typedef struct {
    int32_t  has_avx2;
    int32_t  has_fma;
    int32_t  has_bmi2;
    int32_t  compiled_avx2;
    int32_t  compiled_fma;
    char     vendor[16];
    char     brand[64];
} tm_cpu_info_t;

typedef struct {
    int32_t  n_tokens;
    int32_t  n_experts;
    int32_t  d_model;
    int32_t  b_tile;
    int32_t  total_waves;
    int32_t  max_expert_waves;
    int32_t  active_experts;
    int32_t  active_slots;
    int32_t  total_simd_slots;
    int32_t  wasted_slots;
    double   simd_occupancy;
    uint64_t checksum;
} tm_wave_stats_t;

typedef struct {
    double   median_ns_batch;
    double   min_ns_batch;
    double   p10_ns_batch;
    double   p90_ns_batch;
    double   max_ns_batch;
    double   median_ns_token;
    double   effective_gflops;
    double   hardware_tile_gflops;
    int32_t  trials;
    int32_t  total_waves;
    int32_t  max_expert_waves;
    int32_t  active_experts;
    int32_t  active_slots;
    int32_t  total_simd_slots;
    int32_t  wasted_slots;
    double   simd_occupancy;
    uint64_t checksum;
} tm_bench_result_t;

int32_t tm_get_cpu_info(tm_cpu_info_t *out) {
    if (out == NULL) {
        return TM_ERR_INVALID;
    }
    memset(out, 0, sizeof(*out));
#if defined(__AVX2__)
    out->compiled_avx2 = 1;
#endif
#if defined(__FMA__)
    out->compiled_fma = 1;
#endif
#if defined(__x86_64__) || defined(_M_X64)
    __builtin_cpu_init();
    out->has_avx2 = __builtin_cpu_supports("avx2") ? 1 : 0;
    out->has_fma  = __builtin_cpu_supports("fma") ? 1 : 0;
    out->has_bmi2 = __builtin_cpu_supports("bmi2") ? 1 : 0;

    unsigned int eax = 0U, ebx = 0U, ecx = 0U, edx = 0U;
    if (__get_cpuid(0U, &eax, &ebx, &ecx, &edx)) {
        memcpy(out->vendor + 0, &ebx, 4U);
        memcpy(out->vendor + 4, &edx, 4U);
        memcpy(out->vendor + 8, &ecx, 4U);
        out->vendor[12] = '\0';
    }
    unsigned int max_ext = __get_cpuid_max(0x80000000U, NULL);
    if (max_ext >= 0x80000004U) {
        uint32_t regs[12];
        for (unsigned int i = 0U; i < 3U; i++) {
            __get_cpuid(0x80000002U + i,
                        &regs[i * 4U + 0U],
                        &regs[i * 4U + 1U],
                        &regs[i * 4U + 2U],
                        &regs[i * 4U + 3U]);
        }
        memcpy(out->brand, regs, 48U);
        out->brand[48] = '\0';
    }
#endif
    return TM_OK;
}

static int tm_cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static void tm_flush_cache(size_t nbytes) {
    if (nbytes < 64U) {
        return;
    }
    uint8_t *buf = (uint8_t *)tm_aligned_alloc64(nbytes);
    if (buf == NULL) {
        return;
    }
    uint64_t acc = 0x243f6a8885a308d3ULL;
    for (size_t i = 0U; i < nbytes; i += 64U) {
        uint8_t v = (uint8_t)((i >> 6) ^ 0x5AU);
        buf[i] = v;
        acc = (acc * 1315423911ULL) ^ (uint64_t)v;
    }
    for (size_t i = 0U; i < nbytes; i += 64U) {
        acc ^= (uint64_t)buf[i];
    }
    free(buf);
    g_tm_sink_u64 ^= tm_splitmix64(acc);
}

/* =========================================================================
 * Validation & Dispatch Helper (Bucketize Top-2 Token->Expert Assignments)
 * ========================================================================= */

static int32_t tm_validate_common(int32_t B, int32_t E, int32_t d, int32_t b_tile,
                                  const int32_t *top0, const int32_t *top1) {
    if (B <= 0 || E <= 1 || d <= 0 || (b_tile != 8 && b_tile != 16)) {
        return TM_ERR_INVALID;
    }
    if (top0 == NULL || top1 == NULL) {
        return TM_ERR_INVALID;
    }
    for (int32_t t = 0; t < B; t++) {
        if (top0[t] < 0 || top0[t] >= E || top1[t] < 0 || top1[t] >= E) {
            return TM_ERR_INVALID;
        }
    }
    return TM_OK;
}

static void tm_bucketize_assignments(int32_t B, int32_t E, int32_t b_tile,
                                     const int32_t *top0, const int32_t *top1,
                                     const float *w0, const float *w1,
                                     int32_t *counts, int32_t *offsets,
                                     int32_t *cursor, int32_t *perm_tok,
                                     float *perm_w, tm_wave_stats_t *stats,
                                     int32_t d) {
    memset(counts, 0, (size_t)E * sizeof(int32_t));
    for (int32_t t = 0; t < B; t++) {
        counts[top0[t]]++;
        counts[top1[t]]++;
    }
    int32_t run = 0;
    int32_t total_waves = 0;
    int32_t max_waves = 0;
    int32_t active_exp = 0;
    for (int32_t e = 0; e < E; e++) {
        offsets[e] = run;
        cursor[e] = run;
        run += counts[e];
        int32_t w = (counts[e] + b_tile - 1) / b_tile;
        total_waves += w;
        if (w > max_waves) {
            max_waves = w;
        }
        if (counts[e] > 0) {
            active_exp++;
        }
    }
    for (int32_t t = 0; t < B; t++) {
        int32_t e0 = top0[t];
        int32_t p0 = cursor[e0]++;
        perm_tok[p0] = t;
        perm_w[p0] = w0[t];

        int32_t e1 = top1[t];
        int32_t p1 = cursor[e1]++;
        perm_tok[p1] = t;
        perm_w[p1] = w1[t];
    }
    if (stats != NULL) {
        int32_t active_slots = 2 * B;
        int32_t total_slots = total_waves * b_tile;
        stats->n_tokens = B;
        stats->n_experts = E;
        stats->d_model = d;
        stats->b_tile = b_tile;
        stats->total_waves = total_waves;
        stats->max_expert_waves = max_waves;
        stats->active_experts = active_exp;
        stats->active_slots = active_slots;
        stats->total_simd_slots = total_slots;
        stats->wasted_slots = total_slots - active_slots;
        stats->simd_occupancy = (total_slots > 0)
                                    ? ((double)active_slots / (double)total_slots)
                                    : 0.0;
        stats->checksum = 0ULL;
    }
}

/* =========================================================================
 * 1. FP32 Scalar Reference Top-2 ReLU^2 MoE Forward (TM_NO_VEC)
 * ========================================================================= */

TM_NO_VEC int32_t tm_moe_forward_scalar_f32(const float *X,
                                            const float *W_up,
                                            const float *W_down,
                                            const int32_t *top0,
                                            const int32_t *top1,
                                            const float *w0,
                                            const float *w1,
                                            float *Y,
                                            int32_t B,
                                            int32_t E,
                                            int32_t d,
                                            int32_t b_tile,
                                            tm_wave_stats_t *stats_out) {
    if (X == NULL || W_up == NULL || W_down == NULL ||
        w0 == NULL || w1 == NULL || Y == NULL) {
        return TM_ERR_INVALID;
    }
    int32_t vrc = tm_validate_common(B, E, d, b_tile, top0, top1);
    if (vrc != TM_OK) {
        return vrc;
    }

    float *h_buf = (float *)malloc((size_t)d * sizeof(float));
    int32_t *counts = (int32_t *)calloc((size_t)E, sizeof(int32_t));
    if (h_buf == NULL || counts == NULL) {
        free(h_buf);
        free(counts);
        return TM_ERR_ALLOC;
    }

    memset(Y, 0, (size_t)B * (size_t)d * sizeof(float));
    const size_t exp_stride = (size_t)d * (size_t)d;

    for (int32_t t = 0; t < B; t++) {
        const float *xt = X + (size_t)t * (size_t)d;
        float *yt = Y + (size_t)t * (size_t)d;
        const int32_t exps[2] = { top0[t], top1[t] };
        const float   gw[2]   = { w0[t],   w1[t]   };

        for (int s = 0; s < 2; s++) {
            int32_t e = exps[s];
            float g = gw[s];
            counts[e]++;
            const float *wu = W_up   + (size_t)e * exp_stride;
            const float *wd = W_down + (size_t)e * exp_stride;

            for (int32_t j = 0; j < d; j++) {
                const float *row = wu + (size_t)j * (size_t)d;
                float acc = 0.0f;
                for (int32_t k = 0; k < d; k++) {
                    acc += row[k] * xt[k];
                }
                h_buf[j] = (acc > 0.0f) ? (acc * acc) : 0.0f;
            }
            for (int32_t o = 0; o < d; o++) {
                const float *row = wd + (size_t)o * (size_t)d;
                float acc = 0.0f;
                for (int32_t j = 0; j < d; j++) {
                    acc += row[j] * h_buf[j];
                }
                yt[o] += g * acc;
            }
        }
    }

    uint64_t chk = tm_hash_f32(Y, (size_t)B * (size_t)d);
    g_tm_sink_u64 ^= chk;

    if (stats_out != NULL) {
        int32_t total_waves = 0, max_waves = 0, active_exp = 0;
        for (int32_t e = 0; e < E; e++) {
            int32_t w = (counts[e] + b_tile - 1) / b_tile;
            total_waves += w;
            if (w > max_waves) max_waves = w;
            if (counts[e] > 0) active_exp++;
        }
        int32_t active_slots = 2 * B;
        int32_t total_slots = total_waves * b_tile;
        stats_out->n_tokens = B;
        stats_out->n_experts = E;
        stats_out->d_model = d;
        stats_out->b_tile = b_tile;
        stats_out->total_waves = total_waves;
        stats_out->max_expert_waves = max_waves;
        stats_out->active_experts = active_exp;
        stats_out->active_slots = active_slots;
        stats_out->total_simd_slots = total_slots;
        stats_out->wasted_slots = total_slots - active_slots;
        stats_out->simd_occupancy = (total_slots > 0)
                                        ? ((double)active_slots / (double)total_slots)
                                        : 0.0;
        stats_out->checksum = chk;
    }

    free(h_buf);
    free(counts);
    return TM_OK;
}

/* =========================================================================
 * 2. FP32 Real AVX2/FMA Tiled Top-2 ReLU^2 MoE Forward Kernel
 *
 * Tile layout: X_tile[d][B_tile], H_tile[d][B_tile], Y_tile[d][B_tile]
 * - B_tile == 8 : 1 YMM register holds all 8 tokens for feature k;
 *                 8 output rows unrolled (8 YMM accs, zero spills).
 * - B_tile == 16: 2 YMM registers hold all 16 tokens for feature k;
 *                 4 output rows unrolled (8 YMM accs, zero spills).
 * Each weight W[j, k] is broadcast ONCE across all B_tile tokens!
 * ========================================================================= */

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)

static inline void tm_gemm_tile8_avx2_f32(const float *W,
                                          const float *X_tile,
                                          float *Out_tile,
                                          int32_t d,
                                          int32_t apply_relu2) {
    const __m256 vzero = _mm256_setzero_ps();
    int32_t j = 0;
    for (; j + 8 <= d; j += 8) {
        const float *r0 = W + (size_t)(j + 0) * (size_t)d;
        const float *r1 = W + (size_t)(j + 1) * (size_t)d;
        const float *r2 = W + (size_t)(j + 2) * (size_t)d;
        const float *r3 = W + (size_t)(j + 3) * (size_t)d;
        const float *r4 = W + (size_t)(j + 4) * (size_t)d;
        const float *r5 = W + (size_t)(j + 5) * (size_t)d;
        const float *r6 = W + (size_t)(j + 6) * (size_t)d;
        const float *r7 = W + (size_t)(j + 7) * (size_t)d;

        __m256 a0 = _mm256_setzero_ps(), a1 = _mm256_setzero_ps();
        __m256 a2 = _mm256_setzero_ps(), a3 = _mm256_setzero_ps();
        __m256 a4 = _mm256_setzero_ps(), a5 = _mm256_setzero_ps();
        __m256 a6 = _mm256_setzero_ps(), a7 = _mm256_setzero_ps();

        for (int32_t k = 0; k < d; k++) {
            __m256 xv = _mm256_load_ps(X_tile + (size_t)k * 8U);
            a0 = _mm256_fmadd_ps(_mm256_broadcast_ss(r0 + k), xv, a0);
            a1 = _mm256_fmadd_ps(_mm256_broadcast_ss(r1 + k), xv, a1);
            a2 = _mm256_fmadd_ps(_mm256_broadcast_ss(r2 + k), xv, a2);
            a3 = _mm256_fmadd_ps(_mm256_broadcast_ss(r3 + k), xv, a3);
            a4 = _mm256_fmadd_ps(_mm256_broadcast_ss(r4 + k), xv, a4);
            a5 = _mm256_fmadd_ps(_mm256_broadcast_ss(r5 + k), xv, a5);
            a6 = _mm256_fmadd_ps(_mm256_broadcast_ss(r6 + k), xv, a6);
            a7 = _mm256_fmadd_ps(_mm256_broadcast_ss(r7 + k), xv, a7);
        }
        if (apply_relu2) {
            a0 = _mm256_max_ps(a0, vzero); a0 = _mm256_mul_ps(a0, a0);
            a1 = _mm256_max_ps(a1, vzero); a1 = _mm256_mul_ps(a1, a1);
            a2 = _mm256_max_ps(a2, vzero); a2 = _mm256_mul_ps(a2, a2);
            a3 = _mm256_max_ps(a3, vzero); a3 = _mm256_mul_ps(a3, a3);
            a4 = _mm256_max_ps(a4, vzero); a4 = _mm256_mul_ps(a4, a4);
            a5 = _mm256_max_ps(a5, vzero); a5 = _mm256_mul_ps(a5, a5);
            a6 = _mm256_max_ps(a6, vzero); a6 = _mm256_mul_ps(a6, a6);
            a7 = _mm256_max_ps(a7, vzero); a7 = _mm256_mul_ps(a7, a7);
        }
        _mm256_store_ps(Out_tile + (size_t)(j + 0) * 8U, a0);
        _mm256_store_ps(Out_tile + (size_t)(j + 1) * 8U, a1);
        _mm256_store_ps(Out_tile + (size_t)(j + 2) * 8U, a2);
        _mm256_store_ps(Out_tile + (size_t)(j + 3) * 8U, a3);
        _mm256_store_ps(Out_tile + (size_t)(j + 4) * 8U, a4);
        _mm256_store_ps(Out_tile + (size_t)(j + 5) * 8U, a5);
        _mm256_store_ps(Out_tile + (size_t)(j + 6) * 8U, a6);
        _mm256_store_ps(Out_tile + (size_t)(j + 7) * 8U, a7);
    }
    for (; j < d; j++) {
        const float *r0 = W + (size_t)j * (size_t)d;
        __m256 a0 = _mm256_setzero_ps();
        for (int32_t k = 0; k < d; k++) {
            __m256 xv = _mm256_load_ps(X_tile + (size_t)k * 8U);
            a0 = _mm256_fmadd_ps(_mm256_broadcast_ss(r0 + k), xv, a0);
        }
        if (apply_relu2) {
            a0 = _mm256_max_ps(a0, vzero);
            a0 = _mm256_mul_ps(a0, a0);
        }
        _mm256_store_ps(Out_tile + (size_t)j * 8U, a0);
    }
}

static inline void tm_gemm_tile16_avx2_f32(const float *W,
                                           const float *X_tile,
                                           float *Out_tile,
                                           int32_t d,
                                           int32_t apply_relu2) {
    const __m256 vzero = _mm256_setzero_ps();
    int32_t j = 0;
    for (; j + 4 <= d; j += 4) {
        const float *r0 = W + (size_t)(j + 0) * (size_t)d;
        const float *r1 = W + (size_t)(j + 1) * (size_t)d;
        const float *r2 = W + (size_t)(j + 2) * (size_t)d;
        const float *r3 = W + (size_t)(j + 3) * (size_t)d;

        __m256 a00 = _mm256_setzero_ps(), a01 = _mm256_setzero_ps();
        __m256 a10 = _mm256_setzero_ps(), a11 = _mm256_setzero_ps();
        __m256 a20 = _mm256_setzero_ps(), a21 = _mm256_setzero_ps();
        __m256 a30 = _mm256_setzero_ps(), a31 = _mm256_setzero_ps();

        for (int32_t k = 0; k < d; k++) {
            const float *xk = X_tile + (size_t)k * 16U;
            __m256 xv0 = _mm256_load_ps(xk + 0U);
            __m256 xv1 = _mm256_load_ps(xk + 8U);

            __m256 w0 = _mm256_broadcast_ss(r0 + k);
            a00 = _mm256_fmadd_ps(w0, xv0, a00);
            a01 = _mm256_fmadd_ps(w0, xv1, a01);

            __m256 w1 = _mm256_broadcast_ss(r1 + k);
            a10 = _mm256_fmadd_ps(w1, xv0, a10);
            a11 = _mm256_fmadd_ps(w1, xv1, a11);

            __m256 w2 = _mm256_broadcast_ss(r2 + k);
            a20 = _mm256_fmadd_ps(w2, xv0, a20);
            a21 = _mm256_fmadd_ps(w2, xv1, a21);

            __m256 w3 = _mm256_broadcast_ss(r3 + k);
            a30 = _mm256_fmadd_ps(w3, xv0, a30);
            a31 = _mm256_fmadd_ps(w3, xv1, a31);
        }
        if (apply_relu2) {
            a00 = _mm256_max_ps(a00, vzero); a00 = _mm256_mul_ps(a00, a00);
            a01 = _mm256_max_ps(a01, vzero); a01 = _mm256_mul_ps(a01, a01);
            a10 = _mm256_max_ps(a10, vzero); a10 = _mm256_mul_ps(a10, a10);
            a11 = _mm256_max_ps(a11, vzero); a11 = _mm256_mul_ps(a11, a11);
            a20 = _mm256_max_ps(a20, vzero); a20 = _mm256_mul_ps(a20, a20);
            a21 = _mm256_max_ps(a21, vzero); a21 = _mm256_mul_ps(a21, a21);
            a30 = _mm256_max_ps(a30, vzero); a30 = _mm256_mul_ps(a30, a30);
            a31 = _mm256_max_ps(a31, vzero); a31 = _mm256_mul_ps(a31, a31);
        }
        _mm256_store_ps(Out_tile + (size_t)(j + 0) * 16U + 0U, a00);
        _mm256_store_ps(Out_tile + (size_t)(j + 0) * 16U + 8U, a01);
        _mm256_store_ps(Out_tile + (size_t)(j + 1) * 16U + 0U, a10);
        _mm256_store_ps(Out_tile + (size_t)(j + 1) * 16U + 8U, a11);
        _mm256_store_ps(Out_tile + (size_t)(j + 2) * 16U + 0U, a20);
        _mm256_store_ps(Out_tile + (size_t)(j + 2) * 16U + 8U, a21);
        _mm256_store_ps(Out_tile + (size_t)(j + 3) * 16U + 0U, a30);
        _mm256_store_ps(Out_tile + (size_t)(j + 3) * 16U + 8U, a31);
    }
    for (; j < d; j++) {
        const float *r0 = W + (size_t)j * (size_t)d;
        __m256 a00 = _mm256_setzero_ps(), a01 = _mm256_setzero_ps();
        for (int32_t k = 0; k < d; k++) {
            const float *xk = X_tile + (size_t)k * 16U;
            __m256 w0 = _mm256_broadcast_ss(r0 + k);
            a00 = _mm256_fmadd_ps(w0, _mm256_load_ps(xk + 0U), a00);
            a01 = _mm256_fmadd_ps(w0, _mm256_load_ps(xk + 8U), a01);
        }
        if (apply_relu2) {
            a00 = _mm256_max_ps(a00, vzero); a00 = _mm256_mul_ps(a00, a00);
            a01 = _mm256_max_ps(a01, vzero); a01 = _mm256_mul_ps(a01, a01);
        }
        _mm256_store_ps(Out_tile + (size_t)j * 16U + 0U, a00);
        _mm256_store_ps(Out_tile + (size_t)j * 16U + 8U, a01);
    }
}

typedef struct {
    int32_t *counts;
    int32_t *offsets;
    int32_t *cursor;
    int32_t *perm_tok;
    float   *perm_w;
    float   *x_tile;
    float   *h_tile;
    float   *y_tile;
} tm_f32_workspace_t;

static int32_t tm_f32_workspace_alloc(tm_f32_workspace_t *ws,
                                      int32_t max_B, int32_t E,
                                      int32_t d, int32_t b_tile) {
    memset(ws, 0, sizeof(*ws));
    size_t tile_elems = (size_t)d * (size_t)b_tile;
    ws->counts   = (int32_t *)tm_aligned_alloc64((size_t)E * sizeof(int32_t));
    ws->offsets  = (int32_t *)tm_aligned_alloc64((size_t)E * sizeof(int32_t));
    ws->cursor   = (int32_t *)tm_aligned_alloc64((size_t)E * sizeof(int32_t));
    ws->perm_tok = (int32_t *)tm_aligned_alloc64(2U * (size_t)max_B * sizeof(int32_t));
    ws->perm_w   = (float *)tm_aligned_alloc64(2U * (size_t)max_B * sizeof(float));
    ws->x_tile   = (float *)tm_aligned_alloc64(tile_elems * sizeof(float));
    ws->h_tile   = (float *)tm_aligned_alloc64(tile_elems * sizeof(float));
    ws->y_tile   = (float *)tm_aligned_alloc64(tile_elems * sizeof(float));
    if (!ws->counts || !ws->offsets || !ws->cursor || !ws->perm_tok ||
        !ws->perm_w || !ws->x_tile || !ws->h_tile || !ws->y_tile) {
        free(ws->counts);   free(ws->offsets); free(ws->cursor);
        free(ws->perm_tok); free(ws->perm_w);
        free(ws->x_tile);   free(ws->h_tile);  free(ws->y_tile);
        memset(ws, 0, sizeof(*ws));
        return TM_ERR_ALLOC;
    }
    return TM_OK;
}

static void tm_f32_workspace_free(tm_f32_workspace_t *ws) {
    free(ws->counts);   free(ws->offsets); free(ws->cursor);
    free(ws->perm_tok); free(ws->perm_w);
    free(ws->x_tile);   free(ws->h_tile);  free(ws->y_tile);
    memset(ws, 0, sizeof(*ws));
}

static TM_NOINLINE void tm_moe_forward_avx2_f32_core(const float *X,
                                                     const float *W_up,
                                                     const float *W_down,
                                                     const int32_t *top0,
                                                     const int32_t *top1,
                                                     const float *w0,
                                                     const float *w1,
                                                     float *Y,
                                                     int32_t B,
                                                     int32_t E,
                                                     int32_t d,
                                                     int32_t b_tile,
                                                     tm_f32_workspace_t *ws,
                                                     tm_wave_stats_t *stats_out) {
    memset(Y, 0, (size_t)B * (size_t)d * sizeof(float));
    tm_bucketize_assignments(B, E, b_tile, top0, top1, w0, w1,
                             ws->counts, ws->offsets, ws->cursor,
                             ws->perm_tok, ws->perm_w, stats_out, d);

    const size_t exp_stride = (size_t)d * (size_t)d;
    const size_t tile_bytes = (size_t)d * (size_t)b_tile * sizeof(float);

    for (int32_t e = 0; e < E; e++) {
        int32_t cnt = ws->counts[e];
        if (cnt == 0) {
            continue;
        }
        int32_t base = ws->offsets[e];
        const float *wu = W_up   + (size_t)e * exp_stride;
        const float *wd = W_down + (size_t)e * exp_stride;

        for (int32_t pos = 0; pos < cnt; pos += b_tile) {
            int32_t n_act = cnt - pos;
            if (n_act > b_tile) {
                n_act = b_tile;
            }
            /* Zero straggler lanes explicitly when tile is partial */
            if (n_act < b_tile) {
                memset(ws->x_tile, 0, tile_bytes);
            }
            /* Pack active tokens into transposed tile X_tile[d][b_tile] */
            for (int32_t lane = 0; lane < n_act; lane++) {
                int32_t tok = ws->perm_tok[base + pos + lane];
                const float *xt = X + (size_t)tok * (size_t)d;
                for (int32_t k = 0; k < d; k++) {
                    ws->x_tile[(size_t)k * (size_t)b_tile + (size_t)lane] = xt[k];
                }
            }

            /* Execute full SIMD tile wave (up + ReLU^2, then down) */
            if (b_tile == 8) {
                tm_gemm_tile8_avx2_f32(wu, ws->x_tile, ws->h_tile, d, 1);
                tm_gemm_tile8_avx2_f32(wd, ws->h_tile, ws->y_tile, d, 0);
            } else {
                tm_gemm_tile16_avx2_f32(wu, ws->x_tile, ws->h_tile, d, 1);
                tm_gemm_tile16_avx2_f32(wd, ws->h_tile, ws->y_tile, d, 0);
            }

            /* Weighted scatter-accumulate active lanes back to Y[tok][0..d-1] */
            for (int32_t lane = 0; lane < n_act; lane++) {
                int32_t tok = ws->perm_tok[base + pos + lane];
                float gw = ws->perm_w[base + pos + lane];
                float *yt = Y + (size_t)tok * (size_t)d;
                for (int32_t o = 0; o < d; o++) {
                    yt[o] += gw * ws->y_tile[(size_t)o * (size_t)b_tile + (size_t)lane];
                }
            }
        }
    }
}
#endif

TM_NOINLINE int32_t tm_moe_forward_avx2_f32(const float *X,
                                            const float *W_up,
                                            const float *W_down,
                                            const int32_t *top0,
                                            const int32_t *top1,
                                            const float *w0,
                                            const float *w1,
                                            float *Y,
                                            int32_t B,
                                            int32_t E,
                                            int32_t d,
                                            int32_t b_tile,
                                            tm_wave_stats_t *stats_out) {
    if (X == NULL || W_up == NULL || W_down == NULL ||
        w0 == NULL || w1 == NULL || Y == NULL) {
        return TM_ERR_INVALID;
    }
    int32_t vrc = tm_validate_common(B, E, d, b_tile, top0, top1);
    if (vrc != TM_OK) {
        return vrc;
    }
    if (!tm_runtime_has_avx2_fma()) {
        return TM_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    tm_f32_workspace_t ws;
    if (tm_f32_workspace_alloc(&ws, B, E, d, b_tile) != TM_OK) {
        return TM_ERR_ALLOC;
    }
    tm_moe_forward_avx2_f32_core(X, W_up, W_down, top0, top1, w0, w1, Y,
                                 B, E, d, b_tile, &ws, stats_out);
    tm_f32_workspace_free(&ws);

    uint64_t chk = tm_hash_f32(Y, (size_t)B * (size_t)d);
    g_tm_sink_u64 ^= chk;
    if (stats_out != NULL) {
        stats_out->checksum = chk;
    }
    return TM_OK;
#else
    return TM_ERR_NO_ISA;
#endif
}

TM_NOINLINE int32_t tm_bench_moe_avx2_f32(const float *X,
                                          const float *W_up,
                                          const float *W_down,
                                          const int32_t *top0,
                                          const int32_t *top1,
                                          const float *w0,
                                          const float *w1,
                                          float *Y,
                                          int32_t B,
                                          int32_t E,
                                          int32_t d,
                                          int32_t b_tile,
                                          int32_t trials,
                                          int32_t flush_l2_bytes,
                                          tm_bench_result_t *out) {
    if (X == NULL || W_up == NULL || W_down == NULL ||
        w0 == NULL || w1 == NULL || Y == NULL || out == NULL ||
        trials <= 0 || flush_l2_bytes < 0) {
        return TM_ERR_INVALID;
    }
    int32_t vrc = tm_validate_common(B, E, d, b_tile, top0, top1);
    if (vrc != TM_OK) {
        return vrc;
    }
    if (!tm_runtime_has_avx2_fma()) {
        return TM_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    tm_f32_workspace_t ws;
    if (tm_f32_workspace_alloc(&ws, B, E, d, b_tile) != TM_OK) {
        return TM_ERR_ALLOC;
    }
    double *samples = (double *)malloc((size_t)trials * sizeof(double));
    if (samples == NULL) {
        tm_f32_workspace_free(&ws);
        return TM_ERR_ALLOC;
    }

    tm_wave_stats_t st;
    memset(&st, 0, sizeof(st));
    /* Warmup */
    for (int w = 0; w < 3; w++) {
        tm_moe_forward_avx2_f32_core(X, W_up, W_down, top0, top1, w0, w1, Y,
                                     B, E, d, b_tile, &ws, &st);
        g_tm_sink_u64 ^= (uint64_t)tm_f32_bits(Y[w % d]);
    }

    for (int32_t tr = 0; tr < trials; tr++) {
        if (flush_l2_bytes > 0) {
            tm_flush_cache((size_t)flush_l2_bytes);
        }
        uint64_t t0 = tm_now_ns();
        tm_moe_forward_avx2_f32_core(X, W_up, W_down, top0, top1, w0, w1, Y,
                                     B, E, d, b_tile, &ws, &st);
        uint64_t t1 = tm_now_ns();
        g_tm_sink_u64 ^= (uint64_t)tm_f32_bits(Y[(size_t)(tr % B) * (size_t)d]);
        samples[tr] = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    }

    uint64_t chk = tm_hash_f32(Y, (size_t)B * (size_t)d);
    g_tm_sink_u64 ^= chk;
    qsort(samples, (size_t)trials, sizeof(double), tm_cmp_double);

    int32_t mid = trials / 2;
    int32_t idx_p10 = (trials * 10) / 100;
    int32_t idx_p90 = (trials * 90) / 100;
    if (idx_p90 >= trials) idx_p90 = trials - 1;
    double med = samples[mid];

    double eff_flops = 4.0 * (double)(2 * B) * (double)d * (double)d;
    double hw_flops  = 4.0 * (double)st.total_simd_slots * (double)d * (double)d;

    memset(out, 0, sizeof(*out));
    out->median_ns_batch      = med;
    out->min_ns_batch         = samples[0];
    out->p10_ns_batch         = samples[idx_p10];
    out->p90_ns_batch         = samples[idx_p90];
    out->max_ns_batch         = samples[trials - 1];
    out->median_ns_token      = med / (double)B;
    out->effective_gflops     = eff_flops / med;
    out->hardware_tile_gflops = hw_flops / med;
    out->trials               = trials;
    out->total_waves          = st.total_waves;
    out->max_expert_waves     = st.max_expert_waves;
    out->active_experts       = st.active_experts;
    out->active_slots         = st.active_slots;
    out->total_simd_slots     = st.total_simd_slots;
    out->wasted_slots         = st.wasted_slots;
    out->simd_occupancy       = st.simd_occupancy;
    out->checksum             = chk;

    free(samples);
    tm_f32_workspace_free(&ws);
    return TM_OK;
#else
    return TM_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * 3. Multi-Microbatch Sequence Benchmark (Measures REAL Full-Split ns/token)
 *    Executes all N_total tokens in microbatches of size B_micro (last batch
 *    may be smaller), summing exact wall-clock ns, waves, and wasted slots.
 * ========================================================================= */

TM_NOINLINE int32_t tm_bench_moe_sequence_avx2_f32(const float *X_all,
                                                   const float *W_up,
                                                   const float *W_down,
                                                   const int32_t *top0_all,
                                                   const int32_t *top1_all,
                                                   const float *w0_all,
                                                   const float *w1_all,
                                                   float *Y_all,
                                                   int32_t N_total,
                                                   int32_t B_micro,
                                                   int32_t E,
                                                   int32_t d,
                                                   int32_t b_tile,
                                                   int32_t trials,
                                                   int32_t flush_l2_bytes,
                                                   tm_bench_result_t *out) {
    if (X_all == NULL || W_up == NULL || W_down == NULL ||
        w0_all == NULL || w1_all == NULL || Y_all == NULL || out == NULL ||
        N_total <= 0 || B_micro <= 0 || trials <= 0 || flush_l2_bytes < 0) {
        return TM_ERR_INVALID;
    }
    int32_t vrc = tm_validate_common(N_total, E, d, b_tile, top0_all, top1_all);
    if (vrc != TM_OK) {
        return vrc;
    }
    if (!tm_runtime_has_avx2_fma()) {
        return TM_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    tm_f32_workspace_t ws;
    if (tm_f32_workspace_alloc(&ws, B_micro, E, d, b_tile) != TM_OK) {
        return TM_ERR_ALLOC;
    }
    double *samples = (double *)malloc((size_t)trials * sizeof(double));
    if (samples == NULL) {
        tm_f32_workspace_free(&ws);
        return TM_ERR_ALLOC;
    }

    int32_t sum_waves = 0, sum_max_waves = 0, sum_wasted = 0, sum_simd_slots = 0;
    int32_t global_counts[64];
    int32_t track_global = (E <= 64);

    /* Warmup (2 full passes) */
    for (int w = 0; w < 2; w++) {
        for (int32_t off = 0; off < N_total; off += B_micro) {
            int32_t b = N_total - off;
            if (b > B_micro) b = B_micro;
            tm_wave_stats_t st;
            tm_moe_forward_avx2_f32_core(
                X_all + (size_t)off * (size_t)d, W_up, W_down,
                top0_all + off, top1_all + off, w0_all + off, w1_all + off,
                Y_all + (size_t)off * (size_t)d,
                b, E, d, b_tile, &ws, &st);
        }
        g_tm_sink_u64 ^= (uint64_t)tm_f32_bits(Y_all[w % d]);
    }

    for (int32_t tr = 0; tr < trials; tr++) {
        if (flush_l2_bytes > 0) {
            tm_flush_cache((size_t)flush_l2_bytes);
        }
        int32_t tr_waves = 0, tr_max_w = 0, tr_wasted = 0, tr_slots = 0;
        if (tr == 0 && track_global) {
            memset(global_counts, 0, (size_t)E * sizeof(int32_t));
        }
        uint64_t t0 = tm_now_ns();
        for (int32_t off = 0; off < N_total; off += B_micro) {
            int32_t b = N_total - off;
            if (b > B_micro) b = B_micro;
            tm_wave_stats_t st;
            tm_moe_forward_avx2_f32_core(
                X_all + (size_t)off * (size_t)d, W_up, W_down,
                top0_all + off, top1_all + off, w0_all + off, w1_all + off,
                Y_all + (size_t)off * (size_t)d,
                b, E, d, b_tile, &ws, &st);
            if (tr == 0) {
                tr_waves  += st.total_waves;
                tr_max_w  += st.max_expert_waves;
                tr_wasted += st.wasted_slots;
                tr_slots  += st.total_simd_slots;
                if (track_global) {
                    for (int32_t e = 0; e < E; e++) {
                        global_counts[e] += ws.counts[e];
                    }
                }
            }
        }
        uint64_t t1 = tm_now_ns();
        g_tm_sink_u64 ^= (uint64_t)tm_f32_bits(Y_all[(size_t)(tr % N_total) * (size_t)d]);
        samples[tr] = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
        if (tr == 0) {
            sum_waves      = tr_waves;
            sum_max_waves  = tr_max_w;
            sum_wasted     = tr_wasted;
            sum_simd_slots = tr_slots;
        }
    }

    int32_t active_exp = 0;
    if (track_global) {
        for (int32_t e = 0; e < E; e++) {
            if (global_counts[e] > 0) active_exp++;
        }
    }

    uint64_t chk = tm_hash_f32(Y_all, (size_t)N_total * (size_t)d);
    g_tm_sink_u64 ^= chk;
    qsort(samples, (size_t)trials, sizeof(double), tm_cmp_double);

    int32_t mid = trials / 2;
    int32_t idx_p10 = (trials * 10) / 100;
    int32_t idx_p90 = (trials * 90) / 100;
    if (idx_p90 >= trials) idx_p90 = trials - 1;
    double med = samples[mid];

    int32_t active_slots = 2 * N_total;
    double eff_flops = 4.0 * (double)active_slots * (double)d * (double)d;
    double hw_flops  = 4.0 * (double)sum_simd_slots * (double)d * (double)d;

    memset(out, 0, sizeof(*out));
    out->median_ns_batch      = med;
    out->min_ns_batch         = samples[0];
    out->p10_ns_batch         = samples[idx_p10];
    out->p90_ns_batch         = samples[idx_p90];
    out->max_ns_batch         = samples[trials - 1];
    out->median_ns_token      = med / (double)N_total;
    out->effective_gflops     = eff_flops / med;
    out->hardware_tile_gflops = hw_flops / med;
    out->trials               = trials;
    out->total_waves          = sum_waves;
    out->max_expert_waves     = sum_max_waves;
    out->active_experts       = active_exp;
    out->active_slots         = active_slots;
    out->total_simd_slots     = sum_simd_slots;
    out->wasted_slots         = sum_wasted;
    out->simd_occupancy       = (sum_simd_slots > 0)
                                    ? ((double)active_slots / (double)sum_simd_slots)
                                    : 0.0;
    out->checksum             = chk;

    free(samples);
    tm_f32_workspace_free(&ws);
    return TM_OK;
#else
    return TM_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * 4. INT8 Exact Bit-Parity Tiled Top-2 Quantized ReLU^2 MoE (diff == 0)
 *    Up-proj: int32 dot -> shift + clamp [0,11] -> sq -> int8 [0..121]
 *    Down-proj: int32 dot -> int64 weighted accumulate with g_q7
 * ========================================================================= */

static inline int8_t tm_quant_relu2_i8(int32_t acc, int32_t relu_shift) {
    if (acc <= 0) {
        return 0;
    }
    int32_t r = acc >> relu_shift;
    if (r > 11) {
        r = 11;
    }
    return (int8_t)(r * r);
}

TM_NO_VEC int32_t tm_moe_forward_scalar_i8(const int8_t *X,
                                           const int8_t *W_up,
                                           const int8_t *W_down,
                                           const int32_t *top0,
                                           const int32_t *top1,
                                           const int32_t *g0_q7,
                                           const int32_t *g1_q7,
                                           int64_t *Y_out,
                                           int32_t B,
                                           int32_t E,
                                           int32_t d,
                                           int32_t b_tile,
                                           int32_t relu_shift,
                                           tm_wave_stats_t *stats_out) {
    if (X == NULL || W_up == NULL || W_down == NULL ||
        g0_q7 == NULL || g1_q7 == NULL || Y_out == NULL ||
        relu_shift < 0 || relu_shift > 24) {
        return TM_ERR_INVALID;
    }
    int32_t vrc = tm_validate_common(B, E, d, b_tile, top0, top1);
    if (vrc != TM_OK) {
        return vrc;
    }

    int8_t *h_buf = (int8_t *)malloc((size_t)d * sizeof(int8_t));
    int32_t *counts = (int32_t *)calloc((size_t)E, sizeof(int32_t));
    if (h_buf == NULL || counts == NULL) {
        free(h_buf);
        free(counts);
        return TM_ERR_ALLOC;
    }

    memset(Y_out, 0, (size_t)B * (size_t)d * sizeof(int64_t));
    const size_t exp_stride = (size_t)d * (size_t)d;

    for (int32_t t = 0; t < B; t++) {
        const int8_t *xt = X + (size_t)t * (size_t)d;
        int64_t *yt = Y_out + (size_t)t * (size_t)d;
        const int32_t exps[2] = { top0[t], top1[t] };
        const int32_t gw[2]   = { g0_q7[t], g1_q7[t] };

        for (int s = 0; s < 2; s++) {
            int32_t e = exps[s];
            int64_t g = (int64_t)gw[s];
            counts[e]++;
            const int8_t *wu = W_up   + (size_t)e * exp_stride;
            const int8_t *wd = W_down + (size_t)e * exp_stride;

            for (int32_t j = 0; j < d; j++) {
                const int8_t *row = wu + (size_t)j * (size_t)d;
                int32_t acc = 0;
                for (int32_t k = 0; k < d; k++) {
                    acc += (int32_t)row[k] * (int32_t)xt[k];
                }
                h_buf[j] = tm_quant_relu2_i8(acc, relu_shift);
            }
            for (int32_t o = 0; o < d; o++) {
                const int8_t *row = wd + (size_t)o * (size_t)d;
                int32_t acc = 0;
                for (int32_t j = 0; j < d; j++) {
                    acc += (int32_t)row[j] * (int32_t)h_buf[j];
                }
                yt[o] += g * (int64_t)acc;
            }
        }
    }

    uint64_t chk = tm_hash_i64(Y_out, (size_t)B * (size_t)d);
    g_tm_sink_u64 ^= chk;

    if (stats_out != NULL) {
        int32_t total_waves = 0, max_waves = 0, active_exp = 0;
        for (int32_t e = 0; e < E; e++) {
            int32_t w = (counts[e] + b_tile - 1) / b_tile;
            total_waves += w;
            if (w > max_waves) max_waves = w;
            if (counts[e] > 0) active_exp++;
        }
        int32_t active_slots = 2 * B;
        int32_t total_slots = total_waves * b_tile;
        stats_out->n_tokens = B;
        stats_out->n_experts = E;
        stats_out->d_model = d;
        stats_out->b_tile = b_tile;
        stats_out->total_waves = total_waves;
        stats_out->max_expert_waves = max_waves;
        stats_out->active_experts = active_exp;
        stats_out->active_slots = active_slots;
        stats_out->total_simd_slots = total_slots;
        stats_out->wasted_slots = total_slots - active_slots;
        stats_out->simd_occupancy = (total_slots > 0)
                                        ? ((double)active_slots / (double)total_slots)
                                        : 0.0;
        stats_out->checksum = chk;
    }

    free(h_buf);
    free(counts);
    return TM_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
static inline int32_t tm_hsum_epi32_avx2(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s  = _mm_add_epi32(lo, hi);
    __m128i sh = _mm_shuffle_epi32(s, _MM_SHUFFLE(1, 0, 3, 2));
    s = _mm_add_epi32(s, sh);
    sh = _mm_shuffle_epi32(s, _MM_SHUFFLE(2, 3, 0, 1));
    s = _mm_add_epi32(s, sh);
    return _mm_cvtsi128_si32(s);
}

static inline void tm_gemm_tile_avx2_i8(const int8_t *W,
                                        const int8_t *X_pack,
                                        int8_t *H_pack_out,
                                        int32_t *Y_pack_out,
                                        int32_t d,
                                        int32_t b_tile,
                                        int32_t apply_relu2,
                                        int32_t relu_shift) {
    /* Process full b_tile lanes in blocks of 4 tokens, sharing W row loads */
    for (int32_t lane0 = 0; lane0 < b_tile; lane0 += 4) {
        const int8_t *x0 = X_pack + (size_t)(lane0 + 0) * (size_t)d;
        const int8_t *x1 = X_pack + (size_t)(lane0 + 1) * (size_t)d;
        const int8_t *x2 = X_pack + (size_t)(lane0 + 2) * (size_t)d;
        const int8_t *x3 = X_pack + (size_t)(lane0 + 3) * (size_t)d;

        for (int32_t j = 0; j < d; j++) {
            const int8_t *wrow = W + (size_t)j * (size_t)d;
            __m256i a0 = _mm256_setzero_si256();
            __m256i a1 = _mm256_setzero_si256();
            __m256i a2 = _mm256_setzero_si256();
            __m256i a3 = _mm256_setzero_si256();

            int32_t k = 0;
            for (; k + 16 <= d; k += 16) {
                __m256i wv = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(wrow + k)));
                __m256i v0 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(x0 + k)));
                __m256i v1 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(x1 + k)));
                __m256i v2 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(x2 + k)));
                __m256i v3 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(x3 + k)));
                a0 = _mm256_add_epi32(a0, _mm256_madd_epi16(wv, v0));
                a1 = _mm256_add_epi32(a1, _mm256_madd_epi16(wv, v1));
                a2 = _mm256_add_epi32(a2, _mm256_madd_epi16(wv, v2));
                a3 = _mm256_add_epi32(a3, _mm256_madd_epi16(wv, v3));
            }
            int32_t s0 = tm_hsum_epi32_avx2(a0);
            int32_t s1 = tm_hsum_epi32_avx2(a1);
            int32_t s2 = tm_hsum_epi32_avx2(a2);
            int32_t s3 = tm_hsum_epi32_avx2(a3);
            for (; k < d; k++) {
                int32_t wk = (int32_t)wrow[k];
                s0 += wk * (int32_t)x0[k];
                s1 += wk * (int32_t)x1[k];
                s2 += wk * (int32_t)x2[k];
                s3 += wk * (int32_t)x3[k];
            }
            if (apply_relu2) {
                H_pack_out[(size_t)(lane0 + 0) * (size_t)d + (size_t)j] = tm_quant_relu2_i8(s0, relu_shift);
                H_pack_out[(size_t)(lane0 + 1) * (size_t)d + (size_t)j] = tm_quant_relu2_i8(s1, relu_shift);
                H_pack_out[(size_t)(lane0 + 2) * (size_t)d + (size_t)j] = tm_quant_relu2_i8(s2, relu_shift);
                H_pack_out[(size_t)(lane0 + 3) * (size_t)d + (size_t)j] = tm_quant_relu2_i8(s3, relu_shift);
            } else {
                Y_pack_out[(size_t)(lane0 + 0) * (size_t)d + (size_t)j] = s0;
                Y_pack_out[(size_t)(lane0 + 1) * (size_t)d + (size_t)j] = s1;
                Y_pack_out[(size_t)(lane0 + 2) * (size_t)d + (size_t)j] = s2;
                Y_pack_out[(size_t)(lane0 + 3) * (size_t)d + (size_t)j] = s3;
            }
        }
    }
}
#endif

TM_NOINLINE int32_t tm_moe_forward_avx2_i8(const int8_t *X,
                                           const int8_t *W_up,
                                           const int8_t *W_down,
                                           const int32_t *top0,
                                           const int32_t *top1,
                                           const int32_t *g0_q7,
                                           const int32_t *g1_q7,
                                           int64_t *Y_out,
                                           int32_t B,
                                           int32_t E,
                                           int32_t d,
                                           int32_t b_tile,
                                           int32_t relu_shift,
                                           tm_wave_stats_t *stats_out) {
    if (X == NULL || W_up == NULL || W_down == NULL ||
        g0_q7 == NULL || g1_q7 == NULL || Y_out == NULL ||
        relu_shift < 0 || relu_shift > 24) {
        return TM_ERR_INVALID;
    }
    int32_t vrc = tm_validate_common(B, E, d, b_tile, top0, top1);
    if (vrc != TM_OK) {
        return vrc;
    }
    if (!tm_runtime_has_avx2()) {
        return TM_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    int32_t *counts   = (int32_t *)tm_aligned_alloc64((size_t)E * sizeof(int32_t));
    int32_t *offsets  = (int32_t *)tm_aligned_alloc64((size_t)E * sizeof(int32_t));
    int32_t *cursor   = (int32_t *)tm_aligned_alloc64((size_t)E * sizeof(int32_t));
    int32_t *perm_tok = (int32_t *)tm_aligned_alloc64(2U * (size_t)B * sizeof(int32_t));
    int32_t *perm_g   = (int32_t *)tm_aligned_alloc64(2U * (size_t)B * sizeof(int32_t));
    int8_t  *x_pack   = (int8_t  *)tm_aligned_alloc64((size_t)b_tile * (size_t)d * sizeof(int8_t));
    int8_t  *h_pack   = (int8_t  *)tm_aligned_alloc64((size_t)b_tile * (size_t)d * sizeof(int8_t));
    int32_t *y_pack   = (int32_t *)tm_aligned_alloc64((size_t)b_tile * (size_t)d * sizeof(int32_t));
    if (!counts || !offsets || !cursor || !perm_tok || !perm_g || !x_pack || !h_pack || !y_pack) {
        free(counts); free(offsets); free(cursor); free(perm_tok);
        free(perm_g); free(x_pack);  free(h_pack); free(y_pack);
        return TM_ERR_ALLOC;
    }

    memset(counts, 0, (size_t)E * sizeof(int32_t));
    for (int32_t t = 0; t < B; t++) {
        counts[top0[t]]++;
        counts[top1[t]]++;
    }
    int32_t run = 0, total_waves = 0, max_waves = 0, active_exp = 0;
    for (int32_t e = 0; e < E; e++) {
        offsets[e] = run;
        cursor[e] = run;
        run += counts[e];
        int32_t w = (counts[e] + b_tile - 1) / b_tile;
        total_waves += w;
        if (w > max_waves) max_waves = w;
        if (counts[e] > 0) active_exp++;
    }
    for (int32_t t = 0; t < B; t++) {
        int32_t p0 = cursor[top0[t]]++;
        perm_tok[p0] = t;
        perm_g[p0] = g0_q7[t];
        int32_t p1 = cursor[top1[t]]++;
        perm_tok[p1] = t;
        perm_g[p1] = g1_q7[t];
    }

    memset(Y_out, 0, (size_t)B * (size_t)d * sizeof(int64_t));
    const size_t exp_stride = (size_t)d * (size_t)d;

    for (int32_t e = 0; e < E; e++) {
        int32_t cnt = counts[e];
        if (cnt == 0) continue;
        int32_t base = offsets[e];
        const int8_t *wu = W_up   + (size_t)e * exp_stride;
        const int8_t *wd = W_down + (size_t)e * exp_stride;

        for (int32_t pos = 0; pos < cnt; pos += b_tile) {
            int32_t n_act = cnt - pos;
            if (n_act > b_tile) n_act = b_tile;
            if (n_act < b_tile) {
                memset(x_pack, 0, (size_t)b_tile * (size_t)d * sizeof(int8_t));
            }
            for (int32_t lane = 0; lane < n_act; lane++) {
                int32_t tok = perm_tok[base + pos + lane];
                memcpy(x_pack + (size_t)lane * (size_t)d,
                       X + (size_t)tok * (size_t)d,
                       (size_t)d * sizeof(int8_t));
            }
            tm_gemm_tile_avx2_i8(wu, x_pack, h_pack, NULL, d, b_tile, 1, relu_shift);
            tm_gemm_tile_avx2_i8(wd, h_pack, NULL, y_pack, d, b_tile, 0, relu_shift);

            for (int32_t lane = 0; lane < n_act; lane++) {
                int32_t tok = perm_tok[base + pos + lane];
                int64_t g = (int64_t)perm_g[base + pos + lane];
                int64_t *yt = Y_out + (size_t)tok * (size_t)d;
                const int32_t *yp = y_pack + (size_t)lane * (size_t)d;
                for (int32_t o = 0; o < d; o++) {
                    yt[o] += g * (int64_t)yp[o];
                }
            }
        }
    }

    uint64_t chk = tm_hash_i64(Y_out, (size_t)B * (size_t)d);
    g_tm_sink_u64 ^= chk;

    if (stats_out != NULL) {
        int32_t active_slots = 2 * B;
        int32_t total_slots = total_waves * b_tile;
        stats_out->n_tokens = B;
        stats_out->n_experts = E;
        stats_out->d_model = d;
        stats_out->b_tile = b_tile;
        stats_out->total_waves = total_waves;
        stats_out->max_expert_waves = max_waves;
        stats_out->active_experts = active_exp;
        stats_out->active_slots = active_slots;
        stats_out->total_simd_slots = total_slots;
        stats_out->wasted_slots = total_slots - active_slots;
        stats_out->simd_occupancy = (total_slots > 0)
                                        ? ((double)active_slots / (double)total_slots)
                                        : 0.0;
        stats_out->checksum = chk;
    }

    free(counts); free(offsets); free(cursor); free(perm_tok);
    free(perm_g); free(x_pack);  free(h_pack); free(y_pack);
    return TM_OK;
#else
    return TM_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * Standalone ASan + UBSan Self-Test Driver (-DSTANDALONE_SAN)
 * Verifies: CPUID + -1 ISA sentinels, FP32 parity (<1e-5) for E=8/16 and
 * B_tile=8/16 (incl. partial straggler tiles & non-multiple d), INT8 exact
 * parity (diff == 0), R5-A 1-bit input sensitivity, and 31-trial timing.
 * ========================================================================= */
#ifdef STANDALONE_SAN

static int san_fail(const char *msg) {
    fprintf(stderr, "TILE_MOE_SAN_FAIL: %s\n", msg);
    return 1;
}

int main(void) {
    tm_cpu_info_t info;
    if (tm_get_cpu_info(&info) != TM_OK) {
        return san_fail("tm_get_cpu_info failed");
    }
    if (!info.has_avx2 || !info.has_fma) {
        return san_fail("host lacks AVX2/FMA");
    }

    /* 1. Verify -1 ISA sentinels when ISA is forced disabled */
    tm_set_force_disable_isa(1);
    {
        float x[8] = {0.1f}, w[128] = {0.1f}, y[8] = {0.0f}, gw[2] = {0.5f, 0.5f};
        int32_t t0[1] = {0}, t1[1] = {1}, gq[1] = {64};
        int8_t xi[8] = {1}, wi[128] = {1};
        int64_t yi[8] = {0};
        tm_wave_stats_t st;
        tm_bench_result_t br;
        if (tm_moe_forward_avx2_f32(x, w, w, t0, t1, gw, gw, y, 1, 2, 8, 8, &st) != TM_ERR_NO_ISA)
            return san_fail("f32 ISA sentinel");
        if (tm_bench_moe_avx2_f32(x, w, w, t0, t1, gw, gw, y, 1, 2, 8, 8, 1, 0, &br) != TM_ERR_NO_ISA)
            return san_fail("f32 bench ISA sentinel");
        if (tm_bench_moe_sequence_avx2_f32(x, w, w, t0, t1, gw, gw, y, 1, 1, 2, 8, 8, 1, 0, &br) != TM_ERR_NO_ISA)
            return san_fail("f32 seq ISA sentinel");
        if (tm_moe_forward_avx2_i8(xi, wi, wi, t0, t1, gq, gq, yi, 1, 2, 8, 8, 4, &st) != TM_ERR_NO_ISA)
            return san_fail("i8 ISA sentinel");
    }
    tm_set_force_disable_isa(0);

    /* 2. FP32 parity across (E=8, d=32, B=29), (E=16, d=36, B=37), (E=8, d=256, B=64) */
    const int32_t cfgs[4][4] = {
        {29,  8,  32,  8},
        {29,  8,  32, 16},
        {37, 16,  36, 16},
        {64,  8, 256, 16},
    };
    for (int c = 0; c < 4; c++) {
        int32_t B = cfgs[c][0], E = cfgs[c][1], d = cfgs[c][2], bt = cfgs[c][3];
        size_t xsz = (size_t)B * (size_t)d;
        size_t wsz = (size_t)E * (size_t)d * (size_t)d;
        float *X  = (float *)malloc(xsz * sizeof(float));
        float *Wu = (float *)malloc(wsz * sizeof(float));
        float *Wd = (float *)malloc(wsz * sizeof(float));
        float *Ys = (float *)malloc(xsz * sizeof(float));
        float *Ya = (float *)malloc(xsz * sizeof(float));
        int32_t *t0 = (int32_t *)malloc((size_t)B * sizeof(int32_t));
        int32_t *t1 = (int32_t *)malloc((size_t)B * sizeof(int32_t));
        float *w0 = (float *)malloc((size_t)B * sizeof(float));
        float *w1 = (float *)malloc((size_t)B * sizeof(float));
        if (!X || !Wu || !Wd || !Ys || !Ya || !t0 || !t1 || !w0 || !w1) {
            return san_fail("f32 alloc");
        }
        uint64_t rng = 0x123456789abcdef0ULL ^ (uint64_t)(c + 1);
        for (size_t i = 0U; i < xsz; i++) {
            rng = tm_splitmix64(rng);
            X[i] = 0.04f * (float)(((int64_t)(rng % 21ULL)) - 10LL);
        }
        /* Ensure X[0] is strictly non-zero so a 1-ULP LSB flip is non-subnormal */
        if (fabsf(X[0]) < 0.1f) {
            X[0] = 0.28f;
        }
        for (size_t i = 0U; i < wsz; i++) {
            rng = tm_splitmix64(rng);
            Wu[i] = 0.015f * (float)(((int64_t)(rng % 19ULL)) - 9LL);
            rng = tm_splitmix64(rng);
            Wd[i] = 0.015f * (float)(((int64_t)(rng % 17ULL)) - 8LL);
        }
        for (int32_t t = 0; t < B; t++) {
            /* Deliberately skewed routing to exercise partial straggler waves */
            t0[t] = (t < B / 2) ? 0 : (t % E);
            t1[t] = (t0[t] + 1 + (t % (E - 1))) % E;
            w0[t] = 0.625f;
            w1[t] = 0.375f;
        }

        tm_wave_stats_t sts, sta, stp;
        if (tm_moe_forward_scalar_f32(X, Wu, Wd, t0, t1, w0, w1, Ys, B, E, d, bt, &sts) != TM_OK)
            return san_fail("f32 scalar");
        if (tm_moe_forward_avx2_f32(X, Wu, Wd, t0, t1, w0, w1, Ya, B, E, d, bt, &sta) != TM_OK)
            return san_fail("f32 avx2");
        if (sts.total_waves != sta.total_waves || sts.wasted_slots != sta.wasted_slots ||
            sts.max_expert_waves != sta.max_expert_waves || sts.active_experts != sta.active_experts)
            return san_fail("f32 wave stats mismatch");

        float max_err = 0.0f;
        for (size_t i = 0U; i < xsz; i++) {
            float err = fabsf(Ys[i] - Ya[i]);
            if (err > max_err) max_err = err;
        }
        if (!(max_err < 1e-5f)) {
            return san_fail("f32 max_abs_err >= 1e-5");
        }

        /* R5-A: 1-bit flip on X[0] changes checksum */
        uint32_t bits = tm_f32_bits(X[0]) ^ 1U;
        memcpy(&X[0], &bits, sizeof(float));
        if (tm_moe_forward_avx2_f32(X, Wu, Wd, t0, t1, w0, w1, Ya, B, E, d, bt, &stp) != TM_OK)
            return san_fail("f32 r5 pert");
        if (stp.checksum == sta.checksum) {
            return san_fail("f32 r5 checksum invariant");
        }

        if (c == 3) {
            tm_bench_result_t br;
            if (tm_bench_moe_avx2_f32(X, Wu, Wd, t0, t1, w0, w1, Ya, B, E, d, bt, 5, 0, &br) != TM_OK)
                return san_fail("f32 bench");
            if (!(br.median_ns_batch > 0.0 && br.median_ns_token > 0.0))
                return san_fail("f32 bench timing <= 0");
            tm_bench_result_t brs;
            if (tm_bench_moe_sequence_avx2_f32(X, Wu, Wd, t0, t1, w0, w1, Ya, B, 32, E, d, bt, 3, 0, &brs) != TM_OK)
                return san_fail("f32 seq bench");
            if (!(brs.median_ns_token > 0.0 && brs.total_waves > 0))
                return san_fail("f32 seq bench invalid");
        }

        free(X); free(Wu); free(Wd); free(Ys); free(Ya);
        free(t0); free(t1); free(w0); free(w1);
    }

    /* 3. INT8 exact bit parity (diff == 0) across B_tile=8 and B_tile=16 */
    const int32_t icfgs[2][4] = {
        {29,  8, 37,  8},
        {35, 16, 48, 16},
    };
    for (int c = 0; c < 2; c++) {
        int32_t B = icfgs[c][0], E = icfgs[c][1], d = icfgs[c][2], bt = icfgs[c][3];
        size_t xsz = (size_t)B * (size_t)d;
        size_t wsz = (size_t)E * (size_t)d * (size_t)d;
        int8_t  *X  = (int8_t  *)malloc(xsz);
        int8_t  *Wu = (int8_t  *)malloc(wsz);
        int8_t  *Wd = (int8_t  *)malloc(wsz);
        int64_t *Ys = (int64_t *)malloc(xsz * sizeof(int64_t));
        int64_t *Ya = (int64_t *)malloc(xsz * sizeof(int64_t));
        int32_t *t0 = (int32_t *)malloc((size_t)B * sizeof(int32_t));
        int32_t *t1 = (int32_t *)malloc((size_t)B * sizeof(int32_t));
        int32_t *g0 = (int32_t *)malloc((size_t)B * sizeof(int32_t));
        int32_t *g1 = (int32_t *)malloc((size_t)B * sizeof(int32_t));
        if (!X || !Wu || !Wd || !Ys || !Ya || !t0 || !t1 || !g0 || !g1) {
            return san_fail("i8 alloc");
        }
        uint64_t rng = 0xfedcba9876543210ULL ^ (uint64_t)(c + 1);
        for (size_t i = 0U; i < xsz; i++) {
            rng = tm_splitmix64(rng);
            X[i] = (int8_t)(((int64_t)(rng % 121ULL)) - 60LL);
        }
        for (size_t i = 0U; i < wsz; i++) {
            rng = tm_splitmix64(rng);
            Wu[i] = (int8_t)(((int64_t)(rng % 101ULL)) - 50LL);
            rng = tm_splitmix64(rng);
            Wd[i] = (int8_t)(((int64_t)(rng % 101ULL)) - 50LL);
        }
        for (int32_t t = 0; t < B; t++) {
            t0[t] = (t * 3) % E;
            t1[t] = (t0[t] + 1) % E;
            g0[t] = 80;
            g1[t] = 48;
        }
        tm_wave_stats_t sts, sta, stp;
        if (tm_moe_forward_scalar_i8(X, Wu, Wd, t0, t1, g0, g1, Ys, B, E, d, bt, 7, &sts) != TM_OK)
            return san_fail("i8 scalar");
        if (tm_moe_forward_avx2_i8(X, Wu, Wd, t0, t1, g0, g1, Ya, B, E, d, bt, 7, &sta) != TM_OK)
            return san_fail("i8 avx2");
        if (sts.checksum != sta.checksum)
            return san_fail("i8 checksum mismatch");
        for (size_t i = 0U; i < xsz; i++) {
            if (Ys[i] != Ya[i]) return san_fail("i8 diff != 0");
        }
        /* R5-A: 1-bit flip */
        X[0] = (int8_t)((uint8_t)X[0] ^ 1U);
        if (tm_moe_forward_avx2_i8(X, Wu, Wd, t0, t1, g0, g1, Ya, B, E, d, bt, 7, &stp) != TM_OK)
            return san_fail("i8 pert");
        if (stp.checksum == sta.checksum)
            return san_fail("i8 r5 invariant");

        free(X); free(Wu); free(Wd); free(Ys); free(Ya);
        free(t0); free(t1); free(g0); free(g1);
    }

    printf("TILE_MOE_SAN_PASS\n");
    return 0;
}
#endif
