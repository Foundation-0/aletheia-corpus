/*
 * silicon_impedance.c — Track S255 / EXP-Q124
 * Innate Silicon Roofline & Computational Impedance Metrology
 *
 * Strict C11 (-std=c11 -Wall -Wextra -Werror), zero-UB, runtime CPUID + -1 ISA
 * sentinels, anti-DCE volatile sinks & deterministic checksums.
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
#define SI_OK              0
#define SI_ERR_NO_ISA     -1
#define SI_ERR_INVALID    -2
#define SI_ERR_ALLOC      -3
#define SI_ERR_OVERFLOW   -4

#if defined(__GNUC__) && !defined(__clang__)
#define SI_NOINLINE __attribute__((noinline))
#define SI_NO_VEC   __attribute__((noinline, optimize("no-tree-vectorize,no-tree-slp-vectorize")))
#elif defined(__clang__)
#define SI_NOINLINE __attribute__((noinline))
#define SI_NO_VEC   __attribute__((noinline))
#else
#define SI_NOINLINE
#define SI_NO_VEC
#endif

/* Anti-DCE volatile sinks */
static volatile uint64_t g_si_sink_u64 = 0ULL;
static volatile double   g_si_sink_f64 = 0.0;
static volatile int32_t  g_si_force_disable_isa = 0;

uint64_t si_get_sink_u64(void) {
    return g_si_sink_u64;
}

double si_get_sink_f64(void) {
    return g_si_sink_f64;
}

void si_set_force_disable_isa(int32_t disable) {
    g_si_force_disable_isa = disable ? 1 : 0;
}

static inline uint64_t si_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        clock_gettime(CLOCK_MONOTONIC, &ts);
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t si_splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t si_hash_combine(uint64_t h, uint64_t v) {
    return si_splitmix64(h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2)));
}

static inline uint64_t si_f64_bits(double v) {
    uint64_t bits = 0ULL;
    memcpy(&bits, &v, sizeof(bits));
    return bits;
}

static inline uint32_t si_f32_bits(float v) {
    uint32_t bits = 0U;
    memcpy(&bits, &v, sizeof(bits));
    return bits;
}

static void *si_aligned_alloc64(size_t nbytes) {
    if (nbytes == 0U) {
        return NULL;
    }
    void *ptr = NULL;
    if (posix_memalign(&ptr, 64U, nbytes) != 0) {
        return NULL;
    }
    return ptr;
}

/* =========================================================================
 * 0. CPUID & Runtime ISA Detection
 * ========================================================================= */

typedef struct {
    int32_t  has_sse42;
    int32_t  has_avx;
    int32_t  has_avx2;
    int32_t  has_fma;
    int32_t  has_avx512f;
    int32_t  has_avx512bw;
    int32_t  has_avx512vnni;
    int32_t  compiled_avx2;
    int32_t  compiled_fma;
    uint32_t family;
    uint32_t model;
    uint32_t stepping;
    char     vendor[16];
    char     brand[64];
} si_cpu_features_t;

static int si_runtime_has_avx2(void) {
    if (g_si_force_disable_isa) {
        return 0;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    __builtin_cpu_init();
    return __builtin_cpu_supports("avx2") ? 1 : 0;
#else
    return 0;
#endif
}

static int si_runtime_has_avx2_fma(void) {
    if (g_si_force_disable_isa) {
        return 0;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    __builtin_cpu_init();
    return (__builtin_cpu_supports("avx2") && __builtin_cpu_supports("fma")) ? 1 : 0;
#else
    return 0;
#endif
}

int32_t si_get_cpu_features(si_cpu_features_t *out) {
    if (out == NULL) {
        return SI_ERR_INVALID;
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
    out->has_sse42      = __builtin_cpu_supports("sse4.2") ? 1 : 0;
    out->has_avx        = __builtin_cpu_supports("avx") ? 1 : 0;
    out->has_avx2       = __builtin_cpu_supports("avx2") ? 1 : 0;
    out->has_fma        = __builtin_cpu_supports("fma") ? 1 : 0;
    out->has_avx512f    = __builtin_cpu_supports("avx512f") ? 1 : 0;
    out->has_avx512bw   = __builtin_cpu_supports("avx512bw") ? 1 : 0;
    out->has_avx512vnni = __builtin_cpu_supports("avx512vnni") ? 1 : 0;

    unsigned int eax = 0U, ebx = 0U, ecx = 0U, edx = 0U;
    if (__get_cpuid(0U, &eax, &ebx, &ecx, &edx)) {
        memcpy(out->vendor + 0, &ebx, 4U);
        memcpy(out->vendor + 4, &edx, 4U);
        memcpy(out->vendor + 8, &ecx, 4U);
        out->vendor[12] = '\0';
    }
    if (__get_cpuid(1U, &eax, &ebx, &ecx, &edx)) {
        uint32_t base_family = (eax >> 8) & 0xFU;
        uint32_t ext_family  = (eax >> 20) & 0xFFU;
        uint32_t base_model  = (eax >> 4) & 0xFU;
        uint32_t ext_model   = (eax >> 16) & 0xFU;
        out->stepping = eax & 0xFU;
        out->family   = (base_family == 0xFU) ? (base_family + ext_family) : base_family;
        out->model    = (base_family == 0x6U || base_family == 0xFU)
                            ? ((ext_model << 4) | base_model)
                            : base_model;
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
    return SI_OK;
}

/* =========================================================================
 * 1. Roofline Calibration & Cache Flush
 * ========================================================================= */

typedef struct {
    double   avx2_fp32_gflops;
    double   avx2_fp64_gflops;
    double   avx2_int32_gops;
    double   avx2_int8_mac_gops;
    double   avx2_bitwise_gbitops;
    double   scalar_fp32_gflops;
    double   scalar_int64_gops;
    uint64_t checksum;
} si_compute_peaks_t;

int32_t si_flush_cache_bytes(size_t nbytes, uint64_t *checksum_out) {
    if (nbytes < 64U) {
        return SI_ERR_INVALID;
    }
    uint8_t *buf = (uint8_t *)si_aligned_alloc64(nbytes);
    if (buf == NULL) {
        return SI_ERR_ALLOC;
    }
    uint64_t acc = 0x243f6a8885a308d3ULL;
    for (size_t i = 0U; i < nbytes; i += 64U) {
        uint8_t v = (uint8_t)((i >> 6) ^ 0xA5U);
        buf[i] = v;
        acc = (acc * 1315423911ULL) ^ (uint64_t)v;
    }
    for (size_t i = 0U; i < nbytes; i += 64U) {
        acc ^= (uint64_t)buf[i] + (uint64_t)i;
    }
    free(buf);
    uint64_t h = si_splitmix64(acc);
    g_si_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
}

int32_t si_calib_stream_read_bw_mode(size_t buf_bytes,
                                     int32_t iters,
                                     int32_t do_cold_flush,
                                     int32_t multi_stream,
                                     double *bw_gbs_out,
                                     double *elapsed_ns_out,
                                     uint64_t *checksum_out) {
    if (buf_bytes < 256U || (buf_bytes % 256U) != 0U || iters <= 0 ||
        bw_gbs_out == NULL || elapsed_ns_out == NULL || checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    uint8_t *buf = (uint8_t *)si_aligned_alloc64(buf_bytes);
    if (buf == NULL) {
        return SI_ERR_ALLOC;
    }
    /* Deterministic non-zero fill (also faults in all physical pages) */
    uint64_t n_u64 = (uint64_t)(buf_bytes / 8U);
    uint64_t *u64p = (uint64_t *)buf;
    uint64_t st = 0x123456789abcdef0ULL ^ (uint64_t)buf_bytes;
    for (uint64_t i = 0U; i < n_u64; i++) {
        st = si_splitmix64(st + i);
        u64p[i] = st;
    }

    if (do_cold_flush) {
        uint64_t flush_chk = 0ULL;
        (void)si_flush_cache_bytes(64U * 1024U * 1024U, &flush_chk);
    }

    __m256i a0 = _mm256_setzero_si256();
    __m256i a1 = _mm256_setzero_si256();
    __m256i a2 = _mm256_setzero_si256();
    __m256i a3 = _mm256_setzero_si256();
    __m256i a4 = _mm256_setzero_si256();
    __m256i a5 = _mm256_setzero_si256();
    __m256i a6 = _mm256_setzero_si256();
    __m256i a7 = _mm256_setzero_si256();

    /* Warmup 1 pass if not explicitly cold-flushed */
    if (!do_cold_flush) {
        for (size_t off = 0U; off < buf_bytes; off += 256U) {
            a0 = _mm256_xor_si256(a0, _mm256_load_si256((const __m256i *)(buf + off + 0U)));
            a1 = _mm256_xor_si256(a1, _mm256_load_si256((const __m256i *)(buf + off + 32U)));
            a2 = _mm256_xor_si256(a2, _mm256_load_si256((const __m256i *)(buf + off + 64U)));
            a3 = _mm256_xor_si256(a3, _mm256_load_si256((const __m256i *)(buf + off + 96U)));
            a4 = _mm256_xor_si256(a4, _mm256_load_si256((const __m256i *)(buf + off + 128U)));
            a5 = _mm256_xor_si256(a5, _mm256_load_si256((const __m256i *)(buf + off + 160U)));
            a6 = _mm256_xor_si256(a6, _mm256_load_si256((const __m256i *)(buf + off + 192U)));
            a7 = _mm256_xor_si256(a7, _mm256_load_si256((const __m256i *)(buf + off + 224U)));
        }
    }

    size_t quarter = buf_bytes / 4U;
    int use_4stream = (multi_stream != 0) && (buf_bytes >= 1024U) && ((quarter % 64U) == 0U);
    uint64_t t0 = si_now_ns();
    if (use_4stream) {
        const uint8_t *s0 = buf + 0U * quarter;
        const uint8_t *s1 = buf + 1U * quarter;
        const uint8_t *s2 = buf + 2U * quarter;
        const uint8_t *s3 = buf + 3U * quarter;
        for (int32_t it = 0; it < iters; it++) {
            for (size_t off = 0U; off < quarter; off += 64U) {
                a0 = _mm256_add_epi64(a0, _mm256_load_si256((const __m256i *)(s0 + off + 0U)));
                a1 = _mm256_add_epi64(a1, _mm256_load_si256((const __m256i *)(s0 + off + 32U)));
                a2 = _mm256_add_epi64(a2, _mm256_load_si256((const __m256i *)(s1 + off + 0U)));
                a3 = _mm256_add_epi64(a3, _mm256_load_si256((const __m256i *)(s1 + off + 32U)));
                a4 = _mm256_add_epi64(a4, _mm256_load_si256((const __m256i *)(s2 + off + 0U)));
                a5 = _mm256_add_epi64(a5, _mm256_load_si256((const __m256i *)(s2 + off + 32U)));
                a6 = _mm256_add_epi64(a6, _mm256_load_si256((const __m256i *)(s3 + off + 0U)));
                a7 = _mm256_add_epi64(a7, _mm256_load_si256((const __m256i *)(s3 + off + 32U)));
            }
        }
    } else {
        for (int32_t it = 0; it < iters; it++) {
            for (size_t off = 0U; off < buf_bytes; off += 256U) {
                a0 = _mm256_add_epi64(a0, _mm256_load_si256((const __m256i *)(buf + off + 0U)));
                a1 = _mm256_add_epi64(a1, _mm256_load_si256((const __m256i *)(buf + off + 32U)));
                a2 = _mm256_add_epi64(a2, _mm256_load_si256((const __m256i *)(buf + off + 64U)));
                a3 = _mm256_add_epi64(a3, _mm256_load_si256((const __m256i *)(buf + off + 96U)));
                a4 = _mm256_add_epi64(a4, _mm256_load_si256((const __m256i *)(buf + off + 128U)));
                a5 = _mm256_add_epi64(a5, _mm256_load_si256((const __m256i *)(buf + off + 160U)));
                a6 = _mm256_add_epi64(a6, _mm256_load_si256((const __m256i *)(buf + off + 192U)));
                a7 = _mm256_add_epi64(a7, _mm256_load_si256((const __m256i *)(buf + off + 224U)));
            }
        }
    }
    uint64_t t1 = si_now_ns();

    __m256i comb = _mm256_xor_si256(
        _mm256_xor_si256(_mm256_add_epi64(a0, a1), _mm256_add_epi64(a2, a3)),
        _mm256_xor_si256(_mm256_add_epi64(a4, a5), _mm256_add_epi64(a6, a7)));
    uint64_t lanes[4];
    _mm256_storeu_si256((__m256i *)lanes, comb);
    uint64_t h = si_splitmix64(lanes[0] ^ si_splitmix64(lanes[1]) ^
                               si_splitmix64(lanes[2]) ^ si_splitmix64(lanes[3]));
    g_si_sink_u64 ^= h;
    free(buf);

    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    double total_bytes = (double)buf_bytes * (double)iters;
    *elapsed_ns_out = elapsed_ns;
    *bw_gbs_out     = total_bytes / elapsed_ns; /* SI GB/s = bytes / ns */
    *checksum_out   = h;
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

int32_t si_calib_stream_read_bw(size_t buf_bytes,
                                int32_t iters,
                                int32_t do_cold_flush,
                                double *bw_gbs_out,
                                double *elapsed_ns_out,
                                uint64_t *checksum_out) {
    return si_calib_stream_read_bw_mode(buf_bytes, iters, do_cold_flush, 0,
                                        bw_gbs_out, elapsed_ns_out, checksum_out);
}

typedef struct {
    uint64_t next;
    uint64_t pad[7];
} si_cacheline_node_t;

int32_t si_calib_ptr_chase_latency(size_t buf_bytes,
                                   uint64_t steps,
                                   uint64_t seed,
                                   double *lat_ns_out,
                                   uint64_t *checksum_out) {
    if (buf_bytes < 256U || (buf_bytes % 64U) != 0U || steps < 16U ||
        lat_ns_out == NULL || checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    size_t n_lines = buf_bytes / 64U;
    si_cacheline_node_t *nodes = (si_cacheline_node_t *)si_aligned_alloc64(n_lines * sizeof(*nodes));
    uint64_t *perm = (uint64_t *)malloc(n_lines * sizeof(uint64_t));
    if (nodes == NULL || perm == NULL) {
        free(nodes);
        free(perm);
        return SI_ERR_ALLOC;
    }
    for (size_t i = 0U; i < n_lines; i++) {
        perm[i] = (uint64_t)i;
    }
    uint64_t rng = seed ? seed : 0x9e3779b97f4a7c15ULL;
    for (size_t i = n_lines - 1U; i > 0U; i--) {
        rng = si_splitmix64(rng + (uint64_t)i);
        size_t j = (size_t)(rng % (uint64_t)(i + 1U));
        uint64_t tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }
    memset(nodes, 0, n_lines * sizeof(*nodes));
    for (size_t i = 0U; i < n_lines; i++) {
        nodes[perm[i]].next = perm[(i + 1U) % n_lines];
    }
    free(perm);

    /* Warmup */
    uint64_t idx = 0ULL;
    uint64_t warm_steps = (n_lines * 2U < 65536U) ? (uint64_t)(n_lines * 2U) : 65536ULL;
    for (uint64_t s = 0ULL; s < warm_steps; s++) {
        idx = nodes[idx].next;
    }

    uint64_t q_steps = steps / 4ULL;
    uint64_t actual_steps = q_steps * 4ULL;
    uint64_t t0 = si_now_ns();
    for (uint64_t s = 0ULL; s < q_steps; s++) {
        idx = nodes[idx].next;
        idx = nodes[idx].next;
        idx = nodes[idx].next;
        idx = nodes[idx].next;
    }
    uint64_t t1 = si_now_ns();

    uint64_t h = si_splitmix64(idx ^ actual_steps ^ (uint64_t)buf_bytes);
    g_si_sink_u64 ^= h;
    free(nodes);

    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *lat_ns_out   = elapsed_ns / (double)actual_steps;
    *checksum_out = h;
    return SI_OK;
}

static SI_NO_VEC double si_bench_scalar_fp32_peak(int64_t iters, uint64_t *chk_io) {
    float a0 = 1.0001f, a1 = 1.0002f, a2 = 1.0003f, a3 = 1.0004f;
    float a4 = 1.0005f, a5 = 1.0006f, a6 = 1.0007f, a7 = 1.0008f;
    const float m = 0.9999991f;
    const float b = 0.0000013f;
    uint64_t t0 = si_now_ns();
    for (int64_t i = 0; i < iters; i++) {
        a0 = a0 * m + b; a1 = a1 * m + b; a2 = a2 * m + b; a3 = a3 * m + b;
        a4 = a4 * m + b; a5 = a5 * m + b; a6 = a6 * m + b; a7 = a7 * m + b;
    }
    uint64_t t1 = si_now_ns();
    double sum = (double)a0 + (double)a1 + (double)a2 + (double)a3 +
                 (double)a4 + (double)a5 + (double)a6 + (double)a7;
    g_si_sink_f64 += sum;
    *chk_io = si_hash_combine(*chk_io, si_f64_bits(sum));
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    return (16.0 * (double)iters) / elapsed_ns; /* GFLOP/s */
}

static SI_NO_VEC double si_bench_scalar_int64_peak(int64_t iters, uint64_t *chk_io) {
    uint64_t a0 = 1ULL, a1 = 3ULL, a2 = 5ULL, a3 = 7ULL;
    uint64_t a4 = 11ULL, a5 = 13ULL, a6 = 17ULL, a7 = 19ULL;
    const uint64_t c0 = 0x9e3779b97f4a7c15ULL;
    const uint64_t c1 = 0xbf58476d1ce4e5b9ULL;
    uint64_t t0 = si_now_ns();
    for (int64_t i = 0; i < iters; i++) {
        a0 += c0; a1 ^= c1; a2 += c0; a3 ^= c1;
        a4 += c0; a5 ^= c1; a6 += c0; a7 ^= c1;
    }
    uint64_t t1 = si_now_ns();
    uint64_t s = a0 ^ a1 ^ a2 ^ a3 ^ a4 ^ a5 ^ a6 ^ a7;
    g_si_sink_u64 ^= s;
    *chk_io = si_hash_combine(*chk_io, s);
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    return (8.0 * (double)iters) / elapsed_ns; /* GOP/s */
}

int32_t si_calib_compute_peaks(int64_t iters, si_compute_peaks_t *out) {
    if (iters <= 0 || out == NULL) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2_fma()) {
        return SI_ERR_NO_ISA;
    }
    memset(out, 0, sizeof(*out));
    uint64_t chk = 0x517cc1b727220a95ULL;

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    /* 1. AVX2/FMA FP32 peak (12 independent YMM chains: 12 * 8 * 2 = 192 FLOPs/iter) */
    {
        __m256 v0 = _mm256_set1_ps(1.001f), v1 = _mm256_set1_ps(1.002f);
        __m256 v2 = _mm256_set1_ps(1.003f), v3 = _mm256_set1_ps(1.004f);
        __m256 v4 = _mm256_set1_ps(1.005f), v5 = _mm256_set1_ps(1.006f);
        __m256 v6 = _mm256_set1_ps(1.007f), v7 = _mm256_set1_ps(1.008f);
        __m256 v8 = _mm256_set1_ps(1.009f), v9 = _mm256_set1_ps(1.010f);
        __m256 v10 = _mm256_set1_ps(1.011f), v11 = _mm256_set1_ps(1.012f);
        __m256 m = _mm256_set1_ps(0.9999993f);
        __m256 b = _mm256_set1_ps(0.0000011f);
        uint64_t t0 = si_now_ns();
        for (int64_t i = 0; i < iters; i++) {
            v0  = _mm256_fmadd_ps(v0, m, b);  v1  = _mm256_fmadd_ps(v1, m, b);
            v2  = _mm256_fmadd_ps(v2, m, b);  v3  = _mm256_fmadd_ps(v3, m, b);
            v4  = _mm256_fmadd_ps(v4, m, b);  v5  = _mm256_fmadd_ps(v5, m, b);
            v6  = _mm256_fmadd_ps(v6, m, b);  v7  = _mm256_fmadd_ps(v7, m, b);
            v8  = _mm256_fmadd_ps(v8, m, b);  v9  = _mm256_fmadd_ps(v9, m, b);
            v10 = _mm256_fmadd_ps(v10, m, b); v11 = _mm256_fmadd_ps(v11, m, b);
        }
        uint64_t t1 = si_now_ns();
        __m256 s = _mm256_add_ps(
            _mm256_add_ps(_mm256_add_ps(v0, v1), _mm256_add_ps(v2, v3)),
            _mm256_add_ps(_mm256_add_ps(_mm256_add_ps(v4, v5), _mm256_add_ps(v6, v7)),
                          _mm256_add_ps(_mm256_add_ps(v8, v9), _mm256_add_ps(v10, v11))));
        float lanes[8];
        _mm256_storeu_ps(lanes, s);
        double acc = 0.0;
        for (int k = 0; k < 8; k++) acc += (double)lanes[k];
        g_si_sink_f64 += acc;
        chk = si_hash_combine(chk, si_f64_bits(acc));
        double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
        out->avx2_fp32_gflops = (192.0 * (double)iters) / elapsed_ns;
    }

    /* 2. AVX2/FMA FP64 peak (12 independent YMM chains: 12 * 4 * 2 = 96 FLOPs/iter) */
    {
        __m256d v0 = _mm256_set1_pd(1.001), v1 = _mm256_set1_pd(1.002);
        __m256d v2 = _mm256_set1_pd(1.003), v3 = _mm256_set1_pd(1.004);
        __m256d v4 = _mm256_set1_pd(1.005), v5 = _mm256_set1_pd(1.006);
        __m256d v6 = _mm256_set1_pd(1.007), v7 = _mm256_set1_pd(1.008);
        __m256d v8 = _mm256_set1_pd(1.009), v9 = _mm256_set1_pd(1.010);
        __m256d v10 = _mm256_set1_pd(1.011), v11 = _mm256_set1_pd(1.012);
        __m256d m = _mm256_set1_pd(0.999999993);
        __m256d b = _mm256_set1_pd(0.000000011);
        uint64_t t0 = si_now_ns();
        for (int64_t i = 0; i < iters; i++) {
            v0  = _mm256_fmadd_pd(v0, m, b);  v1  = _mm256_fmadd_pd(v1, m, b);
            v2  = _mm256_fmadd_pd(v2, m, b);  v3  = _mm256_fmadd_pd(v3, m, b);
            v4  = _mm256_fmadd_pd(v4, m, b);  v5  = _mm256_fmadd_pd(v5, m, b);
            v6  = _mm256_fmadd_pd(v6, m, b);  v7  = _mm256_fmadd_pd(v7, m, b);
            v8  = _mm256_fmadd_pd(v8, m, b);  v9  = _mm256_fmadd_pd(v9, m, b);
            v10 = _mm256_fmadd_pd(v10, m, b); v11 = _mm256_fmadd_pd(v11, m, b);
        }
        uint64_t t1 = si_now_ns();
        __m256d s = _mm256_add_pd(
            _mm256_add_pd(_mm256_add_pd(v0, v1), _mm256_add_pd(v2, v3)),
            _mm256_add_pd(_mm256_add_pd(_mm256_add_pd(v4, v5), _mm256_add_pd(v6, v7)),
                          _mm256_add_pd(_mm256_add_pd(v8, v9), _mm256_add_pd(v10, v11))));
        double lanes[4];
        _mm256_storeu_pd(lanes, s);
        double acc = lanes[0] + lanes[1] + lanes[2] + lanes[3];
        g_si_sink_f64 += acc;
        chk = si_hash_combine(chk, si_f64_bits(acc));
        double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
        out->avx2_fp64_gflops = (96.0 * (double)iters) / elapsed_ns;
    }

    /* 3. AVX2 INT32 ALU peak (12 independent YMM chains: 12 * 8 = 96 INT32 ops/iter) */
    {
        __m256i v0 = _mm256_set1_epi32(1), v1 = _mm256_set1_epi32(2);
        __m256i v2 = _mm256_set1_epi32(3), v3 = _mm256_set1_epi32(4);
        __m256i v4 = _mm256_set1_epi32(5), v5 = _mm256_set1_epi32(6);
        __m256i v6 = _mm256_set1_epi32(7), v7 = _mm256_set1_epi32(8);
        __m256i v8 = _mm256_set1_epi32(9), v9 = _mm256_set1_epi32(10);
        __m256i v10 = _mm256_set1_epi32(11), v11 = _mm256_set1_epi32(12);
        __m256i c = _mm256_set1_epi32(0x13579bdf);
        uint64_t t0 = si_now_ns();
        for (int64_t i = 0; i < iters; i++) {
            v0  = _mm256_add_epi32(v0, c);  v1  = _mm256_add_epi32(v1, c);
            v2  = _mm256_add_epi32(v2, c);  v3  = _mm256_add_epi32(v3, c);
            v4  = _mm256_add_epi32(v4, c);  v5  = _mm256_add_epi32(v5, c);
            v6  = _mm256_add_epi32(v6, c);  v7  = _mm256_add_epi32(v7, c);
            v8  = _mm256_add_epi32(v8, c);  v9  = _mm256_add_epi32(v9, c);
            v10 = _mm256_add_epi32(v10, c); v11 = _mm256_add_epi32(v11, c);
        }
        uint64_t t1 = si_now_ns();
        __m256i s = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_add_epi32(v0, v1), _mm256_add_epi32(v2, v3)),
            _mm256_xor_si256(_mm256_xor_si256(_mm256_add_epi32(v4, v5), _mm256_add_epi32(v6, v7)),
                             _mm256_xor_si256(_mm256_add_epi32(v8, v9), _mm256_add_epi32(v10, v11))));
        uint64_t lanes[4];
        _mm256_storeu_si256((__m256i *)lanes, s);
        uint64_t h = lanes[0] ^ lanes[1] ^ lanes[2] ^ lanes[3];
        g_si_sink_u64 ^= h;
        chk = si_hash_combine(chk, h);
        double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
        out->avx2_int32_gops = (96.0 * (double)iters) / elapsed_ns;
    }

    /* 4. AVX2 INT8/INT16 MAC peak (vpmaddwd + vpaddd: 8 chains * 16 MACs * 2 = 256 ops/iter) */
    {
        __m256i a0 = _mm256_setzero_si256(), a1 = _mm256_setzero_si256();
        __m256i a2 = _mm256_setzero_si256(), a3 = _mm256_setzero_si256();
        __m256i a4 = _mm256_setzero_si256(), a5 = _mm256_setzero_si256();
        __m256i a6 = _mm256_setzero_si256(), a7 = _mm256_setzero_si256();
        __m256i w0 = _mm256_set1_epi16(3),  w1 = _mm256_set1_epi16(-5);
        __m256i w2 = _mm256_set1_epi16(7),  w3 = _mm256_set1_epi16(-11);
        __m256i x0 = _mm256_set1_epi16(13), x1 = _mm256_set1_epi16(-17);
        uint64_t t0 = si_now_ns();
        for (int64_t i = 0; i < iters; i++) {
            a0 = _mm256_add_epi32(a0, _mm256_madd_epi16(w0, x0));
            a1 = _mm256_add_epi32(a1, _mm256_madd_epi16(w1, x0));
            a2 = _mm256_add_epi32(a2, _mm256_madd_epi16(w2, x0));
            a3 = _mm256_add_epi32(a3, _mm256_madd_epi16(w3, x0));
            a4 = _mm256_add_epi32(a4, _mm256_madd_epi16(w0, x1));
            a5 = _mm256_add_epi32(a5, _mm256_madd_epi16(w1, x1));
            a6 = _mm256_add_epi32(a6, _mm256_madd_epi16(w2, x1));
            a7 = _mm256_add_epi32(a7, _mm256_madd_epi16(w3, x1));
            x0 = _mm256_xor_si256(x0, a0);
            x1 = _mm256_xor_si256(x1, a4);
        }
        uint64_t t1 = si_now_ns();
        __m256i s = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_add_epi32(a0, a1), _mm256_add_epi32(a2, a3)),
            _mm256_xor_si256(_mm256_add_epi32(a4, a5), _mm256_add_epi32(a6, a7)));
        uint64_t lanes[4];
        _mm256_storeu_si256((__m256i *)lanes, s);
        uint64_t h = lanes[0] ^ lanes[1] ^ lanes[2] ^ lanes[3];
        g_si_sink_u64 ^= h;
        chk = si_hash_combine(chk, h);
        double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
        out->avx2_int8_mac_gops = (256.0 * (double)iters) / elapsed_ns;
    }

    /* 5. AVX2 Bitwise 256-bit logic peak (12 independent YMM chains: 12 * 256 = 3072 bit-ops/iter) */
    {
        __m256i v0 = _mm256_set1_epi64x(0x0123456789abcdefLL);
        __m256i v1 = _mm256_set1_epi64x(0x1123456789abcdefLL);
        __m256i v2 = _mm256_set1_epi64x(0x2123456789abcdefLL);
        __m256i v3 = _mm256_set1_epi64x(0x3123456789abcdefLL);
        __m256i v4 = _mm256_set1_epi64x(0x4123456789abcdefLL);
        __m256i v5 = _mm256_set1_epi64x(0x5123456789abcdefLL);
        __m256i v6 = _mm256_set1_epi64x(0x6123456789abcdefLL);
        __m256i v7 = _mm256_set1_epi64x(0x7123456789abcdefLL);
        __m256i v8 = _mm256_set1_epi64x(0x0223456789abcdefLL);
        __m256i v9 = _mm256_set1_epi64x(0x1223456789abcdefLL);
        __m256i v10 = _mm256_set1_epi64x(0x2223456789abcdefLL);
        __m256i v11 = _mm256_set1_epi64x(0x3223456789abcdefLL);
        __m256i m0 = _mm256_set1_epi64x(0x55aa55aa33cc33ccLL);
        __m256i m1 = _mm256_set1_epi64x(0x0f0f0f0ff0f0f0f0LL);
        uint64_t t0 = si_now_ns();
        for (int64_t i = 0; i < iters; i++) {
            v0  = _mm256_xor_si256(v0, m0);  v1  = _mm256_xor_si256(v1, m1);
            v2  = _mm256_xor_si256(v2, m0);  v3  = _mm256_xor_si256(v3, m1);
            v4  = _mm256_xor_si256(v4, m0);  v5  = _mm256_xor_si256(v5, m1);
            v6  = _mm256_xor_si256(v6, m0);  v7  = _mm256_xor_si256(v7, m1);
            v8  = _mm256_xor_si256(v8, m0);  v9  = _mm256_xor_si256(v9, m1);
            v10 = _mm256_xor_si256(v10, m0); v11 = _mm256_xor_si256(v11, m1);
        }
        uint64_t t1 = si_now_ns();
        __m256i s = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(v0, v1), _mm256_xor_si256(v2, v3)),
            _mm256_xor_si256(_mm256_xor_si256(_mm256_xor_si256(v4, v5), _mm256_xor_si256(v6, v7)),
                             _mm256_xor_si256(_mm256_xor_si256(v8, v9), _mm256_xor_si256(v10, v11))));
        uint64_t lanes[4];
        _mm256_storeu_si256((__m256i *)lanes, s);
        uint64_t h = lanes[0] ^ lanes[1] ^ lanes[2] ^ lanes[3];
        g_si_sink_u64 ^= h;
        chk = si_hash_combine(chk, h);
        double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
        out->avx2_bitwise_gbitops = (3072.0 * (double)iters) / elapsed_ns;
    }

    /* 6 & 7. Scalar baselines */
    out->scalar_fp32_gflops = si_bench_scalar_fp32_peak(iters, &chk);
    out->scalar_int64_gops  = si_bench_scalar_int64_peak(iters, &chk);
    out->checksum = chk;
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * 2. Primitive P1: INT8 Matvec (Scalar C11 vs AVX2/SIMD C11)
 *    y[i] = sum_{j=0}^{K-1} (int32_t)W[i*K + j] * (int32_t)x[j]
 * ========================================================================= */

static uint64_t si_hash_i32_vec(const int32_t *y, int32_t M) {
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(uint32_t)M;
    for (int32_t i = 0; i < M; i++) {
        h = si_hash_combine(h, (uint64_t)(uint32_t)y[i]);
    }
    return h;
}

static SI_NO_VEC void si_p1_matvec_scalar_core(const int8_t *W,
                                               const int8_t *x,
                                               int32_t *y,
                                               int32_t M,
                                               int32_t K) {
    for (int32_t i = 0; i < M; i++) {
        const int8_t *row = W + (size_t)i * (size_t)K;
        int32_t acc = 0;
        for (int32_t j = 0; j < K; j++) {
            acc += (int32_t)row[j] * (int32_t)x[j];
        }
        y[i] = acc;
    }
}

SI_NO_VEC int32_t si_p1_matvec_scalar(const int8_t *W,
                                      const int8_t *x,
                                      int32_t *y,
                                      int32_t M,
                                      int32_t K,
                                      uint64_t *checksum_out) {
    if (W == NULL || x == NULL || y == NULL || M <= 0 || K <= 0) {
        return SI_ERR_INVALID;
    }
    si_p1_matvec_scalar_core(W, x, y, M, K);
    uint64_t h = si_hash_i32_vec(y, M);
    g_si_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
static inline int32_t si_hsum_epi32_avx2(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s  = _mm_add_epi32(lo, hi);
    __m128i sh = _mm_shuffle_epi32(s, _MM_SHUFFLE(1, 0, 3, 2));
    s = _mm_add_epi32(s, sh);
    sh = _mm_shuffle_epi32(s, _MM_SHUFFLE(2, 3, 0, 1));
    s = _mm_add_epi32(s, sh);
    return _mm_cvtsi128_si32(s);
}

static SI_NOINLINE void si_p1_matvec_avx2_core(const int8_t *W,
                                               const int8_t *x,
                                               int32_t *y,
                                               int32_t M,
                                               int32_t K) {
    int32_t i = 0;
    for (; i + 4 <= M; i += 4) {
        const int8_t *r0 = W + (size_t)(i + 0) * (size_t)K;
        const int8_t *r1 = W + (size_t)(i + 1) * (size_t)K;
        const int8_t *r2 = W + (size_t)(i + 2) * (size_t)K;
        const int8_t *r3 = W + (size_t)(i + 3) * (size_t)K;

        __m256i a0 = _mm256_setzero_si256();
        __m256i a1 = _mm256_setzero_si256();
        __m256i a2 = _mm256_setzero_si256();
        __m256i a3 = _mm256_setzero_si256();

        int32_t j = 0;
        for (; j + 16 <= K; j += 16) {
            __m256i xv  = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(x + j)));
            __m256i wv0 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(r0 + j)));
            __m256i wv1 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(r1 + j)));
            __m256i wv2 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(r2 + j)));
            __m256i wv3 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(r3 + j)));
            a0 = _mm256_add_epi32(a0, _mm256_madd_epi16(wv0, xv));
            a1 = _mm256_add_epi32(a1, _mm256_madd_epi16(wv1, xv));
            a2 = _mm256_add_epi32(a2, _mm256_madd_epi16(wv2, xv));
            a3 = _mm256_add_epi32(a3, _mm256_madd_epi16(wv3, xv));
        }

        int32_t s0 = si_hsum_epi32_avx2(a0);
        int32_t s1 = si_hsum_epi32_avx2(a1);
        int32_t s2 = si_hsum_epi32_avx2(a2);
        int32_t s3 = si_hsum_epi32_avx2(a3);
        for (; j < K; j++) {
            int32_t xj = (int32_t)x[j];
            s0 += (int32_t)r0[j] * xj;
            s1 += (int32_t)r1[j] * xj;
            s2 += (int32_t)r2[j] * xj;
            s3 += (int32_t)r3[j] * xj;
        }
        y[i + 0] = s0;
        y[i + 1] = s1;
        y[i + 2] = s2;
        y[i + 3] = s3;
    }
    for (; i < M; i++) {
        const int8_t *r0 = W + (size_t)i * (size_t)K;
        __m256i a0 = _mm256_setzero_si256();
        int32_t j = 0;
        for (; j + 16 <= K; j += 16) {
            __m256i xv  = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(x + j)));
            __m256i wv0 = _mm256_cvtepi8_epi16(_mm_loadu_si128((const __m128i *)(r0 + j)));
            a0 = _mm256_add_epi32(a0, _mm256_madd_epi16(wv0, xv));
        }
        int32_t s0 = si_hsum_epi32_avx2(a0);
        for (; j < K; j++) {
            s0 += (int32_t)r0[j] * (int32_t)x[j];
        }
        y[i] = s0;
    }
}
#endif

SI_NOINLINE int32_t si_p1_matvec_avx2(const int8_t *W,
                                      const int8_t *x,
                                      int32_t *y,
                                      int32_t M,
                                      int32_t K,
                                      uint64_t *checksum_out) {
    if (W == NULL || x == NULL || y == NULL || M <= 0 || K <= 0) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    si_p1_matvec_avx2_core(W, x, y, M, K);
    uint64_t h = si_hash_i32_vec(y, M);
    g_si_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

int32_t si_p1_bench(const int8_t *W,
                    const int8_t *x,
                    int32_t *y,
                    int32_t M,
                    int32_t K,
                    int32_t use_avx2,
                    int32_t reps,
                    double *elapsed_ns_per_rep_out,
                    uint64_t *checksum_out) {
    if (W == NULL || x == NULL || y == NULL || M <= 0 || K <= 0 ||
        reps <= 0 || elapsed_ns_per_rep_out == NULL || checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    if (use_avx2 && !si_runtime_has_avx2()) {
        return SI_ERR_NO_ISA;
    }
    uint64_t t0 = si_now_ns();
    if (use_avx2) {
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
        for (int32_t r = 0; r < reps; r++) {
            si_p1_matvec_avx2_core(W, x, y, M, K);
            g_si_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
#else
        return SI_ERR_NO_ISA;
#endif
    } else {
        for (int32_t r = 0; r < reps; r++) {
            si_p1_matvec_scalar_core(W, x, y, M, K);
            g_si_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
    }
    uint64_t t1 = si_now_ns();
    uint64_t chk = si_hash_i32_vec(y, M);
    g_si_sink_u64 ^= chk;
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *checksum_out = chk;
    return SI_OK;
}

/* =========================================================================
 * 3. Primitive P2: Bit-Packed Parallel 3-SAT Clause Evaluation
 *    65,536 assignments (1,024 uint64_t words) x 128 clauses
 * ========================================================================= */

static uint64_t si_finalize_sat_words(const uint64_t *out_sat,
                                      int32_t n_words,
                                      uint64_t *sat_count_out) {
    uint64_t total_pop = 0ULL;
    uint64_t h = 0xd1b54a32d192ed03ULL ^ (uint64_t)(uint32_t)n_words;
    for (int32_t w = 0; w < n_words; w++) {
        uint64_t val = out_sat[w];
        total_pop += (uint64_t)__builtin_popcountll(val);
        h = si_hash_combine(h, val);
    }
    if (sat_count_out != NULL) {
        *sat_count_out = total_pop;
    }
    g_si_sink_u64 ^= h ^ total_pop;
    return h;
}

static SI_NO_VEC void si_p2_3sat_u64_core(const uint64_t *var_bits,
                                          int32_t n_words,
                                          const int32_t *v0,
                                          const int32_t *v1,
                                          const int32_t *v2,
                                          const uint64_t *neg0,
                                          const uint64_t *neg1,
                                          const uint64_t *neg2,
                                          int32_t n_clauses,
                                          uint64_t *out_sat) {
    for (int32_t w = 0; w < n_words; w++) {
        uint64_t sat = ~0ULL;
        for (int32_t c = 0; c < n_clauses; c++) {
            uint64_t l0 = var_bits[(size_t)v0[c] * (size_t)n_words + (size_t)w] ^ neg0[c];
            uint64_t l1 = var_bits[(size_t)v1[c] * (size_t)n_words + (size_t)w] ^ neg1[c];
            uint64_t l2 = var_bits[(size_t)v2[c] * (size_t)n_words + (size_t)w] ^ neg2[c];
            sat &= (l0 | l1 | l2);
        }
        out_sat[w] = sat;
    }
}

SI_NO_VEC int32_t si_p2_3sat_u64(const uint64_t *var_bits,
                                 int32_t n_vars,
                                 int32_t n_words,
                                 const int32_t *v0,
                                 const int32_t *v1,
                                 const int32_t *v2,
                                 const uint64_t *neg0,
                                 const uint64_t *neg1,
                                 const uint64_t *neg2,
                                 int32_t n_clauses,
                                 uint64_t *out_sat,
                                 uint64_t *sat_count_out,
                                 uint64_t *checksum_out) {
    if (var_bits == NULL || v0 == NULL || v1 == NULL || v2 == NULL ||
        neg0 == NULL || neg1 == NULL || neg2 == NULL || out_sat == NULL ||
        n_vars <= 0 || n_words <= 0 || n_clauses <= 0) {
        return SI_ERR_INVALID;
    }
    for (int32_t c = 0; c < n_clauses; c++) {
        if (v0[c] < 0 || v0[c] >= n_vars ||
            v1[c] < 0 || v1[c] >= n_vars ||
            v2[c] < 0 || v2[c] >= n_vars) {
            return SI_ERR_INVALID;
        }
    }
    si_p2_3sat_u64_core(var_bits, n_words, v0, v1, v2, neg0, neg1, neg2, n_clauses, out_sat);
    uint64_t h = si_finalize_sat_words(out_sat, n_words, sat_count_out);
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
static SI_NOINLINE void si_p2_3sat_avx2_core(const uint64_t *var_bits,
                                             int32_t n_words,
                                             const int32_t *v0,
                                             const int32_t *v1,
                                             const int32_t *v2,
                                             const uint64_t *neg0,
                                             const uint64_t *neg1,
                                             const uint64_t *neg2,
                                             int32_t n_clauses,
                                             uint64_t *out_sat) {
    int32_t w = 0;
    for (; w + 8 <= n_words; w += 8) {
        __m256i sat0 = _mm256_set1_epi64x(-1LL);
        __m256i sat1 = _mm256_set1_epi64x(-1LL);
        for (int32_t c = 0; c < n_clauses; c++) {
            const uint64_t *p0 = var_bits + (size_t)v0[c] * (size_t)n_words + (size_t)w;
            const uint64_t *p1 = var_bits + (size_t)v1[c] * (size_t)n_words + (size_t)w;
            const uint64_t *p2 = var_bits + (size_t)v2[c] * (size_t)n_words + (size_t)w;
            __m256i m0 = _mm256_set1_epi64x((long long)neg0[c]);
            __m256i m1 = _mm256_set1_epi64x((long long)neg1[c]);
            __m256i m2 = _mm256_set1_epi64x((long long)neg2[c]);

            __m256i l0a = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(p0 + 0)), m0);
            __m256i l1a = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(p1 + 0)), m1);
            __m256i l2a = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(p2 + 0)), m2);
            sat0 = _mm256_and_si256(sat0, _mm256_or_si256(_mm256_or_si256(l0a, l1a), l2a));

            __m256i l0b = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(p0 + 4)), m0);
            __m256i l1b = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(p1 + 4)), m1);
            __m256i l2b = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(p2 + 4)), m2);
            sat1 = _mm256_and_si256(sat1, _mm256_or_si256(_mm256_or_si256(l0b, l1b), l2b));
        }
        _mm256_storeu_si256((__m256i *)(out_sat + w + 0), sat0);
        _mm256_storeu_si256((__m256i *)(out_sat + w + 4), sat1);
    }
    for (; w < n_words; w++) {
        uint64_t sat = ~0ULL;
        for (int32_t c = 0; c < n_clauses; c++) {
            uint64_t l0 = var_bits[(size_t)v0[c] * (size_t)n_words + (size_t)w] ^ neg0[c];
            uint64_t l1 = var_bits[(size_t)v1[c] * (size_t)n_words + (size_t)w] ^ neg1[c];
            uint64_t l2 = var_bits[(size_t)v2[c] * (size_t)n_words + (size_t)w] ^ neg2[c];
            sat &= (l0 | l1 | l2);
        }
        out_sat[w] = sat;
    }
}
#endif

SI_NOINLINE int32_t si_p2_3sat_avx2(const uint64_t *var_bits,
                                    int32_t n_vars,
                                    int32_t n_words,
                                    const int32_t *v0,
                                    const int32_t *v1,
                                    const int32_t *v2,
                                    const uint64_t *neg0,
                                    const uint64_t *neg1,
                                    const uint64_t *neg2,
                                    int32_t n_clauses,
                                    uint64_t *out_sat,
                                    uint64_t *sat_count_out,
                                    uint64_t *checksum_out) {
    if (var_bits == NULL || v0 == NULL || v1 == NULL || v2 == NULL ||
        neg0 == NULL || neg1 == NULL || neg2 == NULL || out_sat == NULL ||
        n_vars <= 0 || n_words <= 0 || n_clauses <= 0) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2()) {
        return SI_ERR_NO_ISA;
    }
    for (int32_t c = 0; c < n_clauses; c++) {
        if (v0[c] < 0 || v0[c] >= n_vars ||
            v1[c] < 0 || v1[c] >= n_vars ||
            v2[c] < 0 || v2[c] >= n_vars) {
            return SI_ERR_INVALID;
        }
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    si_p2_3sat_avx2_core(var_bits, n_words, v0, v1, v2, neg0, neg1, neg2, n_clauses, out_sat);
    uint64_t h = si_finalize_sat_words(out_sat, n_words, sat_count_out);
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

int32_t si_p2_bench(const uint64_t *var_bits,
                    int32_t n_vars,
                    int32_t n_words,
                    const int32_t *v0,
                    const int32_t *v1,
                    const int32_t *v2,
                    const uint64_t *neg0,
                    const uint64_t *neg1,
                    const uint64_t *neg2,
                    int32_t n_clauses,
                    uint64_t *out_sat,
                    int32_t use_avx2,
                    int32_t reps,
                    double *elapsed_ns_per_rep_out,
                    uint64_t *sat_count_out,
                    uint64_t *checksum_out) {
    if (var_bits == NULL || v0 == NULL || v1 == NULL || v2 == NULL ||
        neg0 == NULL || neg1 == NULL || neg2 == NULL || out_sat == NULL ||
        n_vars <= 0 || n_words <= 0 || n_clauses <= 0 ||
        reps <= 0 || elapsed_ns_per_rep_out == NULL ||
        sat_count_out == NULL || checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    if (use_avx2 && !si_runtime_has_avx2()) {
        return SI_ERR_NO_ISA;
    }
    for (int32_t c = 0; c < n_clauses; c++) {
        if (v0[c] < 0 || v0[c] >= n_vars ||
            v1[c] < 0 || v1[c] >= n_vars ||
            v2[c] < 0 || v2[c] >= n_vars) {
            return SI_ERR_INVALID;
        }
    }
    uint64_t t0 = si_now_ns();
    if (use_avx2) {
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
        for (int32_t r = 0; r < reps; r++) {
            si_p2_3sat_avx2_core(var_bits, n_words, v0, v1, v2, neg0, neg1, neg2,
                                 n_clauses, out_sat);
            g_si_sink_u64 ^= out_sat[r % n_words];
        }
#else
        return SI_ERR_NO_ISA;
#endif
    } else {
        for (int32_t r = 0; r < reps; r++) {
            si_p2_3sat_u64_core(var_bits, n_words, v0, v1, v2, neg0, neg1, neg2,
                                n_clauses, out_sat);
            g_si_sink_u64 ^= out_sat[r % n_words];
        }
    }
    uint64_t t1 = si_now_ns();
    uint64_t sat_cnt = 0ULL;
    uint64_t chk = si_finalize_sat_words(out_sat, n_words, &sat_cnt);
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *sat_count_out = sat_cnt;
    *checksum_out = chk;
    return SI_OK;
}

/* =========================================================================
 * 4. Primitive P3: Exact-Q Rational Dot Product (__int128 GCD-reduced)
 *    Zero Float, zero UB, explicit overflow checks.
 * ========================================================================= */

typedef __int128          si_i128;
typedef unsigned __int128 si_u128;

static inline si_u128 si_abs_i128(si_i128 x) {
    return (x < 0) ? ((si_u128)(-(x + 1)) + (si_u128)1U) : (si_u128)x;
}

static inline int si_i128_max_check_u128(si_u128 mag, int neg, si_i128 *out) {
    const si_u128 max_pos = ((si_u128)1U << 127) - (si_u128)1U;
    const si_u128 max_neg = ((si_u128)1U << 127);
    if (!neg) {
        if (mag > max_pos) {
            return 0;
        }
        *out = (si_i128)mag;
        return 1;
    } else {
        if (mag > max_neg) {
            return 0;
        }
        if (mag == max_neg) {
            *out = (si_i128)(-((si_i128)max_pos) - 1);
            return 1;
        }
        *out = -(si_i128)mag;
        return 1;
    }
}

static inline int si_mul_u128_checked(si_u128 a, si_u128 b, si_u128 *out) {
    if (a == 0U || b == 0U) {
        *out = 0U;
        return 1;
    }
    if (a > (~(si_u128)0U) / b) {
        return 0;
    }
    *out = a * b;
    return 1;
}

static inline int si_mul_i128_checked(si_i128 a, si_i128 b, si_i128 *out) {
    int neg = ((a < 0) ^ (b < 0)) ? 1 : 0;
    si_u128 ua = si_abs_i128(a);
    si_u128 ub = si_abs_i128(b);
    si_u128 prod = 0U;
    if (!si_mul_u128_checked(ua, ub, &prod)) {
        return 0;
    }
    return si_i128_max_check_u128(prod, neg, out);
}

static inline int si_add_i128_checked(si_i128 a, si_i128 b, si_i128 *out) {
    const si_i128 i128_max = (si_i128)(((si_u128)1U << 127) - (si_u128)1U);
    const si_i128 i128_min = -i128_max - 1;
    if (b > 0 && a > i128_max - b) {
        return 0;
    }
    if (b < 0 && a < i128_min - b) {
        return 0;
    }
    *out = a + b;
    return 1;
}

static inline uint64_t si_gcd_u64(uint64_t a, uint64_t b, uint64_t *ops) {
    if (a == 0ULL) return b;
    if (b == 0ULL) return a;
    int shift = __builtin_ctzll(a | b);
    a >>= __builtin_ctzll(a);
    uint64_t local_ops = 3ULL;
    do {
        b >>= __builtin_ctzll(b);
        if (a > b) {
            uint64_t t = a;
            a = b;
            b = t;
        }
        b -= a;
        local_ops += 4ULL;
    } while (b != 0ULL);
    if (ops != NULL) {
        *ops += local_ops;
    }
    return a << shift;
}

static inline int si_ctz_u128(si_u128 v) {
    uint64_t lo = (uint64_t)v;
    if (lo != 0ULL) {
        return __builtin_ctzll(lo);
    }
    uint64_t hi = (uint64_t)(v >> 64);
    return 64 + __builtin_ctzll(hi);
}

static si_u128 si_gcd_u128(si_u128 a, si_u128 b, uint64_t *ops) {
    if (a == 0U) return b;
    if (b == 0U) return a;
    if (((a | b) >> 64) == 0U) {
        return (si_u128)si_gcd_u64((uint64_t)a, (uint64_t)b, ops);
    }
    int shift = si_ctz_u128(a | b);
    a >>= si_ctz_u128(a);
    uint64_t local_ops = 6ULL;
    do {
        b >>= si_ctz_u128(b);
        if (a > b) {
            si_u128 t = a;
            a = b;
            b = t;
        }
        b -= a;
        local_ops += 8ULL;
    } while (b != 0U);
    if (ops != NULL) {
        *ops += local_ops;
    }
    return a << shift;
}

SI_NOINLINE int32_t si_p3_qdot_one(const int64_t *a_num,
                                   const int64_t *a_den,
                                   const int64_t *b_num,
                                   const int64_t *b_den,
                                   int32_t n,
                                   int64_t *out_num_hi,
                                   uint64_t *out_num_lo,
                                   int64_t *out_den_hi,
                                   uint64_t *out_den_lo,
                                   uint64_t *op_count_out,
                                   uint64_t *checksum_out) {
    if (a_num == NULL || a_den == NULL || b_num == NULL || b_den == NULL ||
        n <= 0 || out_num_hi == NULL || out_num_lo == NULL ||
        out_den_hi == NULL || out_den_lo == NULL) {
        return SI_ERR_INVALID;
    }

    si_i128 acc_num = 0;
    si_u128 acc_den = 1U;
    uint64_t ops = 0ULL;
    uint64_t *ops_ptr = (op_count_out != NULL) ? &ops : NULL;

    for (int32_t i = 0; i < n; i++) {
        if (a_den[i] <= 0 || b_den[i] <= 0) {
            return SI_ERR_INVALID;
        }
        si_i128 pn = (si_i128)a_num[i] * (si_i128)b_num[i];
        si_u128 pd = (si_u128)(uint64_t)a_den[i] * (si_u128)(uint64_t)b_den[i];
        if (ops_ptr != NULL) *ops_ptr += 2ULL;

        if (pn == 0) {
            continue;
        }
        si_u128 gp = si_gcd_u128(si_abs_i128(pn), pd, ops_ptr);
        if (gp > 1U) {
            pn /= (si_i128)gp;
            pd /= gp;
            if (ops_ptr != NULL) *ops_ptr += 2ULL;
        }

        if (acc_num == 0) {
            acc_num = pn;
            acc_den = pd;
            continue;
        }

        si_u128 gd = si_gcd_u128(acc_den, pd, ops_ptr);
        si_u128 a_scale = pd / gd;
        si_u128 b_scale = acc_den / gd;
        si_u128 new_den = 0U;
        if (!si_mul_u128_checked(b_scale, pd, &new_den)) {
            return SI_ERR_OVERFLOW;
        }
        si_i128 term_a = 0, term_b = 0, new_num = 0;
        if (a_scale > (((si_u128)1U << 127) - 1U) || b_scale > (((si_u128)1U << 127) - 1U)) {
            return SI_ERR_OVERFLOW;
        }
        if (!si_mul_i128_checked(acc_num, (si_i128)a_scale, &term_a) ||
            !si_mul_i128_checked(pn, (si_i128)b_scale, &term_b) ||
            !si_add_i128_checked(term_a, term_b, &new_num)) {
            return SI_ERR_OVERFLOW;
        }
        if (ops_ptr != NULL) *ops_ptr += 6ULL;

        if (new_num == 0) {
            acc_num = 0;
            acc_den = 1U;
        } else {
            si_u128 gr = si_gcd_u128(si_abs_i128(new_num), new_den, ops_ptr);
            if (gr > 1U) {
                new_num /= (si_i128)gr;
                new_den /= gr;
                if (ops_ptr != NULL) *ops_ptr += 2ULL;
            }
            acc_num = new_num;
            acc_den = new_den;
        }
    }

    si_u128 num_bits = (si_u128)acc_num;
    int64_t  nhi = (int64_t)(uint64_t)(num_bits >> 64);
    uint64_t nlo = (uint64_t)num_bits;
    int64_t  dhi = (int64_t)(uint64_t)(acc_den >> 64);
    uint64_t dlo = (uint64_t)acc_den;

    *out_num_hi = nhi;
    *out_num_lo = nlo;
    *out_den_hi = dhi;
    *out_den_lo = dlo;
    if (op_count_out != NULL) {
        *op_count_out = ops;
    }
    uint64_t h = si_hash_combine(si_hash_combine((uint64_t)nhi, nlo),
                                 si_hash_combine((uint64_t)dhi, dlo));
    g_si_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
}

int32_t si_p3_bench_batch(const int64_t *a_num,
                          const int64_t *a_den,
                          const int64_t *b_num,
                          const int64_t *b_den,
                          int32_t batch_size,
                          int32_t n,
                          int32_t reps,
                          int64_t *out_num_hi,
                          uint64_t *out_num_lo,
                          int64_t *out_den_hi,
                          uint64_t *out_den_lo,
                          double *elapsed_ns_per_batch_out,
                          uint64_t *total_ops_per_batch_out,
                          uint64_t *checksum_out) {
    if (batch_size <= 0 || n <= 0 || reps <= 0 ||
        elapsed_ns_per_batch_out == NULL || total_ops_per_batch_out == NULL ||
        checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    /* First compute exact op count once outside timed region */
    uint64_t total_ops = 0ULL;
    for (int32_t b = 0; b < batch_size; b++) {
        size_t off = (size_t)b * (size_t)n;
        uint64_t v_ops = 0ULL;
        uint64_t v_chk = 0ULL;
        int32_t rc = si_p3_qdot_one(a_num + off, a_den + off, b_num + off, b_den + off, n,
                                    &out_num_hi[b], &out_num_lo[b],
                                    &out_den_hi[b], &out_den_lo[b],
                                    &v_ops, &v_chk);
        if (rc != SI_OK) {
            return rc;
        }
        total_ops += v_ops;
    }

    uint64_t chk = 0ULL;
    uint64_t t0 = si_now_ns();
    for (int32_t r = 0; r < reps; r++) {
        uint64_t batch_h = 0x3c6ef372fe94f82bULL;
        for (int32_t b = 0; b < batch_size; b++) {
            size_t off = (size_t)b * (size_t)n;
            uint64_t v_chk = 0ULL;
            int32_t rc = si_p3_qdot_one(a_num + off, a_den + off, b_num + off, b_den + off, n,
                                        &out_num_hi[b], &out_num_lo[b],
                                        &out_den_hi[b], &out_den_lo[b],
                                        NULL, &v_chk);
            if (rc != SI_OK) {
                return rc;
            }
            batch_h = si_hash_combine(batch_h, v_chk);
        }
        chk = batch_h;
        g_si_sink_u64 ^= batch_h;
    }
    uint64_t t1 = si_now_ns();
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_batch_out = elapsed_ns / (double)reps;
    *total_ops_per_batch_out  = total_ops;
    *checksum_out             = chk;
    return SI_OK;
}

/* =========================================================================
 * 5. Primitive P4: Sparse ReLU^2 top-2/8 micro-MoE vs Dense 8*d FFN matvec
 * ========================================================================= */

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
static inline float si_hsum_ps_avx2(__m256 v) {
    __m128 lo = _mm256_castps256_ps128(v);
    __m128 hi = _mm256_extractf128_ps(v, 1);
    __m128 s  = _mm_add_ps(lo, hi);
    __m128 sh = _mm_movehdup_ps(s);
    s = _mm_add_ps(s, sh);
    sh = _mm_movehl_ps(sh, s);
    s = _mm_add_ss(s, sh);
    return _mm_cvtss_f32(s);
}

static void si_f32_matvec_avx2(const float *W,
                               const float *x,
                               float *y,
                               int32_t M,
                               int32_t K,
                               int32_t apply_relu2,
                               float scale_add,
                               int32_t accumulate) {
    int32_t i = 0;
    for (; i + 4 <= M; i += 4) {
        const float *r0 = W + (size_t)(i + 0) * (size_t)K;
        const float *r1 = W + (size_t)(i + 1) * (size_t)K;
        const float *r2 = W + (size_t)(i + 2) * (size_t)K;
        const float *r3 = W + (size_t)(i + 3) * (size_t)K;
        __m256 a0 = _mm256_setzero_ps();
        __m256 a1 = _mm256_setzero_ps();
        __m256 a2 = _mm256_setzero_ps();
        __m256 a3 = _mm256_setzero_ps();
        int32_t j = 0;
        for (; j + 8 <= K; j += 8) {
            __m256 xv = _mm256_loadu_ps(x + j);
            a0 = _mm256_fmadd_ps(_mm256_loadu_ps(r0 + j), xv, a0);
            a1 = _mm256_fmadd_ps(_mm256_loadu_ps(r1 + j), xv, a1);
            a2 = _mm256_fmadd_ps(_mm256_loadu_ps(r2 + j), xv, a2);
            a3 = _mm256_fmadd_ps(_mm256_loadu_ps(r3 + j), xv, a3);
        }
        float vals[4];
        vals[0] = si_hsum_ps_avx2(a0);
        vals[1] = si_hsum_ps_avx2(a1);
        vals[2] = si_hsum_ps_avx2(a2);
        vals[3] = si_hsum_ps_avx2(a3);
        for (; j < K; j++) {
            float xj = x[j];
            vals[0] += r0[j] * xj;
            vals[1] += r1[j] * xj;
            vals[2] += r2[j] * xj;
            vals[3] += r3[j] * xj;
        }
        for (int k = 0; k < 4; k++) {
            float v = vals[k];
            if (apply_relu2) {
                v = (v > 0.0f) ? (v * v) : 0.0f;
            }
            if (accumulate) {
                y[i + k] += scale_add * v;
            } else {
                y[i + k] = scale_add * v;
            }
        }
    }
    for (; i < M; i++) {
        const float *r0 = W + (size_t)i * (size_t)K;
        __m256 a0 = _mm256_setzero_ps();
        int32_t j = 0;
        for (; j + 8 <= K; j += 8) {
            a0 = _mm256_fmadd_ps(_mm256_loadu_ps(r0 + j), _mm256_loadu_ps(x + j), a0);
        }
        float v = si_hsum_ps_avx2(a0);
        for (; j < K; j++) {
            v += r0[j] * x[j];
        }
        if (apply_relu2) {
            v = (v > 0.0f) ? (v * v) : 0.0f;
        }
        if (accumulate) {
            y[i] += scale_add * v;
        } else {
            y[i] = scale_add * v;
        }
    }
}
#endif

static uint64_t si_hash_f32_vec(const float *y, int32_t n) {
    uint64_t h = 0x6a09e667f3bcc908ULL ^ (uint64_t)(uint32_t)n;
    for (int32_t i = 0; i < n; i++) {
        h = si_hash_combine(h, (uint64_t)si_f32_bits(y[i]));
    }
    return h;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
static SI_NOINLINE void si_p4_dense_ffn_avx2_core(const float *x,
                                                  const float *W_up,
                                                  const float *W_down,
                                                  float *h_scratch,
                                                  float *y_out,
                                                  int32_t d) {
    int32_t hidden = 8 * d;
    si_f32_matvec_avx2(W_up, x, h_scratch, hidden, d, 1, 1.0f, 0);
    si_f32_matvec_avx2(W_down, h_scratch, y_out, d, hidden, 0, 1.0f, 0);
}

static SI_NOINLINE void si_p4_sparse_moe_avx2_core(const float *x,
                                                   const float *W_gate,
                                                   const float *E_up,
                                                   const float *E_down,
                                                   float *h_scratch,
                                                   float *y_out,
                                                   int32_t d,
                                                   int32_t *top0_out,
                                                   int32_t *top1_out) {
    float logits[8];
    si_f32_matvec_avx2(W_gate, x, logits, 8, d, 0, 1.0f, 0);

    int32_t e0 = 0, e1 = 1;
    if (logits[1] > logits[0]) {
        e0 = 1;
        e1 = 0;
    }
    for (int32_t e = 2; e < 8; e++) {
        if (logits[e] > logits[e0]) {
            e1 = e0;
            e0 = e;
        } else if (logits[e] > logits[e1]) {
            e1 = e;
        }
    }
    float max_l = logits[e0];
    float a0 = expf(logits[e0] - max_l);
    float a1 = expf(logits[e1] - max_l);
    float inv_sum = 1.0f / (a0 + a1);
    float g0 = a0 * inv_sum;
    float g1 = a1 * inv_sum;

    size_t expert_stride = (size_t)d * (size_t)d;
    si_f32_matvec_avx2(E_up + (size_t)e0 * expert_stride, x, h_scratch, d, d, 1, 1.0f, 0);
    si_f32_matvec_avx2(E_down + (size_t)e0 * expert_stride, h_scratch, y_out, d, d, 0, g0, 0);
    si_f32_matvec_avx2(E_up + (size_t)e1 * expert_stride, x, h_scratch, d, d, 1, 1.0f, 0);
    si_f32_matvec_avx2(E_down + (size_t)e1 * expert_stride, h_scratch, y_out, d, d, 0, g1, 1);

    if (top0_out != NULL) *top0_out = e0;
    if (top1_out != NULL) *top1_out = e1;
}
#endif

SI_NOINLINE int32_t si_p4_dense_ffn_avx2(const float *x,
                                         const float *W_up,
                                         const float *W_down,
                                         float *h_scratch,
                                         float *y_out,
                                         int32_t d,
                                         uint64_t *checksum_out) {
    if (x == NULL || W_up == NULL || W_down == NULL ||
        h_scratch == NULL || y_out == NULL || d <= 0) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2_fma()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    si_p4_dense_ffn_avx2_core(x, W_up, W_down, h_scratch, y_out, d);
    uint64_t h = si_hash_f32_vec(y_out, d);
    g_si_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

SI_NOINLINE int32_t si_p4_sparse_moe_avx2(const float *x,
                                          const float *W_gate,
                                          const float *E_up,
                                          const float *E_down,
                                          float *h_scratch,
                                          float *y_out,
                                          int32_t d,
                                          int32_t *top0_out,
                                          int32_t *top1_out,
                                          uint64_t *checksum_out) {
    if (x == NULL || W_gate == NULL || E_up == NULL || E_down == NULL ||
        h_scratch == NULL || y_out == NULL || d <= 0) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2_fma()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    int32_t e0 = -1, e1 = -1;
    si_p4_sparse_moe_avx2_core(x, W_gate, E_up, E_down, h_scratch, y_out, d, &e0, &e1);
    if (top0_out != NULL) *top0_out = e0;
    if (top1_out != NULL) *top1_out = e1;
    uint64_t h = si_hash_f32_vec(y_out, d);
    h = si_hash_combine(h, ((uint64_t)(uint32_t)e0 << 32) | (uint64_t)(uint32_t)e1);
    g_si_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

int32_t si_p4_bench_dense(const float *x,
                          const float *W_up,
                          const float *W_down,
                          float *h_scratch,
                          float *y_out,
                          int32_t d,
                          int32_t reps,
                          double *elapsed_ns_per_rep_out,
                          uint64_t *checksum_out) {
    if (x == NULL || W_up == NULL || W_down == NULL ||
        h_scratch == NULL || y_out == NULL || d <= 0 ||
        reps <= 0 || elapsed_ns_per_rep_out == NULL || checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2_fma()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    uint64_t t0 = si_now_ns();
    for (int32_t r = 0; r < reps; r++) {
        si_p4_dense_ffn_avx2_core(x, W_up, W_down, h_scratch, y_out, d);
        g_si_sink_u64 ^= (uint64_t)si_f32_bits(y_out[r % d]);
    }
    uint64_t t1 = si_now_ns();
    uint64_t chk = si_hash_f32_vec(y_out, d);
    g_si_sink_u64 ^= chk;
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *checksum_out = chk;
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

int32_t si_p4_bench_sparse(const float *x,
                           const float *W_gate,
                           const float *E_up,
                           const float *E_down,
                           float *h_scratch,
                           float *y_out,
                           int32_t d,
                           int32_t reps,
                           int32_t *top0_out,
                           int32_t *top1_out,
                           double *elapsed_ns_per_rep_out,
                           uint64_t *checksum_out) {
    if (x == NULL || W_gate == NULL || E_up == NULL || E_down == NULL ||
        h_scratch == NULL || y_out == NULL || d <= 0 ||
        reps <= 0 || elapsed_ns_per_rep_out == NULL || checksum_out == NULL) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2_fma()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    int32_t e0 = -1, e1 = -1;
    uint64_t t0 = si_now_ns();
    for (int32_t r = 0; r < reps; r++) {
        si_p4_sparse_moe_avx2_core(x, W_gate, E_up, E_down, h_scratch, y_out, d, &e0, &e1);
        g_si_sink_u64 ^= (uint64_t)si_f32_bits(y_out[r % d]);
    }
    uint64_t t1 = si_now_ns();
    uint64_t chk = si_hash_f32_vec(y_out, d);
    chk = si_hash_combine(chk, ((uint64_t)(uint32_t)e0 << 32) | (uint64_t)(uint32_t)e1);
    g_si_sink_u64 ^= chk;
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    if (top0_out != NULL) *top0_out = e0;
    if (top1_out != NULL) *top1_out = e1;
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *checksum_out = chk;
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * 6. Primitive P5: Continuous-time SOLG RK4 ODE + Physarum Erosion
 *    dp[i] = u[i] - u[(i+1)%N]
 *    q[i]  = G[i] * dp[i] * invL[i]
 *    du[i]/dt = I_in[i] - alpha*u[i] - beta*u[i]^3 - q[i] + q[(i+N-1)%N]
 *    dG[i]/dt = |q[i]| * invL[i] - gamma * G[i]
 * ========================================================================= */

static uint64_t si_hash_solg_state(const double *u, const double *G, int32_t N) {
    uint64_t h = 0xbb67ae8584caa73bULL ^ (uint64_t)(uint32_t)N;
    for (int32_t i = 0; i < N; i++) {
        h = si_hash_combine(h, si_f64_bits(u[i]));
        h = si_hash_combine(h, si_f64_bits(G[i]));
    }
    return h;
}

static SI_NO_VEC void si_solg_rhs_scalar(const double *u,
                                         const double *G,
                                         const double *invL,
                                         const double *I_in,
                                         double *q_buf,
                                         double *du,
                                         double *dG,
                                         int32_t N,
                                         double alpha,
                                         double beta,
                                         double gamma) {
    for (int32_t i = 0; i < N; i++) {
        int32_t nxt = (i + 1 == N) ? 0 : (i + 1);
        double dp = u[i] - u[nxt];
        double q  = (G[i] * dp) * invL[i];
        q_buf[i + 1] = q;
        dG[i] = fabs(q) * invL[i] - gamma * G[i];
    }
    q_buf[0] = q_buf[N];
    for (int32_t i = 0; i < N; i++) {
        double ui = u[i];
        double u3 = (ui * ui) * ui;
        du[i] = (I_in[i] - alpha * ui - beta * u3) - q_buf[i + 1] + q_buf[i];
    }
}

SI_NO_VEC int32_t si_p5_solg_rk4_scalar(double *u,
                                        double *G,
                                        const double *invL,
                                        const double *I_in,
                                        int32_t N,
                                        int32_t steps,
                                        double dt,
                                        double alpha,
                                        double beta,
                                        double gamma,
                                        double *elapsed_ns_out,
                                        uint64_t *checksum_out) {
    if (u == NULL || G == NULL || invL == NULL || I_in == NULL ||
        N < 4 || steps <= 0 || dt <= 0.0) {
        return SI_ERR_INVALID;
    }
    size_t nsz = (size_t)N;
    double *scratch = (double *)si_aligned_alloc64((11U * nsz + 2U) * sizeof(double));
    if (scratch == NULL) {
        return SI_ERR_ALLOC;
    }
    double *k1u = scratch + 0U * nsz;
    double *k1g = scratch + 1U * nsz;
    double *k2u = scratch + 2U * nsz;
    double *k2g = scratch + 3U * nsz;
    double *k3u = scratch + 4U * nsz;
    double *k3g = scratch + 5U * nsz;
    double *k4u = scratch + 6U * nsz;
    double *k4g = scratch + 7U * nsz;
    double *ut  = scratch + 8U * nsz;
    double *gt  = scratch + 9U * nsz;
    double *qb  = scratch + 10U * nsz;

    const double hdt = 0.5 * dt;
    const double dt6 = dt / 6.0;
    const double g_min = 1e-9;

    uint64_t t0 = si_now_ns();
    for (int32_t s = 0; s < steps; s++) {
        si_solg_rhs_scalar(u, G, invL, I_in, qb, k1u, k1g, N, alpha, beta, gamma);
        for (int32_t i = 0; i < N; i++) {
            ut[i] = u[i] + hdt * k1u[i];
            gt[i] = G[i] + hdt * k1g[i];
        }
        si_solg_rhs_scalar(ut, gt, invL, I_in, qb, k2u, k2g, N, alpha, beta, gamma);
        for (int32_t i = 0; i < N; i++) {
            ut[i] = u[i] + hdt * k2u[i];
            gt[i] = G[i] + hdt * k2g[i];
        }
        si_solg_rhs_scalar(ut, gt, invL, I_in, qb, k3u, k3g, N, alpha, beta, gamma);
        for (int32_t i = 0; i < N; i++) {
            ut[i] = u[i] + dt * k3u[i];
            gt[i] = G[i] + dt * k3g[i];
        }
        si_solg_rhs_scalar(ut, gt, invL, I_in, qb, k4u, k4g, N, alpha, beta, gamma);
        for (int32_t i = 0; i < N; i++) {
            u[i] = u[i] + dt6 * (k1u[i] + 2.0 * (k2u[i] + k3u[i]) + k4u[i]);
            double gn = G[i] + dt6 * (k1g[i] + 2.0 * (k2g[i] + k3g[i]) + k4g[i]);
            G[i] = (gn > g_min) ? gn : g_min;
        }
    }
    uint64_t t1 = si_now_ns();

    free(scratch);
    uint64_t h = si_hash_solg_state(u, G, N);
    g_si_sink_u64 ^= h;
    g_si_sink_f64 += u[0] + G[0];
    if (elapsed_ns_out != NULL) {
        *elapsed_ns_out = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    }
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
static inline void si_solg_rhs_avx2(double *u_wrap,
                                    const double *G,
                                    const double *invL,
                                    const double *I_in,
                                    double *q_buf,
                                    double *du,
                                    double *dG,
                                    int32_t N,
                                    double alpha,
                                    double beta,
                                    double gamma) {
    /* Ghost wrap element u_wrap[N] = u_wrap[0] enables contiguous unaligned AVX2 loads */
    u_wrap[N] = u_wrap[0];
    const __m256d v_sign_mask = _mm256_set1_pd(-0.0);
    const __m256d v_alpha     = _mm256_set1_pd(alpha);
    const __m256d v_beta      = _mm256_set1_pd(beta);
    const __m256d v_gamma     = _mm256_set1_pd(gamma);

    int32_t i = 0;
    for (; i + 4 <= N; i += 4) {
        __m256d ui   = _mm256_loadu_pd(u_wrap + i);
        __m256d unxt = _mm256_loadu_pd(u_wrap + i + 1);
        __m256d gi   = _mm256_loadu_pd(G + i);
        __m256d il   = _mm256_loadu_pd(invL + i);

        __m256d dp   = _mm256_sub_pd(ui, unxt);
        __m256d q    = _mm256_mul_pd(_mm256_mul_pd(gi, dp), il);
        _mm256_storeu_pd(q_buf + i + 1, q);

        __m256d absq = _mm256_andnot_pd(v_sign_mask, q);
        __m256d dg   = _mm256_fmsub_pd(absq, il, _mm256_mul_pd(v_gamma, gi));
        _mm256_storeu_pd(dG + i, dg);
    }
    for (; i < N; i++) {
        double dp = u_wrap[i] - u_wrap[i + 1];
        double q  = (G[i] * dp) * invL[i];
        q_buf[i + 1] = q;
        dG[i] = fabs(q) * invL[i] - gamma * G[i];
    }

    q_buf[0] = q_buf[N];

    i = 0;
    for (; i + 4 <= N; i += 4) {
        __m256d ui    = _mm256_loadu_pd(u_wrap + i);
        __m256d ii    = _mm256_loadu_pd(I_in + i);
        __m256d qcurr = _mm256_loadu_pd(q_buf + i + 1);
        __m256d qprev = _mm256_loadu_pd(q_buf + i);

        __m256d u2    = _mm256_mul_pd(ui, ui);
        __m256d u3    = _mm256_mul_pd(u2, ui);
        __m256d rhs   = _mm256_fnmadd_pd(v_alpha, ui, ii);
        rhs           = _mm256_fnmadd_pd(v_beta, u3, rhs);
        rhs           = _mm256_add_pd(_mm256_sub_pd(rhs, qcurr), qprev);
        _mm256_storeu_pd(du + i, rhs);
    }
    for (; i < N; i++) {
        double ui = u_wrap[i];
        double u3 = (ui * ui) * ui;
        du[i] = (I_in[i] - alpha * ui - beta * u3) - q_buf[i + 1] + q_buf[i];
    }
}

static inline void si_vec_axpy_avx2(const double *a,
                                    const double *b,
                                    double c,
                                    double *out,
                                    int32_t N) {
    __m256d vc = _mm256_set1_pd(c);
    int32_t i = 0;
    for (; i + 4 <= N; i += 4) {
        __m256d va = _mm256_loadu_pd(a + i);
        __m256d vb = _mm256_loadu_pd(b + i);
        _mm256_storeu_pd(out + i, _mm256_fmadd_pd(vc, vb, va));
    }
    for (; i < N; i++) {
        out[i] = a[i] + c * b[i];
    }
}
#endif

SI_NOINLINE int32_t si_p5_solg_rk4_avx2(double *u,
                                        double *G,
                                        const double *invL,
                                        const double *I_in,
                                        int32_t N,
                                        int32_t steps,
                                        double dt,
                                        double alpha,
                                        double beta,
                                        double gamma,
                                        double *elapsed_ns_out,
                                        uint64_t *checksum_out) {
    if (u == NULL || G == NULL || invL == NULL || I_in == NULL ||
        N < 4 || steps <= 0 || dt <= 0.0) {
        return SI_ERR_INVALID;
    }
    if (!si_runtime_has_avx2_fma()) {
        return SI_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__) && defined(__FMA__)
    size_t nsz = (size_t)N;
    size_t stride = ((nsz + 4U) + 7U) & ~(size_t)7U; /* 64-byte aligned stride with ghost slack */
    double *scratch = (double *)si_aligned_alloc64(12U * stride * sizeof(double));
    if (scratch == NULL) {
        return SI_ERR_ALLOC;
    }
    double *uw  = scratch + 0U * stride;
    double *k1u = scratch + 1U * stride;
    double *k1g = scratch + 2U * stride;
    double *k2u = scratch + 3U * stride;
    double *k2g = scratch + 4U * stride;
    double *k3u = scratch + 5U * stride;
    double *k3g = scratch + 6U * stride;
    double *k4u = scratch + 7U * stride;
    double *k4g = scratch + 8U * stride;
    double *ut  = scratch + 9U * stride;
    double *gt  = scratch + 10U * stride;
    double *qb  = scratch + 11U * stride;

    memcpy(uw, u, nsz * sizeof(double));
    const double hdt = 0.5 * dt;
    const double dt6 = dt / 6.0;
    const __m256d v_two  = _mm256_set1_pd(2.0);
    const __m256d v_dt6  = _mm256_set1_pd(dt6);
    const __m256d v_gmin = _mm256_set1_pd(1e-9);

    uint64_t t0 = si_now_ns();
    for (int32_t s = 0; s < steps; s++) {
        si_solg_rhs_avx2(uw, G, invL, I_in, qb, k1u, k1g, N, alpha, beta, gamma);
        si_vec_axpy_avx2(uw, k1u, hdt, ut, N);
        si_vec_axpy_avx2(G,  k1g, hdt, gt, N);

        si_solg_rhs_avx2(ut, gt, invL, I_in, qb, k2u, k2g, N, alpha, beta, gamma);
        si_vec_axpy_avx2(uw, k2u, hdt, ut, N);
        si_vec_axpy_avx2(G,  k2g, hdt, gt, N);

        si_solg_rhs_avx2(ut, gt, invL, I_in, qb, k3u, k3g, N, alpha, beta, gamma);
        si_vec_axpy_avx2(uw, k3u, dt, ut, N);
        si_vec_axpy_avx2(G,  k3g, dt, gt, N);

        si_solg_rhs_avx2(ut, gt, invL, I_in, qb, k4u, k4g, N, alpha, beta, gamma);

        int32_t i = 0;
        for (; i + 4 <= N; i += 4) {
            __m256d su = _mm256_add_pd(
                _mm256_fmadd_pd(v_two, _mm256_add_pd(_mm256_loadu_pd(k2u + i),
                                                     _mm256_loadu_pd(k3u + i)),
                                _mm256_loadu_pd(k1u + i)),
                _mm256_loadu_pd(k4u + i));
            _mm256_storeu_pd(uw + i, _mm256_fmadd_pd(v_dt6, su, _mm256_loadu_pd(uw + i)));

            __m256d sg = _mm256_add_pd(
                _mm256_fmadd_pd(v_two, _mm256_add_pd(_mm256_loadu_pd(k2g + i),
                                                     _mm256_loadu_pd(k3g + i)),
                                _mm256_loadu_pd(k1g + i)),
                _mm256_loadu_pd(k4g + i));
            __m256d gn = _mm256_fmadd_pd(v_dt6, sg, _mm256_loadu_pd(G + i));
            _mm256_storeu_pd(G + i, _mm256_max_pd(gn, v_gmin));
        }
        for (; i < N; i++) {
            uw[i] = uw[i] + dt6 * (k1u[i] + 2.0 * (k2u[i] + k3u[i]) + k4u[i]);
            double gn = G[i] + dt6 * (k1g[i] + 2.0 * (k2g[i] + k3g[i]) + k4g[i]);
            G[i] = (gn > 1e-9) ? gn : 1e-9;
        }
    }
    uint64_t t1 = si_now_ns();

    memcpy(u, uw, nsz * sizeof(double));
    free(scratch);

    uint64_t h = si_hash_solg_state(u, G, N);
    g_si_sink_u64 ^= h;
    g_si_sink_f64 += u[0] + G[0];
    if (elapsed_ns_out != NULL) {
        *elapsed_ns_out = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    }
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return SI_OK;
#else
    return SI_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * Standalone ASan + UBSan Self-Test Driver (-DSTANDALONE_SAN)
 * ========================================================================= */
#ifdef STANDALONE_SAN

static int fail_msg(const char *msg) {
    fprintf(stderr, "SAN_FAIL: %s\n", msg);
    return 1;
}

int main(void) {
    si_cpu_features_t feat;
    if (si_get_cpu_features(&feat) != SI_OK) {
        return fail_msg("si_get_cpu_features failed");
    }
    if (!feat.has_avx2 || !feat.has_fma) {
        return fail_msg("host lacks AVX2/FMA required for full standalone test");
    }

    /* 1. Verify -1 ISA sentinels when ISA is disabled */
    si_set_force_disable_isa(1);
    {
        double bw = 0.0, ens = 0.0;
        uint64_t chk = 0ULL;
        si_compute_peaks_t pk;
        int8_t W1[16] = {1}, x1[4] = {1};
        int32_t y1[4] = {0};
        uint64_t vb[16] = {1}, neg[1] = {0}, os[1] = {0}, sc = 0ULL;
        int32_t vi[1] = {0};
        float fx[8] = {0.1f}, fw[64] = {0.1f}, fh[64] = {0}, fy[8] = {0};
        double du[4] = {0.1, 0.2, 0.3, 0.4}, dg[4] = {1, 1, 1, 1};
        double dil[4] = {1, 1, 1, 1}, dii[4] = {0.1, 0.1, 0.1, 0.1};

        if (si_calib_stream_read_bw(16384U, 1, 0, &bw, &ens, &chk) != SI_ERR_NO_ISA)
            return fail_msg("stream_read_bw ISA sentinel");
        if (si_calib_compute_peaks(100, &pk) != SI_ERR_NO_ISA)
            return fail_msg("compute_peaks ISA sentinel");
        if (si_p1_matvec_avx2(W1, x1, y1, 4, 4, &chk) != SI_ERR_NO_ISA)
            return fail_msg("p1_avx2 ISA sentinel");
        if (si_p2_3sat_avx2(vb, 1, 1, vi, vi, vi, neg, neg, neg, 1, os, &sc, &chk) != SI_ERR_NO_ISA)
            return fail_msg("p2_avx2 ISA sentinel");
        if (si_p4_dense_ffn_avx2(fx, fw, fw, fh, fy, 4, &chk) != SI_ERR_NO_ISA)
            return fail_msg("p4_dense ISA sentinel");
        if (si_p4_sparse_moe_avx2(fx, fw, fw, fw, fh, fy, 4, NULL, NULL, &chk) != SI_ERR_NO_ISA)
            return fail_msg("p4_sparse ISA sentinel");
        if (si_p5_solg_rk4_avx2(du, dg, dil, dii, 4, 1, 0.01, 0.4, 0.25, 0.5, &ens, &chk) != SI_ERR_NO_ISA)
            return fail_msg("p5_avx2 ISA sentinel");
    }
    si_set_force_disable_isa(0);

    /* 2. Roofline calibration smoke under ASan+UBSan */
    {
        const size_t sizes[4] = {16384U, 262144U, 8388608U, 67108864U};
        for (int s = 0; s < 4; s++) {
            double bw = 0.0, ens = 0.0, lat = 0.0;
            uint64_t chk1 = 0ULL, chk2 = 0ULL;
            if (si_calib_stream_read_bw(sizes[s], 1, 0, &bw, &ens, &chk1) != SI_OK || bw <= 0.0)
                return fail_msg("calib_stream_read_bw");
            if (si_calib_ptr_chase_latency(sizes[s], 2048ULL, 42ULL + (uint64_t)s, &lat, &chk2) != SI_OK || lat <= 0.0)
                return fail_msg("calib_ptr_chase_latency");
        }
        si_compute_peaks_t pk;
        if (si_calib_compute_peaks(10000, &pk) != SI_OK || pk.avx2_fp32_gflops <= 0.0)
            return fail_msg("calib_compute_peaks");
    }

    /* 3. P1 parity + odd-tail + R5-A 1-bit perturbation */
    {
        const int32_t shapes[4][2] = {{256, 336}, {512, 696}, {768, 860}, {19, 37}};
        for (int s = 0; s < 4; s++) {
            int32_t M = shapes[s][0], K = shapes[s][1];
            int8_t *W = (int8_t *)malloc((size_t)M * (size_t)K);
            int8_t *x = (int8_t *)malloc((size_t)K);
            int32_t *ys = (int32_t *)malloc((size_t)M * sizeof(int32_t));
            int32_t *ya = (int32_t *)malloc((size_t)M * sizeof(int32_t));
            if (!W || !x || !ys || !ya) return fail_msg("p1 alloc");
            for (int32_t i = 0; i < M * K; i++) W[i] = (int8_t)(((i * 37 + 13) % 251) - 125);
            for (int32_t j = 0; j < K; j++) x[j] = (int8_t)(((j * 19 + 7) % 241) - 120);
            uint64_t cs = 0ULL, ca = 0ULL, ca_pert = 0ULL;
            if (si_p1_matvec_scalar(W, x, ys, M, K, &cs) != SI_OK) return fail_msg("p1 scalar");
            if (si_p1_matvec_avx2(W, x, ya, M, K, &ca) != SI_OK) return fail_msg("p1 avx2");
            if (cs != ca) return fail_msg("p1 checksum mismatch");
            for (int32_t i = 0; i < M; i++) {
                if (ys[i] != ya[i]) return fail_msg("p1 value mismatch");
            }
            /* R5-A: 1-bit flip */
            x[0] = (int8_t)((uint8_t)x[0] ^ 1U);
            if (si_p1_matvec_avx2(W, x, ya, M, K, &ca_pert) != SI_OK) return fail_msg("p1 pert");
            if (ca_pert == ca) return fail_msg("p1 R5-A invariant");
            free(W); free(x); free(ys); free(ya);
        }
    }

    /* 4. P2 3-SAT parity + R5-A */
    {
        const int32_t n_vars = 16, n_words = 1024, n_clauses = 128;
        uint64_t *vb = (uint64_t *)calloc((size_t)n_vars * (size_t)n_words, sizeof(uint64_t));
        uint64_t *os1 = (uint64_t *)calloc((size_t)n_words, sizeof(uint64_t));
        uint64_t *os2 = (uint64_t *)calloc((size_t)n_words, sizeof(uint64_t));
        int32_t v0[128], v1[128], v2[128];
        uint64_t n0[128], n1[128], n2[128];
        if (!vb || !os1 || !os2) return fail_msg("p2 alloc");
        for (int32_t v = 0; v < n_vars; v++) {
            for (int32_t w = 0; w < n_words; w++) {
                uint64_t word = 0ULL;
                for (int b = 0; b < 64; b++) {
                    int32_t a = w * 64 + b;
                    if ((a >> v) & 1) word |= (1ULL << b);
                }
                vb[(size_t)v * (size_t)n_words + (size_t)w] = word;
            }
        }
        uint64_t rng = 0x12345ULL;
        const int32_t planted = 0x5A3C;
        for (int32_t c = 0; c < n_clauses; c++) {
            rng = si_splitmix64(rng); v0[c] = (int32_t)(rng % (uint64_t)n_vars);
            rng = si_splitmix64(rng); v1[c] = (int32_t)(rng % (uint64_t)n_vars);
            rng = si_splitmix64(rng); v2[c] = (int32_t)(rng % (uint64_t)n_vars);
            rng = si_splitmix64(rng); n0[c] = (rng & 1ULL) ? ~0ULL : 0ULL;
            rng = si_splitmix64(rng); n1[c] = (rng & 1ULL) ? ~0ULL : 0ULL;
            rng = si_splitmix64(rng); n2[c] = (rng & 1ULL) ? ~0ULL : 0ULL;
            /* Ensure planted satisfies clause */
            int b0 = ((planted >> v0[c]) & 1) ^ (n0[c] ? 1 : 0);
            int b1 = ((planted >> v1[c]) & 1) ^ (n1[c] ? 1 : 0);
            int b2 = ((planted >> v2[c]) & 1) ^ (n2[c] ? 1 : 0);
            if (!(b0 | b1 | b2)) n0[c] = ~n0[c];
        }
        uint64_t sc1 = 0ULL, sc2 = 0ULL, c1 = 0ULL, c2 = 0ULL, c_pert = 0ULL;
        if (si_p2_3sat_u64(vb, n_vars, n_words, v0, v1, v2, n0, n1, n2, n_clauses, os1, &sc1, &c1) != SI_OK)
            return fail_msg("p2 u64");
        if (si_p2_3sat_avx2(vb, n_vars, n_words, v0, v1, v2, n0, n1, n2, n_clauses, os2, &sc2, &c2) != SI_OK)
            return fail_msg("p2 avx2");
        if (sc1 != sc2 || c1 != c2 || sc1 == 0ULL) return fail_msg("p2 mismatch");
        for (int32_t w = 0; w < n_words; w++) {
            if (os1[w] != os2[w]) return fail_msg("p2 word mismatch");
        }
        /* R5-A: flip planted bit in variable v0[0] */
        vb[(size_t)v0[0] * (size_t)n_words + (size_t)(planted / 64)] ^= (1ULL << (planted % 64));
        if (si_p2_3sat_avx2(vb, n_vars, n_words, v0, v1, v2, n0, n1, n2, n_clauses, os2, &sc2, &c_pert) != SI_OK)
            return fail_msg("p2 pert");
        if (c_pert == c2) return fail_msg("p2 R5-A invariant");
        free(vb); free(os1); free(os2);
    }

    /* 5. P3 Exact-Q + overflow sentinel + R5-A */
    {
        int64_t an[32], ad[32], bn[32], bd[32];
        for (int i = 0; i < 32; i++) {
            an[i] = (int64_t)((i % 7) - 3) * 11 + 1;
            ad[i] = (int64_t)((i % 12) + 1);
            bn[i] = (int64_t)((i % 9) - 4) * 7 - 2;
            bd[i] = (int64_t)(((i * 3) % 12) + 1);
        }
        int64_t nhi = 0, dhi = 0;
        uint64_t nlo = 0ULL, dlo = 0ULL, ops = 0ULL, chk = 0ULL, chk_p = 0ULL;
        if (si_p3_qdot_one(an, ad, bn, bd, 32, &nhi, &nlo, &dhi, &dlo, &ops, &chk) != SI_OK)
            return fail_msg("p3 qdot");
        an[0] ^= 1LL;
        if (si_p3_qdot_one(an, ad, bn, bd, 32, &nhi, &nlo, &dhi, &dlo, &ops, &chk_p) != SI_OK)
            return fail_msg("p3 pert");
        if (chk_p == chk) return fail_msg("p3 R5-A invariant");

        /* Overflow sentinel check */
        int64_t o_an[2] = {1, 1};
        int64_t o_ad[2] = {4611686018427387847LL, 4611686018427387817LL};
        int64_t o_bn[2] = {1, 1};
        int64_t o_bd[2] = {4611686018427387791LL, 4611686018427387757LL};
        int32_t orc = si_p3_qdot_one(o_an, o_ad, o_bn, o_bd, 2, &nhi, &nlo, &dhi, &dlo, NULL, &chk);
        if (orc != SI_ERR_OVERFLOW) return fail_msg("p3 overflow sentinel");
    }

    /* 6. P4 Dense vs Sparse MoE + R5-A */
    {
        const int32_t d = 32;
        float *x  = (float *)malloc((size_t)d * sizeof(float));
        float *wu = (float *)malloc(8U * (size_t)d * (size_t)d * sizeof(float));
        float *wd = (float *)malloc(8U * (size_t)d * (size_t)d * sizeof(float));
        float *wg = (float *)malloc(8U * (size_t)d * sizeof(float));
        float *hs = (float *)malloc(8U * (size_t)d * sizeof(float));
        float *yd = (float *)malloc((size_t)d * sizeof(float));
        float *ys = (float *)malloc((size_t)d * sizeof(float));
        if (!x || !wu || !wd || !wg || !hs || !yd || !ys) return fail_msg("p4 alloc");
        for (int32_t i = 0; i < d; i++) x[i] = 0.05f * (float)((i % 11) - 5);
        for (size_t i = 0; i < 8U * (size_t)d * (size_t)d; i++) {
            wu[i] = 0.02f * (float)(((int)(i % 17)) - 8);
            wd[i] = 0.02f * (float)(((int)((i * 3U) % 19)) - 9);
        }
        for (size_t i = 0; i < 8U * (size_t)d; i++) wg[i] = 0.03f * (float)(((int)(i % 13)) - 6);
        uint64_t cd = 0ULL, cs = 0ULL, cs_p = 0ULL;
        int32_t e0 = -1, e1 = -1;
        if (si_p4_dense_ffn_avx2(x, wu, wd, hs, yd, d, &cd) != SI_OK) return fail_msg("p4 dense");
        if (si_p4_sparse_moe_avx2(x, wg, wu, wd, hs, ys, d, &e0, &e1, &cs) != SI_OK)
            return fail_msg("p4 sparse");
        if (e0 < 0 || e0 >= 8 || e1 < 0 || e1 >= 8 || e0 == e1) return fail_msg("p4 routing");
        /* R5-A: flip LSB of x[0] */
        uint32_t bits = si_f32_bits(x[0]) ^ 1U;
        memcpy(&x[0], &bits, sizeof(float));
        if (si_p4_sparse_moe_avx2(x, wg, wu, wd, hs, ys, d, &e0, &e1, &cs_p) != SI_OK)
            return fail_msg("p4 pert");
        if (cs_p == cs) return fail_msg("p4 R5-A invariant");
        free(x); free(wu); free(wd); free(wg); free(hs); free(yd); free(ys);
    }

    /* 7. P5 SOLG RK4 + Physarum parity + R5-A */
    {
        const int32_t N = 64;
        double us[64], gs[64], ua[64], ga[64], il[64], ii[64];
        for (int32_t i = 0; i < N; i++) {
            us[i] = ua[i] = 0.25 * sin((double)i * 0.31);
            gs[i] = ga[i] = 0.8 + 0.2 * cos((double)i * 0.17);
            il[i] = 1.0 / (0.7 + 0.05 * (double)(i % 7));
            ii[i] = 0.15 * cos((double)i * 0.23);
        }
        double es = 0.0, ea = 0.0;
        uint64_t cs = 0ULL, ca = 0ULL, ca_p = 0ULL;
        if (si_p5_solg_rk4_scalar(us, gs, il, ii, N, 20, 0.01, 0.4, 0.25, 0.5, &es, &cs) != SI_OK)
            return fail_msg("p5 scalar");
        if (si_p5_solg_rk4_avx2(ua, ga, il, ii, N, 20, 0.01, 0.4, 0.25, 0.5, &ea, &ca) != SI_OK)
            return fail_msg("p5 avx2");
        double max_err = 0.0;
        for (int32_t i = 0; i < N; i++) {
            double eu = fabs(us[i] - ua[i]);
            double eg = fabs(gs[i] - ga[i]);
            if (eu > max_err) max_err = eu;
            if (eg > max_err) max_err = eg;
        }
        if (!(max_err <= 1e-12)) return fail_msg("p5 max_abs_err > 1e-12");
        /* R5-A: 1-bit flip in non-zero initial u[1] (1 ULP) */
        for (int32_t i = 0; i < N; i++) {
            ua[i] = 0.25 * sin((double)i * 0.31);
            ga[i] = 0.8 + 0.2 * cos((double)i * 0.17);
        }
        uint64_t ub = si_f64_bits(ua[1]) ^ 1ULL;
        memcpy(&ua[1], &ub, sizeof(double));
        if (si_p5_solg_rk4_avx2(ua, ga, il, ii, N, 20, 0.01, 0.4, 0.25, 0.5, &ea, &ca_p) != SI_OK)
            return fail_msg("p5 pert");
        if (ca_p == ca) return fail_msg("p5 R5-A invariant");
    }

    printf("STANDALONE_SAN_PASS cpu=\"%s\" avx2=%d fma=%d sink=0x%016llx\n",
           feat.brand, feat.has_avx2, feat.has_fma, (unsigned long long)g_si_sink_u64);
    return 0;
}
#endif
