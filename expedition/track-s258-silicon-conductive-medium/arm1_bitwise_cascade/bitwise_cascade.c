/*
 * bitwise_cascade.c — Track S258 / EXP-Q126 Arm 1
 * Series-Parallel Bitwise Collapse & Dynamic L1d->L2->L3 Silicon-Impedance Cascade
 *
 * Strict C11 (-std=c11 -Wall -Wextra -Werror), zero-UB, runtime CPUID + -1 ISA
 * sentinels, anti-DCE volatile sinks, deterministic checksums, bit-exact AVX2<->scalar
 * parity across:
 *   1. Real AVX2 1-bit XNOR-__builtin_popcountll matvec (bit-packed uint64_t)
 *   2. Real AVX2 2-bit vpshufb LUT-in-registers matvec (4 weights/byte, 16-entry nibble LUT)
 *   3. Real AVX2 INT8 baseline matvec (matched reference)
 *   4. Live C11 Series-Parallel network & Dynamic L1d->L2->L3 Reflected-Back-Pressure Cascade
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
#define BC_OK            0
#define BC_ERR_NO_ISA   -1
#define BC_ERR_INVALID  -2
#define BC_ERR_ALLOC    -3
#define BC_ERR_OVERFLOW -4

/* Precision modes for layers */
#define BC_PREC_INT8    0
#define BC_PREC_LUT2    1
#define BC_PREC_XNOR1   2

#define BC_MAX_CLASSES  16

#if defined(__GNUC__) && !defined(__clang__)
#define BC_NOINLINE __attribute__((noinline))
#define BC_NO_VEC   __attribute__((noinline, optimize("no-tree-vectorize,no-tree-slp-vectorize")))
#elif defined(__clang__)
#define BC_NOINLINE __attribute__((noinline))
#define BC_NO_VEC   __attribute__((noinline))
#else
#define BC_NOINLINE
#define BC_NO_VEC
#endif

/* Anti-DCE volatile sinks & test ISA override */
static volatile uint64_t g_bc_sink_u64 = 0ULL;
static volatile int32_t  g_bc_force_disable_isa = 0;

uint64_t bc_get_sink_u64(void) {
    return g_bc_sink_u64;
}

void bc_set_force_disable_isa(int32_t disable) {
    g_bc_force_disable_isa = disable ? 1 : 0;
}

static inline uint64_t bc_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        clock_gettime(CLOCK_MONOTONIC, &ts);
    }
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint64_t bc_splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t bc_hash_combine(uint64_t h, uint64_t v) {
    return bc_splitmix64(h ^ (v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2)));
}

static uint64_t bc_hash_i32_vec(const int32_t *y, int32_t M) {
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(uint32_t)M;
    for (int32_t i = 0; i < M; i++) {
        h = bc_hash_combine(h, (uint64_t)(uint32_t)y[i]);
    }
    return h;
}

static uint64_t bc_hash_f32_vec(const float *y, int32_t n) {
    uint64_t h = 0x517cc1b727220a95ULL ^ (uint64_t)(uint32_t)n;
    for (int32_t i = 0; i < n; i++) {
        uint32_t bits = 0U;
        memcpy(&bits, &y[i], sizeof(bits));
        h = bc_hash_combine(h, (uint64_t)bits);
    }
    return h;
}

static void *bc_aligned_alloc64(size_t nbytes) {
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
    int32_t  has_bmi2;
    int32_t  has_popcnt;
    int32_t  compiled_avx2;
    int32_t  compiled_fma;
    uint32_t family;
    uint32_t model;
    uint32_t stepping;
    char     vendor[16];
    char     brand[64];
} bc_cpu_features_t;

static int bc_runtime_has_avx2(void) {
    if (g_bc_force_disable_isa) {
        return 0;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    __builtin_cpu_init();
    return __builtin_cpu_supports("avx2") ? 1 : 0;
#else
    return 0;
#endif
}

int32_t bc_get_cpu_features(bc_cpu_features_t *out) {
    if (out == NULL) {
        return BC_ERR_INVALID;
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
    out->has_sse42  = __builtin_cpu_supports("sse4.2") ? 1 : 0;
    out->has_avx    = __builtin_cpu_supports("avx") ? 1 : 0;
    out->has_avx2   = __builtin_cpu_supports("avx2") ? 1 : 0;
    out->has_fma    = __builtin_cpu_supports("fma") ? 1 : 0;
    out->has_bmi2   = __builtin_cpu_supports("bmi2") ? 1 : 0;
    out->has_popcnt = __builtin_cpu_supports("popcnt") ? 1 : 0;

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
    return BC_OK;
}

/* =========================================================================
 * 1. LLC Cache Eviction Helper (R5 Cold-Cache Flush Control)
 * ========================================================================= */

int32_t bc_flush_cache_bytes(size_t nbytes, uint64_t *checksum_out) {
    if (nbytes < 64U) {
        return BC_ERR_INVALID;
    }
    uint8_t *buf = (uint8_t *)bc_aligned_alloc64(nbytes);
    if (buf == NULL) {
        return BC_ERR_ALLOC;
    }
    uint64_t acc = 0x243f6a8885a308d3ULL;
    for (size_t i = 0U; i < nbytes; i += 64U) {
        uint8_t v = (uint8_t)((i >> 6) ^ 0x5AU);
        buf[i] = v;
        acc = (acc * 1315423911ULL) ^ (uint64_t)v;
    }
    for (size_t i = 0U; i < nbytes; i += 64U) {
        acc ^= (uint64_t)buf[i] + (uint64_t)i;
    }
    free(buf);
    uint64_t h = bc_splitmix64(acc);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
}

/* =========================================================================
 * 2. Kernel 1: 1-bit XNOR-__builtin_popcountll Matvec
 *    signs[j] >= 0 -> bit 1 (+1), signs[j] < 0 -> bit 0 (-1)
 *    y[i] = sum_j s(W[i,j]) * s(x[j]) = K - 2 * popcnt(W_bits[i] ^ x_bits)
 * ========================================================================= */

int32_t bc_pack_1bit(const int8_t *signs, int32_t M, int32_t K, uint64_t *packed_out) {
    if (signs == NULL || packed_out == NULL || M <= 0 || K <= 0 || (K % 64) != 0) {
        return BC_ERR_INVALID;
    }
    int32_t n_words = K / 64;
    for (int32_t i = 0; i < M; i++) {
        const int8_t *row = signs + (size_t)i * (size_t)K;
        uint64_t *dst = packed_out + (size_t)i * (size_t)n_words;
        for (int32_t w = 0; w < n_words; w++) {
            uint64_t bits = 0ULL;
            int32_t base = w * 64;
            for (int32_t b = 0; b < 64; b++) {
                if (row[base + b] >= 0) {
                    bits |= (1ULL << b);
                }
            }
            dst[w] = bits;
        }
    }
    return BC_OK;
}

int32_t bc_unpack_1bit(const uint64_t *packed, int32_t M, int32_t K, int8_t *signs_out) {
    if (packed == NULL || signs_out == NULL || M <= 0 || K <= 0 || (K % 64) != 0) {
        return BC_ERR_INVALID;
    }
    int32_t n_words = K / 64;
    for (int32_t i = 0; i < M; i++) {
        const uint64_t *src = packed + (size_t)i * (size_t)n_words;
        int8_t *dst = signs_out + (size_t)i * (size_t)K;
        for (int32_t w = 0; w < n_words; w++) {
            uint64_t bits = src[w];
            int32_t base = w * 64;
            for (int32_t b = 0; b < 64; b++) {
                dst[base + b] = ((bits >> b) & 1ULL) ? (int8_t)1 : (int8_t)-1;
            }
        }
    }
    return BC_OK;
}

static BC_NO_VEC void bc_xnor_matvec_scalar_core(const uint64_t *W_bits,
                                                 const uint64_t *x_bits,
                                                 int32_t *y,
                                                 int32_t M,
                                                 int32_t K) {
    int32_t n_words = K / 64;
    for (int32_t i = 0; i < M; i++) {
        const uint64_t *row = W_bits + (size_t)i * (size_t)n_words;
        int32_t xor_cnt = 0;
        for (int32_t w = 0; w < n_words; w++) {
            xor_cnt += __builtin_popcountll(row[w] ^ x_bits[w]);
        }
        y[i] = K - 2 * xor_cnt;
    }
}

BC_NO_VEC int32_t bc_xnor_matvec_scalar(const uint64_t *W_bits,
                                        const uint64_t *x_bits,
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K,
                                        uint64_t *checksum_out) {
    if (W_bits == NULL || x_bits == NULL || y == NULL || M <= 0 || K <= 0 || (K % 64) != 0) {
        return BC_ERR_INVALID;
    }
    bc_xnor_matvec_scalar_core(W_bits, x_bits, y, M, K);
    uint64_t h = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
static inline int32_t bc_popcnt_m256i_u64(__m256i v) {
    uint64_t lanes[4];
    _mm256_storeu_si256((__m256i *)lanes, v);
    return __builtin_popcountll(lanes[0]) +
           __builtin_popcountll(lanes[1]) +
           __builtin_popcountll(lanes[2]) +
           __builtin_popcountll(lanes[3]);
}

static BC_NOINLINE void bc_xnor_matvec_avx2_core(const uint64_t *W_bits,
                                                 const uint64_t *x_bits,
                                                 int32_t *y,
                                                 int32_t M,
                                                 int32_t K) {
    int32_t n_words = K / 64;
    int32_t i = 0;

    if (n_words == 1) {
        /* 4 consecutive rows packed into one 256-bit AVX2 register */
        __m256i xv = _mm256_set1_epi64x((long long)x_bits[0]);
        for (; i + 4 <= M; i += 4) {
            __m256i wv = _mm256_loadu_si256((const __m256i *)(W_bits + (size_t)i));
            __m256i dv = _mm256_xor_si256(wv, xv);
            uint64_t lanes[4];
            _mm256_storeu_si256((__m256i *)lanes, dv);
            y[i + 0] = K - 2 * __builtin_popcountll(lanes[0]);
            y[i + 1] = K - 2 * __builtin_popcountll(lanes[1]);
            y[i + 2] = K - 2 * __builtin_popcountll(lanes[2]);
            y[i + 3] = K - 2 * __builtin_popcountll(lanes[3]);
        }
        for (; i < M; i++) {
            y[i] = K - 2 * __builtin_popcountll(W_bits[i] ^ x_bits[0]);
        }
        return;
    }

    /* General path: 4 rows in parallel across 256-bit (4 x uint64_t) AVX2 XNOR */
    for (; i + 4 <= M; i += 4) {
        const uint64_t *r0 = W_bits + (size_t)(i + 0) * (size_t)n_words;
        const uint64_t *r1 = W_bits + (size_t)(i + 1) * (size_t)n_words;
        const uint64_t *r2 = W_bits + (size_t)(i + 2) * (size_t)n_words;
        const uint64_t *r3 = W_bits + (size_t)(i + 3) * (size_t)n_words;
        int32_t c0 = 0, c1 = 0, c2 = 0, c3 = 0;
        int32_t w = 0;
        for (; w + 4 <= n_words; w += 4) {
            __m256i xv = _mm256_loadu_si256((const __m256i *)(x_bits + w));
            __m256i d0 = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(r0 + w)), xv);
            __m256i d1 = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(r1 + w)), xv);
            __m256i d2 = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(r2 + w)), xv);
            __m256i d3 = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(r3 + w)), xv);
            c0 += bc_popcnt_m256i_u64(d0);
            c1 += bc_popcnt_m256i_u64(d1);
            c2 += bc_popcnt_m256i_u64(d2);
            c3 += bc_popcnt_m256i_u64(d3);
        }
        for (; w < n_words; w++) {
            uint64_t xw = x_bits[w];
            c0 += __builtin_popcountll(r0[w] ^ xw);
            c1 += __builtin_popcountll(r1[w] ^ xw);
            c2 += __builtin_popcountll(r2[w] ^ xw);
            c3 += __builtin_popcountll(r3[w] ^ xw);
        }
        y[i + 0] = K - 2 * c0;
        y[i + 1] = K - 2 * c1;
        y[i + 2] = K - 2 * c2;
        y[i + 3] = K - 2 * c3;
    }
    for (; i < M; i++) {
        const uint64_t *r0 = W_bits + (size_t)i * (size_t)n_words;
        int32_t c0 = 0;
        int32_t w = 0;
        for (; w + 4 <= n_words; w += 4) {
            __m256i xv = _mm256_loadu_si256((const __m256i *)(x_bits + w));
            __m256i d0 = _mm256_xor_si256(_mm256_loadu_si256((const __m256i *)(r0 + w)), xv);
            c0 += bc_popcnt_m256i_u64(d0);
        }
        for (; w < n_words; w++) {
            c0 += __builtin_popcountll(r0[w] ^ x_bits[w]);
        }
        y[i] = K - 2 * c0;
    }
}
#endif

BC_NOINLINE int32_t bc_xnor_matvec_avx2(const uint64_t *W_bits,
                                        const uint64_t *x_bits,
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K,
                                        uint64_t *checksum_out) {
    if (W_bits == NULL || x_bits == NULL || y == NULL || M <= 0 || K <= 0 || (K % 64) != 0) {
        return BC_ERR_INVALID;
    }
    if (!bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    bc_xnor_matvec_avx2_core(W_bits, x_bits, y, M, K);
    uint64_t h = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
#else
    return BC_ERR_NO_ISA;
#endif
}

int32_t bc_xnor_bench(const uint64_t *W_bits,
                      const uint64_t *x_bits,
                      int32_t *y,
                      int32_t M,
                      int32_t K,
                      int32_t use_avx2,
                      int32_t reps,
                      double *elapsed_ns_per_rep_out,
                      uint64_t *checksum_out) {
    if (W_bits == NULL || x_bits == NULL || y == NULL || M <= 0 || K <= 0 ||
        (K % 64) != 0 || reps <= 0 || elapsed_ns_per_rep_out == NULL || checksum_out == NULL) {
        return BC_ERR_INVALID;
    }
    if (use_avx2 && !bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
    uint64_t t0 = bc_now_ns();
    if (use_avx2) {
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
        for (int32_t r = 0; r < reps; r++) {
            bc_xnor_matvec_avx2_core(W_bits, x_bits, y, M, K);
            g_bc_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
#else
        return BC_ERR_NO_ISA;
#endif
    } else {
        for (int32_t r = 0; r < reps; r++) {
            bc_xnor_matvec_scalar_core(W_bits, x_bits, y, M, K);
            g_bc_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
    }
    uint64_t t1 = bc_now_ns();
    uint64_t chk = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= chk;
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *checksum_out = chk;
    return BC_OK;
}

/* =========================================================================
 * 3. Kernel 2: 2-bit vpshufb LUT-in-Registers Matvec
 *    4 weights per byte, 32-row SIMD tile layout (tail rows row-major).
 *    16-entry split-byte (lo/hi) AVX2 nibble LUT: bit-exact int32_t output
 *    with ZERO multiplications in inner loop and ZERO int16 overflow for
 *    all int8_t x in [-128, 127] and codebook[c] in [-3, +3].
 * ========================================================================= */

static int bc_validate_codebook(const int8_t codebook[4]) {
    if (codebook == NULL) {
        return 0;
    }
    for (int i = 0; i < 4; i++) {
        if (codebook[i] < -3 || codebook[i] > 3) {
            return 0;
        }
    }
    return 1;
}

size_t bc_packed_2bit_bytes(int32_t M, int32_t K) {
    if (M <= 0 || K <= 0 || (K % 4) != 0) {
        return 0U;
    }
    return (size_t)M * (size_t)(K / 4);
}

int32_t bc_pack_2bit_tiles(const uint8_t *codes, int32_t M, int32_t K, uint8_t *packed_out) {
    if (codes == NULL || packed_out == NULL || M <= 0 || K <= 0 || (K % 4) != 0) {
        return BC_ERR_INVALID;
    }
    int32_t n_groups = K / 4;
    int32_t full_rows = (M / 32) * 32;

    /* Validate all codes in [0..3] */
    size_t total = (size_t)M * (size_t)K;
    for (size_t idx = 0U; idx < total; idx++) {
        if (codes[idx] > 3U) {
            return BC_ERR_INVALID;
        }
    }

    /* 32-row SIMD tiles: tile_off + g*32 + r holds 4 cols (g*4..g*4+3) of row (i+r) */
    for (int32_t i = 0; i < full_rows; i += 32) {
        uint8_t *tile = packed_out + (size_t)i * (size_t)n_groups;
        for (int32_t g = 0; g < n_groups; g++) {
            int32_t col = g * 4;
            uint8_t *dst = tile + (size_t)g * 32U;
            for (int32_t r = 0; r < 32; r++) {
                const uint8_t *src = codes + (size_t)(i + r) * (size_t)K + (size_t)col;
                dst[r] = (uint8_t)((src[0] & 3U) |
                                   ((src[1] & 3U) << 2) |
                                   ((src[2] & 3U) << 4) |
                                   ((src[3] & 3U) << 6));
            }
        }
    }

    /* Tail rows (M % 32): contiguous row-major packed 4 weights/byte */
    for (int32_t i = full_rows; i < M; i++) {
        uint8_t *dst = packed_out + (size_t)i * (size_t)n_groups;
        const uint8_t *src_row = codes + (size_t)i * (size_t)K;
        for (int32_t g = 0; g < n_groups; g++) {
            const uint8_t *src = src_row + (size_t)(g * 4);
            dst[g] = (uint8_t)((src[0] & 3U) |
                               ((src[1] & 3U) << 2) |
                               ((src[2] & 3U) << 4) |
                               ((src[3] & 3U) << 6));
        }
    }
    return BC_OK;
}

int32_t bc_unpack_2bit_tiles(const uint8_t *packed, int32_t M, int32_t K, uint8_t *codes_out) {
    if (packed == NULL || codes_out == NULL || M <= 0 || K <= 0 || (K % 4) != 0) {
        return BC_ERR_INVALID;
    }
    int32_t n_groups = K / 4;
    int32_t full_rows = (M / 32) * 32;

    for (int32_t i = 0; i < full_rows; i += 32) {
        const uint8_t *tile = packed + (size_t)i * (size_t)n_groups;
        for (int32_t g = 0; g < n_groups; g++) {
            int32_t col = g * 4;
            const uint8_t *src = tile + (size_t)g * 32U;
            for (int32_t r = 0; r < 32; r++) {
                uint8_t b = src[r];
                uint8_t *dst = codes_out + (size_t)(i + r) * (size_t)K + (size_t)col;
                dst[0] = (uint8_t)(b & 3U);
                dst[1] = (uint8_t)((b >> 2) & 3U);
                dst[2] = (uint8_t)((b >> 4) & 3U);
                dst[3] = (uint8_t)((b >> 6) & 3U);
            }
        }
    }
    for (int32_t i = full_rows; i < M; i++) {
        const uint8_t *src = packed + (size_t)i * (size_t)n_groups;
        uint8_t *dst_row = codes_out + (size_t)i * (size_t)K;
        for (int32_t g = 0; g < n_groups; g++) {
            uint8_t b = src[g];
            uint8_t *dst = dst_row + (size_t)(g * 4);
            dst[0] = (uint8_t)(b & 3U);
            dst[1] = (uint8_t)((b >> 2) & 3U);
            dst[2] = (uint8_t)((b >> 4) & 3U);
            dst[3] = (uint8_t)((b >> 6) & 3U);
        }
    }
    return BC_OK;
}

static BC_NO_VEC void bc_lut2_matvec_scalar_core(const uint8_t *W_packed,
                                                 const int8_t *x,
                                                 const int8_t codebook[4],
                                                 int32_t *y,
                                                 int32_t M,
                                                 int32_t K) {
    int32_t n_groups = K / 4;
    int32_t full_rows = (M / 32) * 32;

    for (int32_t i = 0; i < full_rows; i += 32) {
        const uint8_t *tile = W_packed + (size_t)i * (size_t)n_groups;
        for (int32_t r = 0; r < 32; r++) {
            int32_t acc = 0;
            for (int32_t g = 0; g < n_groups; g++) {
                uint8_t b = tile[(size_t)g * 32U + (size_t)r];
                int32_t c0 = (int32_t)codebook[b & 3U];
                int32_t c1 = (int32_t)codebook[(b >> 2) & 3U];
                int32_t c2 = (int32_t)codebook[(b >> 4) & 3U];
                int32_t c3 = (int32_t)codebook[(b >> 6) & 3U];
                int32_t col = g * 4;
                acc += c0 * (int32_t)x[col + 0] +
                       c1 * (int32_t)x[col + 1] +
                       c2 * (int32_t)x[col + 2] +
                       c3 * (int32_t)x[col + 3];
            }
            y[i + r] = acc;
        }
    }

    for (int32_t i = full_rows; i < M; i++) {
        const uint8_t *row = W_packed + (size_t)i * (size_t)n_groups;
        int32_t acc = 0;
        for (int32_t g = 0; g < n_groups; g++) {
            uint8_t b = row[g];
            int32_t col = g * 4;
            acc += (int32_t)codebook[b & 3U] * (int32_t)x[col + 0] +
                   (int32_t)codebook[(b >> 2) & 3U] * (int32_t)x[col + 1] +
                   (int32_t)codebook[(b >> 4) & 3U] * (int32_t)x[col + 2] +
                   (int32_t)codebook[(b >> 6) & 3U] * (int32_t)x[col + 3];
        }
        y[i] = acc;
    }
}

BC_NO_VEC int32_t bc_lut2_matvec_scalar(const uint8_t *W_packed,
                                        const int8_t *x,
                                        const int8_t codebook[4],
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K,
                                        uint64_t *checksum_out) {
    if (W_packed == NULL || x == NULL || y == NULL || M <= 0 || K <= 0 ||
        (K % 4) != 0 || !bc_validate_codebook(codebook)) {
        return BC_ERR_INVALID;
    }
    bc_lut2_matvec_scalar_core(W_packed, x, codebook, y, M, K);
    uint64_t h = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
/* Build split-byte 16-entry nibble LUTs for activation vector x[0..K-1] */
static void bc_build_lut2_tables(const int8_t *x,
                                 const int8_t codebook[4],
                                 int32_t n_pairs,
                                 uint8_t *lut_lo,
                                 uint8_t *lut_hi) {
    for (int32_t p = 0; p < n_pairs; p++) {
        int32_t x0 = (int32_t)x[2 * p + 0];
        int32_t x1 = (int32_t)x[2 * p + 1];
        uint8_t *dlo = lut_lo + (size_t)p * 16U;
        uint8_t *dhi = lut_hi + (size_t)p * 16U;
        for (int32_t c1 = 0; c1 < 4; c1++) {
            int32_t v1 = (int32_t)codebook[c1] * x1;
            for (int32_t c0 = 0; c0 < 4; c0++) {
                int32_t val = (int32_t)codebook[c0] * x0 + v1;
                uint16_t u = (uint16_t)(int16_t)val;
                int32_t nib = (c1 << 2) | c0;
                dlo[nib] = (uint8_t)(u & 0xFFU);
                dhi[nib] = (uint8_t)((u >> 8) & 0xFFU);
            }
        }
    }
}

static BC_NOINLINE void bc_lut2_matvec_avx2_with_lut(const uint8_t *W_packed,
                                                     const int8_t *x,
                                                     const int8_t codebook[4],
                                                     const uint8_t *lut_lo,
                                                     const uint8_t *lut_hi,
                                                     int32_t *y,
                                                     int32_t M,
                                                     int32_t K) {
    int32_t n_groups = K / 4;
    int32_t full_rows = (M / 32) * 32;
    const __m256i mask_0f = _mm256_set1_epi8(0x0F);

    for (int32_t i = 0; i < full_rows; i += 32) {
        const uint8_t *tile = W_packed + (size_t)i * (size_t)n_groups;
        __m256i sum32_0 = _mm256_setzero_si256(); /* rows 0..7   */
        __m256i sum32_1 = _mm256_setzero_si256(); /* rows 8..15  */
        __m256i sum32_2 = _mm256_setzero_si256(); /* rows 16..23 */
        __m256i sum32_3 = _mm256_setzero_si256(); /* rows 24..31 */

        /* Flush int16 accumulators every 16 groups (32 pairs = 64 cols):
         * max |sum| <= 32 * 768 = 24,576 < 32,767 (provably overflow-free). */
        for (int32_t g0 = 0; g0 < n_groups; g0 += 16) {
            int32_t g_end = g0 + 16;
            if (g_end > n_groups) {
                g_end = n_groups;
            }
            __m256i acc16_a = _mm256_setzero_si256(); /* lo8=[r0..r7],   hi8=[r16..r23] */
            __m256i acc16_b = _mm256_setzero_si256(); /* lo8=[r8..r15],  hi8=[r24..r31] */

            for (int32_t g = g0; g < g_end; g++) {
                __m256i raw = _mm256_loadu_si256((const __m256i *)(tile + (size_t)g * 32U));
                __m256i nib_lo = _mm256_and_si256(raw, mask_0f);
                __m256i nib_hi = _mm256_and_si256(_mm256_srli_epi16(raw, 4), mask_0f);

                int32_t p0 = g * 2;
                int32_t p1 = p0 + 1;

                __m256i l0_lo = _mm256_broadcastsi128_si256(
                    _mm_loadu_si128((const __m128i *)(lut_lo + (size_t)p0 * 16U)));
                __m256i l0_hi = _mm256_broadcastsi128_si256(
                    _mm_loadu_si128((const __m128i *)(lut_hi + (size_t)p0 * 16U)));
                __m256i l1_lo = _mm256_broadcastsi128_si256(
                    _mm_loadu_si128((const __m128i *)(lut_lo + (size_t)p1 * 16U)));
                __m256i l1_hi = _mm256_broadcastsi128_si256(
                    _mm_loadu_si128((const __m128i *)(lut_hi + (size_t)p1 * 16U)));

                __m256i b0_lo = _mm256_shuffle_epi8(l0_lo, nib_lo);
                __m256i b0_hi = _mm256_shuffle_epi8(l0_hi, nib_lo);
                __m256i b1_lo = _mm256_shuffle_epi8(l1_lo, nib_hi);
                __m256i b1_hi = _mm256_shuffle_epi8(l1_hi, nib_hi);

                __m256i v0_a = _mm256_unpacklo_epi8(b0_lo, b0_hi);
                __m256i v0_b = _mm256_unpackhi_epi8(b0_lo, b0_hi);
                __m256i v1_a = _mm256_unpacklo_epi8(b1_lo, b1_hi);
                __m256i v1_b = _mm256_unpackhi_epi8(b1_lo, b1_hi);

                acc16_a = _mm256_add_epi16(acc16_a, _mm256_add_epi16(v0_a, v1_a));
                acc16_b = _mm256_add_epi16(acc16_b, _mm256_add_epi16(v0_b, v1_b));
            }

            sum32_0 = _mm256_add_epi32(sum32_0, _mm256_cvtepi16_epi32(_mm256_castsi256_si128(acc16_a)));
            sum32_1 = _mm256_add_epi32(sum32_1, _mm256_cvtepi16_epi32(_mm256_castsi256_si128(acc16_b)));
            sum32_2 = _mm256_add_epi32(sum32_2, _mm256_cvtepi16_epi32(_mm256_extracti128_si256(acc16_a, 1)));
            sum32_3 = _mm256_add_epi32(sum32_3, _mm256_cvtepi16_epi32(_mm256_extracti128_si256(acc16_b, 1)));
        }

        _mm256_storeu_si256((__m256i *)(y + i + 0),  sum32_0);
        _mm256_storeu_si256((__m256i *)(y + i + 8),  sum32_1);
        _mm256_storeu_si256((__m256i *)(y + i + 16), sum32_2);
        _mm256_storeu_si256((__m256i *)(y + i + 24), sum32_3);
    }

    /* Tail rows (M % 32) */
    for (int32_t i = full_rows; i < M; i++) {
        const uint8_t *row = W_packed + (size_t)i * (size_t)n_groups;
        int32_t acc = 0;
        for (int32_t g = 0; g < n_groups; g++) {
            uint8_t b = row[g];
            int32_t col = g * 4;
            acc += (int32_t)codebook[b & 3U] * (int32_t)x[col + 0] +
                   (int32_t)codebook[(b >> 2) & 3U] * (int32_t)x[col + 1] +
                   (int32_t)codebook[(b >> 4) & 3U] * (int32_t)x[col + 2] +
                   (int32_t)codebook[(b >> 6) & 3U] * (int32_t)x[col + 3];
        }
        y[i] = acc;
    }
}

static int32_t bc_lut2_matvec_avx2_core(const uint8_t *W_packed,
                                        const int8_t *x,
                                        const int8_t codebook[4],
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K) {
    int32_t n_pairs = K / 2;
    uint8_t stack_lo[512 * 16];
    uint8_t stack_hi[512 * 16];
    uint8_t *lut_lo = stack_lo;
    uint8_t *lut_hi = stack_hi;
    int heap = 0;

    if (n_pairs > 512) {
        size_t bytes = (size_t)n_pairs * 16U;
        lut_lo = (uint8_t *)bc_aligned_alloc64(bytes);
        lut_hi = (uint8_t *)bc_aligned_alloc64(bytes);
        if (lut_lo == NULL || lut_hi == NULL) {
            free(lut_lo);
            free(lut_hi);
            return BC_ERR_ALLOC;
        }
        heap = 1;
    }

    bc_build_lut2_tables(x, codebook, n_pairs, lut_lo, lut_hi);
    bc_lut2_matvec_avx2_with_lut(W_packed, x, codebook, lut_lo, lut_hi, y, M, K);

    if (heap) {
        free(lut_lo);
        free(lut_hi);
    }
    return BC_OK;
}
#endif

BC_NOINLINE int32_t bc_lut2_matvec_avx2(const uint8_t *W_packed,
                                        const int8_t *x,
                                        const int8_t codebook[4],
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K,
                                        uint64_t *checksum_out) {
    if (W_packed == NULL || x == NULL || y == NULL || M <= 0 || K <= 0 ||
        (K % 4) != 0 || !bc_validate_codebook(codebook)) {
        return BC_ERR_INVALID;
    }
    if (!bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    int32_t rc = bc_lut2_matvec_avx2_core(W_packed, x, codebook, y, M, K);
    if (rc != BC_OK) {
        return rc;
    }
    uint64_t h = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
#else
    return BC_ERR_NO_ISA;
#endif
}

int32_t bc_lut2_bench(const uint8_t *W_packed,
                      const int8_t *x,
                      const int8_t codebook[4],
                      int32_t *y,
                      int32_t M,
                      int32_t K,
                      int32_t use_avx2,
                      int32_t reps,
                      double *elapsed_ns_per_rep_out,
                      uint64_t *checksum_out) {
    if (W_packed == NULL || x == NULL || y == NULL || M <= 0 || K <= 0 ||
        (K % 4) != 0 || !bc_validate_codebook(codebook) || reps <= 0 ||
        elapsed_ns_per_rep_out == NULL || checksum_out == NULL) {
        return BC_ERR_INVALID;
    }
    if (use_avx2 && !bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
    uint64_t t0 = bc_now_ns();
    if (use_avx2) {
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
        for (int32_t r = 0; r < reps; r++) {
            int32_t rc = bc_lut2_matvec_avx2_core(W_packed, x, codebook, y, M, K);
            if (rc != BC_OK) {
                return rc;
            }
            g_bc_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
#else
        return BC_ERR_NO_ISA;
#endif
    } else {
        for (int32_t r = 0; r < reps; r++) {
            bc_lut2_matvec_scalar_core(W_packed, x, codebook, y, M, K);
            g_bc_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
    }
    uint64_t t1 = bc_now_ns();
    uint64_t chk = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= chk;
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *checksum_out = chk;
    return BC_OK;
}

/* =========================================================================
 * 4. Kernel 3: Real AVX2 INT8 Baseline Matvec (Matched Reference)
 *    y[i] = sum_{j=0}^{K-1} (int32_t)W[i*K + j] * (int32_t)x[j]
 * ========================================================================= */

static BC_NO_VEC void bc_int8_matvec_scalar_core(const int8_t *W,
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

BC_NO_VEC int32_t bc_int8_matvec_scalar(const int8_t *W,
                                        const int8_t *x,
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K,
                                        uint64_t *checksum_out) {
    if (W == NULL || x == NULL || y == NULL || M <= 0 || K <= 0) {
        return BC_ERR_INVALID;
    }
    bc_int8_matvec_scalar_core(W, x, y, M, K);
    uint64_t h = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
static inline int32_t bc_hsum_epi32_avx2(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s  = _mm_add_epi32(lo, hi);
    __m128i sh = _mm_shuffle_epi32(s, _MM_SHUFFLE(1, 0, 3, 2));
    s = _mm_add_epi32(s, sh);
    sh = _mm_shuffle_epi32(s, _MM_SHUFFLE(2, 3, 0, 1));
    s = _mm_add_epi32(s, sh);
    return _mm_cvtsi128_si32(s);
}

static BC_NOINLINE void bc_int8_matvec_avx2_core(const int8_t *W,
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
        int32_t s0 = bc_hsum_epi32_avx2(a0);
        int32_t s1 = bc_hsum_epi32_avx2(a1);
        int32_t s2 = bc_hsum_epi32_avx2(a2);
        int32_t s3 = bc_hsum_epi32_avx2(a3);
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
        int32_t s0 = bc_hsum_epi32_avx2(a0);
        for (; j < K; j++) {
            s0 += (int32_t)r0[j] * (int32_t)x[j];
        }
        y[i] = s0;
    }
}
#endif

BC_NOINLINE int32_t bc_int8_matvec_avx2(const int8_t *W,
                                        const int8_t *x,
                                        int32_t *y,
                                        int32_t M,
                                        int32_t K,
                                        uint64_t *checksum_out) {
    if (W == NULL || x == NULL || y == NULL || M <= 0 || K <= 0) {
        return BC_ERR_INVALID;
    }
    if (!bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    bc_int8_matvec_avx2_core(W, x, y, M, K);
    uint64_t h = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= h;
    if (checksum_out != NULL) {
        *checksum_out = h;
    }
    return BC_OK;
#else
    return BC_ERR_NO_ISA;
#endif
}

int32_t bc_int8_bench(const int8_t *W,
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
        return BC_ERR_INVALID;
    }
    if (use_avx2 && !bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
    uint64_t t0 = bc_now_ns();
    if (use_avx2) {
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
        for (int32_t r = 0; r < reps; r++) {
            bc_int8_matvec_avx2_core(W, x, y, M, K);
            g_bc_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
#else
        return BC_ERR_NO_ISA;
#endif
    } else {
        for (int32_t r = 0; r < reps; r++) {
            bc_int8_matvec_scalar_core(W, x, y, M, K);
            g_bc_sink_u64 ^= (uint64_t)(uint32_t)y[r % M];
        }
    }
    uint64_t t1 = bc_now_ns();
    uint64_t chk = bc_hash_i32_vec(y, M);
    g_bc_sink_u64 ^= chk;
    double elapsed_ns = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *elapsed_ns_per_rep_out = elapsed_ns / (double)reps;
    *checksum_out = chk;
    return BC_OK;
}

/* =========================================================================
 * 5. Live C11 Series-Parallel Network & Dynamic L1d->L2->L3 Cascade Runner
 * ========================================================================= */

typedef struct {
    int32_t  M;
    int32_t  K;
    int32_t  mode;          /* BC_PREC_INT8, BC_PREC_LUT2, BC_PREC_XNOR1 */
    int8_t   codebook[4];   /* used when mode == BC_PREC_LUT2 */
    const void  *weights;   /* int8_t* / uint8_t* (tiled) / uint64_t* */
    const float *scales;    /* [M] per-row float scale */
    const float *bias;      /* [M] optional (may be NULL) */
} bc_linear_t;

typedef struct {
    int32_t     d_in;
    int32_t     d_h;
    int32_t     n_branches;
    int32_t     d_b;
    int32_t     n_classes;
    int32_t     has_mid;
    float       branch_scale;   /* e.g. 1.0f / (float)n_branches */
    bc_linear_t w_in;           /* [d_h, d_in] */
    const float *norm1_w;       /* [d_h] */
    bc_linear_t w_mid;          /* [d_h, d_h], used if has_mid != 0 */
    const float *norm2_w;       /* [d_h], used if has_mid != 0 */
    bc_linear_t w_up;           /* [n_branches * d_b, d_h] stacked across branches */
    bc_linear_t w_down;         /* [n_branches * d_h, d_b] per-branch contiguous [b * d_h, d_b] */
    const float *norm_out_w;    /* [d_h] */
    bc_linear_t w_head;         /* [n_classes, d_h] */
} bc_sp_net_t;

typedef struct {
    int32_t  n_tokens;
    int32_t  count_t0;
    int32_t  count_t1;
    int32_t  count_t2;
    double   elapsed_ns_total;
    double   ns_per_token;
    uint64_t checksum;
} bc_cascade_stats_t;

/* Reusable scratch workspace (allocated once per batch, zero malloc in hot loop) */
typedef struct {
    int32_t  max_dim;
    int32_t  max_up;
    int8_t  *q_in;
    int8_t  *q_h;
    int8_t  *q_b;
    uint64_t *bits_in;
    uint64_t *bits_h;
    uint64_t *bits_b;
    int32_t *i32_buf;
    float   *h_buf;
    float   *h2_buf;
    float   *up_buf;
    float   *par_buf;
    uint8_t *lut_lo;
    uint8_t *lut_hi;
} bc_scratch_t;

static int32_t bc_scratch_init(bc_scratch_t *sc, int32_t max_dim, int32_t max_up) {
    memset(sc, 0, sizeof(*sc));
    if (max_dim <= 0 || max_up <= 0) {
        return BC_ERR_INVALID;
    }
    int32_t i32_len = (max_up > max_dim) ? max_up : max_dim;
    if (i32_len < BC_MAX_CLASSES) {
        i32_len = BC_MAX_CLASSES;
    }
    int32_t max_words = (max_dim + 63) / 64;
    int32_t max_pairs = (max_dim + 1) / 2;

    sc->max_dim = max_dim;
    sc->max_up  = max_up;
    sc->q_in    = (int8_t *)bc_aligned_alloc64((size_t)max_dim);
    sc->q_h     = (int8_t *)bc_aligned_alloc64((size_t)max_dim);
    sc->q_b     = (int8_t *)bc_aligned_alloc64((size_t)max_dim);
    sc->bits_in = (uint64_t *)bc_aligned_alloc64((size_t)max_words * sizeof(uint64_t));
    sc->bits_h  = (uint64_t *)bc_aligned_alloc64((size_t)max_words * sizeof(uint64_t));
    sc->bits_b  = (uint64_t *)bc_aligned_alloc64((size_t)max_words * sizeof(uint64_t));
    sc->i32_buf = (int32_t *)bc_aligned_alloc64((size_t)i32_len * sizeof(int32_t));
    sc->h_buf   = (float *)bc_aligned_alloc64((size_t)max_dim * sizeof(float));
    sc->h2_buf  = (float *)bc_aligned_alloc64((size_t)max_dim * sizeof(float));
    sc->up_buf  = (float *)bc_aligned_alloc64((size_t)max_up * sizeof(float));
    sc->par_buf = (float *)bc_aligned_alloc64((size_t)max_dim * sizeof(float));
    sc->lut_lo  = (uint8_t *)bc_aligned_alloc64((size_t)max_pairs * 16U);
    sc->lut_hi  = (uint8_t *)bc_aligned_alloc64((size_t)max_pairs * 16U);

    if (!sc->q_in || !sc->q_h || !sc->q_b || !sc->bits_in || !sc->bits_h || !sc->bits_b ||
        !sc->i32_buf || !sc->h_buf || !sc->h2_buf || !sc->up_buf || !sc->par_buf ||
        !sc->lut_lo || !sc->lut_hi) {
        free(sc->q_in); free(sc->q_h); free(sc->q_b);
        free(sc->bits_in); free(sc->bits_h); free(sc->bits_b);
        free(sc->i32_buf); free(sc->h_buf); free(sc->h2_buf);
        free(sc->up_buf); free(sc->par_buf);
        free(sc->lut_lo); free(sc->lut_hi);
        memset(sc, 0, sizeof(*sc));
        return BC_ERR_ALLOC;
    }
    return BC_OK;
}

static void bc_scratch_free(bc_scratch_t *sc) {
    free(sc->q_in); free(sc->q_h); free(sc->q_b);
    free(sc->bits_in); free(sc->bits_h); free(sc->bits_b);
    free(sc->i32_buf); free(sc->h_buf); free(sc->h2_buf);
    free(sc->up_buf); free(sc->par_buf);
    free(sc->lut_lo); free(sc->lut_hi);
    memset(sc, 0, sizeof(*sc));
}

static inline float bc_quantize_vec_i8(const float *x, int32_t n, int8_t *q_out) {
    float amax = 0.0f;
    for (int32_t i = 0; i < n; i++) {
        float a = fabsf(x[i]);
        if (a > amax) {
            amax = a;
        }
    }
    if (amax <= 1e-8f) {
        memset(q_out, 0, (size_t)n);
        return 1.0f;
    }
    float scale = amax / 127.0f;
    float inv = 127.0f / amax;
    for (int32_t i = 0; i < n; i++) {
        float v = x[i] * inv;
        int32_t qi = (int32_t)lrintf(v);
        if (qi > 127) qi = 127;
        if (qi < -127) qi = -127;
        q_out[i] = (int8_t)qi;
    }
    return scale;
}

static inline float bc_binarize_vec_u64(const float *x, int32_t n, uint64_t *bits_out) {
    int32_t n_words = n / 64;
    float sum_abs = 0.0f;
    for (int32_t w = 0; w < n_words; w++) {
        uint64_t bits = 0ULL;
        int32_t base = w * 64;
        for (int32_t b = 0; b < 64; b++) {
            float v = x[base + b];
            sum_abs += fabsf(v);
            if (v >= 0.0f) {
                bits |= (1ULL << b);
            }
        }
        bits_out[w] = bits;
    }
    return (n > 0) ? (sum_abs / (float)n) : 1.0f;
}

static inline void bc_rmsnorm_inplace(float *x, const float *w, int32_t n) {
    float ss = 0.0f;
    for (int32_t i = 0; i < n; i++) {
        ss += x[i] * x[i];
    }
    float inv_rms = 1.0f / sqrtf(ss / (float)n + 1e-5f);
    if (w != NULL) {
        for (int32_t i = 0; i < n; i++) {
            x[i] = x[i] * inv_rms * w[i];
        }
    } else {
        for (int32_t i = 0; i < n; i++) {
            x[i] = x[i] * inv_rms;
        }
    }
}

static inline void bc_relu_inplace(float *x, int32_t n) {
    for (int32_t i = 0; i < n; i++) {
        if (x[i] < 0.0f) {
            x[i] = 0.0f;
        }
    }
}

static int bc_validate_linear(const bc_linear_t *lin, int32_t expected_M, int32_t expected_K) {
    if (lin == NULL || lin->weights == NULL || lin->scales == NULL) {
        return 0;
    }
    if (lin->M != expected_M || lin->K != expected_K || lin->M <= 0 || lin->K <= 0) {
        return 0;
    }
    if (lin->mode == BC_PREC_INT8) {
        return 1;
    }
    if (lin->mode == BC_PREC_LUT2) {
        return ((lin->K % 4) == 0) && bc_validate_codebook(lin->codebook);
    }
    if (lin->mode == BC_PREC_XNOR1) {
        return (lin->K % 64) == 0;
    }
    return 0;
}

static int bc_validate_net(const bc_sp_net_t *net) {
    if (net == NULL) {
        return 0;
    }
    if (net->d_in <= 0 || net->d_h <= 0 || net->n_branches <= 0 || net->d_b <= 0 ||
        net->n_classes <= 0 || net->n_classes > BC_MAX_CLASSES) {
        return 0;
    }
    if ((net->d_in % 64) != 0 || (net->d_h % 64) != 0 || (net->d_b % 64) != 0) {
        return 0;
    }
    if (!bc_validate_linear(&net->w_in, net->d_h, net->d_in)) {
        return 0;
    }
    if (net->has_mid && !bc_validate_linear(&net->w_mid, net->d_h, net->d_h)) {
        return 0;
    }
    if (!bc_validate_linear(&net->w_up, net->n_branches * net->d_b, net->d_h)) {
        return 0;
    }
    if (!bc_validate_linear(&net->w_down, net->n_branches * net->d_h, net->d_b)) {
        return 0;
    }
    if (!bc_validate_linear(&net->w_head, net->n_classes, net->d_h)) {
        return 0;
    }
    return 1;
}

#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
static void bc_linear_eval_avx2(const bc_linear_t *lin,
                                const float *x,
                                float *out,
                                int8_t *q_tmp,
                                uint64_t *bits_tmp,
                                int32_t *i32_tmp,
                                uint8_t *lut_lo,
                                uint8_t *lut_hi) {
    float x_scale = 1.0f;
    if (lin->mode == BC_PREC_INT8) {
        x_scale = bc_quantize_vec_i8(x, lin->K, q_tmp);
        bc_int8_matvec_avx2_core((const int8_t *)lin->weights, q_tmp, i32_tmp, lin->M, lin->K);
    } else if (lin->mode == BC_PREC_LUT2) {
        x_scale = bc_quantize_vec_i8(x, lin->K, q_tmp);
        bc_build_lut2_tables(q_tmp, lin->codebook, lin->K / 2, lut_lo, lut_hi);
        bc_lut2_matvec_avx2_with_lut((const uint8_t *)lin->weights, q_tmp, lin->codebook,
                                     lut_lo, lut_hi, i32_tmp, lin->M, lin->K);
    } else {
        x_scale = bc_binarize_vec_u64(x, lin->K, bits_tmp);
        bc_xnor_matvec_avx2_core((const uint64_t *)lin->weights, bits_tmp, i32_tmp, lin->M, lin->K);
    }

    if (lin->bias != NULL) {
        for (int32_t i = 0; i < lin->M; i++) {
            out[i] = (float)i32_tmp[i] * (x_scale * lin->scales[i]) + lin->bias[i];
        }
    } else {
        for (int32_t i = 0; i < lin->M; i++) {
            out[i] = (float)i32_tmp[i] * (x_scale * lin->scales[i]);
        }
    }
}

static void bc_sp_net_forward_one_avx2(const bc_sp_net_t *net,
                                       const float *x,
                                       float *logits_out,
                                       bc_scratch_t *sc) {
    /* 1. Serial spine input projection + ReLU + RMSNorm */
    bc_linear_eval_avx2(&net->w_in, x, sc->h_buf, sc->q_in, sc->bits_in,
                        sc->i32_buf, sc->lut_lo, sc->lut_hi);
    bc_relu_inplace(sc->h_buf, net->d_h);
    bc_rmsnorm_inplace(sc->h_buf, net->norm1_w, net->d_h);

    /* 2. Optional serial spine mid projection + ReLU + RMSNorm */
    if (net->has_mid) {
        bc_linear_eval_avx2(&net->w_mid, sc->h_buf, sc->h2_buf, sc->q_h, sc->bits_h,
                            sc->i32_buf, sc->lut_lo, sc->lut_hi);
        bc_relu_inplace(sc->h2_buf, net->d_h);
        bc_rmsnorm_inplace(sc->h2_buf, net->norm2_w, net->d_h);
        memcpy(sc->h_buf, sc->h2_buf, (size_t)net->d_h * sizeof(float));
    }

    /* 3. Parallel branch bank: stacked W_up [B * d_b, d_h] */
    bc_linear_eval_avx2(&net->w_up, sc->h_buf, sc->up_buf, sc->q_h, sc->bits_h,
                        sc->i32_buf, sc->lut_lo, sc->lut_hi);
    int32_t total_up = net->n_branches * net->d_b;
    bc_relu_inplace(sc->up_buf, total_up);

    /* Accumulate B parallel down-projections into par_buf */
    memset(sc->par_buf, 0, (size_t)net->d_h * sizeof(float));
    size_t down_row_stride = 0U;
    if (net->w_down.mode == BC_PREC_INT8) {
        down_row_stride = (size_t)net->d_h * (size_t)net->d_b;
    } else if (net->w_down.mode == BC_PREC_LUT2) {
        down_row_stride = (size_t)net->d_h * (size_t)(net->d_b / 4);
    } else {
        down_row_stride = (size_t)net->d_h * (size_t)(net->d_b / 64) * sizeof(uint64_t);
    }

    for (int32_t b = 0; b < net->n_branches; b++) {
        const float *zb = sc->up_buf + (size_t)b * (size_t)net->d_b;
        bc_linear_t sub_down;
        sub_down.M = net->d_h;
        sub_down.K = net->d_b;
        sub_down.mode = net->w_down.mode;
        memcpy(sub_down.codebook, net->w_down.codebook, 4U);
        sub_down.weights = (const uint8_t *)net->w_down.weights + (size_t)b * down_row_stride;
        sub_down.scales  = net->w_down.scales + (size_t)b * (size_t)net->d_h;
        sub_down.bias    = (net->w_down.bias != NULL)
                               ? (net->w_down.bias + (size_t)b * (size_t)net->d_h)
                               : NULL;

        bc_linear_eval_avx2(&sub_down, zb, sc->h2_buf, sc->q_b, sc->bits_b,
                            sc->i32_buf, sc->lut_lo, sc->lut_hi);
        for (int32_t i = 0; i < net->d_h; i++) {
            sc->par_buf[i] += sc->h2_buf[i];
        }
    }

    /* Residual sum with parallel variance-dilution scaling + RMSNorm */
    float bscale = net->branch_scale;
    for (int32_t i = 0; i < net->d_h; i++) {
        sc->h_buf[i] = sc->h_buf[i] + bscale * sc->par_buf[i];
    }
    bc_rmsnorm_inplace(sc->h_buf, net->norm_out_w, net->d_h);

    /* 4. Serial spine classifier head */
    bc_linear_eval_avx2(&net->w_head, sc->h_buf, logits_out, sc->q_h, sc->bits_h,
                        sc->i32_buf, sc->lut_lo, sc->lut_hi);
}
#endif

static inline float bc_reflected_backpressure(const float *logits, int32_t C) {
    /* Normalized Shannon entropy H(p) / log(C) in [0, 1] (selected strictly on train_cal/val) */
    if (C <= 1) {
        return 0.0f;
    }
    float max_l = logits[0];
    for (int32_t c = 1; c < C; c++) {
        if (logits[c] > max_l) {
            max_l = logits[c];
        }
    }
    float probs[BC_MAX_CLASSES];
    float sum_e = 0.0f;
    for (int32_t c = 0; c < C; c++) {
        float e = expf(logits[c] - max_l);
        probs[c] = e;
        sum_e += e;
    }
    float inv_s = (sum_e > 0.0f) ? (1.0f / sum_e) : (1.0f / (float)C);
    float h = 0.0f;
    for (int32_t c = 0; c < C; c++) {
        float p = probs[c] * inv_s;
        if (p > 1e-12f) {
            h -= p * logf(p);
        }
    }
    float norm_h = h / logf((float)C);
    if (norm_h < 0.0f) norm_h = 0.0f;
    if (norm_h > 1.0f) norm_h = 1.0f;
    return norm_h;
}

int32_t bc_sp_net_run_batch(const bc_sp_net_t *net,
                            const float *X_all,
                            int32_t n_tokens,
                            int32_t x_stride,
                            int32_t do_cold_flush,
                            float *logits_out,
                            double *ns_per_token_out,
                            uint64_t *checksum_out) {
    if (!bc_validate_net(net) || X_all == NULL || logits_out == NULL ||
        n_tokens <= 0 || x_stride < net->d_in || ns_per_token_out == NULL || checksum_out == NULL) {
        return BC_ERR_INVALID;
    }
    if (!bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    int32_t max_dim = net->d_in;
    if (net->d_h > max_dim) max_dim = net->d_h;
    if (net->d_b > max_dim) max_dim = net->d_b;
    int32_t max_up = net->n_branches * net->d_b;

    bc_scratch_t sc;
    int32_t rc = bc_scratch_init(&sc, max_dim, max_up);
    if (rc != BC_OK) {
        return rc;
    }

    if (do_cold_flush) {
        uint64_t fchk = 0ULL;
        int32_t frc = bc_flush_cache_bytes(64U * 1024U * 1024U, &fchk);
        if (frc != BC_OK) {
            bc_scratch_free(&sc);
            return frc;
        }
    }

    uint64_t t0 = bc_now_ns();
    for (int32_t t = 0; t < n_tokens; t++) {
        const float *xt = X_all + (size_t)t * (size_t)x_stride;
        float *lt = logits_out + (size_t)t * (size_t)net->n_classes;
        bc_sp_net_forward_one_avx2(net, xt, lt, &sc);
    }
    uint64_t t1 = bc_now_ns();

    bc_scratch_free(&sc);

    uint64_t chk = bc_hash_f32_vec(logits_out, n_tokens * net->n_classes);
    g_bc_sink_u64 ^= chk;
    double elapsed = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    *ns_per_token_out = elapsed / (double)n_tokens;
    *checksum_out = chk;
    return BC_OK;
#else
    return BC_ERR_NO_ISA;
#endif
}

int32_t bc_cascade_run_batch(const bc_sp_net_t *tier0,
                             const bc_sp_net_t *tier1,
                             const bc_sp_net_t *tier2,
                             const float *X_all,
                             int32_t n_tokens,
                             int32_t d_in_full,
                             float tau0,
                             float tau1,
                             const int8_t *forced_tier,
                             int32_t do_cold_flush,
                             float *logits_out,
                             int8_t *exit_tier_out,
                             bc_cascade_stats_t *stats_out) {
    if (!bc_validate_net(tier0) || !bc_validate_net(tier1) || !bc_validate_net(tier2) ||
        X_all == NULL || logits_out == NULL || exit_tier_out == NULL || stats_out == NULL ||
        n_tokens <= 0 || d_in_full < tier0->d_in || d_in_full < tier1->d_in || d_in_full < tier2->d_in) {
        return BC_ERR_INVALID;
    }
    if (tier0->n_classes != tier1->n_classes || tier1->n_classes != tier2->n_classes) {
        return BC_ERR_INVALID;
    }
    if (!bc_runtime_has_avx2()) {
        return BC_ERR_NO_ISA;
    }
#if (defined(__x86_64__) || defined(_M_X64)) && defined(__AVX2__)
    int32_t C = tier0->n_classes;
    int32_t max_dim = d_in_full;
    const bc_sp_net_t *nets[3] = {tier0, tier1, tier2};
    int32_t max_up = 64;
    for (int k = 0; k < 3; k++) {
        if (nets[k]->d_h > max_dim) max_dim = nets[k]->d_h;
        if (nets[k]->d_b > max_dim) max_dim = nets[k]->d_b;
        int32_t up = nets[k]->n_branches * nets[k]->d_b;
        if (up > max_up) max_up = up;
    }

    bc_scratch_t sc;
    int32_t rc = bc_scratch_init(&sc, max_dim, max_up);
    if (rc != BC_OK) {
        return rc;
    }

    if (do_cold_flush) {
        uint64_t fchk = 0ULL;
        int32_t frc = bc_flush_cache_bytes(64U * 1024U * 1024U, &fchk);
        if (frc != BC_OK) {
            bc_scratch_free(&sc);
            return frc;
        }
    }

    int32_t c0 = 0, c1 = 0, c2 = 0;
    uint64_t t0 = bc_now_ns();
    for (int32_t t = 0; t < n_tokens; t++) {
        const float *xt = X_all + (size_t)t * (size_t)d_in_full;
        float *lt = logits_out + (size_t)t * (size_t)C;

        /* Tier 0: L1d <= 44 KiB bitwise core */
        bc_sp_net_forward_one_avx2(tier0, xt, lt, &sc);
        if (forced_tier != NULL) {
            int8_t ft = forced_tier[t];
            if (ft <= 0) {
                exit_tier_out[t] = 0;
                c0++;
                continue;
            }
            /* Tier 1: L2 <= 1 MiB 2-bit vpshufb specialist */
            bc_sp_net_forward_one_avx2(tier1, xt, lt, &sc);
            if (ft == 1) {
                exit_tier_out[t] = 1;
                c1++;
                continue;
            }
            /* Tier 2: L3 INT8 full residual */
            bc_sp_net_forward_one_avx2(tier2, xt, lt, &sc);
            exit_tier_out[t] = 2;
            c2++;
        } else {
            float bp0 = bc_reflected_backpressure(lt, C);
            if (bp0 <= tau0) {
                exit_tier_out[t] = 0;
                c0++;
                continue;
            }
            /* Spill across L1d -> L2 impedance barrier */
            bc_sp_net_forward_one_avx2(tier1, xt, lt, &sc);
            float bp1 = bc_reflected_backpressure(lt, C);
            if (bp1 <= tau1) {
                exit_tier_out[t] = 1;
                c1++;
                continue;
            }
            /* Spill across L2 -> L3 impedance barrier */
            bc_sp_net_forward_one_avx2(tier2, xt, lt, &sc);
            exit_tier_out[t] = 2;
            c2++;
        }
    }
    uint64_t t1 = bc_now_ns();
    bc_scratch_free(&sc);

    uint64_t chk = bc_hash_f32_vec(logits_out, n_tokens * C);
    g_bc_sink_u64 ^= chk;
    double elapsed = (double)((t1 > t0) ? (t1 - t0) : 1ULL);
    stats_out->n_tokens = n_tokens;
    stats_out->count_t0 = c0;
    stats_out->count_t1 = c1;
    stats_out->count_t2 = c2;
    stats_out->elapsed_ns_total = elapsed;
    stats_out->ns_per_token = elapsed / (double)n_tokens;
    stats_out->checksum = chk;
    return BC_OK;
#else
    return BC_ERR_NO_ISA;
#endif
}

/* =========================================================================
 * 6. Standalone ASan + UBSan Verification Harness (-DBC_BUILD_SAN_MAIN)
 * ========================================================================= */
#ifdef BC_BUILD_SAN_MAIN
int main(void) {
    bc_cpu_features_t feat;
    if (bc_get_cpu_features(&feat) != BC_OK) {
        fprintf(stderr, "SAN_FAIL: bc_get_cpu_features\n");
        return 1;
    }
    if (!feat.has_avx2) {
        fprintf(stderr, "SAN_FAIL: AVX2 unavailable on host\n");
        return 1;
    }

    /* 1. Verify 1-bit XNOR pack/unpack + scalar<->AVX2 exact parity across shapes */
    const int32_t xnor_shapes[][2] = {{64, 64}, {128, 256}, {37, 192}, {3, 64}};
    for (size_t s = 0U; s < sizeof(xnor_shapes) / sizeof(xnor_shapes[0]); s++) {
        int32_t M = xnor_shapes[s][0];
        int32_t K = xnor_shapes[s][1];
        int32_t nw = K / 64;
        int8_t *w_signs = (int8_t *)malloc((size_t)M * (size_t)K);
        int8_t *w_rt    = (int8_t *)malloc((size_t)M * (size_t)K);
        int8_t *x_signs = (int8_t *)malloc((size_t)K);
        uint64_t *W_p   = (uint64_t *)bc_aligned_alloc64((size_t)M * (size_t)nw * sizeof(uint64_t));
        uint64_t *x_p   = (uint64_t *)bc_aligned_alloc64((size_t)nw * sizeof(uint64_t));
        int32_t *ys     = (int32_t *)calloc((size_t)M, sizeof(int32_t));
        int32_t *ya     = (int32_t *)calloc((size_t)M, sizeof(int32_t));
        if (!w_signs || !w_rt || !x_signs || !W_p || !x_p || !ys || !ya) {
            fprintf(stderr, "SAN_FAIL: alloc xnor\n");
            return 1;
        }
        uint64_t rng = 0x1122334455667788ULL ^ (uint64_t)s;
        for (int32_t i = 0; i < M * K; i++) {
            rng = bc_splitmix64(rng);
            w_signs[i] = (rng & 1ULL) ? 1 : -1;
        }
        for (int32_t j = 0; j < K; j++) {
            rng = bc_splitmix64(rng);
            x_signs[j] = (rng & 1ULL) ? 1 : -1;
        }
        if (bc_pack_1bit(w_signs, M, K, W_p) != BC_OK ||
            bc_unpack_1bit(W_p, M, K, w_rt) != BC_OK ||
            bc_pack_1bit(x_signs, 1, K, x_p) != BC_OK) {
            fprintf(stderr, "SAN_FAIL: pack/unpack 1bit\n");
            return 1;
        }
        if (memcmp(w_signs, w_rt, (size_t)M * (size_t)K) != 0) {
            fprintf(stderr, "SAN_FAIL: 1bit roundtrip mismatch\n");
            return 1;
        }
        uint64_t cs = 0ULL, ca = 0ULL;
        if (bc_xnor_matvec_scalar(W_p, x_p, ys, M, K, &cs) != BC_OK ||
            bc_xnor_matvec_avx2(W_p, x_p, ya, M, K, &ca) != BC_OK ||
            cs != ca) {
            fprintf(stderr, "SAN_FAIL: xnor parity mismatch\n");
            return 1;
        }
        for (int32_t i = 0; i < M; i++) {
            if (ys[i] != ya[i]) {
                fprintf(stderr, "SAN_FAIL: xnor elem diff at %d\n", i);
                return 1;
            }
        }
        free(w_signs); free(w_rt); free(x_signs);
        free(W_p); free(x_p); free(ys); free(ya);
    }

    /* 2. Verify 2-bit vpshufb LUT pack/unpack + scalar<->AVX2 exact parity */
    const int32_t lut2_shapes[][2] = {{64, 64}, {320, 320}, {77, 132}, {3, 320}};
    const int8_t codebooks[2][4] = {{-3, -1, 1, 3}, {-1, 0, 1, 0}};
    for (size_t cb = 0U; cb < 2U; cb++) {
        for (size_t s = 0U; s < sizeof(lut2_shapes) / sizeof(lut2_shapes[0]); s++) {
            int32_t M = lut2_shapes[s][0];
            int32_t K = lut2_shapes[s][1];
            uint8_t *codes = (uint8_t *)malloc((size_t)M * (size_t)K);
            uint8_t *rt    = (uint8_t *)malloc((size_t)M * (size_t)K);
            uint8_t *pack  = (uint8_t *)bc_aligned_alloc64(bc_packed_2bit_bytes(M, K));
            int8_t  *xv    = (int8_t *)malloc((size_t)K);
            int32_t *ys    = (int32_t *)calloc((size_t)M, sizeof(int32_t));
            int32_t *ya    = (int32_t *)calloc((size_t)M, sizeof(int32_t));
            if (!codes || !rt || !pack || !xv || !ys || !ya) {
                fprintf(stderr, "SAN_FAIL: alloc lut2\n");
                return 1;
            }
            uint64_t rng = 0x9988776655443322ULL ^ (uint64_t)(s * 17U + cb);
            for (int32_t i = 0; i < M * K; i++) {
                rng = bc_splitmix64(rng);
                codes[i] = (uint8_t)(rng & 3ULL);
            }
            for (int32_t j = 0; j < K; j++) {
                rng = bc_splitmix64(rng);
                xv[j] = (int8_t)((int32_t)(rng % 255ULL) - 127);
            }
            if (bc_pack_2bit_tiles(codes, M, K, pack) != BC_OK ||
                bc_unpack_2bit_tiles(pack, M, K, rt) != BC_OK) {
                fprintf(stderr, "SAN_FAIL: pack/unpack 2bit\n");
                return 1;
            }
            if (memcmp(codes, rt, (size_t)M * (size_t)K) != 0) {
                fprintf(stderr, "SAN_FAIL: 2bit roundtrip mismatch\n");
                return 1;
            }
            uint64_t cs = 0ULL, ca = 0ULL;
            if (bc_lut2_matvec_scalar(pack, xv, codebooks[cb], ys, M, K, &cs) != BC_OK ||
                bc_lut2_matvec_avx2(pack, xv, codebooks[cb], ya, M, K, &ca) != BC_OK ||
                cs != ca) {
                fprintf(stderr, "SAN_FAIL: lut2 parity mismatch\n");
                return 1;
            }
            for (int32_t i = 0; i < M; i++) {
                if (ys[i] != ya[i]) {
                    fprintf(stderr, "SAN_FAIL: lut2 elem diff at %d\n", i);
                    return 1;
                }
            }
            free(codes); free(rt); free(pack); free(xv); free(ys); free(ya);
        }
    }

    /* 3. Verify INT8 matvec scalar<->AVX2 exact parity */
    {
        int32_t M = 71, K = 135;
        int8_t *W = (int8_t *)malloc((size_t)M * (size_t)K);
        int8_t *x = (int8_t *)malloc((size_t)K);
        int32_t *ys = (int32_t *)calloc((size_t)M, sizeof(int32_t));
        int32_t *ya = (int32_t *)calloc((size_t)M, sizeof(int32_t));
        uint64_t rng = 0xCAFEBABE12345678ULL;
        for (int32_t i = 0; i < M * K; i++) {
            rng = bc_splitmix64(rng);
            W[i] = (int8_t)((int32_t)(rng % 255ULL) - 127);
        }
        for (int32_t j = 0; j < K; j++) {
            rng = bc_splitmix64(rng);
            x[j] = (int8_t)((int32_t)(rng % 255ULL) - 127);
        }
        uint64_t cs = 0ULL, ca = 0ULL;
        if (bc_int8_matvec_scalar(W, x, ys, M, K, &cs) != BC_OK ||
            bc_int8_matvec_avx2(W, x, ya, M, K, &ca) != BC_OK ||
            cs != ca) {
            fprintf(stderr, "SAN_FAIL: int8 parity mismatch\n");
            return 1;
        }
        free(W); free(x); free(ys); free(ya);
    }

    /* 4. Verify runtime -1 ISA sentinels */
    bc_set_force_disable_isa(1);
    {
        uint64_t W1[1] = {0xAAAAAAAAAAAAAAAAULL}, x1[1] = {0x5555555555555555ULL};
        uint8_t W2[1] = {0x1BU};
        int8_t x2[4] = {1, -1, 2, -2}, cb[4] = {-3, -1, 1, 3}, W8[4] = {1, 2, 3, 4};
        int32_t y[1] = {0};
        uint64_t chk = 0ULL;
        if (bc_xnor_matvec_avx2(W1, x1, y, 1, 64, &chk) != BC_ERR_NO_ISA ||
            bc_lut2_matvec_avx2(W2, x2, cb, y, 1, 4, &chk) != BC_ERR_NO_ISA ||
            bc_int8_matvec_avx2(W8, x2, y, 1, 4, &chk) != BC_ERR_NO_ISA) {
            fprintf(stderr, "SAN_FAIL: ISA -1 sentinel failed\n");
            bc_set_force_disable_isa(0);
            return 1;
        }
    }
    bc_set_force_disable_isa(0);

    /* 5. Exercise live 3-tier dynamic cascade & cache flush under ASan+UBSan */
    {
        const int32_t D_IN = 64, D_H = 64, B = 2, D_B = 64, C = 3, NTOK = 8;
        int8_t *w_in_i8 = (int8_t *)calloc((size_t)(D_H * D_IN), 1U);
        uint64_t *w_up_1b = (uint64_t *)bc_aligned_alloc64((size_t)(B * D_B) * sizeof(uint64_t));
        uint64_t *w_dn_1b = (uint64_t *)bc_aligned_alloc64((size_t)(B * D_H) * sizeof(uint64_t));
        uint8_t *w_up_2b  = (uint8_t *)bc_aligned_alloc64(bc_packed_2bit_bytes(B * D_B, D_H));
        uint8_t *w_dn_2b  = (uint8_t *)bc_aligned_alloc64(bc_packed_2bit_bytes(B * D_H, D_B));
        int8_t *w_up_i8   = (int8_t *)calloc((size_t)(B * D_B * D_H), 1U);
        int8_t *w_dn_i8   = (int8_t *)calloc((size_t)(B * D_H * D_B), 1U);
        int8_t *w_hd_i8   = (int8_t *)calloc((size_t)(C * D_H), 1U);
        float *s_h = (float *)malloc((size_t)D_H * sizeof(float));
        float *s_up = (float *)malloc((size_t)(B * D_B) * sizeof(float));
        float *s_dn = (float *)malloc((size_t)(B * D_H) * sizeof(float));
        float *s_hd = (float *)malloc((size_t)C * sizeof(float));
        float *ones_h = (float *)malloc((size_t)D_H * sizeof(float));
        float *X = (float *)malloc((size_t)(NTOK * D_IN) * sizeof(float));
        float *logits = (float *)calloc((size_t)(NTOK * C), sizeof(float));
        int8_t *exits = (int8_t *)calloc((size_t)NTOK, 1U);

        for (int32_t i = 0; i < D_H; i++) { s_h[i] = 0.01f; ones_h[i] = 1.0f; }
        for (int32_t i = 0; i < B * D_B; i++) { s_up[i] = 0.01f; w_up_1b[i] = 0xA5A55A5AA5A55A5AULL ^ (uint64_t)i; }
        for (int32_t i = 0; i < B * D_H; i++) { s_dn[i] = 0.01f; w_dn_1b[i] = 0x5A5AA5A55A5AA5A5ULL ^ (uint64_t)i; }
        for (int32_t i = 0; i < C; i++) { s_hd[i] = 0.02f; }
        memset(w_up_2b, 0xE4, bc_packed_2bit_bytes(B * D_B, D_H));
        memset(w_dn_2b, 0x1B, bc_packed_2bit_bytes(B * D_H, D_B));
        for (int32_t i = 0; i < D_H * D_IN; i++) w_in_i8[i] = (int8_t)((i % 15) - 7);
        for (int32_t i = 0; i < C * D_H; i++) w_hd_i8[i] = (int8_t)(((i * 3) % 15) - 7);
        for (int32_t i = 0; i < NTOK * D_IN; i++) X[i] = ((float)(i % 11) - 5.0f) * 0.25f;

        bc_sp_net_t t0, t1, t2;
        memset(&t0, 0, sizeof(t0));
        t0.d_in = D_IN; t0.d_h = D_H; t0.n_branches = B; t0.d_b = D_B; t0.n_classes = C;
        t0.has_mid = 0; t0.branch_scale = 0.5f;
        t0.w_in = (bc_linear_t){D_H, D_IN, BC_PREC_INT8, {0,0,0,0}, w_in_i8, s_h, NULL};
        t0.norm1_w = ones_h;
        t0.w_up = (bc_linear_t){B * D_B, D_H, BC_PREC_XNOR1, {0,0,0,0}, w_up_1b, s_up, NULL};
        t0.w_down = (bc_linear_t){B * D_H, D_B, BC_PREC_XNOR1, {0,0,0,0}, w_dn_1b, s_dn, NULL};
        t0.norm_out_w = ones_h;
        t0.w_head = (bc_linear_t){C, D_H, BC_PREC_INT8, {0,0,0,0}, w_hd_i8, s_hd, NULL};

        t1 = t0;
        t1.w_up = (bc_linear_t){B * D_B, D_H, BC_PREC_LUT2, {-3,-1,1,3}, w_up_2b, s_up, NULL};
        t1.w_down = (bc_linear_t){B * D_H, D_B, BC_PREC_LUT2, {-3,-1,1,3}, w_dn_2b, s_dn, NULL};

        t2 = t0;
        t2.w_up = (bc_linear_t){B * D_B, D_H, BC_PREC_INT8, {0,0,0,0}, w_up_i8, s_up, NULL};
        t2.w_down = (bc_linear_t){B * D_H, D_B, BC_PREC_INT8, {0,0,0,0}, w_dn_i8, s_dn, NULL};

        bc_cascade_stats_t st;
        if (bc_cascade_run_batch(&t0, &t1, &t2, X, NTOK, D_IN, 0.25f, 0.45f, NULL, 0, logits, exits, &st) != BC_OK) {
            fprintf(stderr, "SAN_FAIL: cascade run\n");
            return 1;
        }
        int8_t forced[8] = {0, 0, 1, 1, 2, 0, 1, 2};
        if (bc_cascade_run_batch(&t0, &t1, &t2, X, NTOK, D_IN, 0.25f, 0.45f, forced, 0, logits, exits, &st) != BC_OK) {
            fprintf(stderr, "SAN_FAIL: forced cascade run\n");
            return 1;
        }
        double ns_flush = 0.0;
        uint64_t chk_flush = 0ULL;
        if (bc_sp_net_run_batch(&t0, X, 1, D_IN, 1, logits, &ns_flush, &chk_flush) != BC_OK) {
            fprintf(stderr, "SAN_FAIL: cold-flush net run\n");
            return 1;
        }
        if (bc_cascade_run_batch(&t0, &t1, &t2, X, 1, D_IN, 0.25f, 0.45f, NULL, 1, logits, exits, &st) != BC_OK) {
            fprintf(stderr, "SAN_FAIL: cold-flush cascade run\n");
            return 1;
        }
        uint64_t fchk = 0ULL;
        if (bc_flush_cache_bytes(1024U * 1024U, &fchk) != BC_OK) {
            fprintf(stderr, "SAN_FAIL: cache flush\n");
            return 1;
        }
        if (bc_flush_cache_bytes(16U, &fchk) != BC_ERR_INVALID) {
            fprintf(stderr, "SAN_FAIL: cache flush invalid-size check\n");
            return 1;
        }

        free(w_in_i8); free(w_up_1b); free(w_dn_1b);
        free(w_up_2b); free(w_dn_2b); free(w_up_i8); free(w_dn_i8);
        free(w_hd_i8); free(s_h); free(s_up); free(s_dn); free(s_hd);
        free(ones_h); free(X); free(logits); free(exits);
    }

    printf("BC_STANDALONE_SAN_PASS cpu=\"%s\" avx2=%d fma=%d sink=0x%016llx\n",
           feat.brand, feat.has_avx2, feat.has_fma, (unsigned long long)g_bc_sink_u64);
    return 0;
}
#endif /* BC_BUILD_SAN_MAIN */
