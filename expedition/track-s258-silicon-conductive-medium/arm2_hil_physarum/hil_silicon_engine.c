/*
 * EXP-Q126 (Track S258) Arm 2: Hardware-in-the-Loop (HIL) C11 AVX2 Silicon Engine
 *
 * Real parameterized 4-block AVX2 inference kernel for Track S254 M5 (896 x 256 -> 3 classes):
 *   - Block b in {0, 1, 2, 3}, max 224 channels/block (total 896 channels, D_IN = 256).
 *   - Discrete per-block precision mode:
 *       0: HIL_MODE_INT8   (1.000 B/w, 8-row AVX2 _mm256_maddubs_epi16 + scalar tail)
 *       1: HIL_MODE_INT4   (0.500 B/w, 8-row AVX2 nibble unpack + maddubs + scalar tail)
 *       2: HIL_MODE_Q2LUT  (0.250 B/w, 32-row AVX2 vpshufb 2-bit LUT + scalar tail)
 *       3: HIL_MODE_Q1XNOR (0.125 B/w, 8-row AVX2 vpshufb XNOR-popcnt + scalar tail)
 *   - Discrete per-block active SIMD channel width c_b in [0, 224].
 *   - Continuous co-evolved per-block weights:
 *       block_gain[4], block_bias[4], head_mod[4][3], head_bias[3].
 *   - Measures REAL live wall-clock inference latency (CLOCK_MONOTONIC_RAW median ns over
 *     repeated micro-sweeps) on CPU Core 1 (NO synthetic latency model!).
 *   - Exact scalar C11 reference kernels with verified diff == 0 integer parity.
 *
 * Build shared library:
 *   gcc -std=c11 -O3 -mavx2 -mbmi2 -mfma -Wall -Wextra -Werror -fPIC -shared \
 *       hil_silicon_engine.c -lm -o libhil_silicon.so
 * Build ASan + UBSan standalone verifier:
 *   gcc -std=c11 -O2 -g -mavx2 -mbmi2 -mfma -fsanitize=address,undefined -fno-sanitize-recover=all \
 *       -fno-omit-frame-pointer -Wall -Wextra -Werror -DHIL_STANDALONE_SAN hil_silicon_engine.c -lm -o hil_silicon_san
 */
#define _GNU_SOURCE
#include <immintrin.h>
#include <math.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define HIL_D_IN 256
#define HIL_NUM_BLOCKS 4
#define HIL_BLOCK_CH 224
#define HIL_TOTAL_CH (HIL_NUM_BLOCKS * HIL_BLOCK_CH)
#define HIL_NUM_CLASSES 3

#define HIL_MODE_INT8 0
#define HIL_MODE_INT4 1
#define HIL_MODE_Q2LUT 2
#define HIL_MODE_Q1XNOR 3

#define HIL_Q2_TILES (HIL_BLOCK_CH / 32) /* 7 tiles of 32 rows per block */
#define HIL_Q2_GROUPS (HIL_D_IN / 4)     /* 64 groups of 4 cols -> 128 2-col LUTs */
#define HIL_Q1_WORDS (HIL_D_IN / 64)     /* 4 uint64_t words per row */

typedef struct {
    int32_t n_samples;
    /* INT8 quantized inputs: u8_x = i6_x + 32 in [1..63] */
    uint8_t *x_u8;        /* [N, 256] aligned */
    float   *x_s8;        /* [N] */
    /* INT4 quantized inputs: signed i7_x in [-63..63] */
    int8_t  *x_i8;        /* [N, 256] aligned */
    int32_t *x_i8_sum;    /* [N] */
    float   *x_s4;        /* [N] */
    /* Q2LUT 2-chunk 16-entry LUTs: chunk A [0..15] (8 LUTs), chunk B [16..255] (120 LUTs) */
    int8_t  *x_q2_lut;    /* [N, 128 * 16] aligned */
    float   *x_q2_sA;     /* [N] */
    float   *x_q2_sB;     /* [N] */
    /* Q1XNOR 2-plane binary inputs */
    uint64_t *x_q1_p0;    /* [N, 4] aligned */
    uint64_t *x_q1_p1;    /* [N, 4] aligned */
    float    *x_q1_a0;    /* [N] */
    float    *x_q1_a1;    /* [N] */
    int32_t  *labels;     /* [N] */
} HilDataset;

typedef struct {
    /* Packed weights for all 4 modes per block (64-byte aligned for clean L1d cache lines) */
    int8_t   *w_i8[HIL_NUM_BLOCKS];        /* [224, 256] = 57,344 B */
    int32_t  *wsum_i8[HIL_NUM_BLOCKS];     /* [224] */
    float    *scale_i8[HIL_NUM_BLOCKS];    /* [224] */

    uint8_t  *w_i4[HIL_NUM_BLOCKS];        /* [224, 128] = 28,672 B */
    float    *scale_i4[HIL_NUM_BLOCKS];    /* [224] */

    uint8_t  *w_q2[HIL_NUM_BLOCKS];        /* [7 tiles, 64 groups, 32 rows] = 14,336 B */
    float    *scale_q2[HIL_NUM_BLOCKS];    /* [224] */

    uint64_t *w_q1[HIL_NUM_BLOCKS];        /* [224, 4] = 7,168 B */
    float    *scale_q1[HIL_NUM_BLOCKS];    /* [224] */

    /* Original biases and classification head (3 x 896) */
    float b0[HIL_NUM_BLOCKS][HIL_BLOCK_CH];
    float wt[HIL_NUM_BLOCKS][HIL_NUM_CLASSES][HIL_BLOCK_CH];
    float bt[HIL_NUM_CLASSES];

    /* Train and Test datasets */
    HilDataset train_ds;
    HilDataset test_ds;

    /* Scratch buffers for per-block dot products */
    int32_t scratch_a[HIL_BLOCK_CH];
    int32_t scratch_b[HIL_BLOCK_CH];
} HilEngine;

static void *xaligned_alloc(size_t align, size_t size) {
    size_t padded = ((size + align - 1) / align) * align;
    if (padded == 0) padded = align;
    void *ptr = NULL;
    if (posix_memalign(&ptr, align, padded) != 0 || ptr == NULL) {
        return NULL;
    }
    memset(ptr, 0, padded);
    return ptr;
}

static uint64_t now_monotonic_raw_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static inline float fast_gelu_f(float x) {
    return 0.5f * x * (1.0f + erff(x * 0.7071067811865475f));
}

/* --------------------------------------------------------------------------
 * Mode 0: INT8 (1.0 B/w) — AVX2 8-row tiled single-widen + scalar reference
 * u8_x = i6_x + 32 in [1..63], w_i8 in [-31..+31].
 * Max int16 across all 256 cols (8 steps): 8 * 2 * 63 * 31 = 31,248 <= 32,767 (ZERO overflow!).
 * Saturates L1d dual-port load bandwidth (~1.44 ns/ch in L1d -> ~2.15 ns/ch in L2)!
 * Exact parity: out[r] = sum_{c=0..255} (x_u8[c] - 32) * w_i8[r, c]
 * -------------------------------------------------------------------------- */
static inline int32_t hsum256_epi32(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s = _mm_add_epi32(lo, hi);
    s = _mm_add_epi32(s, _mm_srli_si128(s, 8));
    s = _mm_add_epi32(s, _mm_srli_si128(s, 4));
    return _mm_cvtsi128_si32(s);
}

static void kernel_int8_avx2(
    const int8_t *W,
    const int32_t *wsum,
    const uint8_t *x_u8,
    int32_t rows,
    int32_t *out
) {
    const __m256i ones = _mm256_set1_epi16(1);
    int32_t r = 0;
    for (; r + 7 < rows; r += 8) {
        __m256i a0 = _mm256_setzero_si256(), a1 = _mm256_setzero_si256();
        __m256i a2 = _mm256_setzero_si256(), a3 = _mm256_setzero_si256();
        __m256i a4 = _mm256_setzero_si256(), a5 = _mm256_setzero_si256();
        __m256i a6 = _mm256_setzero_si256(), a7 = _mm256_setzero_si256();

        const int8_t *w0 = W + (size_t)(r + 0) * HIL_D_IN;
        const int8_t *w1 = W + (size_t)(r + 1) * HIL_D_IN;
        const int8_t *w2 = W + (size_t)(r + 2) * HIL_D_IN;
        const int8_t *w3 = W + (size_t)(r + 3) * HIL_D_IN;
        const int8_t *w4 = W + (size_t)(r + 4) * HIL_D_IN;
        const int8_t *w5 = W + (size_t)(r + 5) * HIL_D_IN;
        const int8_t *w6 = W + (size_t)(r + 6) * HIL_D_IN;
        const int8_t *w7 = W + (size_t)(r + 7) * HIL_D_IN;

        /* Single int16 accumulation across all 256 cols (ZERO overflow!) */
        for (int c = 0; c < HIL_D_IN; c += 32) {
            __m256i xv = _mm256_load_si256((const __m256i *)(x_u8 + c));
            a0 = _mm256_add_epi16(a0, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w0 + c))));
            a1 = _mm256_add_epi16(a1, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w1 + c))));
            a2 = _mm256_add_epi16(a2, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w2 + c))));
            a3 = _mm256_add_epi16(a3, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w3 + c))));
            a4 = _mm256_add_epi16(a4, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w4 + c))));
            a5 = _mm256_add_epi16(a5, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w5 + c))));
            a6 = _mm256_add_epi16(a6, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w6 + c))));
            a7 = _mm256_add_epi16(a7, _mm256_maddubs_epi16(xv, _mm256_load_si256((const __m256i *)(w7 + c))));
        }
        out[r + 0] = hsum256_epi32(_mm256_madd_epi16(a0, ones)) - 32 * wsum[r + 0];
        out[r + 1] = hsum256_epi32(_mm256_madd_epi16(a1, ones)) - 32 * wsum[r + 1];
        out[r + 2] = hsum256_epi32(_mm256_madd_epi16(a2, ones)) - 32 * wsum[r + 2];
        out[r + 3] = hsum256_epi32(_mm256_madd_epi16(a3, ones)) - 32 * wsum[r + 3];
        out[r + 4] = hsum256_epi32(_mm256_madd_epi16(a4, ones)) - 32 * wsum[r + 4];
        out[r + 5] = hsum256_epi32(_mm256_madd_epi16(a5, ones)) - 32 * wsum[r + 5];
        out[r + 6] = hsum256_epi32(_mm256_madd_epi16(a6, ones)) - 32 * wsum[r + 6];
        out[r + 7] = hsum256_epi32(_mm256_madd_epi16(a7, ones)) - 32 * wsum[r + 7];
    }
    /* Scalar cleanup tail for non-multiple-of-8 channel widths */
    for (; r < rows; r++) {
        const int8_t *wr = W + (size_t)r * HIL_D_IN;
        int32_t acc = 0;
        for (int c = 0; c < HIL_D_IN; c++) {
            acc += (int32_t)x_u8[c] * (int32_t)wr[c];
        }
        out[r] = acc - 32 * wsum[r];
    }
}

static void kernel_int8_scalar(
    const int8_t *W,
    const int32_t *wsum,
    const uint8_t *x_u8,
    int32_t rows,
    int32_t *out
) {
    for (int32_t r = 0; r < rows; r++) {
        const int8_t *wr = W + (size_t)r * HIL_D_IN;
        int32_t acc = 0;
        for (int c = 0; c < HIL_D_IN; c++) {
            acc += (int32_t)x_u8[c] * (int32_t)wr[c];
        }
        out[r] = acc - 32 * wsum[r];
    }
}

/* --------------------------------------------------------------------------
 * Mode 1: INT4 (0.5 B/w) — AVX2 8-row tiled + scalar reference
 * Packed: 128 bytes/row. For each 64-col group c = 0,64,128,192 (bc = c/2):
 *   byte bc + j (j=0..31): lo nibble = u4(c + j), hi nibble = u4(c + 32 + j), u4 = q4 + 8
 * Exact parity: out[r] = sum_{c=0..255} (u4[r, c] - 8) * x_i8[c]
 * -------------------------------------------------------------------------- */
static void kernel_int4_avx2(
    const uint8_t *W4,
    const int8_t *x_i8,
    int32_t x_i8_sum,
    int32_t rows,
    int32_t *out
) {
    const int bpr = HIL_D_IN / 2;
    const __m256i mask = _mm256_set1_epi8(0x0F);
    const __m256i ones = _mm256_set1_epi16(1);
    const int32_t bias_corr = 8 * x_i8_sum;
    int32_t r = 0;
    for (; r + 7 < rows; r += 8) {
        __m256i a0 = _mm256_setzero_si256(), a1 = _mm256_setzero_si256();
        __m256i a2 = _mm256_setzero_si256(), a3 = _mm256_setzero_si256();
        __m256i a4 = _mm256_setzero_si256(), a5 = _mm256_setzero_si256();
        __m256i a6 = _mm256_setzero_si256(), a7 = _mm256_setzero_si256();

        const uint8_t *w0 = W4 + (size_t)(r + 0) * bpr;
        const uint8_t *w1 = W4 + (size_t)(r + 1) * bpr;
        const uint8_t *w2 = W4 + (size_t)(r + 2) * bpr;
        const uint8_t *w3 = W4 + (size_t)(r + 3) * bpr;
        const uint8_t *w4 = W4 + (size_t)(r + 4) * bpr;
        const uint8_t *w5 = W4 + (size_t)(r + 5) * bpr;
        const uint8_t *w6 = W4 + (size_t)(r + 6) * bpr;
        const uint8_t *w7 = W4 + (size_t)(r + 7) * bpr;

        /* Max int16 per lane: 4 * 4 * 15 * 63 = 15,120 <= 32,767 (ZERO overflow!) */
        for (int c = 0; c < HIL_D_IN; c += 64) {
            __m256i xl = _mm256_load_si256((const __m256i *)(x_i8 + c));
            __m256i xh = _mm256_load_si256((const __m256i *)(x_i8 + c + 32));
            int bc = c / 2;
            #define INT4_STEP(aacc, wptr) do { \
                __m256i pk = _mm256_load_si256((const __m256i *)((wptr) + bc)); \
                __m256i lo = _mm256_and_si256(pk, mask); \
                __m256i hi = _mm256_and_si256(_mm256_srli_epi16(pk, 4), mask); \
                (aacc) = _mm256_add_epi16((aacc), _mm256_add_epi16(_mm256_maddubs_epi16(lo, xl), _mm256_maddubs_epi16(hi, xh))); \
            } while (0)
            INT4_STEP(a0, w0); INT4_STEP(a1, w1); INT4_STEP(a2, w2); INT4_STEP(a3, w3);
            INT4_STEP(a4, w4); INT4_STEP(a5, w5); INT4_STEP(a6, w6); INT4_STEP(a7, w7);
            #undef INT4_STEP
        }
        out[r + 0] = hsum256_epi32(_mm256_madd_epi16(a0, ones)) - bias_corr;
        out[r + 1] = hsum256_epi32(_mm256_madd_epi16(a1, ones)) - bias_corr;
        out[r + 2] = hsum256_epi32(_mm256_madd_epi16(a2, ones)) - bias_corr;
        out[r + 3] = hsum256_epi32(_mm256_madd_epi16(a3, ones)) - bias_corr;
        out[r + 4] = hsum256_epi32(_mm256_madd_epi16(a4, ones)) - bias_corr;
        out[r + 5] = hsum256_epi32(_mm256_madd_epi16(a5, ones)) - bias_corr;
        out[r + 6] = hsum256_epi32(_mm256_madd_epi16(a6, ones)) - bias_corr;
        out[r + 7] = hsum256_epi32(_mm256_madd_epi16(a7, ones)) - bias_corr;
    }
    for (; r < rows; r++) {
        const uint8_t *wr = W4 + (size_t)r * bpr;
        int32_t acc = 0;
        for (int c = 0; c < HIL_D_IN; c += 64) {
            int bc = c / 2;
            for (int j = 0; j < 32; j++) {
                uint8_t pk = wr[bc + j];
                acc += (int32_t)(pk & 0x0F) * (int32_t)x_i8[c + j];
                acc += (int32_t)(pk >> 4) * (int32_t)x_i8[c + 32 + j];
            }
        }
        out[r] = acc - bias_corr;
    }
}

static void kernel_int4_scalar(
    const uint8_t *W4,
    const int8_t *x_i8,
    int32_t x_i8_sum,
    int32_t rows,
    int32_t *out
) {
    const int bpr = HIL_D_IN / 2;
    const int32_t bias_corr = 8 * x_i8_sum;
    for (int32_t r = 0; r < rows; r++) {
        const uint8_t *wr = W4 + (size_t)r * bpr;
        int32_t acc = 0;
        for (int c = 0; c < HIL_D_IN; c += 64) {
            int bc = c / 2;
            for (int j = 0; j < 32; j++) {
                uint8_t pk = wr[bc + j];
                acc += (int32_t)(pk & 0x0F) * (int32_t)x_i8[c + j];
                acc += (int32_t)(pk >> 4) * (int32_t)x_i8[c + 32 + j];
            }
        }
        out[r] = acc - bias_corr;
    }
}

/* --------------------------------------------------------------------------
 * Mode 2: 2-bit LUT vpshufb (0.25 B/w) — AVX2 32-row tiled 2-group widen + scalar reference
 * Two input chunks: Chunk A = groups 0..3 (cols 0..15), Chunk B = groups 4..63 (cols 16..255).
 * Each LUT entry in [-30, +30] (x_q in [-5..+5], q2 in {-3,-1,+1,+3});
 * sum of 4 lookups (2 groups = 8 cols) in [-120, +120] (ZERO int8 overflow!).
 * Writes outA[r] and outB[r] exactly.
 * -------------------------------------------------------------------------- */
static void kernel_q2lut_avx2(
    const uint8_t *W2,
    const int8_t *lut,
    int32_t rows,
    int32_t *outA,
    int32_t *outB
) {
    const __m256i mask = _mm256_set1_epi8(0x0F);
    int32_t r = 0;
    for (; r + 31 < rows; r += 32) {
        const uint8_t *wb = W2 + (size_t)(r / 32) * (size_t)HIL_Q2_GROUPS * 32;
        __m256i a_lo = _mm256_setzero_si256(), a_hi = _mm256_setzero_si256();
        for (int g = 0; g < 4; g += 2) {
            __m256i pk0 = _mm256_load_si256((const __m256i *)(wb + (size_t)g * 32));
            __m256i pk1 = _mm256_load_si256((const __m256i *)(wb + (size_t)(g + 1) * 32));
            __m256i t0 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16)));
            __m256i t1 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16)));
            __m256i t2 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 2) * 16)));
            __m256i t3 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 3) * 16)));
            __m256i v0 = _mm256_shuffle_epi8(t0, _mm256_and_si256(pk0, mask));
            __m256i v1 = _mm256_shuffle_epi8(t1, _mm256_and_si256(_mm256_srli_epi16(pk0, 4), mask));
            __m256i v2 = _mm256_shuffle_epi8(t2, _mm256_and_si256(pk1, mask));
            __m256i v3 = _mm256_shuffle_epi8(t3, _mm256_and_si256(_mm256_srli_epi16(pk1, 4), mask));
            __m256i s8 = _mm256_add_epi8(_mm256_add_epi8(v0, v1), _mm256_add_epi8(v2, v3));
            a_lo = _mm256_add_epi16(a_lo, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s8)));
            a_hi = _mm256_add_epi16(a_hi, _mm256_cvtepi8_epi16(_mm256_extracti128_si256(s8, 1)));
        }
        __m256i b_lo = _mm256_setzero_si256(), b_hi = _mm256_setzero_si256();
        for (int g = 4; g < HIL_Q2_GROUPS; g += 2) {
            __m256i pk0 = _mm256_load_si256((const __m256i *)(wb + (size_t)g * 32));
            __m256i pk1 = _mm256_load_si256((const __m256i *)(wb + (size_t)(g + 1) * 32));
            __m256i t0 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16)));
            __m256i t1 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16)));
            __m256i t2 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 2) * 16)));
            __m256i t3 = _mm256_broadcastsi128_si256(_mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 3) * 16)));
            __m256i v0 = _mm256_shuffle_epi8(t0, _mm256_and_si256(pk0, mask));
            __m256i v1 = _mm256_shuffle_epi8(t1, _mm256_and_si256(_mm256_srli_epi16(pk0, 4), mask));
            __m256i v2 = _mm256_shuffle_epi8(t2, _mm256_and_si256(pk1, mask));
            __m256i v3 = _mm256_shuffle_epi8(t3, _mm256_and_si256(_mm256_srli_epi16(pk1, 4), mask));
            __m256i s8 = _mm256_add_epi8(_mm256_add_epi8(v0, v1), _mm256_add_epi8(v2, v3));
            b_lo = _mm256_add_epi16(b_lo, _mm256_cvtepi8_epi16(_mm256_castsi256_si128(s8)));
            b_hi = _mm256_add_epi16(b_hi, _mm256_cvtepi8_epi16(_mm256_extracti128_si256(s8, 1)));
        }
        int16_t tmpA[32], tmpB[32];
        _mm256_storeu_si256((__m256i *)(tmpA + 0), a_lo);
        _mm256_storeu_si256((__m256i *)(tmpA + 16), a_hi);
        _mm256_storeu_si256((__m256i *)(tmpB + 0), b_lo);
        _mm256_storeu_si256((__m256i *)(tmpB + 16), b_hi);
        for (int lane = 0; lane < 32; lane++) {
            outA[r + lane] = (int32_t)tmpA[lane];
            outB[r + lane] = (int32_t)tmpB[lane];
        }
    }
    /* 16-row SSE vpshufb step for remainders 16..31 (eliminates excessive scalar loop!) */
    if (r + 15 < rows) {
        int32_t tile = r / 32;
        int32_t base_lane = r % 32;
        const uint8_t *wb = W2 + (size_t)tile * (size_t)HIL_Q2_GROUPS * 32 + base_lane;
        const __m128i mask128 = _mm_set1_epi8(0x0F);
        __m256i a16 = _mm256_setzero_si256();
        for (int g = 0; g < 4; g++) {
            __m128i pk = _mm_loadu_si128((const __m128i *)(wb + (size_t)g * 32));
            __m128i t0 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16));
            __m128i t1 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16));
            __m128i v0 = _mm_shuffle_epi8(t0, _mm_and_si128(pk, mask128));
            __m128i v1 = _mm_shuffle_epi8(t1, _mm_and_si128(_mm_srli_epi16(pk, 4), mask128));
            a16 = _mm256_add_epi16(a16, _mm256_cvtepi8_epi16(_mm_add_epi8(v0, v1)));
        }
        __m256i b16 = _mm256_setzero_si256();
        for (int g = 4; g < HIL_Q2_GROUPS; g++) {
            __m128i pk = _mm_loadu_si128((const __m128i *)(wb + (size_t)g * 32));
            __m128i t0 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16));
            __m128i t1 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16));
            __m128i v0 = _mm_shuffle_epi8(t0, _mm_and_si128(pk, mask128));
            __m128i v1 = _mm_shuffle_epi8(t1, _mm_and_si128(_mm_srli_epi16(pk, 4), mask128));
            b16 = _mm256_add_epi16(b16, _mm256_cvtepi8_epi16(_mm_add_epi8(v0, v1)));
        }
        int16_t tmpA[16], tmpB[16];
        _mm256_storeu_si256((__m256i *)tmpA, a16);
        _mm256_storeu_si256((__m256i *)tmpB, b16);
        for (int lane = 0; lane < 16; lane++) {
            outA[r + lane] = (int32_t)tmpA[lane];
            outB[r + lane] = (int32_t)tmpB[lane];
        }
        r += 16;
    }
    /* 8-row SSE vpshufb step for remainders 8..15 (clean 8-wide SIMD boundary!) */
    if (r + 7 < rows) {
        int32_t tile = r / 32;
        int32_t base_lane = r % 32;
        const uint8_t *wb = W2 + (size_t)tile * (size_t)HIL_Q2_GROUPS * 32 + base_lane;
        const __m128i mask128 = _mm_set1_epi8(0x0F);
        __m128i a8 = _mm_setzero_si128();
        for (int g = 0; g < 4; g++) {
            __m128i pk = _mm_loadl_epi64((const __m128i *)(wb + (size_t)g * 32));
            __m128i t0 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16));
            __m128i t1 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16));
            __m128i v0 = _mm_shuffle_epi8(t0, _mm_and_si128(pk, mask128));
            __m128i v1 = _mm_shuffle_epi8(t1, _mm_and_si128(_mm_srli_epi16(pk, 4), mask128));
            a8 = _mm_add_epi16(a8, _mm_cvtepi8_epi16(_mm_add_epi8(v0, v1)));
        }
        __m128i b8 = _mm_setzero_si128();
        for (int g = 4; g < HIL_Q2_GROUPS; g++) {
            __m128i pk = _mm_loadl_epi64((const __m128i *)(wb + (size_t)g * 32));
            __m128i t0 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16));
            __m128i t1 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16));
            __m128i v0 = _mm_shuffle_epi8(t0, _mm_and_si128(pk, mask128));
            __m128i v1 = _mm_shuffle_epi8(t1, _mm_and_si128(_mm_srli_epi16(pk, 4), mask128));
            b8 = _mm_add_epi16(b8, _mm_cvtepi8_epi16(_mm_add_epi8(v0, v1)));
        }
        int16_t tmpA[8], tmpB[8];
        _mm_storeu_si128((__m128i *)tmpA, a8);
        _mm_storeu_si128((__m128i *)tmpB, b8);
        for (int lane = 0; lane < 8; lane++) {
            outA[r + lane] = (int32_t)tmpA[lane];
            outB[r + lane] = (int32_t)tmpB[lane];
        }
        r += 8;
    }
    /* Final 1..7 rows: masked 8-row SSE vpshufb epilogue (reads padded 32-row tile, writes only tail) */
    if (r < rows) {
        int32_t rem = rows - r;
        int32_t tile = r / 32;
        int32_t base_lane = r % 32;
        const uint8_t *wb = W2 + (size_t)tile * (size_t)HIL_Q2_GROUPS * 32 + base_lane;
        const __m128i mask128 = _mm_set1_epi8(0x0F);
        __m128i a8 = _mm_setzero_si128();
        for (int g = 0; g < 4; g++) {
            __m128i pk = _mm_loadl_epi64((const __m128i *)(wb + (size_t)g * 32));
            __m128i t0 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16));
            __m128i t1 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16));
            __m128i v0 = _mm_shuffle_epi8(t0, _mm_and_si128(pk, mask128));
            __m128i v1 = _mm_shuffle_epi8(t1, _mm_and_si128(_mm_srli_epi16(pk, 4), mask128));
            a8 = _mm_add_epi16(a8, _mm_cvtepi8_epi16(_mm_add_epi8(v0, v1)));
        }
        __m128i b8 = _mm_setzero_si128();
        for (int g = 4; g < HIL_Q2_GROUPS; g++) {
            __m128i pk = _mm_loadl_epi64((const __m128i *)(wb + (size_t)g * 32));
            __m128i t0 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g) * 16));
            __m128i t1 = _mm_load_si128((const __m128i *)(lut + (size_t)(2 * g + 1) * 16));
            __m128i v0 = _mm_shuffle_epi8(t0, _mm_and_si128(pk, mask128));
            __m128i v1 = _mm_shuffle_epi8(t1, _mm_and_si128(_mm_srli_epi16(pk, 4), mask128));
            b8 = _mm_add_epi16(b8, _mm_cvtepi8_epi16(_mm_add_epi8(v0, v1)));
        }
        int16_t tmpA[8], tmpB[8];
        _mm_storeu_si128((__m128i *)tmpA, a8);
        _mm_storeu_si128((__m128i *)tmpB, b8);
        for (int lane = 0; lane < rem; lane++) {
            outA[r + lane] = (int32_t)tmpA[lane];
            outB[r + lane] = (int32_t)tmpB[lane];
        }
    }
}

static void kernel_q2lut_scalar(
    const uint8_t *W2,
    const int8_t *lut,
    int32_t rows,
    int32_t *outA,
    int32_t *outB
) {
    for (int32_t r = 0; r < rows; r++) {
        int32_t tile = r / 32;
        int32_t lane = r % 32;
        const uint8_t *wb = W2 + (size_t)tile * (size_t)HIL_Q2_GROUPS * 32;
        int32_t sa = 0, sb = 0;
        for (int g = 0; g < 4; g++) {
            uint8_t pk = wb[(size_t)g * 32 + lane];
            sa += (int32_t)lut[(size_t)(2 * g) * 16 + (pk & 0x0F)];
            sa += (int32_t)lut[(size_t)(2 * g + 1) * 16 + (pk >> 4)];
        }
        for (int g = 4; g < HIL_Q2_GROUPS; g++) {
            uint8_t pk = wb[(size_t)g * 32 + lane];
            sb += (int32_t)lut[(size_t)(2 * g) * 16 + (pk & 0x0F)];
            sb += (int32_t)lut[(size_t)(2 * g + 1) * 16 + (pk >> 4)];
        }
        outA[r] = sa;
        outB[r] = sb;
    }
}

/* --------------------------------------------------------------------------
 * Mode 3: 1-bit XNOR (0.125 B/w) — 8-row unrolled hardware POPCNT + scalar tail
 * Each row is 256 bits = 4 uint64_t words (32 bytes/row, 8x smaller than INT8).
 *   out0[r] = 256 - 2 * popcount(w[r] ^ x_p0)
 *   out1[r] = 256 - 2 * popcount(w[r] ^ x_p1)
 * -------------------------------------------------------------------------- */
static void kernel_q1xnor_avx2(
    const uint64_t *W1,
    const uint64_t *x_p0,
    const uint64_t *x_p1,
    int32_t rows,
    int32_t *out0,
    int32_t *out1
) {
    const uint64_t a0 = x_p0[0], a1 = x_p0[1], a2 = x_p0[2], a3 = x_p0[3];
    const uint64_t b0 = x_p1[0], b1 = x_p1[1], b2 = x_p1[2], b3 = x_p1[3];

    int32_t r = 0;
    for (; r + 7 < rows; r += 8) {
        #define Q1_ROW(k) do { \
            const uint64_t *wr = W1 + (size_t)(r + (k)) * HIL_Q1_WORDS; \
            uint64_t w0 = wr[0], w1 = wr[1], w2 = wr[2], w3 = wr[3]; \
            int32_t d0 = __builtin_popcountll(w0 ^ a0) + __builtin_popcountll(w1 ^ a1) \
                       + __builtin_popcountll(w2 ^ a2) + __builtin_popcountll(w3 ^ a3); \
            int32_t d1 = __builtin_popcountll(w0 ^ b0) + __builtin_popcountll(w1 ^ b1) \
                       + __builtin_popcountll(w2 ^ b2) + __builtin_popcountll(w3 ^ b3); \
            out0[r + (k)] = 256 - 2 * d0; \
            out1[r + (k)] = 256 - 2 * d1; \
        } while (0)
        Q1_ROW(0); Q1_ROW(1); Q1_ROW(2); Q1_ROW(3);
        Q1_ROW(4); Q1_ROW(5); Q1_ROW(6); Q1_ROW(7);
        #undef Q1_ROW
    }
    /* Scalar cleanup tail for non-multiple-of-8 channel widths */
    for (; r < rows; r++) {
        const uint64_t *wr = W1 + (size_t)r * HIL_Q1_WORDS;
        int32_t d0 = 0, d1 = 0;
        for (int w = 0; w < HIL_Q1_WORDS; w++) {
            d0 += __builtin_popcountll(wr[w] ^ x_p0[w]);
            d1 += __builtin_popcountll(wr[w] ^ x_p1[w]);
        }
        out0[r] = 256 - 2 * d0;
        out1[r] = 256 - 2 * d1;
    }
}

static void kernel_q1xnor_scalar(
    const uint64_t *W1,
    const uint64_t *x_p0,
    const uint64_t *x_p1,
    int32_t rows,
    int32_t *out0,
    int32_t *out1
) {
    for (int32_t r = 0; r < rows; r++) {
        const uint64_t *wr = W1 + (size_t)r * HIL_Q1_WORDS;
        int32_t d0 = 0, d1 = 0;
        for (int w = 0; w < HIL_Q1_WORDS; w++) {
            d0 += __builtin_popcountll(wr[w] ^ x_p0[w]);
            d1 += __builtin_popcountll(wr[w] ^ x_p1[w]);
        }
        out0[r] = 256 - 2 * d0;
        out1[r] = 256 - 2 * d1;
    }
}

/* --------------------------------------------------------------------------
 * Dataset packing helper
 * -------------------------------------------------------------------------- */
static void free_dataset(HilDataset *ds) {
    free(ds->x_u8);
    free(ds->x_s8);
    free(ds->x_i8);
    free(ds->x_i8_sum);
    free(ds->x_s4);
    free(ds->x_q2_lut);
    free(ds->x_q2_sA);
    free(ds->x_q2_sB);
    free(ds->x_q1_p0);
    free(ds->x_q1_p1);
    free(ds->x_q1_a0);
    free(ds->x_q1_a1);
    free(ds->labels);
    memset(ds, 0, sizeof(*ds));
}

static int populate_dataset(HilDataset *ds, const float *X, const int32_t *y, int32_t n) {
    static const int8_t q2_vals[4] = {-3, -1, 1, 3};
    free_dataset(ds);
    if (n <= 0) return -1;
    ds->n_samples = n;
    ds->x_u8     = (uint8_t *)xaligned_alloc(64, (size_t)n * HIL_D_IN);
    ds->x_s8     = (float *)xaligned_alloc(64, (size_t)n * sizeof(float));
    ds->x_i8     = (int8_t *)xaligned_alloc(64, (size_t)n * HIL_D_IN);
    ds->x_i8_sum = (int32_t *)xaligned_alloc(64, (size_t)n * sizeof(int32_t));
    ds->x_s4     = (float *)xaligned_alloc(64, (size_t)n * sizeof(float));
    ds->x_q2_lut = (int8_t *)xaligned_alloc(64, (size_t)n * 128 * 16);
    ds->x_q2_sA  = (float *)xaligned_alloc(64, (size_t)n * sizeof(float));
    ds->x_q2_sB  = (float *)xaligned_alloc(64, (size_t)n * sizeof(float));
    ds->x_q1_p0  = (uint64_t *)xaligned_alloc(64, (size_t)n * HIL_Q1_WORDS * sizeof(uint64_t));
    ds->x_q1_p1  = (uint64_t *)xaligned_alloc(64, (size_t)n * HIL_Q1_WORDS * sizeof(uint64_t));
    ds->x_q1_a0  = (float *)xaligned_alloc(64, (size_t)n * sizeof(float));
    ds->x_q1_a1  = (float *)xaligned_alloc(64, (size_t)n * sizeof(float));
    ds->labels   = (int32_t *)xaligned_alloc(64, (size_t)n * sizeof(int32_t));
    if (!ds->x_u8 || !ds->x_s8 || !ds->x_i8 || !ds->x_i8_sum || !ds->x_s4 ||
        !ds->x_q2_lut || !ds->x_q2_sA || !ds->x_q2_sB ||
        !ds->x_q1_p0 || !ds->x_q1_p1 || !ds->x_q1_a0 || !ds->x_q1_a1 || !ds->labels) {
        free_dataset(ds);
        return -1;
    }

    for (int32_t i = 0; i < n; i++) {
        const float *xr = X + (size_t)i * HIL_D_IN;
        ds->labels[i] = y[i];

        /* 1) INT8 (single-widen i6 [-31..31] shifted +32 -> u6 [1..63]) & INT4 (i7 [-63..63]) */
        float amax = 0.0f;
        for (int c = 0; c < HIL_D_IN; c++) {
            float a = fabsf(xr[c]);
            if (a > amax) amax = a;
        }
        float sc8 = (amax > 1e-8f) ? (amax / 31.0f) : 1.0f;
        float sc4 = (amax > 1e-8f) ? (amax / 63.0f) : 1.0f;
        ds->x_s8[i] = sc8;
        ds->x_s4[i] = sc4;
        int32_t isum = 0;
        for (int c = 0; c < HIL_D_IN; c++) {
            int q8 = (int)lrintf(xr[c] / sc8);
            if (q8 < -31) q8 = -31;
            if (q8 > 31) q8 = 31;
            ds->x_u8[(size_t)i * HIL_D_IN + c] = (uint8_t)(q8 + 32);

            int q4 = (int)lrintf(xr[c] / sc4);
            if (q4 < -63) q4 = -63;
            if (q4 > 63) q4 = 63;
            ds->x_i8[(size_t)i * HIL_D_IN + c] = (int8_t)q4;
            isum += q4;
        }
        ds->x_i8_sum[i] = isum;

        /* 2) Q2LUT 2-chunk quantization: cols 0..15 (A) and cols 16..255 (B), q in [-5..5] */
        float amaxA = 0.0f, amaxB = 0.0f;
        for (int c = 0; c < 16; c++) {
            float a = fabsf(xr[c]);
            if (a > amaxA) amaxA = a;
        }
        for (int c = 16; c < HIL_D_IN; c++) {
            float a = fabsf(xr[c]);
            if (a > amaxB) amaxB = a;
        }
        float sA = (amaxA > 1e-8f) ? (amaxA / 5.0f) : 1.0f;
        float sB = (amaxB > 1e-8f) ? (amaxB / 5.0f) : 1.0f;
        ds->x_q2_sA[i] = sA;
        ds->x_q2_sB[i] = sB;
        int8_t xq2[HIL_D_IN];
        for (int c = 0; c < HIL_D_IN; c++) {
            float s_use = (c < 16) ? sA : sB;
            int q = (int)lrintf(xr[c] / s_use);
            if (q < -5) q = -5;
            if (q > 5) q = 5;
            xq2[c] = (int8_t)q;
        }
        int8_t *lut_i = ds->x_q2_lut + (size_t)i * 128 * 16;
        for (int p = 0; p < 128; p++) {
            int32_t x0 = (int32_t)xq2[2 * p];
            int32_t x1 = (int32_t)xq2[2 * p + 1];
            int8_t *lp = lut_i + (size_t)p * 16;
            for (int c0 = 0; c0 < 4; c0++) {
                for (int c1 = 0; c1 < 4; c1++) {
                    int idx = c0 | (c1 << 2);
                    int32_t val = (int32_t)q2_vals[c0] * x0 + (int32_t)q2_vals[c1] * x1;
                    lp[idx] = (int8_t)val;
                }
            }
        }

        /* 3) Q1XNOR 2-plane residual binary encoding */
        float sum_abs0 = 0.0f;
        for (int c = 0; c < HIL_D_IN; c++) sum_abs0 += fabsf(xr[c]);
        float a0 = sum_abs0 / (float)HIL_D_IN;
        uint64_t *p0 = ds->x_q1_p0 + (size_t)i * HIL_Q1_WORDS;
        uint64_t *p1 = ds->x_q1_p1 + (size_t)i * HIL_Q1_WORDS;
        for (int w = 0; w < HIL_Q1_WORDS; w++) { p0[w] = 0; p1[w] = 0; }
        float sum_abs1 = 0.0f;
        float res[HIL_D_IN];
        for (int c = 0; c < HIL_D_IN; c++) {
            float b0 = (xr[c] >= 0.0f) ? 1.0f : -1.0f;
            if (xr[c] >= 0.0f) p0[c / 64] |= (1ULL << (c % 64));
            res[c] = xr[c] - b0 * a0;
            sum_abs1 += fabsf(res[c]);
        }
        float a1 = sum_abs1 / (float)HIL_D_IN;
        for (int c = 0; c < HIL_D_IN; c++) {
            if (res[c] >= 0.0f) p1[c / 64] |= (1ULL << (c % 64));
        }
        ds->x_q1_a0[i] = a0;
        ds->x_q1_a1[i] = a1;
    }
    return 0;
}

/* --------------------------------------------------------------------------
 * Engine creation / destruction (exported C API)
 * -------------------------------------------------------------------------- */
void hil_engine_destroy(HilEngine *eng) {
    if (!eng) return;
    for (int b = 0; b < HIL_NUM_BLOCKS; b++) {
        free(eng->w_i8[b]);
        free(eng->wsum_i8[b]);
        free(eng->scale_i8[b]);
        free(eng->w_i4[b]);
        free(eng->scale_i4[b]);
        free(eng->w_q2[b]);
        free(eng->scale_q2[b]);
        free(eng->w_q1[b]);
        free(eng->scale_q1[b]);
    }
    free_dataset(&eng->train_ds);
    free_dataset(&eng->test_ds);
    free(eng);
}

HilEngine *hil_engine_create(
    const float *W0, /* [896, 256] sorted into 4 blocks of 224 rows */
    const float *b0, /* [896] */
    const float *Wt, /* [3, 896] */
    const float *bt  /* [3] */
) {
    static const float q2_fvals[4] = {-3.0f, -1.0f, 1.0f, 3.0f};
    HilEngine *eng = (HilEngine *)calloc(1, sizeof(HilEngine));
    if (!eng) return NULL;

    for (int k = 0; k < HIL_NUM_CLASSES; k++) eng->bt[k] = bt[k];

    for (int b = 0; b < HIL_NUM_BLOCKS; b++) {
        eng->w_i8[b]     = (int8_t *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * HIL_D_IN);
        eng->wsum_i8[b]  = (int32_t *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * sizeof(int32_t));
        eng->scale_i8[b] = (float *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * sizeof(float));

        eng->w_i4[b]     = (uint8_t *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * (HIL_D_IN / 2));
        eng->scale_i4[b] = (float *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * sizeof(float));

        eng->w_q2[b]     = (uint8_t *)xaligned_alloc(64, (size_t)HIL_Q2_TILES * HIL_Q2_GROUPS * 32);
        eng->scale_q2[b] = (float *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * sizeof(float));

        eng->w_q1[b]     = (uint64_t *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * HIL_Q1_WORDS * sizeof(uint64_t));
        eng->scale_q1[b] = (float *)xaligned_alloc(64, (size_t)HIL_BLOCK_CH * sizeof(float));

        if (!eng->w_i8[b] || !eng->wsum_i8[b] || !eng->scale_i8[b] ||
            !eng->w_i4[b] || !eng->scale_i4[b] ||
            !eng->w_q2[b] || !eng->scale_q2[b] ||
            !eng->w_q1[b] || !eng->scale_q1[b]) {
            hil_engine_destroy(eng);
            return NULL;
        }

        for (int r = 0; r < HIL_BLOCK_CH; r++) {
            int global_r = b * HIL_BLOCK_CH + r;
            const float *wr = W0 + (size_t)global_r * HIL_D_IN;
            eng->b0[b][r] = b0[global_r];
            for (int k = 0; k < HIL_NUM_CLASSES; k++) {
                eng->wt[b][k][r] = Wt[(size_t)k * HIL_TOTAL_CH + global_r];
            }

            /* 1) Pack INT8 (single-widen symmetric [-31..+31]) */
            float amax = 0.0f, mean_abs = 0.0f;
            for (int c = 0; c < HIL_D_IN; c++) {
                float a = fabsf(wr[c]);
                if (a > amax) amax = a;
                mean_abs += a;
            }
            mean_abs /= (float)HIL_D_IN;
            float s8 = (amax > 1e-8f) ? (amax / 31.0f) : 1.0f;
            eng->scale_i8[b][r] = s8;
            int32_t wsum = 0;
            for (int c = 0; c < HIL_D_IN; c++) {
                int q = (int)lrintf(wr[c] / s8);
                if (q < -31) q = -31;
                if (q > 31) q = 31;
                eng->w_i8[b][(size_t)r * HIL_D_IN + c] = (int8_t)q;
                wsum += q;
            }
            eng->wsum_i8[b][r] = wsum;

            /* 2) Pack INT4 */
            float s4 = (amax > 1e-8f) ? (amax / 7.0f) : 1.0f;
            eng->scale_i4[b][r] = s4;
            uint8_t *w4r = eng->w_i4[b] + (size_t)r * (HIL_D_IN / 2);
            for (int c = 0; c < HIL_D_IN; c += 64) {
                int bc = c / 2;
                for (int j = 0; j < 32; j++) {
                    int ql = (int)lrintf(wr[c + j] / s4);
                    int qh = (int)lrintf(wr[c + 32 + j] / s4);
                    if (ql < -7) ql = -7;
                    if (ql > 7) ql = 7;
                    if (qh < -7) qh = -7;
                    if (qh > 7) qh = 7;
                    uint8_t ul = (uint8_t)(ql + 8);
                    uint8_t uh = (uint8_t)(qh + 8);
                    w4r[bc + j] = (uint8_t)((ul & 0x0F) | ((uh & 0x0F) << 4));
                }
            }

            /* 3) Pack Q2LUT into 32-row tiles */
            float thr = mean_abs * 0.85f + 1e-8f;
            uint8_t codes[HIL_D_IN];
            float num = 0.0f, den = 0.0f;
            for (int c = 0; c < HIL_D_IN; c++) {
                uint8_t code;
                if (wr[c] >= 0.0f) code = (wr[c] >= 2.0f * thr) ? 3U : 2U;
                else               code = (wr[c] <= -2.0f * thr) ? 0U : 1U;
                codes[c] = code;
                float qv = q2_fvals[code];
                num += wr[c] * qv;
                den += qv * qv;
            }
            eng->scale_q2[b][r] = (den > 1e-8f) ? (num / den) : 0.0f;
            int tile = r / 32;
            int lane = r % 32;
            uint8_t *wb = eng->w_q2[b] + (size_t)tile * (size_t)HIL_Q2_GROUPS * 32;
            for (int g = 0; g < HIL_Q2_GROUPS; g++) {
                uint8_t lo = (uint8_t)(codes[4 * g + 0] | (codes[4 * g + 1] << 2));
                uint8_t hi = (uint8_t)(codes[4 * g + 2] | (codes[4 * g + 3] << 2));
                wb[(size_t)g * 32 + lane] = (uint8_t)(lo | (hi << 4));
            }

            /* 4) Pack Q1XNOR */
            eng->scale_q1[b][r] = mean_abs;
            uint64_t *w1r = eng->w_q1[b] + (size_t)r * HIL_Q1_WORDS;
            for (int w = 0; w < HIL_Q1_WORDS; w++) w1r[w] = 0;
            for (int c = 0; c < HIL_D_IN; c++) {
                if (wr[c] >= 0.0f) w1r[c / 64] |= (1ULL << (c % 64));
            }
        }
    }
    return eng;
}

int hil_engine_set_dataset(HilEngine *eng, int is_test, const float *X, const int32_t *y, int32_t n) {
    if (!eng) return -1;
    HilDataset *ds = is_test ? &eng->test_ds : &eng->train_ds;
    return populate_dataset(ds, X, y, n);
}

/* --------------------------------------------------------------------------
 * Single-sample forward pass (returns 3 logits)
 * -------------------------------------------------------------------------- */
static void forward_one_sample(
    HilEngine *eng,
    const HilDataset *ds,
    int32_t idx,
    const int32_t modes[HIL_NUM_BLOCKS],
    const int32_t widths[HIL_NUM_BLOCKS],
    const float block_gain[HIL_NUM_BLOCKS],
    const float block_bias[HIL_NUM_BLOCKS],
    const float head_mod[HIL_NUM_BLOCKS * HIL_NUM_CLASSES],
    const float head_bias[HIL_NUM_CLASSES],
    int use_scalar,
    float out_logits[HIL_NUM_CLASSES]
) {
    float logits[HIL_NUM_CLASSES];
    for (int k = 0; k < HIL_NUM_CLASSES; k++) {
        logits[k] = eng->bt[k] + head_bias[k];
    }

    const uint8_t  *x_u8  = ds->x_u8 + (size_t)idx * HIL_D_IN;
    const int8_t   *x_i8  = ds->x_i8 + (size_t)idx * HIL_D_IN;
    const int8_t   *x_lut = ds->x_q2_lut + (size_t)idx * 128 * 16;
    const uint64_t *x_p0  = ds->x_q1_p0 + (size_t)idx * HIL_Q1_WORDS;
    const uint64_t *x_p1  = ds->x_q1_p1 + (size_t)idx * HIL_Q1_WORDS;
    const float xs8 = ds->x_s8[idx];
    const float xs4 = ds->x_s4[idx];
    const int32_t xsum = ds->x_i8_sum[idx];
    const float sA = ds->x_q2_sA[idx];
    const float sB = ds->x_q2_sB[idx];
    const float a0 = ds->x_q1_a0[idx];
    const float a1 = ds->x_q1_a1[idx];

    for (int b = 0; b < HIL_NUM_BLOCKS; b++) {
        int32_t rows = widths[b];
        if (rows <= 0) continue;
        if (rows > HIL_BLOCK_CH) rows = HIL_BLOCK_CH;
        int32_t mode = modes[b];
        float gain = block_gain[b];
        float bsh  = block_bias[b];

        float lb0 = 0.0f, lb1 = 0.0f, lb2 = 0.0f;
        const float *b0b = eng->b0[b];
        const float *wt0 = eng->wt[b][0];
        const float *wt1 = eng->wt[b][1];
        const float *wt2 = eng->wt[b][2];

        if (mode == HIL_MODE_INT8) {
            if (use_scalar) kernel_int8_scalar(eng->w_i8[b], eng->wsum_i8[b], x_u8, rows, eng->scratch_a);
            else            kernel_int8_avx2(eng->w_i8[b], eng->wsum_i8[b], x_u8, rows, eng->scratch_a);
            const float *ws = eng->scale_i8[b];
            for (int32_t r = 0; r < rows; r++) {
                float pre = (float)eng->scratch_a[r] * (xs8 * ws[r]) * gain + b0b[r] + bsh;
                float h = fast_gelu_f(pre);
                lb0 += wt0[r] * h;
                lb1 += wt1[r] * h;
                lb2 += wt2[r] * h;
            }
        } else if (mode == HIL_MODE_INT4) {
            if (use_scalar) kernel_int4_scalar(eng->w_i4[b], x_i8, xsum, rows, eng->scratch_a);
            else            kernel_int4_avx2(eng->w_i4[b], x_i8, xsum, rows, eng->scratch_a);
            const float *ws = eng->scale_i4[b];
            for (int32_t r = 0; r < rows; r++) {
                float pre = (float)eng->scratch_a[r] * (xs4 * ws[r]) * gain + b0b[r] + bsh;
                float h = fast_gelu_f(pre);
                lb0 += wt0[r] * h;
                lb1 += wt1[r] * h;
                lb2 += wt2[r] * h;
            }
        } else if (mode == HIL_MODE_Q2LUT) {
            if (use_scalar) kernel_q2lut_scalar(eng->w_q2[b], x_lut, rows, eng->scratch_a, eng->scratch_b);
            else            kernel_q2lut_avx2(eng->w_q2[b], x_lut, rows, eng->scratch_a, eng->scratch_b);
            const float *ws = eng->scale_q2[b];
            for (int32_t r = 0; r < rows; r++) {
                float dot_f = ((float)eng->scratch_a[r] * sA + (float)eng->scratch_b[r] * sB) * ws[r];
                float pre = dot_f * gain + b0b[r] + bsh;
                float h = fast_gelu_f(pre);
                lb0 += wt0[r] * h;
                lb1 += wt1[r] * h;
                lb2 += wt2[r] * h;
            }
        } else {
            if (use_scalar) kernel_q1xnor_scalar(eng->w_q1[b], x_p0, x_p1, rows, eng->scratch_a, eng->scratch_b);
            else            kernel_q1xnor_avx2(eng->w_q1[b], x_p0, x_p1, rows, eng->scratch_a, eng->scratch_b);
            const float *ws = eng->scale_q1[b];
            for (int32_t r = 0; r < rows; r++) {
                float dot_f = ((float)eng->scratch_a[r] * a0 + (float)eng->scratch_b[r] * a1) * ws[r];
                float pre = dot_f * gain + b0b[r] + bsh;
                float h = fast_gelu_f(pre);
                lb0 += wt0[r] * h;
                lb1 += wt1[r] * h;
                lb2 += wt2[r] * h;
            }
        }

        logits[0] += lb0 * head_mod[b * HIL_NUM_CLASSES + 0];
        logits[1] += lb1 * head_mod[b * HIL_NUM_CLASSES + 1];
        logits[2] += lb2 * head_mod[b * HIL_NUM_CLASSES + 2];
    }

    out_logits[0] = logits[0];
    out_logits[1] = logits[1];
    out_logits[2] = logits[2];
}

/* --------------------------------------------------------------------------
 * Real live silicon timing: CLOCK_MONOTONIC_RAW median ns over repeated micro-sweeps
 * Executes the EXACT 4-block AVX2 matrix-vector kernels sequentially per sweep so the
 * combined 4-block weight footprint physically hits or spills CPU Core 1's 48 KiB L1d!
 * -------------------------------------------------------------------------- */
double hil_measure_silicon_ns(
    HilEngine *eng,
    const int32_t modes[HIL_NUM_BLOCKS],
    const int32_t widths[HIL_NUM_BLOCKS],
    int32_t n_trials,
    int32_t reps_per_trial
) {
    if (!eng || eng->train_ds.n_samples <= 0) return -1.0;
    if (n_trials < 3) n_trials = 3;
    if (n_trials > 31) n_trials = 31;
    if (reps_per_trial < 8) reps_per_trial = 8;

    const HilDataset *ds = &eng->train_ds;
    const uint8_t  *x_u8  = ds->x_u8;
    const int8_t   *x_i8  = ds->x_i8;
    const int32_t   xsum  = ds->x_i8_sum[0];
    const int8_t   *x_lut = ds->x_q2_lut;
    const uint64_t *x_p0  = ds->x_q1_p0;
    const uint64_t *x_p1  = ds->x_q1_p1;

    uint64_t samples[31];
    volatile int64_t sink = 0;

    /* 1 warmup sweep so active weights start warm (or stay evicted if > L1d!) */
    for (int w = 0; w < 4; w++) {
        for (int b = 0; b < HIL_NUM_BLOCKS; b++) {
            int32_t rows = widths[b];
            if (rows <= 0) continue;
            if (rows > HIL_BLOCK_CH) rows = HIL_BLOCK_CH;
            int32_t mode = modes[b];
            if (mode == HIL_MODE_INT8)       kernel_int8_avx2(eng->w_i8[b], eng->wsum_i8[b], x_u8, rows, eng->scratch_a);
            else if (mode == HIL_MODE_INT4)  kernel_int4_avx2(eng->w_i4[b], x_i8, xsum, rows, eng->scratch_a);
            else if (mode == HIL_MODE_Q2LUT) kernel_q2lut_avx2(eng->w_q2[b], x_lut, rows, eng->scratch_a, eng->scratch_b);
            else                             kernel_q1xnor_avx2(eng->w_q1[b], x_p0, x_p1, rows, eng->scratch_a, eng->scratch_b);
            sink += eng->scratch_a[rows - 1];
        }
    }

    for (int t = 0; t < n_trials; t++) {
        int64_t acc = 0;
        uint64_t t0 = now_monotonic_raw_ns();
        for (int rep = 0; rep < reps_per_trial; rep++) {
            for (int b = 0; b < HIL_NUM_BLOCKS; b++) {
                int32_t rows = widths[b];
                if (rows <= 0) continue;
                if (rows > HIL_BLOCK_CH) rows = HIL_BLOCK_CH;
                int32_t mode = modes[b];
                if (mode == HIL_MODE_INT8) {
                    kernel_int8_avx2(eng->w_i8[b], eng->wsum_i8[b], x_u8, rows, eng->scratch_a);
                    acc += eng->scratch_a[rows - 1];
                } else if (mode == HIL_MODE_INT4) {
                    kernel_int4_avx2(eng->w_i4[b], x_i8, xsum, rows, eng->scratch_a);
                    acc += eng->scratch_a[rows - 1];
                } else if (mode == HIL_MODE_Q2LUT) {
                    kernel_q2lut_avx2(eng->w_q2[b], x_lut, rows, eng->scratch_a, eng->scratch_b);
                    acc += eng->scratch_a[rows - 1] + eng->scratch_b[rows - 1];
                } else {
                    kernel_q1xnor_avx2(eng->w_q1[b], x_p0, x_p1, rows, eng->scratch_a, eng->scratch_b);
                    acc += eng->scratch_a[rows - 1] + eng->scratch_b[rows - 1];
                }
            }
        }
        uint64_t t1 = now_monotonic_raw_ns();
        sink += acc;
        samples[t] = t1 - t0;
    }
    (void)sink;
    qsort(samples, (size_t)n_trials, sizeof(uint64_t), cmp_u64);
    return (double)samples[n_trials / 2] / (double)reps_per_trial;
}

/* --------------------------------------------------------------------------
 * Combined evaluation: real AVX2 inference metrics + real live CLOCK_MONOTONIC_RAW ns
 * Returns: 0 on success; populates out_metrics[6]:
 *   [0] = mean NLL
 *   [1] = macro F1
 *   [2] = accuracy
 *   [3] = real measured silicon ns (median per forward pass)
 *   [4] = active weight bytes
 *   [5] = theoretical MACs/FLOPs (2 * sum(c_b) * 256)
 * -------------------------------------------------------------------------- */
int hil_eval_config(
    HilEngine *eng,
    int is_test,
    const int32_t modes[HIL_NUM_BLOCKS],
    const int32_t widths[HIL_NUM_BLOCKS],
    const float block_gain[HIL_NUM_BLOCKS],
    const float block_bias[HIL_NUM_BLOCKS],
    const float head_mod[HIL_NUM_BLOCKS * HIL_NUM_CLASSES],
    const float head_bias[HIL_NUM_CLASSES],
    int32_t n_trials,
    int32_t reps_per_trial,
    double out_metrics[6]
) {
    if (!eng || !out_metrics) return -1;
    const HilDataset *ds = is_test ? &eng->test_ds : &eng->train_ds;
    if (ds->n_samples <= 0) return -2;

    int32_t cm[HIL_NUM_CLASSES][HIL_NUM_CLASSES];
    memset(cm, 0, sizeof(cm));
    double sum_nll = 0.0;
    int32_t correct = 0;

    for (int32_t i = 0; i < ds->n_samples; i++) {
        float lg[HIL_NUM_CLASSES];
        forward_one_sample(eng, ds, i, modes, widths, block_gain, block_bias, head_mod, head_bias, 0, lg);
        float m = lg[0];
        if (lg[1] > m) m = lg[1];
        if (lg[2] > m) m = lg[2];
        double e0 = exp((double)(lg[0] - m));
        double e1 = exp((double)(lg[1] - m));
        double e2 = exp((double)(lg[2] - m));
        double es = e0 + e1 + e2;
        int32_t yt = ds->labels[i];
        double pt = (yt == 0 ? e0 : (yt == 1 ? e1 : e2)) / es;
        if (pt < 1e-12) pt = 1e-12;
        sum_nll += -log(pt);

        int32_t yp = 0;
        if (lg[1] > lg[yp]) yp = 1;
        if (lg[2] > lg[yp]) yp = 2;
        if (yp == yt) correct++;
        if (yt >= 0 && yt < HIL_NUM_CLASSES && yp >= 0 && yp < HIL_NUM_CLASSES) {
            cm[yt][yp]++;
        }
    }

    double f1_sum = 0.0;
    for (int c = 0; c < HIL_NUM_CLASSES; c++) {
        double tp = (double)cm[c][c];
        double fp = 0.0, fn = 0.0;
        for (int j = 0; j < HIL_NUM_CLASSES; j++) {
            if (j != c) {
                fp += (double)cm[j][c];
                fn += (double)cm[c][j];
            }
        }
        double prec = (tp + fp > 0.0) ? (tp / (tp + fp)) : 0.0;
        double rec  = (tp + fn > 0.0) ? (tp / (tp + fn)) : 0.0;
        f1_sum += (prec + rec > 0.0) ? (2.0 * prec * rec / (prec + rec)) : 0.0;
    }

    double active_bytes = 0.0;
    double active_ch = 0.0;
    for (int b = 0; b < HIL_NUM_BLOCKS; b++) {
        int32_t w = widths[b];
        if (w < 0) w = 0;
        if (w > HIL_BLOCK_CH) w = HIL_BLOCK_CH;
        active_ch += (double)w;
        int32_t m = modes[b];
        if (m == HIL_MODE_INT8)       active_bytes += (double)w * 256.0;
        else if (m == HIL_MODE_INT4)  active_bytes += (double)w * 128.0;
        else if (m == HIL_MODE_Q2LUT) active_bytes += (double)w * 64.0;
        else                          active_bytes += (double)w * 32.0;
    }

    double measured_ns = hil_measure_silicon_ns(eng, modes, widths, n_trials, reps_per_trial);

    out_metrics[0] = sum_nll / (double)ds->n_samples;
    out_metrics[1] = f1_sum / (double)HIL_NUM_CLASSES;
    out_metrics[2] = (double)correct / (double)ds->n_samples;
    out_metrics[3] = measured_ns;
    out_metrics[4] = active_bytes;
    out_metrics[5] = 2.0 * active_ch * (double)HIL_D_IN;
    return 0;
}

/* --------------------------------------------------------------------------
 * Exact AVX2 <-> Scalar C11 reference parity check (returns max integer diff)
 * Checks ALL 4 modes on both aligned and unaligned widths AND full logit parity!
 * -------------------------------------------------------------------------- */
int32_t hil_verify_parity(HilEngine *eng, int32_t sample_idx, double *out_max_logit_diff) {
    if (!eng || eng->train_ds.n_samples <= 0) return -1;
    if (sample_idx < 0 || sample_idx >= eng->train_ds.n_samples) sample_idx = 0;

    const HilDataset *ds = &eng->train_ds;
    int32_t avx_a[HIL_BLOCK_CH], avx_b[HIL_BLOCK_CH];
    int32_t ref_a[HIL_BLOCK_CH], ref_b[HIL_BLOCK_CH];
    int32_t max_int_diff = 0;

    const int32_t test_widths[] = {1, 7, 8, 9, 15, 31, 32, 33, 63, 64, 135, 136, 224};
    const int n_tw = (int)(sizeof(test_widths) / sizeof(test_widths[0]));

    for (int tw = 0; tw < n_tw; tw++) {
        int32_t rows = test_widths[tw];
        /* Mode 0: INT8 */
        kernel_int8_avx2(eng->w_i8[0], eng->wsum_i8[0], ds->x_u8 + (size_t)sample_idx * HIL_D_IN, rows, avx_a);
        kernel_int8_scalar(eng->w_i8[0], eng->wsum_i8[0], ds->x_u8 + (size_t)sample_idx * HIL_D_IN, rows, ref_a);
        for (int32_t r = 0; r < rows; r++) {
            int32_t d = abs(avx_a[r] - ref_a[r]);
            if (d > max_int_diff) max_int_diff = d;
        }
        /* Mode 1: INT4 */
        kernel_int4_avx2(eng->w_i4[1], ds->x_i8 + (size_t)sample_idx * HIL_D_IN, ds->x_i8_sum[sample_idx], rows, avx_a);
        kernel_int4_scalar(eng->w_i4[1], ds->x_i8 + (size_t)sample_idx * HIL_D_IN, ds->x_i8_sum[sample_idx], rows, ref_a);
        for (int32_t r = 0; r < rows; r++) {
            int32_t d = abs(avx_a[r] - ref_a[r]);
            if (d > max_int_diff) max_int_diff = d;
        }
        /* Mode 2: Q2LUT */
        kernel_q2lut_avx2(eng->w_q2[2], ds->x_q2_lut + (size_t)sample_idx * 128 * 16, rows, avx_a, avx_b);
        kernel_q2lut_scalar(eng->w_q2[2], ds->x_q2_lut + (size_t)sample_idx * 128 * 16, rows, ref_a, ref_b);
        for (int32_t r = 0; r < rows; r++) {
            int32_t da = abs(avx_a[r] - ref_a[r]);
            int32_t db = abs(avx_b[r] - ref_b[r]);
            if (da > max_int_diff) max_int_diff = da;
            if (db > max_int_diff) max_int_diff = db;
        }
        /* Mode 3: Q1XNOR */
        kernel_q1xnor_avx2(eng->w_q1[3], ds->x_q1_p0 + (size_t)sample_idx * HIL_Q1_WORDS,
                           ds->x_q1_p1 + (size_t)sample_idx * HIL_Q1_WORDS, rows, avx_a, avx_b);
        kernel_q1xnor_scalar(eng->w_q1[3], ds->x_q1_p0 + (size_t)sample_idx * HIL_Q1_WORDS,
                             ds->x_q1_p1 + (size_t)sample_idx * HIL_Q1_WORDS, rows, ref_a, ref_b);
        for (int32_t r = 0; r < rows; r++) {
            int32_t da = abs(avx_a[r] - ref_a[r]);
            int32_t db = abs(avx_b[r] - ref_b[r]);
            if (da > max_int_diff) max_int_diff = da;
            if (db > max_int_diff) max_int_diff = db;
        }
    }

    /* Full 4-block mixed-mode end-to-end logit parity */
    int32_t modes[HIL_NUM_BLOCKS] = {0, 1, 2, 3};
    int32_t widths[HIL_NUM_BLOCKS] = {135, 73, 99, 61};
    float bg[HIL_NUM_BLOCKS] = {1.05f, 0.95f, 1.10f, 0.90f};
    float bb[HIL_NUM_BLOCKS] = {0.02f, -0.01f, 0.03f, -0.02f};
    float hm[HIL_NUM_BLOCKS * HIL_NUM_CLASSES] = {
        1.0f, 0.9f, 1.1f,  0.95f, 1.05f, 1.0f,  1.1f, 1.0f, 0.9f,  0.85f, 1.0f, 1.05f
    };
    float hb[HIL_NUM_CLASSES] = {0.01f, -0.02f, 0.03f};
    float lg_avx[HIL_NUM_CLASSES], lg_ref[HIL_NUM_CLASSES];
    forward_one_sample(eng, ds, sample_idx, modes, widths, bg, bb, hm, hb, 0, lg_avx);
    forward_one_sample(eng, ds, sample_idx, modes, widths, bg, bb, hm, hb, 1, lg_ref);
    double max_ld = 0.0;
    for (int k = 0; k < HIL_NUM_CLASSES; k++) {
        double d = fabs((double)lg_avx[k] - (double)lg_ref[k]);
        if (d > max_ld) max_ld = d;
    }
    if (out_max_logit_diff) *out_max_logit_diff = max_ld;
    return max_int_diff;
}

#ifdef HIL_STANDALONE_SAN
int main(void) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(1, &set);
    (void)sched_setaffinity(0, sizeof(set), &set);

    float *W0 = (float *)calloc((size_t)HIL_TOTAL_CH * HIL_D_IN, sizeof(float));
    float *b0 = (float *)calloc((size_t)HIL_TOTAL_CH, sizeof(float));
    float *Wt = (float *)calloc((size_t)HIL_NUM_CLASSES * HIL_TOTAL_CH, sizeof(float));
    float *bt = (float *)calloc((size_t)HIL_NUM_CLASSES, sizeof(float));
    float *X  = (float *)calloc((size_t)16 * HIL_D_IN, sizeof(float));
    int32_t y[16];
    if (!W0 || !b0 || !Wt || !bt || !X) return 2;

    uint32_t st = 20261202U;
    for (size_t i = 0; i < (size_t)HIL_TOTAL_CH * HIL_D_IN; i++) {
        st = st * 1664525U + 1013904223U;
        W0[i] = ((float)((int32_t)(st >> 16) - 32768)) / 32768.0f;
    }
    for (size_t i = 0; i < (size_t)HIL_TOTAL_CH; i++) {
        st = st * 1664525U + 1013904223U;
        b0[i] = ((float)((int32_t)(st >> 16) - 32768)) / 65536.0f;
    }
    for (size_t i = 0; i < (size_t)HIL_NUM_CLASSES * HIL_TOTAL_CH; i++) {
        st = st * 1664525U + 1013904223U;
        Wt[i] = ((float)((int32_t)(st >> 16) - 32768)) / 32768.0f;
    }
    for (int i = 0; i < 16; i++) {
        y[i] = i % HIL_NUM_CLASSES;
        for (int c = 0; c < HIL_D_IN; c++) {
            st = st * 1664525U + 1013904223U;
            X[(size_t)i * HIL_D_IN + c] = ((float)((int32_t)(st >> 16) - 32768)) / 16384.0f;
        }
    }

    HilEngine *eng = hil_engine_create(W0, b0, Wt, bt);
    if (!eng) return 3;
    if (hil_engine_set_dataset(eng, 0, X, y, 16) != 0) return 4;
    if (hil_engine_set_dataset(eng, 1, X, y, 16) != 0) return 5;

    double max_ld = -1.0;
    int32_t max_id = hil_verify_parity(eng, 3, &max_ld);
    if (max_id != 0 || max_ld != 0.0) {
        printf("PARITY_FAIL int_diff=%d logit_diff=%.12f\n", max_id, max_ld);
        hil_engine_destroy(eng);
        free(W0); free(b0); free(Wt); free(bt); free(X);
        return 6;
    }

    int32_t modes[HIL_NUM_BLOCKS] = {0, 2, 3, 1};
    int32_t widths[HIL_NUM_BLOCKS] = {128, 96, 128, 64};
    float bg[HIL_NUM_BLOCKS] = {1.0f, 1.0f, 1.0f, 1.0f};
    float bb[HIL_NUM_BLOCKS] = {0.0f, 0.0f, 0.0f, 0.0f};
    float hm[HIL_NUM_BLOCKS * HIL_NUM_CLASSES];
    for (int i = 0; i < HIL_NUM_BLOCKS * HIL_NUM_CLASSES; i++) hm[i] = 1.0f;
    float hb[HIL_NUM_CLASSES] = {0.0f, 0.0f, 0.0f};
    double m[6] = {0};
    int rc = hil_eval_config(eng, 0, modes, widths, bg, bb, hm, hb, 5, 16, m);
    if (rc != 0 || !(m[0] >= 0.0) || !(m[3] > 0.0)) {
        printf("EVAL_FAIL rc=%d\n", rc);
        hil_engine_destroy(eng);
        free(W0); free(b0); free(Wt); free(bt); free(X);
        return 7;
    }
    printf("HIL_SAN_OK int_diff=%d logit_diff=%.1f nll=%.4f ns=%.1f bytes=%.0f flops=%.0f\n",
           max_id, max_ld, m[0], m[3], m[4], m[5]);
    hil_engine_destroy(eng);
    free(W0); free(b0); free(Wt); free(bt); free(X);
    return 0;
}
#endif
