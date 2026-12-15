#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

#define E8_NCODES 65536u
#define E8_DIMS_PER_CODE 8u
#define E8_COLS_MAX ((size_t)1 << 20)

static uint8_t e8_lut[E8_NCODES][E8_DIMS_PER_CODE];
static int e8_lut_ready;

static inline void e8_decode_bits(uint16_t code, int8_t *out)
{
    const int c = code >> 15;
    const int bias = c ? 3 : 2;
    unsigned sum = 0;
    for (unsigned i = 0; i < 7; i++) {
        const unsigned a = (code >> (2u * i)) & 3u;
        sum += a;
        out[i] = (int8_t)(2*(int)a - bias);
    }
    const unsigned a7 = 2u * ((code >> 14) & 1u) + (sum & 1u);
    out[7] = (int8_t)(2*(int)a7 - bias);
}

void e8_init(void)
{
    /* Initialize once before sharing the LUT across workers. */
    if (e8_lut_ready)
        return;
    for (unsigned code = 0; code < E8_NCODES; code++) {
        int8_t decoded[E8_DIMS_PER_CODE];
        e8_decode_bits((uint16_t)code, decoded);
        for (unsigned j = 0; j < E8_DIMS_PER_CODE; j++)
            e8_lut[code][j] = (uint8_t)(decoded[j] + 4);
    }
    e8_lut_ready = 1;
}

void e8_decode(uint16_t code, int8_t *out)
{
    if (out == NULL)
        return;
    e8_decode_bits(code, out);
}

static inline int32_t e8_sum_x(const int8_t *x, size_t cols)
{
    int32_t sum = 0;
    for (size_t i = 0; i < cols; i++)
        sum += x[i];
    return sum;
}

static int32_t e8_dot_scalar(const uint16_t *codes, const int8_t *x,
                             size_t cols, int32_t sum_x)
{
    const size_t ncodes = cols / E8_DIMS_PER_CODE;
    int32_t acc = 0;
    for (size_t i = 0; i < ncodes; i++) {
        const uint8_t *w = e8_lut[codes[i]];
        const int8_t *xb = x + i * E8_DIMS_PER_CODE;
        for (unsigned j = 0; j < E8_DIMS_PER_CODE; j++)
            acc += (int32_t)w[j] * (int32_t)xb[j];
    }
    return acc - 4 * sum_x;
}

#if defined(__AVX2__)
static inline uint64_t e8_load64(const void *p)
{
    uint64_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline int32_t e8_hsum256_epi32(__m256i v)
{
    const __m128i lo = _mm256_castsi256_si128(v);
    const __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s = _mm_add_epi32(lo, hi);
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, 0x4e));
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, 0xb1));
    return _mm_cvtsi128_si32(s);
}

static inline __m256i e8_load4_weights(const uint16_t *codes)
{
    const uint64_t w0 = e8_load64(e8_lut[codes[0]]);
    const uint64_t w1 = e8_load64(e8_lut[codes[1]]);
    const uint64_t w2 = e8_load64(e8_lut[codes[2]]);
    const uint64_t w3 = e8_load64(e8_lut[codes[3]]);
    return _mm256_set_epi64x((long long)w3, (long long)w2,
                             (long long)w1, (long long)w0);
}

static inline int32_t e8_tail_biased(const uint16_t *codes, const int8_t *x,
                                     size_t first, size_t ncodes)
{
    int32_t acc = 0;
    for (size_t i = first; i < ncodes; i++) {
        const uint8_t *w = e8_lut[codes[i]];
        const int8_t *xb = x + i * E8_DIMS_PER_CODE;
        for (unsigned j = 0; j < E8_DIMS_PER_CODE; j++)
            acc += (int32_t)w[j] * (int32_t)xb[j];
    }
    return acc;
}

static int32_t e8_dot_avx2(const uint16_t *codes, const int8_t *x,
                           size_t cols, int32_t sum_x)
{
    const size_t ncodes = cols / E8_DIMS_PER_CODE;
    const __m256i ones = _mm256_set1_epi16(1);
    __m256i vacc = _mm256_setzero_si256();
    size_t i = 0;
    for (; i + 4 <= ncodes; i += 4) {
        const __m256i w = e8_load4_weights(codes + i);
        const __m256i xv = _mm256_loadu_si256((const __m256i *)(x + i * E8_DIMS_PER_CODE));
        const __m256i pairs = _mm256_maddubs_epi16(w, xv);
        vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(pairs, ones));
    }
    int32_t acc = e8_hsum256_epi32(vacc);
    acc += e8_tail_biased(codes, x, i, ncodes);
    return acc - 4 * sum_x;
}

#if (defined(__AVX512VNNI__) && defined(__AVX512VL__)) || defined(__AVXVNNI__)
#define E8_HAVE_VNNI 1
static int32_t e8_dot_vnni(const uint16_t *codes, const int8_t *x,
                           size_t cols, int32_t sum_x)
{
    const size_t ncodes = cols / E8_DIMS_PER_CODE;
    __m256i vacc = _mm256_setzero_si256();
    size_t i = 0;
    for (; i + 4 <= ncodes; i += 4) {
        const __m256i w = e8_load4_weights(codes + i);
        const __m256i xv = _mm256_loadu_si256((const __m256i *)(x + i * E8_DIMS_PER_CODE));
#if defined(__AVX512VNNI__) && defined(__AVX512VL__)
        vacc = _mm256_dpbusd_epi32(vacc, w, xv);
#else
        vacc = _mm256_dpbusd_avx_epi32(vacc, w, xv);
#endif
    }
    int32_t acc = e8_hsum256_epi32(vacc);
    acc += e8_tail_biased(codes, x, i, ncodes);
    return acc - 4 * sum_x;
}
#endif
#endif

static inline int32_t e8_dot(const uint16_t *codes, const int8_t *x,
                             size_t cols, int32_t sum_x)
{
#if defined(E8_SCALAR)
    return e8_dot_scalar(codes, x, cols, sum_x);
#elif defined(E8_HAVE_VNNI)
    return e8_dot_vnni(codes, x, cols, sum_x);
#elif defined(__AVX2__)
    return e8_dot_avx2(codes, x, cols, sum_x);
#else
    return e8_dot_scalar(codes, x, cols, sum_x);
#endif
}

int e8_gemv(const uint16_t *codes, const int8_t *x, const float *row_scale,
            float xscale, float *y, size_t rows, size_t cols)
{
    if (codes == NULL || x == NULL || row_scale == NULL || y == NULL)
        return 0;
    if (rows == 0 || cols == 0 || (cols % E8_DIMS_PER_CODE) != 0)
        return 0;
    if (cols > E8_COLS_MAX)
        return 0;
    if (rows > SIZE_MAX / cols)
        return 0;

    const size_t elements = rows * cols;
    const size_t ncodes = elements / E8_DIMS_PER_CODE;
    if (ncodes > SIZE_MAX / sizeof(uint16_t))
        return 0;
    if (rows > SIZE_MAX / sizeof(float))
        return 0;
    if (cols > SIZE_MAX / sizeof(int8_t))
        return 0;

    if (!e8_lut_ready)
        e8_init();

    const int32_t sum_x = e8_sum_x(x, cols);
    const size_t stride = cols / E8_DIMS_PER_CODE;
    for (size_t r = 0; r < rows; r++) {
        const int32_t dot = e8_dot(codes + r * stride, x, cols, sum_x);
        y[r] = (float)dot * (0.5f * row_scale[r]) * xscale;
    }
    return 1;
}

#ifdef E8_TEST_MAIN
#include <stdio.h>
#include <stdlib.h>

#define E8_CHECK(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "e8 selftest fail %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        exit(1); \
    } \
} while (0)

static void ref_decode(uint16_t code, int8_t *out)
{
    const int c = code >> 15;
    const int sub = c ? 3 : 2;
    unsigned parity = 0;
    for (unsigned i = 0; i < 7; i++) {
        const unsigned a = (code >> (2u * i)) & 3u;
        parity += a;
        out[i] = (int8_t)(2 * (int)a - sub);
    }
    const unsigned a7 = 2u * ((code >> 14) & 1u) + (parity & 1u);
    out[7] = (int8_t)(2 * (int)a7 - sub);
}

static int32_t ref_dot(const uint16_t *codes, const int8_t *x, size_t cols)
{
    int32_t acc = 0;
    for (size_t i = 0; i < cols / 8; i++) {
        int8_t q[8];
        ref_decode(codes[i], q);
        for (unsigned j = 0; j < 8; j++)
            acc += (int32_t)q[j] * (int32_t)x[i * 8 + j];
    }
    return acc;
}

static void test_book(void)
{
    static const uint16_t known[] = {0u, 32768u, 65535u};
    static const int8_t known_value[] = {-2, -3, 3};
    int8_t q[8];

    e8_init();
    for (unsigned k = 0; k < 3; k++) {
        e8_decode(known[k], q);
        for (unsigned j = 0; j < 8; j++)
            E8_CHECK(q[j] == known_value[k]);
    }

    for (unsigned code = 0; code < 65536u; code++) {
        const int c = code >> 15;
        int sum_q2 = 0;
        e8_decode((uint16_t)code, q);
        for (unsigned j = 0; j < 8; j++) {
            if (c) {
                E8_CHECK(q[j] >= -3 && q[j] <= 3 && (q[j] & 1) != 0);
            } else {
                E8_CHECK(q[j] >= -2 && q[j] <= 4 && (q[j] & 1) == 0);
            }
            E8_CHECK(e8_lut[code][j] == (uint8_t)(q[j] + 4));
            sum_q2 += q[j];
        }
        E8_CHECK((sum_q2 & 3) == 0);
    }
}

static void test_dots(void)
{
    enum { MAX_ROWS = 7, MAX_COLS = 1024, MAX_CODES = MAX_ROWS * MAX_COLS / 8 };
    static uint16_t codes[MAX_CODES];
    static int8_t x[MAX_COLS];
    static float scales[MAX_ROWS];
    static float y[MAX_ROWS];
    static const size_t col_cases[] = {8, 16, 24, 32, 40, 72, 128, 1024};
    static const float xscales[] = {1.0f, 0.5f, -0.75f, 3.25f};
    uint32_t state = 0x12345678u;

    for (size_t i = 0; i < MAX_CODES; i++) {
        state = state * 1664525u + 1013904223u;
        codes[i] = (uint16_t)(state >> 16);
    }
    for (size_t i = 0; i < MAX_COLS; i++) {
        static const int8_t extreme[] = {-128, -127, -1, 0, 1, 127, 126, -126};
        x[i] = extreme[(i * 5 + i / 8) % 8];
    }
    for (size_t r = 0; r < MAX_ROWS; r++)
        scales[r] = (r == 0) ? 0.0f : (r & 1 ? -0.03125f * (float)r : 0.0625f * (float)r);

    for (size_t cc = 0; cc < sizeof(col_cases) / sizeof(col_cases[0]); cc++) {
        const size_t cols = col_cases[cc];
        const size_t stride = cols / 8;
        const int32_t sx = e8_sum_x(x, cols);
        for (size_t r = 0; r < MAX_ROWS; r++) {
            const uint16_t *row = codes + r * stride;
            const int32_t expected = ref_dot(row, x, cols);
            E8_CHECK(e8_dot_scalar(row, x, cols, sx) == expected);
#if defined(__AVX2__)
            E8_CHECK(e8_dot_avx2(row, x, cols, sx) == expected);
#endif
#if defined(E8_HAVE_VNNI)
            E8_CHECK(e8_dot_vnni(row, x, cols, sx) == expected);
#endif
        }
        for (size_t xs = 0; xs < sizeof(xscales) / sizeof(xscales[0]); xs++) {
            E8_CHECK(e8_gemv(codes, x, scales, xscales[xs], y, MAX_ROWS, cols) == 1);
            for (size_t r = 0; r < MAX_ROWS; r++) {
                const int32_t dot = ref_dot(codes + r * stride, x, cols);
                const float expected = (float)dot * (0.5f * scales[r]) * xscales[xs];
                E8_CHECK(y[r] == expected);
            }
        }
    }
}

static void test_invalid(void)
{
    uint16_t codes[1] = {0};
    int8_t x[8] = {0};
    float scales[1] = {1.0f};
    float y[1] = {0.0f};

    E8_CHECK(e8_gemv(NULL, x, scales, 1.0f, y, 1, 8) == 0);
    E8_CHECK(e8_gemv(codes, NULL, scales, 1.0f, y, 1, 8) == 0);
    E8_CHECK(e8_gemv(codes, x, NULL, 1.0f, y, 1, 8) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, NULL, 1, 8) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, y, 0, 8) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, y, 1, 0) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, y, 1, 7) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, y, 1, E8_COLS_MAX + 8) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, y, SIZE_MAX / 8 + 1, 8) == 0);
    E8_CHECK(e8_gemv(codes, x, scales, 1.0f, y, 1, 8) == 1);
}

int main(void)
{
    test_book();
    test_dots();
    test_invalid();
#if defined(E8_SCALAR)
    const char *paths = "scalar";
#elif defined(E8_HAVE_VNNI)
    const char *paths = "scalar,avx2,vnni";
#elif defined(__AVX2__)
    const char *paths = "scalar,avx2";
#else
    const char *paths = "scalar";
#endif
    printf("e8 selftest: PASS codewords=65536 paths=%s\n", paths);
    return 0;
}
#endif
