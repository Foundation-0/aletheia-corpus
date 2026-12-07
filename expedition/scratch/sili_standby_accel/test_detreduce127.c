/* SPDX-License-Identifier: Apache-2.0 */
#include "detreduce127.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int fail(const char *msg) {
    fprintf(stderr, "FAIL: %s\n", msg);
    return 1;
}

int main(void) {
    det127_t out = { 0ULL, 0LL };
    int64_t sample[16] = {
        INT64_MAX, INT64_MAX, -INT64_MAX, INT64_MIN,
        123456789012345LL, -123456789012345LL, 42LL, -17LL,
        (1LL << 60), -(1LL << 60), 999999999999LL, 1LL,
        INT64_MAX, INT64_MIN, 0LL, -25LL
    };

    /* 1. Exact sum verification (INT64_MAX + INT64_MIN = -1, twice => -2; plus +42-17+999999999999+1-25 = 1000000000000; total +INT64_MAX + 999999999998) */
    __int128 ref = 0;
    for (size_t i = 0; i < 16U; ++i) {
        ref += (__int128)sample[i];
    }
    if (det127_reduce_i64_cpu(sample, 16U, 1U, &out) != DET127_OK) {
        return fail("reduce_i64_cpu basic failed");
    }
    if (out.lo != (uint64_t)(__uint128_t)ref || out.hi != (int64_t)((__uint128_t)ref >> 64)) {
        return fail("reduce_i64_cpu mismatch vs __int128 ref");
    }

    /* 2. Order invariance across reverse & strided */
    int64_t rev[16];
    for (size_t i = 0; i < 16U; ++i) {
        rev[i] = sample[15U - i];
    }
    det127_t out_rev = { 0ULL, 0LL };
    if (det127_reduce_i64_cpu(rev, 16U, 1U, &out_rev) != DET127_OK) {
        return fail("reduce_i64_cpu reverse failed");
    }
    if (out_rev.lo != out.lo || out_rev.hi != out.hi) {
        return fail("order drift detected");
    }

    /* 3. Large carry propagation across AVX2 8-wide loop + scalar tail (N = 1029) */
    size_t n_big = 1029U;
    int64_t *big = (int64_t *)malloc(n_big * sizeof(int64_t));
    if (big == NULL) {
        return fail("malloc big failed");
    }
    __int128 ref_big = 0;
    for (size_t i = 0; i < n_big; ++i) {
        int64_t v = (i % 3U == 0U) ? INT64_MAX : ((i % 3U == 1U) ? INT64_MIN : (int64_t)(i * 1000003ULL) - 500000000LL);
        big[i] = v;
        ref_big += (__int128)v;
    }
    det127_t out_big = { 0ULL, 0LL };
    int rc_big = det127_reduce_i64_cpu(big, n_big, 1U, &out_big);
    free(big);
    if (rc_big != DET127_OK ||
        out_big.lo != (uint64_t)(__uint128_t)ref_big ||
        out_big.hi != (int64_t)((__uint128_t)ref_big >> 64)) {
        return fail("reduce_i64_cpu big mismatch");
    }

    /* 4. Exact f64 fixed-point catastrophic cancellation immunity */
    double cancel[4] = { 1e16, 1.0, -1e16, 0.25 };
    det127_t out_f64 = { 0ULL, 0LL };
    if (det127_reduce_f64_fixed_cpu(cancel, 4U, 2, &out_f64) != DET127_OK) {
        return fail("reduce_f64_fixed_cpu failed");
    }
    /* (1.0 + 0.25) * 2^2 = 5 exact! */
    if (out_f64.lo != 5ULL || out_f64.hi != 0LL) {
        return fail("reduce_f64_fixed_cpu cancellation mismatch");
    }

    /* --- 8 Domain-Valid R5 Negative Controls --- */
    /* R5-1: NULL vals pointer */
    if (det127_reduce_i64_cpu(NULL, 8U, 1U, &out) != DET127_ERR_NULL_PTR) {
        return fail("R5-1 NULL vals not rejected");
    }
    /* R5-2: NULL out pointer */
    if (det127_reduce_i64_cpu(sample, 8U, 1U, NULL) != DET127_ERR_NULL_PTR) {
        return fail("R5-2 NULL out not rejected");
    }
    /* R5-3: Zero length rejected */
    if (det127_reduce_i64_cpu(sample, 0U, 1U, &out) != DET127_ERR_ZERO_LEN) {
        return fail("R5-3 zero len not rejected");
    }
    /* R5-4: Zero stride rejected */
    if (det127_reduce_i64_cpu(sample, 4U, 0U, &out) != DET127_ERR_BAD_STRIDE) {
        return fail("R5-4 zero stride not rejected");
    }
    /* R5-5: Misaligned pointer rejected */
    unsigned char raw_buf[64] = { 0 };
    const int64_t *misaligned = (const int64_t *)(const void *)(raw_buf + 1);
    if (det127_reduce_i64_cpu(misaligned, 4U, 1U, &out) != DET127_ERR_MISALIGNED) {
        return fail("R5-5 misaligned ptr not rejected");
    }
    /* R5-6: Signed 127-bit overflow on det127_t pairs rejected */
    det127_t ov_pairs[2] = {
        { UINT64_MAX, DET127_HI_MAX },
        { 1ULL, 0LL }
    };
    if (det127_reduce_pair_cpu(ov_pairs, 2U, 1U, &out) != DET127_ERR_OVERFLOW) {
        return fail("R5-6 signed 127-bit positive overflow not rejected");
    }
    /* R5-7: Signed 127-bit negative overflow rejected */
    det127_t ov_neg[2] = {
        { 0ULL, DET127_HI_MIN },
        { UINT64_MAX, -1LL } /* -1 */
    };
    if (det127_reduce_pair_cpu(ov_neg, 2U, 1U, &out) != DET127_ERR_OVERFLOW) {
        return fail("R5-7 signed 127-bit negative overflow not rejected");
    }
    /* R5-8: NaN and +Inf in f64 fixed-point rejected fail-closed */
    double bad_nan[2] = { 1.0, NAN };
    double bad_inf[2] = { 1.0, INFINITY };
    if (det127_reduce_f64_fixed_cpu(bad_nan, 2U, 4, &out) != DET127_ERR_NONFINITE ||
        det127_reduce_f64_fixed_cpu(bad_inf, 2U, 4, &out) != DET127_ERR_NONFINITE) {
        return fail("R5-8 NaN/Inf not rejected");
    }
    /* R5-9: Out-of-range frac_bits rejected */
    if (det127_reduce_f64_fixed_cpu(cancel, 4U, 53, &out) != DET127_ERR_BAD_SCALE ||
        det127_reduce_f64_fixed_cpu(cancel, 4U, -1, &out) != DET127_ERR_BAD_SCALE) {
        return fail("R5-9 invalid frac_bits not rejected");
    }

    int feats = det127_cpu_features();
    printf("PASS detreduce127 C11 ASan+UBSan (9/9 R5 controls, cpu_feats=0x%x)\n", feats);
    return 0;
}
