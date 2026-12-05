/* SPDX-License-Identifier: Apache-2.0 */
#include "detreduce127.h"

#include <math.h>
#include <stdint.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

#if defined(__x86_64__) || defined(_M_X64)
#include <cpuid.h>
#endif

static int det127_in_signed127_range(int64_t hi) {
    return (hi >= DET127_HI_MIN) && (hi <= DET127_HI_MAX);
}

static int det127_add_checked_i128(
    __int128 a,
    __int128 b,
    __int128 *sum_out
) {
    __int128 res = 0;
    if (__builtin_add_overflow(a, b, &res)) {
        return DET127_ERR_OVERFLOW;
    }
    *sum_out = res;
    return DET127_OK;
}

static __int128 det127_to_i128(det127_t v) {
    __uint128_t u = (((__uint128_t)(uint64_t)v.hi) << 64) | (__uint128_t)v.lo;
    return (__int128)u;
}

static det127_t det127_from_i128(__int128 v) {
    __uint128_t u = (__uint128_t)v;
    det127_t out;
    out.lo = (uint64_t)u;
    out.hi = (int64_t)(u >> 64);
    return out;
}

int det127_cpu_features(void) {
    int mask = 0;
#if defined(__x86_64__) || defined(_M_X64)
    unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
    if (__get_cpuid_max(0, NULL) < 7U) {
        return -1;
    }
    if (!__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
        return -1;
    }
    if (ecx & (1U << 12)) {
        mask |= (1 << 1); /* FMA */
    }
    if (!__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) {
        return -1;
    }
    if (ebx & (1U << 5)) {
        mask |= (1 << 0); /* AVX2 */
    }
    if (ebx & (1U << 16)) {
        mask |= (1 << 2); /* AVX-512F */
    }
#endif
    return mask;
}

int det127_reduce_i64_cpu(
    const int64_t *vals,
    size_t n,
    size_t stride,
    det127_t *out
) {
    if (vals == NULL || out == NULL) {
        return DET127_ERR_NULL_PTR;
    }
    if (n == 0U) {
        return DET127_ERR_ZERO_LEN;
    }
    if (stride == 0U || stride > (SIZE_MAX / sizeof(int64_t))) {
        return DET127_ERR_BAD_STRIDE;
    }
    if (n > 1U && (n - 1U) > (SIZE_MAX / stride)) {
        return DET127_ERR_OVERFLOW;
    }
    if (((uintptr_t)vals % _Alignof(int64_t)) != 0U) {
        return DET127_ERR_MISALIGNED;
    }

    __int128 acc = 0;
    size_t i = 0U;

#if defined(__AVX2__)
    if (stride == 1U && n >= 8U) {
        /* 2x unrolled 4-wide AVX2 exact 128-bit signed carry-tracked accumulators
         * (8 independent exact 128-bit lanes -> saturates Tiger Lake dual-port vector ALU).
         */
        const __m256i v_zero = _mm256_setzero_si256();
        const __m256i v_sign = _mm256_set1_epi64x((long long)INT64_MIN);
        __m256i lo0 = v_zero, hi0 = v_zero;
        __m256i lo1 = v_zero, hi1 = v_zero;

        size_t vec_end = n & ~((size_t)7U);
        for (; i < vec_end; i += 8U) {
            __m256i x0 = _mm256_loadu_si256((const __m256i *)(const void *)(vals + i));
            __m256i x1 = _mm256_loadu_si256((const __m256i *)(const void *)(vals + i + 4U));

            __m256i sum_lo0 = _mm256_add_epi64(lo0, x0);
            __m256i x0_hi   = _mm256_cmpgt_epi64(v_zero, x0);
            __m256i carry0  = _mm256_cmpgt_epi64(
                _mm256_xor_si256(lo0, v_sign),
                _mm256_xor_si256(sum_lo0, v_sign)
            );
            hi0 = _mm256_sub_epi64(_mm256_add_epi64(hi0, x0_hi), carry0);
            lo0 = sum_lo0;

            __m256i sum_lo1 = _mm256_add_epi64(lo1, x1);
            __m256i x1_hi   = _mm256_cmpgt_epi64(v_zero, x1);
            __m256i carry1  = _mm256_cmpgt_epi64(
                _mm256_xor_si256(lo1, v_sign),
                _mm256_xor_si256(sum_lo1, v_sign)
            );
            hi1 = _mm256_sub_epi64(_mm256_add_epi64(hi1, x1_hi), carry1);
            lo1 = sum_lo1;
        }

        uint64_t lane_lo[8];
        int64_t  lane_hi[8];
        _mm256_storeu_si256((__m256i *)(void *)(lane_lo + 0), lo0);
        _mm256_storeu_si256((__m256i *)(void *)(lane_lo + 4), lo1);
        _mm256_storeu_si256((__m256i *)(void *)(lane_hi + 0), hi0);
        _mm256_storeu_si256((__m256i *)(void *)(lane_hi + 4), hi1);

        for (int k = 0; k < 8; ++k) {
            det127_t part = { lane_lo[k], lane_hi[k] };
            int rc = det127_add_checked_i128(acc, det127_to_i128(part), &acc);
            if (rc != DET127_OK) {
                return rc;
            }
        }
    }
#endif

    for (; i < n; ++i) {
        __int128 x = (__int128)vals[i * stride];
        int rc = det127_add_checked_i128(acc, x, &acc);
        if (rc != DET127_OK) {
            return rc;
        }
    }

    det127_t res = det127_from_i128(acc);
    if (!det127_in_signed127_range(res.hi)) {
        return DET127_ERR_OVERFLOW;
    }
    *out = res;
    return DET127_OK;
}

int det127_reduce_pair_cpu(
    const det127_t *vals,
    size_t n,
    size_t stride,
    det127_t *out
) {
    if (vals == NULL || out == NULL) {
        return DET127_ERR_NULL_PTR;
    }
    if (n == 0U) {
        return DET127_ERR_ZERO_LEN;
    }
    if (stride == 0U || stride > (SIZE_MAX / sizeof(det127_t))) {
        return DET127_ERR_BAD_STRIDE;
    }
    if (n > 1U && (n - 1U) > (SIZE_MAX / stride)) {
        return DET127_ERR_OVERFLOW;
    }
    if (((uintptr_t)vals % _Alignof(det127_t)) != 0U) {
        return DET127_ERR_MISALIGNED;
    }

    __int128 acc = 0;
    for (size_t i = 0U; i < n; ++i) {
        det127_t v = vals[i * stride];
        if (!det127_in_signed127_range(v.hi)) {
            return DET127_ERR_OVERFLOW;
        }
        int rc = det127_add_checked_i128(acc, det127_to_i128(v), &acc);
        if (rc != DET127_OK) {
            return rc;
        }
    }

    det127_t res = det127_from_i128(acc);
    if (!det127_in_signed127_range(res.hi)) {
        return DET127_ERR_OVERFLOW;
    }
    *out = res;
    return DET127_OK;
}

int det127_reduce_f64_fixed_cpu(
    const double *vals,
    size_t n,
    int frac_bits,
    det127_t *out
) {
    if (vals == NULL || out == NULL) {
        return DET127_ERR_NULL_PTR;
    }
    if (n == 0U) {
        return DET127_ERR_ZERO_LEN;
    }
    if (frac_bits < 0 || frac_bits > 52) {
        return DET127_ERR_BAD_SCALE;
    }
    if (((uintptr_t)vals % _Alignof(double)) != 0U) {
        return DET127_ERR_MISALIGNED;
    }

    /* Exact IEEE-754 binary decomposition: x = (-1)^s * m * 2^(e - 52).
     * Scaled by 2^frac_bits => (-1)^s * m * 2^(e - 52 + frac_bits).
     * Bounds: require |x * 2^frac_bits| < 2^120 per element so exact shift fits in __int128.
     */
    __int128 acc = 0;
    for (size_t i = 0U; i < n; ++i) {
        double d = vals[i];
        if (!isfinite(d)) {
            return DET127_ERR_NONFINITE;
        }
        if (d == 0.0) {
            continue;
        }
        int exp2 = 0;
        double mant = frexp(d, &exp2); /* |mant| in [0.5, 1.0), d = mant * 2^exp2 */
        int sign = (mant < 0.0) ? -1 : 1;
        double amant = fabs(mant);
        uint64_t sig53 = (uint64_t)ldexp(amant, 53); /* exact integer in [2^52, 2^53 - 1] */
        int shift = exp2 - 53 + frac_bits;
        if (shift > 67) {
            return DET127_ERR_OVERFLOW;
        }
        __uint128_t mag = 0;
        if (shift >= 0) {
            mag = ((__uint128_t)sig53) << (unsigned)shift;
        } else {
            int rshift = -shift;
            if (rshift < 64) {
                /* Exact round-to-nearest-even toward fixed-point lattice */
                uint64_t half = 1ULL << (unsigned)(rshift - 1);
                uint64_t mask = (1ULL << (unsigned)rshift) - 1ULL;
                uint64_t rem = sig53 & mask;
                uint64_t q = sig53 >> (unsigned)rshift;
                if (rem > half || (rem == half && (q & 1ULL))) {
                    q += 1ULL;
                }
                mag = (__uint128_t)q;
            } else {
                mag = 0;
            }
        }
        __int128 term = (sign < 0) ? -(__int128)mag : (__int128)mag;
        int rc = det127_add_checked_i128(acc, term, &acc);
        if (rc != DET127_OK) {
            return rc;
        }
    }

    det127_t res = det127_from_i128(acc);
    if (!det127_in_signed127_range(res.hi)) {
        return DET127_ERR_OVERFLOW;
    }
    *out = res;
    return DET127_OK;
}

#ifndef DET127_ENABLE_CUDA
int det127_cuda_available(void) {
    return 0;
}

int det127_reduce_i64_cuda(
    const int64_t *host_vals,
    size_t n,
    det127_t *out,
    double *kernel_ms_out,
    double *e2e_ms_out,
    int warmup_iters,
    int bench_iters
) {
    (void)host_vals;
    (void)n;
    (void)out;
    (void)kernel_ms_out;
    (void)e2e_ms_out;
    (void)warmup_iters;
    (void)bench_iters;
    return DET127_ERR_CUDA_UNAVAIL;
}

int det127_reduce_pair_cuda(
    const det127_t *host_vals,
    size_t n,
    det127_t *out,
    double *kernel_ms_out,
    double *e2e_ms_out
) {
    (void)host_vals;
    (void)n;
    (void)out;
    (void)kernel_ms_out;
    (void)e2e_ms_out;
    return DET127_ERR_CUDA_UNAVAIL;
}
#endif
