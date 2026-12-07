/* SPDX-License-Identifier: Apache-2.0 */
#ifndef DETREDUCE127_H
#define DETREDUCE127_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Exact signed 127-bit integer stored in two's-complement 128-bit limbs:
 *   value = (int128_t)((((__uint128_t)(uint64_t)hi) << 64) | lo)
 * Valid signed 127-bit domain: [-2^126, +2^126 - 1], i.e.:
 *   -(1LL << 62) <= hi <= (1LL << 62) - 1
 */
typedef struct det127_t {
    uint64_t lo;
    int64_t  hi;
} det127_t;

#define DET127_OK                0
#define DET127_ERR_NULL_PTR     -1
#define DET127_ERR_ZERO_LEN     -2
#define DET127_ERR_BAD_STRIDE   -3
#define DET127_ERR_MISALIGNED   -4
#define DET127_ERR_OVERFLOW     -5
#define DET127_ERR_NONFINITE    -6
#define DET127_ERR_BAD_SCALE    -7
#define DET127_ERR_CUDA_UNAVAIL -8
#define DET127_ERR_CUDA_RUNTIME -9

#define DET127_HI_MIN (-(1LL << 62))
#define DET127_HI_MAX ((1LL << 62) - 1LL)

/* CPU ISA bitmask (returns -1 on invalid probe). */
int det127_cpu_features(void);

/* Exact signed 127-bit reduction over int64_t array (AVX2 4-wide + scalar tail).
 * stride is in elements (must be >= 1; stride == 1 enables AVX2 fast path).
 */
int det127_reduce_i64_cpu(
    const int64_t *vals,
    size_t n,
    size_t stride,
    det127_t *out
);

/* Exact signed 127-bit reduction over two-limb det127_t array with strict
 * intermediate 128-bit and final signed 127-bit overflow detection.
 */
int det127_reduce_pair_cpu(
    const det127_t *vals,
    size_t n,
    size_t stride,
    det127_t *out
);

/* Exact fixed-point conversion + 127-bit reduction of finite IEEE-754 doubles
 * scaled by 2^frac_bits (frac_bits in [0, 52]). Rejects NaN/Inf/overflow fail-closed.
 */
int det127_reduce_f64_fixed_cpu(
    const double *vals,
    size_t n,
    int frac_bits,
    det127_t *out
);

/* CUDA sm_86 PTX add.cc/addc exact 127-bit reductions (returns DET127_ERR_CUDA_UNAVAIL if no CUDA). */
int det127_cuda_available(void);

int det127_reduce_i64_cuda(
    const int64_t *host_vals,
    size_t n,
    det127_t *out,
    double *kernel_ms_out,
    double *e2e_ms_out,
    int warmup_iters,
    int bench_iters
);

int det127_reduce_pair_cuda(
    const det127_t *host_vals,
    size_t n,
    det127_t *out,
    double *kernel_ms_out,
    double *e2e_ms_out
);

#ifdef __cplusplus
}
#endif

#endif /* DETREDUCE127_H */
