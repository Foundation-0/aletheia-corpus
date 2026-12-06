/* SPDX-License-Identifier: Apache-2.0
 * EXP-PC-WSC-V1: Proof-Carrying Weight-Space Compiler C11 Reference Micro-Kernel.
 * Clean-room C11 implementation extending D1_no_diag:
 *   - MiraiS LUT-free 32-bit Feistel hash + exact inverse verification
 *   - 4-lane SWAR biased_weights exactness & [0, 109] range check
 *   - IEEE-754 BF16 | 0x43004300u zero-rounding unpack check (<= 128 exact, 129 break)
 *   - Sloane Hall Class-III Had.16.3 block-16 orthogonality & activation rotation
 *   - Zero-extra-bit Feistel-Had.16.3 row GEMV benchmark & exactness check
 *
 * Build & verify:
 *   cc -std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors -o pcwsc_kernel pcwsc_kernel.c -lm
 *   cc -std=c11 -O1 -g -Wall -Wextra -Werror -pedantic-errors \
 *      -fsanitize=address,undefined -fno-sanitize-recover=all -o pcwsc_kernel_san pcwsc_kernel.c -lm
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const uint32_t PCWSC_HASH_MUL = 0xCFCCB83Fu;
static const uint32_t PCWSC_HASH_MUL_INV = 0x321337BFu;
static const uint32_t PCWSC_HASH_INC = 0x584B4AA3u;
static const uint32_t PCWSC_HASH_AVAL = 0x85EBCA6Bu;
static const uint32_t PCWSC_HASH_AVAL_INV = 0xA5CB9243u;
static const uint32_t PCWSC_TWO_BIT_MASK = 0x33333333u;
static const uint32_t PCWSC_NIBBLE_MASK = 0x0F0F0F0Fu;
static const uint32_t PCWSC_BF16_EVEN_MASK = 0x00FF00FFu;
static const uint32_t PCWSC_BF16_BIAS_OR = 0x43004300u;

static const uint16_t HAD163_MASKS[16] = {
    0x0000u, 0xAAAAu, 0xCCCCu, 0x6666u,
    0xF0F0u, 0x5A5Au, 0x3C3Cu, 0x9696u,
    0xFF00u, 0x17E8u, 0x8B74u, 0x639Cu,
    0x2DD2u, 0xC53Au, 0x59A6u, 0xB14Eu
};

static inline uint32_t feistel_fold(uint32_t x) {
    return x ^ (x >> 16u);
}

static inline uint32_t full_feistel_hash(uint32_t s) {
    uint32_t h = s * PCWSC_HASH_MUL + PCWSC_HASH_INC;
    h = feistel_fold(h);
    h = h * PCWSC_HASH_AVAL;
    return feistel_fold(h);
}

static inline uint32_t full_feistel_hash_inv(uint32_t y) {
    uint32_t h = feistel_fold(y) * PCWSC_HASH_AVAL_INV;
    h = feistel_fold(h);
    return (h - PCWSC_HASH_INC) * PCWSC_HASH_MUL_INV;
}

static inline uint32_t biased_weights_swar(uint32_t word) {
    uint32_t nibble_sums = word - 3u * ((word >> 2u) & PCWSC_TWO_BIT_MASK);
    uint32_t byte_sums = (nibble_sums + (nibble_sums >> 4u)) & PCWSC_NIBBLE_MASK;
    uint32_t low_dither = ((word & PCWSC_NIBBLE_MASK) * 3u) & PCWSC_NIBBLE_MASK;
    return (byte_sums << 3u) + low_dither;
}

static inline uint32_t biased_weight_scalar(uint8_t b) {
    uint32_t s = (uint32_t)(b & 3u) + (uint32_t)((b >> 2u) & 3u) +
                 (uint32_t)((b >> 4u) & 3u) + (uint32_t)((b >> 6u) & 3u);
    uint32_t dither = (3u * (uint32_t)(b & 15u)) & 15u;
    return (s << 3u) + dither;
}

static inline float bf16_bits_to_f32(uint16_t bf16) {
    uint32_t bits = ((uint32_t)bf16) << 16u;
    float out = 0.0f;
    memcpy(&out, &bits, sizeof(float));
    return out;
}

static inline void unpack_bf16_dual_lane(uint32_t packed_even, float *lo_out, float *hi_out) {
    uint32_t ored = (packed_even & PCWSC_BF16_EVEN_MASK) | PCWSC_BF16_BIAS_OR;
    uint16_t lo16 = (uint16_t)(ored & 0xFFFFu);
    uint16_t hi16 = (uint16_t)((ored >> 16u) & 0xFFFFu);
    *lo_out = bf16_bits_to_f32(lo16) - 128.0f;
    *hi_out = bf16_bits_to_f32(hi16) - 128.0f;
}

static void had163_rot_vec(const float *x, float *y, int k_cols) {
    if (k_cols <= 0 || (k_cols % 16) != 0) {
        fprintf(stderr, "INVALID_HAD163_DIMS\n");
        exit(3);
    }
    for (int blk = 0; blk < k_cols; blk += 16) {
        for (int r = 0; r < 16; ++r) {
            uint16_t mask = HAD163_MASKS[r];
            float acc = 0.0f;
            for (int c = 0; c < 16; ++c) {
                float sgn = ((mask >> (unsigned)c) & 1u) ? -0.25f : 0.25f;
                acc += sgn * x[blk + c];
            }
            y[blk + r] = acc;
        }
    }
}

static inline uint32_t row_init_state(int row_idx) {
    return ((uint32_t)(row_idx + 1) * 0x9E3779B1u) & 0xFFFFu;
}

/* Zero-extra-bit Feistel 2-bit (T=4 bits/pair) row GEMV without Had.16.3 vs with Had.16.3 */
static void gemv_feistel_2bit(
    const uint8_t *packed_codes, /* M * (K / 4) bytes: 2 nibbles = 2 steps = 4 weights per byte */
    const float *row_scales,
    const float *x_vec,
    float *y_out,
    int m_rows,
    int k_cols,
    int apply_had163
) {
    if (m_rows <= 0 || k_cols <= 0 || (k_cols % 16) != 0 || (k_cols % 4) != 0) {
        fprintf(stderr, "INVALID_GEMV_DIMS\n");
        exit(3);
    }
    float *x_use = NULL;
    if (apply_had163) {
        x_use = (float *)malloc((size_t)k_cols * sizeof(float));
        if (!x_use) {
            fprintf(stderr, "OOM\n");
            exit(2);
        }
        had163_rot_vec(x_vec, x_use, k_cols);
    }
    const float *xv = apply_had163 ? x_use : x_vec;
    const float inv_std = 1.0f / sqrtf(369.25f);
    const int bytes_per_row = k_cols / 4;

    for (int r = 0; r < m_rows; ++r) {
        uint32_t state = row_init_state(r);
        const uint8_t *row_ptr = packed_codes + (size_t)r * (size_t)bytes_per_row;
        float dot = 0.0f;
        for (int bi = 0; bi < bytes_per_row; ++bi) {
            uint8_t byte_val = row_ptr[bi];
            uint32_t u0 = (uint32_t)(byte_val & 0x0Fu);
            uint32_t u1 = (uint32_t)((byte_val >> 4u) & 0x0Fu);

            state = ((state << 4u) & 0xFFFFu) | u0;
            uint32_t h0 = full_feistel_hash(state);
            uint32_t bw0 = biased_weights_swar(h0);
            float w00 = 0.0f, w01 = 0.0f;
            unpack_bf16_dual_lane((bw0 & 0xFFu) | (((bw0 >> 8u) & 0xFFu) << 16u), &w00, &w01);
            dot += ((w00 - 55.5f) * inv_std) * xv[4 * bi + 0];
            dot += ((w01 - 55.5f) * inv_std) * xv[4 * bi + 1];

            state = ((state << 4u) & 0xFFFFu) | u1;
            uint32_t h1 = full_feistel_hash(state);
            uint32_t bw1 = biased_weights_swar(h1);
            float w10 = 0.0f, w11 = 0.0f;
            unpack_bf16_dual_lane((bw1 & 0xFFu) | (((bw1 >> 8u) & 0xFFu) << 16u), &w10, &w11);
            dot += ((w10 - 55.5f) * inv_std) * xv[4 * bi + 2];
            dot += ((w11 - 55.5f) * inv_std) * xv[4 * bi + 3];
        }
        y_out[r] = row_scales[r] * dot;
    }
    free(x_use);
}

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

int main(void) {
    /* 1. Verify Feistel bijection across all 65,536 16-bit states + 4 sentinel 32-bit states */
    const uint32_t sentinels[4] = {0u, 1u, 0xDEADBEEFu, 0xFFFFFFFFu};
    for (int i = 0; i < 4; ++i) {
        if (full_feistel_hash_inv(full_feistel_hash(sentinels[i])) != sentinels[i]) {
            fprintf(stderr, "FEISTEL_SENTINEL_FAIL\n");
            return 1;
        }
    }
    for (uint32_t s = 0u; s < 65536u; ++s) {
        if (full_feistel_hash_inv(full_feistel_hash(s)) != s) {
            fprintf(stderr, "FEISTEL_16BIT_FAIL\n");
            return 1;
        }
    }

    /* 2. Verify SWAR biased_weights exactness & [0, 109] range + BF16 | 0x4300 <= 128 */
    uint32_t max_bw = 0u;
    for (uint32_t b = 0u; b < 256u; ++b) {
        uint32_t sc = biased_weight_scalar((uint8_t)b);
        if (sc > max_bw) {
            max_bw = sc;
        }
        uint32_t w32 = b | (b << 8u) | (b << 16u) | (b << 24u);
        uint32_t sw = biased_weights_swar(w32);
        for (uint32_t lane = 0u; lane < 4u; ++lane) {
            if (((sw >> (8u * lane)) & 0xFFu) != sc) {
                fprintf(stderr, "SWAR_MISMATCH\n");
                return 1;
            }
        }
        float f_lo = 0.0f, f_hi = 0.0f;
        unpack_bf16_dual_lane(sc | (sc << 16u), &f_lo, &f_hi);
        if (f_lo != (float)sc || f_hi != (float)sc) {
            fprintf(stderr, "BF16_HEADROOM_MISMATCH\n");
            return 1;
        }
    }
    if (max_bw != 109u) {
        fprintf(stderr, "MAX_BW_MISMATCH\n");
        return 1;
    }
    /* Verify exact boundary at 128 and first break at 129 -> 130 */
    float b128_lo = 0.0f, b128_hi = 0.0f;
    unpack_bf16_dual_lane(128u | (129u << 16u), &b128_lo, &b128_hi);
    if (b128_lo != 128.0f || b128_hi != 130.0f) {
        fprintf(stderr, "BF16_BOUNDARY_FAIL\n");
        return 1;
    }

    /* 3. Verify Had.16.3 exact orthogonality (H * H^T = 16 I, H^T * H = 16 I) */
    for (int i = 0; i < 16; ++i) {
        for (int j = 0; j < 16; ++j) {
            int dr = 0;
            int dl = 0;
            for (int t = 0; t < 16; ++t) {
                int hir = ((HAD163_MASKS[i] >> (unsigned)t) & 1u) ? -1 : 1;
                int hjr = ((HAD163_MASKS[j] >> (unsigned)t) & 1u) ? -1 : 1;
                int hit = ((HAD163_MASKS[t] >> (unsigned)i) & 1u) ? -1 : 1;
                int hjt = ((HAD163_MASKS[t] >> (unsigned)j) & 1u) ? -1 : 1;
                dr += hir * hjr;
                dl += hit * hjt;
            }
            int expected = (i == j) ? 16 : 0;
            if (dr != expected || dl != expected) {
                fprintf(stderr, "HAD163_ORTH_FAIL\n");
                return 1;
            }
        }
    }

    /* 4. Amortized GEMV overhead benchmark on SmolLM2-360M layer dimensions (960 x 960) */
    const int m_rows = 960;
    const int k_cols = 960;
    const int bytes_per_row = k_cols / 4;
    uint8_t *codes = (uint8_t *)malloc((size_t)m_rows * (size_t)bytes_per_row);
    float *scales = (float *)malloc((size_t)m_rows * sizeof(float));
    float *x_vec = (float *)malloc((size_t)k_cols * sizeof(float));
    float *y_base = (float *)malloc((size_t)m_rows * sizeof(float));
    float *y_had = (float *)malloc((size_t)m_rows * sizeof(float));
    if (!codes || !scales || !x_vec || !y_base || !y_had) {
        fprintf(stderr, "BENCH_OOM\n");
        free(codes);
        free(scales);
        free(x_vec);
        free(y_base);
        free(y_had);
        return 2;
    }

    uint32_t rng = 0x12345678u;
    for (int i = 0; i < m_rows * bytes_per_row; ++i) {
        rng = rng * 1664525u + 1013904223u;
        codes[i] = (uint8_t)(rng >> 24u);
    }
    for (int i = 0; i < m_rows; ++i) {
        scales[i] = 0.02f + 0.0001f * (float)(i % 32);
    }
    for (int i = 0; i < k_cols; ++i) {
        x_vec[i] = sinf((float)(i + 1) * 0.13f);
    }

    /* Warmup */
    gemv_feistel_2bit(codes, scales, x_vec, y_base, m_rows, k_cols, 0);
    gemv_feistel_2bit(codes, scales, x_vec, y_had, m_rows, k_cols, 1);

    const int iters = 25;
    double t0 = now_ns();
    for (int it = 0; it < iters; ++it) {
        gemv_feistel_2bit(codes, scales, x_vec, y_base, m_rows, k_cols, 0);
    }
    double t_base_ns = (now_ns() - t0) / (double)iters;

    double t1 = now_ns();
    for (int it = 0; it < iters; ++it) {
        gemv_feistel_2bit(codes, scales, x_vec, y_had, m_rows, k_cols, 1);
    }
    double t_had_ns = (now_ns() - t1) / (double)iters;

    double ratio = (t_base_ns > 0.0) ? (t_had_ns / t_base_ns) : 1.0;
    double checksum = 0.0;
    for (int i = 0; i < m_rows; ++i) {
        checksum += (double)y_had[i];
    }

    printf("{\"c11_feistel_bijection_ok\":true,\"c11_swar_256_ok\":true,\"c11_max_bw\":%u,"
           "\"c11_bf16_128_exact\":true,\"c11_bf16_129_break\":130,\"c11_had163_orth_ok\":true,"
           "\"gemv_dims\":[%d,%d],\"base_us\":%.2f,\"had163_us\":%.2f,\"overhead_ratio\":%.6f,"
           "\"checksum\":%.6f}\n",
           max_bw, m_rows, k_cols, t_base_ns / 1000.0, t_had_ns / 1000.0, ratio, checksum);

    free(codes);
    free(scales);
    free(x_vec);
    free(y_base);
    free(y_had);
    return 0;
}
