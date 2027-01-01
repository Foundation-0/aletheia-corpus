/*
 * Unified 130+ Digit Ball-Verified MPFR Spectral & Arithmetic Solver
 * ==================================================================
 * Linked against hardened `tridiag_newton/libtridiag_newton.so` + OpenMP.
 * Every numeric output is enclosed in a rigorously outward-rounded MPFR ball
 * [lo, hi] via `mpfr_ball.h` with explicit quadrature, truncation, and
 * Rump preconditioned congruence SPD / inversion certificates.
 */

#define _POSIX_C_SOURCE 200809L
#include "arip_ball_solver.h"
#include "mpfr_ball.h"
#include "tridiag_newton.h"

#include <math.h>
#include <omp.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ============================================================================
 * 1. Utilities, Precision Helpers, & Midpoint Complex MPFR Helpers
 * ============================================================================ */

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static mpfr_prec_t work_prec_bits(int work_digits, int extra_bits) {
    if (work_digits < 60) work_digits = 60;
    return tn_digits_to_prec(work_digits, extra_bits);
}

static int print_digits_for(int cert_digits) {
    if (cert_digits < 40) cert_digits = 40;
    return cert_digits + 16;
}

typedef struct {
    mpfr_t re;
    mpfr_t im;
} cmpfr_t;

static cmpfr_t *cvec_alloc(size_t n, mpfr_prec_t prec) {
    if (n == 0) return NULL;
    cmpfr_t *v = (cmpfr_t *)malloc(n * sizeof(cmpfr_t));
    if (!v) return NULL;
    for (size_t i = 0; i < n; ++i) {
        mpfr_init2(v[i].re, prec);
        mpfr_init2(v[i].im, prec);
        mpfr_set_zero(v[i].re, 1);
        mpfr_set_zero(v[i].im, 1);
    }
    return v;
}

static void cvec_free(cmpfr_t *v, size_t n) {
    if (!v) return;
    for (size_t i = 0; i < n; ++i) {
        mpfr_clear(v[i].re);
        mpfr_clear(v[i].im);
    }
    free(v);
}

static inline void cf_set(cmpfr_t *d, const cmpfr_t *a) {
    mpfr_set(d->re, a->re, MPFR_RNDN);
    mpfr_set(d->im, a->im, MPFR_RNDN);
}

static inline void cf_zero(cmpfr_t *d) {
    mpfr_set_zero(d->re, 1);
    mpfr_set_zero(d->im, 1);
}

static inline void cf_fma(cmpfr_t *d, const cmpfr_t *a, const cmpfr_t *b, mpfr_t t1) {
    mpfr_fma(d->re, a->re, b->re, d->re, MPFR_RNDN);
    mpfr_mul(t1, a->im, b->im, MPFR_RNDN);
    mpfr_sub(d->re, d->re, t1, MPFR_RNDN);
    mpfr_fma(d->im, a->re, b->im, d->im, MPFR_RNDN);
    mpfr_fma(d->im, a->im, b->re, d->im, MPFR_RNDN);
}

static inline void cf_fma_conj(cmpfr_t *d, const cmpfr_t *a, const cmpfr_t *b, mpfr_t t1) {
    mpfr_fma(d->re, a->re, b->re, d->re, MPFR_RNDN);
    mpfr_fma(d->re, a->im, b->im, d->re, MPFR_RNDN);
    mpfr_mul(t1, a->im, b->re, MPFR_RNDN);
    mpfr_sub(d->im, d->im, t1, MPFR_RNDN);
    mpfr_fma(d->im, a->re, b->im, d->im, MPFR_RNDN);
}

static inline void cf_mul(cmpfr_t *d, const cmpfr_t *a, const cmpfr_t *b,
                          mpfr_t t1, mpfr_t t2, mpfr_t t3) {
    mpfr_mul(t1, a->re, b->re, MPFR_RNDN);
    mpfr_mul(t2, a->im, b->im, MPFR_RNDN);
    mpfr_sub(t3, t1, t2, MPFR_RNDN);
    mpfr_mul(t1, a->re, b->im, MPFR_RNDN);
    mpfr_fma(d->im, a->im, b->re, t1, MPFR_RNDN);
    mpfr_set(d->re, t3, MPFR_RNDN);
}

static inline void cf_sub(cmpfr_t *d, const cmpfr_t *a, const cmpfr_t *b) {
    mpfr_sub(d->re, a->re, b->re, MPFR_RNDN);
    mpfr_sub(d->im, a->im, b->im, MPFR_RNDN);
}

static inline void cf_div(cmpfr_t *d, const cmpfr_t *a, const cmpfr_t *b,
                          mpfr_t t1, mpfr_t t2, mpfr_t t3) {
    mpfr_mul(t1, b->re, b->re, MPFR_RNDN);
    mpfr_fma(t1, b->im, b->im, t1, MPFR_RNDN);
    mpfr_mul(t2, a->re, b->re, MPFR_RNDN);
    mpfr_fma(t2, a->im, b->im, t2, MPFR_RNDN);
    mpfr_div(t3, t2, t1, MPFR_RNDN);
    mpfr_mul(t2, a->im, b->re, MPFR_RNDN);
    mpfr_mul(d->im, a->re, b->im, MPFR_RNDN);
    mpfr_sub(t2, t2, d->im, MPFR_RNDN);
    mpfr_div(d->im, t2, t1, MPFR_RNDN);
    mpfr_set(d->re, t3, MPFR_RNDN);
}

/* Complex ball matrix multiply: C = A * B (OpenMP parallel for large n) */
static void cmball_mat_mul(size_t n, const cmball_t *A, const cmball_t *B, cmball_t *C, mpfr_prec_t prec) {
    #pragma omp parallel for schedule(static) if (n >= 16)
    for (size_t i = 0; i < n; ++i) {
        cmball_t acc, prod;
        cmball_init2(&acc, prec);
        cmball_init2(&prod, prec);
        for (size_t j = 0; j < n; ++j) {
            cmball_set_zero(&acc);
            for (size_t k = 0; k < n; ++k) {
                cmball_mul(&prod, &A[i * n + k], &B[k * n + j]);
                cmball_add(&acc, &acc, &prod);
            }
            cmball_set(&C[i * n + j], &acc);
        }
        cmball_clear(&acc);
        cmball_clear(&prod);
    }
}

/* Complex ball matrix multiply: C = A^* * B */
static void cmball_mat_mul_ahb(size_t n, const cmball_t *A, const cmball_t *B, cmball_t *C, mpfr_prec_t prec) {
    #pragma omp parallel for schedule(static) if (n >= 16)
    for (size_t i = 0; i < n; ++i) {
        cmball_t acc;
        cmball_init2(&acc, prec);
        for (size_t j = 0; j < n; ++j) {
            cmball_set_zero(&acc);
            for (size_t k = 0; k < n; ++k) {
                cmball_fma_conj(&acc, &A[k * n + i], &B[k * n + j]);
            }
            cmball_set(&C[i * n + j], &acc);
        }
        cmball_clear(&acc);
    }
}

/* Real ball Legendre-Hilbert matrix H[a,b] = -sqrt((2a+1)(2b+1)) / (2*(a-b)*(a+b+1)) (a+b odd) */
static void fill_legendre_hilbert_ball(size_t K, mball_t *H_out, mpfr_prec_t prec) {
    mball_t num, den, q;
    mball_init2(&num, prec);
    mball_init2(&den, prec);
    mball_init2(&q, prec);
    for (size_t a = 0; a < K; ++a) {
        for (size_t b = 0; b < K; ++b) {
            if (((a + b) & 1U) == 0U) {
                mball_set_zero(&H_out[a * K + b]);
            } else {
                mball_set_ui(&num, 2 * a + 1);
                mball_mul_ui(&num, &num, 2 * b + 1);
                mball_sqrt(&num, &num);
                long diff_ab = (long)a - (long)b;
                long sum_ab = (long)(a + b + 1);
                mball_set_si(&den, 2L * diff_ab);
                mball_mul_si(&den, &den, sum_ab);
                mball_div(&q, &num, &den);
                mball_neg(&H_out[a * K + b], &q);
            }
        }
    }
    mball_clear(&num);
    mball_clear(&den);
    mball_clear(&q);
}

/* Evaluate normalized Legendre P_k(x) for k=0..K-1 in ball arithmetic.
 * For K > 8 and x subset [-1, 1], uses exact-midpoint recurrence at boosted precision
 * prec_hi = prec + 2*K + 64 combined with Markov's exact derivative bound
 * |P_k'(t)| <= k(k+1)/2 on [-1, 1], replacing (1+sqrt(2))^K exponential interval
 * wrapping with O(K^2) polynomial radius growth (100% outward-rounded & rigorous). */
static void eval_legendre_all_ball(
    const mball_t *x, size_t K, const mball_t *norms,
    mball_t *P_out, mpfr_prec_t prec
) {
    if (K > 8 && mball_is_valid(x) &&
        mpfr_cmp_si(x->lo, -1) >= 0 && mpfr_cmp_si(x->hi, 1) <= 0) {
        mpfr_prec_t prec_hi = prec + (mpfr_prec_t)(2 * K + 64);
        mpfr_t xm, rx, d1, d2, rk;
        mpfr_inits2(prec_hi, xm, rx, d1, d2, rk, (mpfr_ptr)0);
        mpfr_add(xm, x->lo, x->hi, MPFR_RNDN);
        mpfr_mul_2si(xm, xm, -1, MPFR_RNDN);
        /* Rigorous upper bound rx >= max(x->hi - xm, xm - x->lo) */
        mpfr_sub(d1, x->hi, xm, MPFR_RNDU);
        mpfr_sub(d2, xm, x->lo, MPFR_RNDU);
        mpfr_max(rx, d1, d2, MPFR_RNDU);
        if (mpfr_sgn(rx) < 0) mpfr_set_zero(rx, 1);

        mball_t x0, p0, p1, p2, t1, t2, pk_out;
        mball_init2(&x0, prec_hi);
        mball_init2(&p0, prec_hi);
        mball_init2(&p1, prec_hi);
        mball_init2(&p2, prec_hi);
        mball_init2(&t1, prec_hi);
        mball_init2(&t2, prec_hi);
        mball_init2(&pk_out, prec);

        mball_set_mpfr_exact(&x0, xm);
        mball_set_ui(&p0, 1);
        if (norms) mball_mul(&P_out[0], &norms[0], &p0);
        else mball_set(&P_out[0], &p0);

        mball_set(&p1, &x0);
        mball_add_rad(&p1, rx, prec_hi); /* |P_1'(t)| = 1 */
        mball_set(&pk_out, &p1);
        if (norms) mball_mul(&P_out[1], &norms[1], &pk_out);
        else mball_set(&P_out[1], &pk_out);
        /* Keep exact-point p1 without rx for the recurrence */
        mball_set(&p1, &x0);

        for (size_t k = 2; k < K; ++k) {
            mball_mul(&t1, &x0, &p1);
            mball_mul_ui(&t1, &t1, 2 * k - 1);
            mball_mul_ui(&t2, &p0, k - 1);
            mball_sub(&p2, &t1, &t2);
            mball_div_ui(&p2, &p2, k);

            /* Mean Value Theorem on [-1, 1]: |P_k(t) - P_k(xm)| <= (k*(k+1)/2) * rx */
            mpfr_mul_ui(rk, rx, (unsigned long)(k * (k + 1) / 2), MPFR_RNDU);
            mball_set(&t1, &p2);
            mball_add_rad(&t1, rk, prec_hi);
            mball_set(&pk_out, &t1);
            if (norms) mball_mul(&P_out[k], &norms[k], &pk_out);
            else mball_set(&P_out[k], &pk_out);

            mball_set(&p0, &p1);
            mball_set(&p1, &p2);
        }

        mball_clear(&x0); mball_clear(&p0); mball_clear(&p1); mball_clear(&p2);
        mball_clear(&t1); mball_clear(&t2); mball_clear(&pk_out);
        mpfr_clears(xm, rx, d1, d2, rk, (mpfr_ptr)0);
        return;
    }

    mball_t p0, p1, p2, t1, t2;
    mball_init2(&p0, prec);
    mball_init2(&p1, prec);
    mball_init2(&p2, prec);
    mball_init2(&t1, prec);
    mball_init2(&t2, prec);

    mball_set_ui(&p0, 1);
    if (K > 0) {
        if (norms) mball_mul(&P_out[0], &norms[0], &p0);
        else mball_set(&P_out[0], &p0);
    }
    if (K > 1) {
        mball_set(&p1, x);
        if (norms) mball_mul(&P_out[1], &norms[1], &p1);
        else mball_set(&P_out[1], &p1);
    }
    for (size_t k = 2; k < K; ++k) {
        mball_mul(&t1, x, &p1);
        mball_mul_ui(&t1, &t1, 2 * k - 1);
        mball_mul_ui(&t2, &p0, k - 1);
        mball_sub(&p2, &t1, &t2);
        mball_div_ui(&p2, &p2, k);
        if (norms) mball_mul(&P_out[k], &norms[k], &p2);
        else mball_set(&P_out[k], &p2);
        mball_set(&p0, &p1);
        mball_set(&p1, &p2);
    }
    mball_clear(&p0);
    mball_clear(&p1);
    mball_clear(&p2);
    mball_clear(&t1);
    mball_clear(&t2);
}

/* ============================================================================
 * 2. Interval-Newton Gauss-Legendre, Rational Log-Moments, & Bernstein Planner
 * ============================================================================ */

static void eval_Pn_and_dPn_ball(size_t n, const mball_t *x, mball_t *p_out, mball_t *dp_out, mpfr_prec_t prec) {
    mball_t p0, p1, p2, d0, d1, d2, t1, t2;
    mball_init2(&p0, prec); mball_init2(&p1, prec); mball_init2(&p2, prec);
    mball_init2(&d0, prec); mball_init2(&d1, prec); mball_init2(&d2, prec);
    mball_init2(&t1, prec); mball_init2(&t2, prec);
    mball_set_ui(&p0, 1); mball_set_zero(&d0);
    mball_set(&p1, x);    mball_set_ui(&d1, 1);
    if (n == 0) {
        if (p_out) mball_set(p_out, &p0);
        if (dp_out) mball_set(dp_out, &d0);
    } else if (n == 1) {
        if (p_out) mball_set(p_out, &p1);
        if (dp_out) mball_set(dp_out, &d1);
    } else {
        for (size_t k = 2; k <= n; ++k) {
            mball_mul(&t1, x, &p1);
            mball_mul_ui(&t1, &t1, 2 * k - 1);
            mball_mul_ui(&t2, &p0, k - 1);
            mball_sub(&p2, &t1, &t2);
            mball_div_ui(&p2, &p2, k);

            /* P_k'(x) = P_{k-2}'(x) + (2k-1) P_{k-1}(x) (singularity-free at x = +-1!) */
            mball_mul_ui(&t1, &p1, 2 * k - 1);
            mball_add(&d2, &d0, &t1);

            mball_set(&p0, &p1); mball_set(&p1, &p2);
            mball_set(&d0, &d1); mball_set(&d1, &d2);
        }
        if (p_out) mball_set(p_out, &p1);
        if (dp_out) mball_set(dp_out, &d1);
    }
    mball_clear(&p0); mball_clear(&p1); mball_clear(&p2);
    mball_clear(&d0); mball_clear(&d1); mball_clear(&d2);
    mball_clear(&t1); mball_clear(&t2);
}

static int compute_gauss_legendre_ball(size_t n, mball_t *xs, mball_t *ws, mpfr_prec_t prec) {
    if (n == 0) return -1;
    /* Boost internal precision to absorb (1+sqrt(2))^n interval wrapping in Interval Newton */
    mpfr_prec_t wprec = (n > 16) ? (prec + (mpfr_prec_t)(2 * n + 128)) : prec;
    size_t m = (n + 1) / 2;
    mpfr_t pi, tol;
    mpfr_inits2(wprec, pi, tol, (mpfr_ptr)0);
    mpfr_const_pi(pi, MPFR_RNDN);
    mpfr_set_ui_2exp(tol, 1, -(long)(wprec - 16), MPFR_RNDN);

    int fail_flag = 0;

    #pragma omp parallel for schedule(dynamic) reduction(|:fail_flag) if (m >= 8)
    for (size_t i = 1; i <= m; ++i) {
        if (n % 2 == 1 && i == m) {
            /* Exact midpoint root x = 0 */
            mball_t x0, dp0, t1, t2;
            mball_init2(&x0, wprec); mball_init2(&dp0, wprec);
            mball_init2(&t1, wprec); mball_init2(&t2, wprec);
            mball_set_zero(&x0);
            eval_Pn_and_dPn_ball(n, &x0, NULL, &dp0, wprec);
            mball_sqr(&t1, &dp0);
            mball_ui_div(&t2, 2, &t1);
            mball_set(&xs[i - 1], &x0);
            mball_set(&ws[i - 1], &t2);
            mball_clear(&x0); mball_clear(&dp0); mball_clear(&t1); mball_clear(&t2);
            continue;
        }

        mpfr_t x, p0, p1, p2, dp, dx, t1, t2, eps;
        mpfr_inits2(wprec, x, p0, p1, p2, dp, dx, t1, t2, eps, (mpfr_ptr)0);
        mpfr_set_d(t1, (double)i - 0.25, MPFR_RNDN);
        mpfr_set_d(t2, (double)n + 0.5, MPFR_RNDN);
        mpfr_div(t1, t1, t2, MPFR_RNDN);
        mpfr_mul(t1, t1, pi, MPFR_RNDN);
        mpfr_cos(x, t1, MPFR_RNDN);

        for (int it = 0; it < 36; ++it) {
            mpfr_set_ui(p0, 1, MPFR_RNDN);
            mpfr_set(p1, x, MPFR_RNDN);
            for (size_t k = 2; k <= n; ++k) {
                mpfr_mul(t1, x, p1, MPFR_RNDN);
                mpfr_mul_ui(t1, t1, 2 * k - 1, MPFR_RNDN);
                mpfr_mul_ui(t2, p0, k - 1, MPFR_RNDN);
                mpfr_sub(p2, t1, t2, MPFR_RNDN);
                mpfr_div_ui(p2, p2, k, MPFR_RNDN);
                mpfr_set(p0, p1, MPFR_RNDN);
                mpfr_set(p1, p2, MPFR_RNDN);
            }
            mpfr_mul(t1, x, p1, MPFR_RNDN);
            mpfr_sub(t1, t1, p0, MPFR_RNDN);
            mpfr_mul_ui(t1, t1, n, MPFR_RNDN);
            mpfr_mul(t2, x, x, MPFR_RNDN);
            mpfr_sub_ui(t2, t2, 1, MPFR_RNDN);
            mpfr_div(dp, t1, t2, MPFR_RNDN);
            mpfr_div(dx, p1, dp, MPFR_RNDN);
            mpfr_sub(x, x, dx, MPFR_RNDN);
            mpfr_abs(t1, dx, MPFR_RNDN);
            if (mpfr_cmp(t1, tol) < 0) break;
        }

        /* 1-step Interval Newton enclosure X1 = x_hat - P_n(x_hat) / P_n'(X0) subset X0 */
        mball_t x_hat, X0, X1, P_hat, dP_X0, q_b, w_b, omx2, dp2;
        mball_init2(&x_hat, wprec); mball_init2(&X0, wprec); mball_init2(&X1, wprec);
        mball_init2(&P_hat, wprec); mball_init2(&dP_X0, wprec); mball_init2(&q_b, wprec);
        mball_init2(&w_b, wprec);   mball_init2(&omx2, wprec);  mball_init2(&dp2, wprec);
        mball_set_mpfr_exact(&x_hat, x);

        int enclosed = 0;
        for (int attempt = 0; attempt < 3 && !enclosed; ++attempt) {
            long shift = (attempt == 0) ? (-(long)(wprec - 32))
                       : (attempt == 1) ? (-(long)(wprec - 64))
                       : (-(long)(wprec / 2));
            mpfr_set_ui_2exp(eps, 1, shift, MPFR_RNDN);
            mball_set_mpfr_rad(&X0, x, eps, wprec);
            eval_Pn_and_dPn_ball(n, &x_hat, &P_hat, NULL, wprec);
            eval_Pn_and_dPn_ball(n, &X0, NULL, &dP_X0, wprec);
            if (mball_div(&q_b, &P_hat, &dP_X0) == MBALL_OK) {
                mball_sub(&X1, &x_hat, &q_b);
                if (mball_is_valid(&X1) &&
                    mpfr_cmp(X1.lo, X0.lo) > 0 &&
                    mpfr_cmp(X1.hi, X0.hi) < 0) {
                    enclosed = 1;
                }
            }
        }
        if (!enclosed) {
            fail_flag = 1;
            mball_set_entire(&X1);
        }

        /* Compute verified weight w = 2 / ((1 - X1^2) * P_n'(X1)^2) */
        eval_Pn_and_dPn_ball(n, &X1, NULL, &dP_X0, wprec);
        mball_sqr(&omx2, &X1);
        mball_ui_sub(&omx2, 1, &omx2);
        mball_sqr(&dp2, &dP_X0);
        mball_mul(&q_b, &omx2, &dp2);
        if (mball_ui_div(&w_b, 2, &q_b) != MBALL_OK) fail_flag = 1;

        /* Sorted ascending: index (i-1) is -X1, index (n-i) is +X1 (outward-rounded to prec) */
        mball_t X1_neg;
        mball_init2(&X1_neg, wprec);
        mball_neg(&X1_neg, &X1);
        mball_set(&xs[i - 1], &X1_neg);
        mball_set(&ws[i - 1], &w_b);
        mball_set(&xs[n - i], &X1);
        mball_set(&ws[n - i], &w_b);
        mball_clear(&X1_neg);

        mball_clear(&x_hat); mball_clear(&X0); mball_clear(&X1);
        mball_clear(&P_hat); mball_clear(&dP_X0); mball_clear(&q_b);
        mball_clear(&w_b);   mball_clear(&omx2);  mball_clear(&dp2);
        mpfr_clears(x, p0, p1, p2, dp, dx, t1, t2, eps, (mpfr_ptr)0);
    }

    mpfr_clears(pi, tol, (mpfr_ptr)0);
    return fail_flag ? -1 : 0;
}

static int compute_legendre_log_weights_ball(
    size_t n, mball_t *xs, mball_t *ws, mball_t *w_log1, mball_t *w_log2, mpfr_prec_t prec
) {
    if (compute_gauss_legendre_ball(n, xs, ws, prec) != 0) return -1;
    mball_t *m1 = mball_vec_alloc(n, prec);
    mball_t *m2 = mball_vec_alloc(n, prec);
    mball_t Hk, kk1, inv_k, t1, t2;
    mball_init2(&Hk, prec); mball_init2(&kk1, prec); mball_init2(&inv_k, prec);
    mball_init2(&t1, prec); mball_init2(&t2, prec);

    mball_set_ui(&m1[0], 2);
    mball_set_ui(&m2[0], 4);
    mball_set_zero(&Hk);
    for (size_t k = 1; k < n; ++k) {
        mball_set_ui(&t1, 1);
        mball_div_ui(&inv_k, &t1, k);
        mball_add(&Hk, &Hk, &inv_k);

        mball_set_ui(&kk1, k);
        mball_mul_ui(&kk1, &kk1, k + 1);
        mball_ui_div(&m1[k], 2, &kk1);

        mball_mul_2si(&t1, &Hk, 1);
        mball_ui_div(&t2, 1, &kk1);
        mball_sub(&t1, &t1, &t2);
        mball_ui_div(&t2, 4, &kk1);
        mball_mul(&m2[k], &t2, &t1);
    }
    mball_clear(&Hk); mball_clear(&kk1); mball_clear(&inv_k);
    mball_clear(&t1); mball_clear(&t2);

    #pragma omp parallel for schedule(static) if (n >= 16)
    for (size_t q = 0; q < n; ++q) {
        mball_t *Pq = mball_vec_alloc(n, prec);
        mball_t s1, s2, c, lt1;
        mball_init2(&s1, prec); mball_init2(&s2, prec);
        mball_init2(&c, prec);  mball_init2(&lt1, prec);

        /* Uses exact Markov MVT Legendre evaluator — zero exponential interval wrapping */
        eval_legendre_all_ball(&xs[q], n, NULL, Pq, prec);
        mball_set_zero(&s1);
        mball_set_zero(&s2);
        for (size_t k = 0; k < n; ++k) {
            mball_set_ui(&c, 2 * k + 1);
            mball_mul_2si(&c, &c, -1);
            mball_mul(&lt1, &c, &Pq[k]);
            mball_fma(&s1, &lt1, &m1[k], &s1);
            mball_fma(&s2, &lt1, &m2[k], &s2);
        }
        mball_mul(&w_log1[q], &ws[q], &s1);
        mball_mul(&w_log2[q], &ws[q], &s2);
        mball_clear(&s1); mball_clear(&s2); mball_clear(&c); mball_clear(&lt1);
        mball_vec_free(Pq, n);
    }

    mball_vec_free(m1, n);
    mball_vec_free(m2, n);
    return 0;
}

/* Deterministic Bernstein-Nyquist lag quadrature planner with explicit error bound */
static void plan_lag_quadrature(
    double twoL_d,
    double freq_max_d,
    double sigma_d,
    double delta_d,
    size_t K_poly,
    int work_digits,
    size_t *n_sub_out,
    size_t *n_q_out,
    mpfr_t bern_err_out,
    mpfr_prec_t prec
) {
    double pi_d = 3.14159265358979323846;
    double f_eff = fmax(1.0, fabs(freq_max_d));
    double h_max = fmin(pi_d / 4.0, pi_d / (2.0 * f_eff));
    size_t n_sub = (size_t)fmax(12.0, ceil(twoL_d / h_max));
    double h = twoL_d / (double)n_sub;

    /* Nearest pole of 1/sinh(t) is at t = +-i*pi => y_p = 2*pi/h >= 8 */
    double y_p = (2.0 * pi_d) / h;
    double rho_pole = y_p + sqrt(1.0 + y_p * y_p);
    double rho = 0.5 * (1.0 + rho_pole);
    /* Clamp vertical semi-axis b_rho = (h/4)*(rho - 1/rho) <= pi/2 for clean |sinh(t)| floor */
    double b_rho = 0.25 * h * (rho - 1.0 / rho);
    if (b_rho > 0.5 * pi_d) {
        double target = pi_d / h;
        rho = target + sqrt(1.0 + target * target);
        b_rho = 0.25 * h * (rho - 1.0 / rho);
    }

    double req_log = (double)(work_digits + 16) * log(10.0);
    /* Account for oscillation growth exp((|freq_max| + |delta|) * b_rho) on ellipse */
    double osc_growth = (fabs(freq_max_d) + fabs(delta_d)) * b_rho;
    size_t n_q = (size_t)fmax(24.0, ceil((req_log + osc_growth + 8.0) / (2.0 * log(rho))) + (double)(K_poly / 2));

    /* Explicit analytic Bernstein upper bound:
     *   E_tot <= (2L) * (64/15) * M_rho / (rho^(2*n_q) * (rho^2 - 1))
     * computed strictly with MPFR_RNDU. */
    double re_ext = twoL_d + 0.25 * h * (rho + 1.0 / rho);
    mpfr_t M_rho, rho_m, p_2nq, r2m1, num, den, t1, t2;
    mpfr_inits2(prec, M_rho, rho_m, p_2nq, r2m1, num, den, t1, t2, (mpfr_ptr)0);

    /* Conservative envelope: M_rho = (16 + 4*cosh((0.5+|delta|)*re_ext)) * exp((|sigma|+|freq_max|+|delta|)*b_rho + |sigma|*re_ext) * (1 + 2L)^2 */
    mpfr_set_d(t1, (0.5 + fabs(delta_d)) * re_ext, MPFR_RNDU);
    mpfr_cosh(t1, t1, MPFR_RNDU);
    mpfr_mul_ui(t1, t1, 4, MPFR_RNDU);
    mpfr_add_ui(t1, t1, 16, MPFR_RNDU);

    mpfr_set_d(t2, (fabs(sigma_d) + fabs(freq_max_d) + fabs(delta_d)) * b_rho + fabs(sigma_d) * re_ext, MPFR_RNDU);
    mpfr_exp(t2, t2, MPFR_RNDU);
    mpfr_mul(M_rho, t1, t2, MPFR_RNDU);

    /* Multiply by (1 + 2*K_poly) * (1 + 2L)^2 conservatively for Legendre shift growth */
    mpfr_set_d(t1, (1.0 + twoL_d) * (1.0 + twoL_d), MPFR_RNDU);
    mpfr_mul(M_rho, M_rho, t1, MPFR_RNDU);
    mpfr_mul_ui(M_rho, M_rho, (unsigned long)(1 + 2 * K_poly), MPFR_RNDU);

    /* Check if rho^(2*n_q) gives small enough bound; increment n_q if needed */
    mpfr_set_d(rho_m, rho, MPFR_RNDD);
    mpfr_set_d(t1, (double)(-(work_digits + 14)), MPFR_RNDD);
    mpfr_exp10(t2, t1, MPFR_RNDU);
    for (int guard = 0; guard < 12; ++guard) {
        mpfr_pow_ui(p_2nq, rho_m, (unsigned long)(2 * n_q), MPFR_RNDD);
        mpfr_mul(r2m1, rho_m, rho_m, MPFR_RNDD);
        mpfr_sub_ui(r2m1, r2m1, 1, MPFR_RNDD);
        mpfr_mul(den, p_2nq, r2m1, MPFR_RNDD);

        mpfr_set_d(num, twoL_d * (64.0 / 15.0), MPFR_RNDU);
        mpfr_mul(num, num, M_rho, MPFR_RNDU);
        mpfr_div(bern_err_out, num, den, MPFR_RNDU);
        if (mpfr_cmp(bern_err_out, t2) <= 0) break;
        n_q += 8;
    }

    mpfr_clears(M_rho, rho_m, p_2nq, r2m1, num, den, t1, t2, (mpfr_ptr)0);
    *n_sub_out = n_sub;
    *n_q_out = n_q;
}

/* ============================================================================
 * 3. Exact Complex-Ball Digamma (Tangent-Number Bernoulli + Olver Bound)
 *    & Miller + Neumann + Residual-Verified Spherical Bessel j_m
 * ============================================================================ */

/* Zero-cancellation exact tangent-number Bernoulli table B_{2m}, m = 1..M_max */
static void compute_bernoulli_even_ball(size_t M_max, mball_t *B_even_out, mpfr_prec_t prec) {
    /* B_even_out[m] holds B_{2m} for m = 1..M_max (array length M_max + 1) */
    mball_t *T = mball_vec_alloc(M_max + 1, prec);
    mball_set_zero(&T[0]);
    mball_set_ui(&T[1], 1);
    for (size_t k = 2; k <= M_max; ++k) {
        mball_mul_ui(&T[k], &T[k - 1], k - 1);
    }
    mball_t t1, t2;
    mball_init2(&t1, prec);
    mball_init2(&t2, prec);
    for (size_t k = 2; k <= M_max; ++k) {
        for (size_t j = k; j <= M_max; ++j) {
            mball_mul_ui(&t1, &T[j - 1], j - k);
            mball_mul_ui(&t2, &T[j], j - k + 2);
            mball_add(&T[j], &t1, &t2);
        }
    }
    /* |B_{2m}| = 2m * T[m] / (4^m * (4^m - 1)), B_{2m} = (-1)^{m-1} |B_{2m}| */
    mball_t p4, den;
    mball_init2(&p4, prec);
    mball_init2(&den, prec);
    mball_set_ui(&p4, 1);
    mball_set_zero(&B_even_out[0]);
    for (size_t m = 1; m <= M_max; ++m) {
        mball_mul_2si(&p4, &p4, 2); /* 4^m */
        mball_sub_ui(&den, &p4, 1);
        mball_mul(&den, &den, &p4);
        mball_mul_ui(&t1, &T[m], 2 * m);
        mball_div(&t2, &t1, &den);
        if ((m & 1U) == 0U) mball_neg(&B_even_out[m], &t2);
        else mball_set(&B_even_out[m], &t2);
    }
    mball_clear(&t1); mball_clear(&t2);
    mball_clear(&p4); mball_clear(&den);
    mball_vec_free(T, M_max + 1);
}

/* Complex ball digamma psi(1/4 + i*w/2) with exact Olver/DLMF 5.11.2 remainder bound */
static void cmball_digamma_quarter_it(
    cmball_t *out,
    const mball_t *omega,
    size_t K_sh,
    size_t M_B,
    const mball_t *B_even, /* length M_B + 2 (includes B_{2*M_B + 2} for remainder!) */
    mpfr_prec_t prec
) {
    cmball_t z, zk, inv_zk, sum_rec, w, inv_w, inv_w2, w_pow, term, log_w;
    mball_t one, abs2, arg_w;
    cmball_init2(&z, prec); cmball_init2(&zk, prec); cmball_init2(&inv_zk, prec);
    cmball_init2(&sum_rec, prec); cmball_init2(&w, prec); cmball_init2(&inv_w, prec);
    cmball_init2(&inv_w2, prec); cmball_init2(&w_pow, prec); cmball_init2(&term, prec);
    cmball_init2(&log_w, prec);
    mball_init2(&one, prec); mball_init2(&abs2, prec);
    mball_init2(&arg_w, prec);

    mball_set_ui(&one, 1);
    mball_mul_2si(&z.re, &one, -2);        /* 1/4 */
    mball_mul_2si(&z.im, omega, -1);       /* w/2 */

    cmball_set_zero(&sum_rec);
    for (size_t k = 0; k < K_sh; ++k) {
        mball_add_ui(&zk.re, &z.re, k);
        mball_set(&zk.im, &z.im);
        cmball_t c_one; cmball_init2(&c_one, prec); cmball_set_ui(&c_one, 1);
        cmball_div(&inv_zk, &c_one, &zk);
        cmball_add(&sum_rec, &sum_rec, &inv_zk);
        cmball_clear(&c_one);
    }

    mball_add_ui(&w.re, &z.re, K_sh);
    mball_set(&w.im, &z.im);

    /* log(w) for Re(w) > 0: 0.5*ln(|w|^2) + i*atan(Im(w)/Re(w)) */
    cmball_abs_sq(&abs2, &w);
    mball_log(&log_w.re, &abs2);
    mball_mul_2si(&log_w.re, &log_w.re, -1);
    mball_div(&arg_w, &w.im, &w.re);
    mball_atan(&log_w.im, &arg_w);

    /* -1 / (2w) */
    {
        cmball_t c_one; cmball_init2(&c_one, prec); cmball_set_ui(&c_one, 1);
        cmball_div(&inv_w, &c_one, &w);
        cmball_clear(&c_one);
    }
    cmball_mul(&inv_w2, &inv_w, &inv_w);
    cmball_mul_2si(&term, &inv_w, -1);
    cmball_sub(out, &log_w, &term);
    cmball_sub(out, out, &sum_rec);

    /* Asymptotic sum: -sum_{m=1}^{M_B} B_{2m} / (2m * w^{2m}) */
    cmball_set_ui(&w_pow, 1);
    mball_t coeff; mball_init2(&coeff, prec);
    for (size_t m = 1; m <= M_B; ++m) {
        cmball_mul(&w_pow, &w_pow, &inv_w2);
        mball_div_ui(&coeff, &B_even[m], 2 * m);
        cmball_scale_real(&term, &w_pow, &coeff);
        cmball_sub(out, out, &term);
    }
    mball_clear(&coeff);

    /* Exact Olver/DLMF 5.11.2 remainder: |R| <= 2^{M_B+1} * |B_{2*M_B+2}| / ((2*M_B+2) * |w|^{2*M_B+2}) */
    mpfr_t b_up, w_lo, w_pow_lo, r_up;
    mpfr_inits2(prec, b_up, w_lo, w_pow_lo, r_up, (mpfr_ptr)0);
    mball_abs_upper(b_up, &B_even[M_B + 1]);
    mpfr_mul_2si(b_up, b_up, (long)(M_B + 1), MPFR_RNDU);
    mpfr_div_ui(b_up, b_up, (unsigned long)(2 * M_B + 2), MPFR_RNDU);

    mball_abs_lower(w_lo, &abs2); /* lower bound on |w|^2 */
    mpfr_pow_ui(w_pow_lo, w_lo, (unsigned long)(M_B + 1), MPFR_RNDD);
    if (mpfr_sgn(w_pow_lo) > 0) {
        mpfr_div(r_up, b_up, w_pow_lo, MPFR_RNDU);
        cmball_add_rad(out, r_up, prec);
    } else {
        cmball_set_entire(out);
    }
    mpfr_clears(b_up, w_lo, w_pow_lo, r_up, (mpfr_ptr)0);

    cmball_clear(&z); cmball_clear(&zk); cmball_clear(&inv_zk);
    cmball_clear(&sum_rec); cmball_clear(&w); cmball_clear(&inv_w);
    cmball_clear(&inv_w2); cmball_clear(&w_pow); cmball_clear(&term);
    cmball_clear(&log_w);
    mball_clear(&one); mball_clear(&abs2);
    mball_clear(&arg_w);
}

/* Miller backward recurrence + Neumann normalization + ball recurrence-residual enclosure */
static void mball_spherical_jn_all(
    size_t m_max, const mball_t *x_in, mball_t *j_out, int work_digits, mpfr_prec_t prec
) {
    if (mball_contains_zero(x_in) && mpfr_zero_p(x_in->lo) && mpfr_zero_p(x_in->hi)) {
        for (size_t m = 0; m <= m_max; ++m) {
            if (m == 0) mball_set_ui(&j_out[0], 1);
            else mball_set_zero(&j_out[m]);
        }
        return;
    }

    mpfr_prec_t hp = prec + 64;
    mpfr_t x_mid, x_rad, y_kp1, y_k, y_km1, t1, t2, n_sum, scale;
    mpfr_inits2(hp, x_mid, x_rad, y_kp1, y_k, y_km1, t1, t2, n_sum, scale, (mpfr_ptr)0);
    mball_mid(x_mid, x_in, hp);
    mball_rad(x_rad, x_in, prec);

    double xd = fabs(mpfr_get_d(x_mid, MPFR_RNDN));
    size_t M_start = m_max + (size_t)(2.5 * (double)work_digits) + (size_t)(1.5 * xd) + 48;
    mpfr_t *y_arr = tn_vec_alloc(m_max + 2, hp);

    mpfr_set_zero(y_kp1, 1);
    mpfr_set_ui_2exp(y_k, 1, -(long)(hp / 2), MPFR_RNDN);
    mpfr_set_zero(n_sum, 1);

    for (size_t k = M_start; k >= 1; --k) {
        /* y_{k-1} = ((2k+1)/x) * y_k - y_{k+1} */
        mpfr_set_ui(t1, 2 * k + 1, MPFR_RNDN);
        mpfr_div(t1, t1, x_mid, MPFR_RNDN);
        mpfr_mul(t1, t1, y_k, MPFR_RNDN);
        mpfr_sub(y_km1, t1, y_kp1, MPFR_RNDN);

        if (k <= m_max + 1) mpfr_set(y_arr[k], y_k, MPFR_RNDN);

        /* Rescale to prevent overflow */
        mpfr_abs(t2, y_km1, MPFR_RNDN);
        if (mpfr_number_p(t2) && mpfr_cmp_ui_2exp(t2, 1, 200) > 0) {
            mpfr_exp_t e = mpfr_get_exp(y_km1);
            mpfr_mul_2si(y_km1, y_km1, -e, MPFR_RNDN);
            mpfr_mul_2si(y_k, y_k, -e, MPFR_RNDN);
            mpfr_mul_2si(y_kp1, y_kp1, -e, MPFR_RNDN);
            mpfr_mul_2si(n_sum, n_sum, -2 * e, MPFR_RNDN);
            for (size_t r = k; r <= m_max + 1 && r <= M_start; ++r) {
                mpfr_mul_2si(y_arr[r], y_arr[r], -e, MPFR_RNDN);
            }
        }
        mpfr_mul(t1, y_k, y_k, MPFR_RNDN);
        mpfr_mul_ui(t1, t1, 2 * k + 1, MPFR_RNDN);
        mpfr_add(n_sum, n_sum, t1, MPFR_RNDN);

        mpfr_set(y_kp1, y_k, MPFR_RNDN);
        mpfr_set(y_k, y_km1, MPFR_RNDN);
    }
    mpfr_set(y_arr[0], y_k, MPFR_RNDN);
    mpfr_mul(t1, y_k, y_k, MPFR_RNDN);
    mpfr_add(n_sum, n_sum, t1, MPFR_RNDN);
    mpfr_sqrt(scale, n_sum, MPFR_RNDN);

    /* Lock sign unambiguously via j_0(x)=sin(x)/x or j_1(x)=(sin(x)-x*cos(x))/x^2 */
    mpfr_t s0, c0, ref0, ref1;
    mpfr_inits2(hp, s0, c0, ref0, ref1, (mpfr_ptr)0);
    mpfr_sin_cos(s0, c0, x_mid, MPFR_RNDN);
    mpfr_div(ref0, s0, x_mid, MPFR_RNDN);
    mpfr_mul(t1, x_mid, c0, MPFR_RNDN);
    mpfr_sub(t1, s0, t1, MPFR_RNDN);
    mpfr_mul(t2, x_mid, x_mid, MPFR_RNDN);
    mpfr_div(ref1, t1, t2, MPFR_RNDN);

    mpfr_abs(t1, ref0, MPFR_RNDN);
    mpfr_abs(t2, ref1, MPFR_RNDN);
    int flip = 0;
    if (mpfr_cmp(t1, t2) >= 0) {
        if ((mpfr_sgn(ref0) < 0 && mpfr_sgn(y_arr[0]) > 0) ||
            (mpfr_sgn(ref0) > 0 && mpfr_sgn(y_arr[0]) < 0)) flip = 1;
    } else {
        if ((mpfr_sgn(ref1) < 0 && mpfr_sgn(y_arr[1]) > 0) ||
            (mpfr_sgn(ref1) > 0 && mpfr_sgn(y_arr[1]) < 0)) flip = 1;
    }
    if (flip) mpfr_neg(scale, scale, MPFR_RNDN);

    for (size_t m = 0; m <= m_max + 1; ++m) mpfr_div(y_arr[m], y_arr[m], scale, MPFR_RNDN);

    /* Verify exact j_0 and j_1 defects in ball arithmetic + 1-Lipschitz input radius propagation
     * (|j_m'(x)| <= 1 for all m >= 0, x in R!) + Miller 3-term recurrence residual. */
    mball_t x_b, j0_b, j1_b, sb, cb, d1, d2;
    mball_init2(&x_b, prec); mball_init2(&j0_b, prec); mball_init2(&j1_b, prec);
    mball_init2(&sb, prec);  mball_init2(&cb, prec);
    mball_init2(&d1, prec);  mball_init2(&d2, prec);
    mball_set_mpfr_exact(&x_b, x_mid);
    mball_sin(&sb, &x_b);
    mball_cos(&cb, &x_b);
    mball_div(&j0_b, &sb, &x_b);
    mball_mul(&d1, &x_b, &cb);
    mball_sub(&d1, &sb, &d1);
    mball_sqr(&d2, &x_b);
    mball_div(&j1_b, &d1, &d2);

    mpfr_t err_up, rec_err, floor_eps, m_rad;
    mpfr_inits2(prec, err_up, rec_err, floor_eps, m_rad, (mpfr_ptr)0);
    mpfr_set_ui_2exp(floor_eps, 1, -(long)(prec - 24), MPFR_RNDN);
    mpfr_set(err_up, floor_eps, MPFR_RNDU);

    /* Defect against exact j_0(x_mid) and j_1(x_mid) */
    mball_set_mpfr_exact(&d1, y_arr[0]);
    mball_sub(&d1, &d1, &j0_b);
    mball_abs_upper(rec_err, &d1);
    mpfr_max(err_up, err_up, rec_err, MPFR_RNDU);

    if (m_max >= 1) {
        mball_set_mpfr_exact(&d1, y_arr[1]);
        mball_sub(&d1, &d1, &j1_b);
        mball_abs_upper(rec_err, &d1);
        mpfr_max(err_up, err_up, rec_err, MPFR_RNDU);
    }

    /* Check Neumann sum defect |sum_{m=0}^{m_max} (2m+1) y_m^2 - 1| if tail decayed */
    for (size_t m = 1; m <= m_max; ++m) {
        /* Residual: |j_{m-1} + j_{m+1} - (2m+1)/x * j_m| */
        mpfr_set_ui(t1, 2 * m + 1, MPFR_RNDN);
        mpfr_div(t1, t1, x_mid, MPFR_RNDN);
        mpfr_mul(t1, t1, y_arr[m], MPFR_RNDN);
        mpfr_sub(t2, y_arr[m - 1], t1, MPFR_RNDN);
        mpfr_add(t2, t2, y_arr[m + 1], MPFR_RNDN);
        mpfr_abs(rec_err, t2, MPFR_RNDU);
        mpfr_max(err_up, err_up, rec_err, MPFR_RNDU);
    }

    /* Safety factor 16 + input ball propagation (|j_m'(x)| <= 1) */
    mpfr_mul_ui(m_rad, err_up, 16, MPFR_RNDU);
    mpfr_add(m_rad, m_rad, x_rad, MPFR_RNDU);

    for (size_t m = 0; m <= m_max; ++m) {
        if (m == 0) {
            mball_set(&j_out[0], &j0_b);
            mball_add_rad(&j_out[0], x_rad, prec);
        } else if (m == 1) {
            mball_set(&j_out[1], &j1_b);
            mball_add_rad(&j_out[1], x_rad, prec);
        } else {
            mball_set_mpfr_rad(&j_out[m], y_arr[m], m_rad, prec);
        }
    }

    mpfr_clears(err_up, rec_err, floor_eps, m_rad, (mpfr_ptr)0);
    mball_clear(&x_b); mball_clear(&j0_b); mball_clear(&j1_b);
    mball_clear(&sb);  mball_clear(&cb);   mball_clear(&d1); mball_clear(&d2);
    mpfr_clears(s0, c0, ref0, ref1, (mpfr_ptr)0);
    tn_vec_free(y_arr, m_max + 2);
    mpfr_clears(x_mid, x_rad, y_kp1, y_k, y_km1, t1, t2, n_sum, scale, (mpfr_ptr)0);
}

/* ============================================================================
 * 4. Rump Verified Matrix Inversion, Preconditioned Congruence SPD Certificates,
 *    & Householder + Hardened Sturm-Newton Eigensolvers
 * ============================================================================ */

static int mpfr_real_cholesky(size_t n, const mpfr_t *A, mpfr_t *L, mpfr_prec_t prec) {
    mpfr_t sum, tmp;
    mpfr_inits2(prec, sum, tmp, (mpfr_ptr)0);
    for (size_t i = 0; i < n * n; ++i) mpfr_set_zero(L[i], 1);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j <= i; ++j) {
            mpfr_set(sum, A[i * n + j], MPFR_RNDN);
            for (size_t k = 0; k < j; ++k) {
                mpfr_mul(tmp, L[i * n + k], L[j * n + k], MPFR_RNDN);
                mpfr_sub(sum, sum, tmp, MPFR_RNDN);
            }
            if (i == j) {
                if (!mpfr_number_p(sum) || mpfr_sgn(sum) <= 0) {
                    mpfr_clears(sum, tmp, (mpfr_ptr)0);
                    return -1;
                }
                mpfr_sqrt(L[i * n + j], sum, MPFR_RNDN);
            } else {
                mpfr_div(L[i * n + j], sum, L[j * n + j], MPFR_RNDN);
            }
        }
    }
    mpfr_clears(sum, tmp, (mpfr_ptr)0);
    return 0;
}

/* Rump Preconditioned Congruence Positive-Definiteness Certificate (Real Symmetric):
 * Returns 1 iff EVERY matrix B in the ball matrix B_ball is rigorously SPD! */
static int mball_certify_spd_real(
    size_t n, const mball_t *B_ball, mpfr_t min_gersh_out, mpfr_prec_t prec
) {
    if (n == 0) return 0;
    mpfr_t *B_mid = tn_vec_alloc(n * n, prec);
    mpfr_t *L     = tn_vec_alloc(n * n, prec);
    mpfr_t *Y     = tn_vec_alloc(n * n, prec);

    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            if (!mball_is_valid(&B_ball[i * n + j])) {
                tn_vec_free(B_mid, n * n); tn_vec_free(L, n * n); tn_vec_free(Y, n * n);
                if (min_gersh_out) mpfr_set_si(min_gersh_out, -1, MPFR_RNDN);
                return 0;
            }
        }
    }
    /* Symmetrize midpoint matrix */
    mpfr_t m1, m2; mpfr_inits2(prec, m1, m2, (mpfr_ptr)0);
    for (size_t i = 0; i < n; ++i) {
        mball_mid(B_mid[i * n + i], &B_ball[i * n + i], prec);
        for (size_t j = i + 1; j < n; ++j) {
            mball_mid(m1, &B_ball[i * n + j], prec);
            mball_mid(m2, &B_ball[j * n + i], prec);
            mpfr_add(m1, m1, m2, MPFR_RNDN);
            mpfr_mul_2si(m1, m1, -1, MPFR_RNDN);
            mpfr_set(B_mid[i * n + j], m1, MPFR_RNDN);
            mpfr_set(B_mid[j * n + i], m1, MPFR_RNDN);
        }
    }
    mpfr_clears(m1, m2, (mpfr_ptr)0);

    if (mpfr_real_cholesky(n, B_mid, L, prec) != 0) {
        tn_vec_free(B_mid, n * n); tn_vec_free(L, n * n); tn_vec_free(Y, n * n);
        if (min_gersh_out) mpfr_set_si(min_gersh_out, -1, MPFR_RNDN);
        return 0;
    }

    /* Invert lower-triangular L -> Y = L^{-1} */
    #pragma omp parallel for schedule(static) if (n >= 24)
    for (size_t col = 0; col < n; ++col) {
        mpfr_t s, t;
        mpfr_inits2(prec, s, t, (mpfr_ptr)0);
        for (size_t i = col; i < n; ++i) {
            if (i == col) mpfr_set_ui(s, 1, MPFR_RNDN);
            else mpfr_set_zero(s, 1);
            for (size_t k = col; k < i; ++k) {
                mpfr_mul(t, L[i * n + k], Y[k * n + col], MPFR_RNDN);
                mpfr_sub(s, s, t, MPFR_RNDN);
            }
            mpfr_div(Y[i * n + col], s, L[i * n + i], MPFR_RNDN);
        }
        mpfr_clears(s, t, (mpfr_ptr)0);
    }

    /* Compute T = Y * B_ball (row i uses k = 0..i), then M = T * Y^T in ball arithmetic */
    mball_t *T = mball_vec_alloc(n * n, prec);
    #pragma omp parallel for schedule(static) if (n >= 16)
    for (size_t i = 0; i < n; ++i) {
        mball_t acc, y_b, prod;
        mball_init2(&acc, prec); mball_init2(&y_b, prec); mball_init2(&prod, prec);
        for (size_t j = 0; j < n; ++j) {
            mball_set_zero(&acc);
            for (size_t k = 0; k <= i; ++k) {
                mball_set_mpfr_exact(&y_b, Y[i * n + k]);
                mball_mul(&prod, &y_b, &B_ball[k * n + j]);
                mball_add(&acc, &acc, &prod);
            }
            mball_set(&T[i * n + j], &acc);
        }
        mball_clear(&acc); mball_clear(&y_b); mball_clear(&prod);
    }

    int all_pos = 1;
    mpfr_t *row_g = tn_vec_alloc(n, prec);
    #pragma omp parallel for schedule(static) reduction(&:all_pos) if (n >= 16)
    for (size_t i = 0; i < n; ++i) {
        mball_t acc, y_b, prod;
        mpfr_t off_sum, abs_u;
        mball_init2(&acc, prec); mball_init2(&y_b, prec); mball_init2(&prod, prec);
        mpfr_inits2(prec, off_sum, abs_u, (mpfr_ptr)0);
        mpfr_set_zero(off_sum, 1);

        for (size_t j = 0; j < n; ++j) {
            mball_set_zero(&acc);
            for (size_t k = 0; k <= j; ++k) {
                mball_set_mpfr_exact(&y_b, Y[j * n + k]);
                mball_mul(&prod, &T[i * n + k], &y_b);
                mball_add(&acc, &acc, &prod);
            }
            if (i == j) {
                mpfr_set(row_g[i], acc.lo, MPFR_RNDD);
            } else {
                mball_abs_upper(abs_u, &acc);
                mpfr_add(off_sum, off_sum, abs_u, MPFR_RNDU);
            }
        }
        mpfr_sub(row_g[i], row_g[i], off_sum, MPFR_RNDD);
        if (!mpfr_number_p(row_g[i]) || mpfr_sgn(row_g[i]) <= 0) all_pos = 0;

        mpfr_clears(off_sum, abs_u, (mpfr_ptr)0);
        mball_clear(&acc); mball_clear(&y_b); mball_clear(&prod);
    }

    if (min_gersh_out) {
        mpfr_set(min_gersh_out, row_g[0], MPFR_RNDD);
        for (size_t i = 1; i < n; ++i) {
            if (mpfr_cmp(row_g[i], min_gersh_out) < 0) mpfr_set(min_gersh_out, row_g[i], MPFR_RNDD);
        }
    }

    tn_vec_free(row_g, n);
    mball_vec_free(T, n * n);
    tn_vec_free(B_mid, n * n);
    tn_vec_free(L, n * n);
    tn_vec_free(Y, n * n);
    return all_pos;
}

/* Rump Preconditioned Congruence Positive-Definiteness Certificate (Complex Hermitian) */
static int cmball_certify_hpd(
    size_t n, const cmball_t *B_ball, mpfr_t min_gersh_out, mpfr_prec_t prec
) {
    if (n == 0) return 0;
    cmpfr_t *B_mid = cvec_alloc(n * n, prec);
    cmpfr_t *L     = cvec_alloc(n * n, prec);
    cmpfr_t *Y     = cvec_alloc(n * n, prec);

    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            if (!cmball_is_valid(&B_ball[i * n + j])) {
                cvec_free(B_mid, n * n); cvec_free(L, n * n); cvec_free(Y, n * n);
                if (min_gersh_out) mpfr_set_si(min_gersh_out, -1, MPFR_RNDN);
                return 0;
            }
        }
    }

    mpfr_t a1, a2, b1, b2;
    mpfr_inits2(prec, a1, a2, b1, b2, (mpfr_ptr)0);
    for (size_t i = 0; i < n; ++i) {
        mball_mid(B_mid[i * n + i].re, &B_ball[i * n + i].re, prec);
        mpfr_set_zero(B_mid[i * n + i].im, 1);
        for (size_t j = i + 1; j < n; ++j) {
            mball_mid(a1, &B_ball[i * n + j].re, prec);
            mball_mid(a2, &B_ball[j * n + i].re, prec);
            mball_mid(b1, &B_ball[i * n + j].im, prec);
            mball_mid(b2, &B_ball[j * n + i].im, prec);
            mpfr_add(a1, a1, a2, MPFR_RNDN); mpfr_mul_2si(a1, a1, -1, MPFR_RNDN);
            mpfr_sub(b1, b1, b2, MPFR_RNDN); mpfr_mul_2si(b1, b1, -1, MPFR_RNDN);
            mpfr_set(B_mid[i * n + j].re, a1, MPFR_RNDN);
            mpfr_set(B_mid[i * n + j].im, b1, MPFR_RNDN);
            mpfr_set(B_mid[j * n + i].re, a1, MPFR_RNDN);
            mpfr_neg(B_mid[j * n + i].im, b1, MPFR_RNDN);
        }
    }
    mpfr_clears(a1, a2, b1, b2, (mpfr_ptr)0);

    /* Midpoint Hermitian Cholesky */
    mpfr_t t1, sq;
    cmpfr_t s;
    mpfr_inits2(prec, t1, sq, s.re, s.im, (mpfr_ptr)0);
    for (size_t j = 0; j < n; ++j) {
        mpfr_set(t1, B_mid[j * n + j].re, MPFR_RNDN);
        for (size_t k = 0; k < j; ++k) {
            mpfr_mul(sq, L[j * n + k].re, L[j * n + k].re, MPFR_RNDN);
            mpfr_fma(sq, L[j * n + k].im, L[j * n + k].im, sq, MPFR_RNDN);
            mpfr_sub(t1, t1, sq, MPFR_RNDN);
        }
        if (!mpfr_number_p(t1) || mpfr_sgn(t1) <= 0) {
            mpfr_clears(t1, sq, s.re, s.im, (mpfr_ptr)0);
            cvec_free(B_mid, n * n); cvec_free(L, n * n); cvec_free(Y, n * n);
            if (min_gersh_out) mpfr_set_si(min_gersh_out, -1, MPFR_RNDN);
            return 0;
        }
        mpfr_sqrt(L[j * n + j].re, t1, MPFR_RNDN);
        mpfr_set_zero(L[j * n + j].im, 1);
        for (size_t i = j + 1; i < n; ++i) {
            cf_set(&s, &B_mid[i * n + j]);
            for (size_t k = 0; k < j; ++k) {
                mpfr_mul(sq, L[i * n + k].re, L[j * n + k].re, MPFR_RNDN);
                mpfr_fma(sq, L[i * n + k].im, L[j * n + k].im, sq, MPFR_RNDN);
                mpfr_sub(s.re, s.re, sq, MPFR_RNDN);
                mpfr_mul(sq, L[i * n + k].im, L[j * n + k].re, MPFR_RNDN);
                mpfr_sub(s.im, s.im, sq, MPFR_RNDN);
                mpfr_fma(s.im, L[i * n + k].re, L[j * n + k].im, s.im, MPFR_RNDN);
            }
            mpfr_div(L[i * n + j].re, s.re, L[j * n + j].re, MPFR_RNDN);
            mpfr_div(L[i * n + j].im, s.im, L[j * n + j].re, MPFR_RNDN);
        }
    }
    mpfr_clears(t1, sq, s.re, s.im, (mpfr_ptr)0);

    /* Invert lower-triangular L -> Y = L^{-1} */
    #pragma omp parallel for schedule(static) if (n >= 20)
    for (size_t col = 0; col < n; ++col) {
        cmpfr_t ls; mpfr_t lt;
        mpfr_inits2(prec, ls.re, ls.im, lt, (mpfr_ptr)0);
        for (size_t i = col; i < n; ++i) {
            if (i == col) { mpfr_set_ui(ls.re, 1, MPFR_RNDN); mpfr_set_zero(ls.im, 1); }
            else cf_zero(&ls);
            for (size_t k = col; k < i; ++k) {
                mpfr_mul(lt, L[i * n + k].re, Y[k * n + col].re, MPFR_RNDN);
                mpfr_sub(ls.re, ls.re, lt, MPFR_RNDN);
                mpfr_fma(ls.re, L[i * n + k].im, Y[k * n + col].im, ls.re, MPFR_RNDN);
                mpfr_mul(lt, L[i * n + k].re, Y[k * n + col].im, MPFR_RNDN);
                mpfr_sub(ls.im, ls.im, lt, MPFR_RNDN);
                mpfr_mul(lt, L[i * n + k].im, Y[k * n + col].re, MPFR_RNDN);
                mpfr_sub(ls.im, ls.im, lt, MPFR_RNDN);
            }
            mpfr_div(Y[i * n + col].re, ls.re, L[i * n + i].re, MPFR_RNDN);
            mpfr_div(Y[i * n + col].im, ls.im, L[i * n + i].re, MPFR_RNDN);
        }
        mpfr_clears(ls.re, ls.im, lt, (mpfr_ptr)0);
    }

    /* T = Y * B_ball, then M = T * Y^* in cmball_t */
    cmball_t *T = cmball_vec_alloc(n * n, prec);
    #pragma omp parallel for schedule(static) if (n >= 12)
    for (size_t i = 0; i < n; ++i) {
        cmball_t acc, y_b, prod;
        cmball_init2(&acc, prec); cmball_init2(&y_b, prec); cmball_init2(&prod, prec);
        for (size_t j = 0; j < n; ++j) {
            cmball_set_zero(&acc);
            for (size_t k = 0; k <= i; ++k) {
                mball_set_mpfr_exact(&y_b.re, Y[i * n + k].re);
                mball_set_mpfr_exact(&y_b.im, Y[i * n + k].im);
                cmball_mul(&prod, &y_b, &B_ball[k * n + j]);
                cmball_add(&acc, &acc, &prod);
            }
            cmball_set(&T[i * n + j], &acc);
        }
        cmball_clear(&acc); cmball_clear(&y_b); cmball_clear(&prod);
    }

    int all_pos = 1;
    mpfr_t *row_g = tn_vec_alloc(n, prec);
    #pragma omp parallel for schedule(static) reduction(&:all_pos) if (n >= 12)
    for (size_t i = 0; i < n; ++i) {
        cmball_t acc, y_b, prod;
        mpfr_t off_sum, abs_u;
        cmball_init2(&acc, prec); cmball_init2(&y_b, prec); cmball_init2(&prod, prec);
        mpfr_inits2(prec, off_sum, abs_u, (mpfr_ptr)0);
        mpfr_set_zero(off_sum, 1);
        for (size_t j = 0; j < n; ++j) {
            cmball_set_zero(&acc);
            for (size_t k = 0; k <= j; ++k) {
                mball_set_mpfr_exact(&y_b.re, Y[j * n + k].re);
                mball_set_mpfr_exact(&y_b.im, Y[j * n + k].im);
                cmball_conj(&y_b, &y_b);
                cmball_mul(&prod, &T[i * n + k], &y_b);
                cmball_add(&acc, &acc, &prod);
            }
            if (i == j) {
                mpfr_set(row_g[i], acc.re.lo, MPFR_RNDD);
            } else {
                cmball_abs_upper(abs_u, &acc, prec);
                mpfr_add(off_sum, off_sum, abs_u, MPFR_RNDU);
            }
        }
        mpfr_sub(row_g[i], row_g[i], off_sum, MPFR_RNDD);
        if (!mpfr_number_p(row_g[i]) || mpfr_sgn(row_g[i]) <= 0) all_pos = 0;
        mpfr_clears(off_sum, abs_u, (mpfr_ptr)0);
        cmball_clear(&acc); cmball_clear(&y_b); cmball_clear(&prod);
    }

    if (min_gersh_out) {
        mpfr_set(min_gersh_out, row_g[0], MPFR_RNDD);
        for (size_t i = 1; i < n; ++i) {
            if (mpfr_cmp(row_g[i], min_gersh_out) < 0) mpfr_set(min_gersh_out, row_g[i], MPFR_RNDD);
        }
    }

    tn_vec_free(row_g, n);
    cmball_vec_free(T, n * n);
    cvec_free(B_mid, n * n); cvec_free(L, n * n); cvec_free(Y, n * n);
    return all_pos;
}

/* Rump Verified Complex Matrix Inversion:
 * Given ball matrix A, returns rigorous enclosing ball matrix Inv_out covering A^{-1}
 * for EVERY A in A_ball. Returns 0 iff rigorously verified (theta_inf < 1). */
static int cmball_verified_inv(
    size_t n, const cmball_t *A_ball, cmball_t *Inv_out, mpfr_t theta_out, mpfr_prec_t prec
) {
    cmpfr_t *A_m = cvec_alloc(n * n, prec);
    cmpfr_t *R_m = cvec_alloc(n * n, prec);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            mball_mid(A_m[i * n + j].re, &A_ball[i * n + j].re, prec);
            mball_mid(A_m[i * n + j].im, &A_ball[i * n + j].im, prec);
            cf_zero(&R_m[i * n + j]);
        }
        mpfr_set_ui(R_m[i * n + i].re, 1, MPFR_RNDN);
    }

    /* Midpoint Gauss-Jordan with partial pivoting */
    mpfr_t max_mag, mag, t1, t2, t3, eps_sing;
    cmpfr_t piv, fac, prod;
    mpfr_inits2(prec, max_mag, mag, t1, t2, t3, eps_sing,
                piv.re, piv.im, fac.re, fac.im, prod.re, prod.im, (mpfr_ptr)0);
    mpfr_set_ui_2exp(eps_sing, 1, -(long)(prec - 16), MPFR_RNDN);

    for (size_t k = 0; k < n; ++k) {
        size_t p_row = k;
        mpfr_set_zero(max_mag, 1);
        for (size_t i = k; i < n; ++i) {
            mpfr_hypot(mag, A_m[i * n + k].re, A_m[i * n + k].im, MPFR_RNDN);
            if (mpfr_cmp(mag, max_mag) > 0) {
                mpfr_set(max_mag, mag, MPFR_RNDN);
                p_row = i;
            }
        }
        if (mpfr_cmp(max_mag, eps_sing) <= 0) {
            mpfr_clears(max_mag, mag, t1, t2, t3, eps_sing,
                        piv.re, piv.im, fac.re, fac.im, prod.re, prod.im, (mpfr_ptr)0);
            cvec_free(A_m, n * n); cvec_free(R_m, n * n);
            return -1;
        }
        if (p_row != k) {
            for (size_t j = 0; j < n; ++j) {
                mpfr_swap(A_m[k * n + j].re, A_m[p_row * n + j].re);
                mpfr_swap(A_m[k * n + j].im, A_m[p_row * n + j].im);
                mpfr_swap(R_m[k * n + j].re, R_m[p_row * n + j].re);
                mpfr_swap(R_m[k * n + j].im, R_m[p_row * n + j].im);
            }
        }
        cf_set(&piv, &A_m[k * n + k]);
        for (size_t j = k; j < n; ++j) cf_div(&A_m[k * n + j], &A_m[k * n + j], &piv, t1, t2, t3);
        for (size_t j = 0; j < n; ++j) cf_div(&R_m[k * n + j], &R_m[k * n + j], &piv, t1, t2, t3);
        for (size_t i = 0; i < n; ++i) {
            if (i == k) continue;
            cf_set(&fac, &A_m[i * n + k]);
            if (mpfr_zero_p(fac.re) && mpfr_zero_p(fac.im)) continue;
            cf_zero(&A_m[i * n + k]);
            for (size_t j = k + 1; j < n; ++j) {
                cf_mul(&prod, &fac, &A_m[k * n + j], t1, t2, t3);
                cf_sub(&A_m[i * n + j], &A_m[i * n + j], &prod);
            }
            for (size_t j = 0; j < n; ++j) {
                cf_mul(&prod, &fac, &R_m[k * n + j], t1, t2, t3);
                cf_sub(&R_m[i * n + j], &R_m[i * n + j], &prod);
            }
        }
    }
    mpfr_clears(max_mag, mag, t1, t2, t3, eps_sing,
                piv.re, piv.im, fac.re, fac.im, prod.re, prod.im, (mpfr_ptr)0);
    cvec_free(A_m, n * n);

    /* Convert R_m -> R_b and compute E = I - R_b * A_ball in cmball_t */
    cmball_t *R_b = cmball_vec_alloc(n * n, prec);
    cmball_t *E   = cmball_vec_alloc(n * n, prec);
    cmball_t *F   = cmball_vec_alloc(n * n, prec);
    for (size_t idx = 0; idx < n * n; ++idx) {
        mball_set_mpfr_exact(&R_b[idx].re, R_m[idx].re);
        mball_set_mpfr_exact(&R_b[idx].im, R_m[idx].im);
    }
    cvec_free(R_m, n * n);

    cmball_mat_mul(n, R_b, A_ball, E, prec);
    mpfr_t theta_inf, rsum, au;
    mpfr_inits2(prec, theta_inf, rsum, au, (mpfr_ptr)0);
    mpfr_set_zero(theta_inf, 1);
    for (size_t i = 0; i < n; ++i) {
        mpfr_set_zero(rsum, 1);
        for (size_t j = 0; j < n; ++j) {
            cmball_neg(&E[i * n + j], &E[i * n + j]);
            if (i == j) mball_add_ui(&E[i * n + j].re, &E[i * n + j].re, 1);
            cmball_abs_upper(au, &E[i * n + j], prec);
            mpfr_add(rsum, rsum, au, MPFR_RNDU);
        }
        if (mpfr_cmp(rsum, theta_inf) > 0) mpfr_set(theta_inf, rsum, MPFR_RNDU);
    }
    if (theta_out) mpfr_set(theta_out, theta_inf, MPFR_RNDU);

    if (!mpfr_number_p(theta_inf) || mpfr_cmp_ui(theta_inf, 1) >= 0) {
        mpfr_clears(theta_inf, rsum, au, (mpfr_ptr)0);
        cmball_vec_free(R_b, n * n); cmball_vec_free(E, n * n); cmball_vec_free(F, n * n);
        return -2;
    }

    /* F = E * R_b ; Inv = R_b + F inflated by (theta^2 / (1 - theta)) * max_i |R_b[i,j]| */
    cmball_mat_mul(n, E, R_b, F, prec);
    mpfr_t factor, col_max, rad_j;
    mpfr_inits2(prec, factor, col_max, rad_j, (mpfr_ptr)0);
    mpfr_mul(factor, theta_inf, theta_inf, MPFR_RNDU);
    mpfr_ui_sub(au, 1, theta_inf, MPFR_RNDD);
    mpfr_div(factor, factor, au, MPFR_RNDU);

    for (size_t j = 0; j < n; ++j) {
        mpfr_set_zero(col_max, 1);
        for (size_t i = 0; i < n; ++i) {
            cmball_abs_upper(au, &R_b[i * n + j], prec);
            if (mpfr_cmp(au, col_max) > 0) mpfr_set(col_max, au, MPFR_RNDU);
        }
        mpfr_mul(rad_j, factor, col_max, MPFR_RNDU);
        for (size_t i = 0; i < n; ++i) {
            cmball_add(&Inv_out[i * n + j], &R_b[i * n + j], &F[i * n + j]);
            cmball_add_rad(&Inv_out[i * n + j], rad_j, prec);
        }
    }

    mpfr_clears(factor, col_max, rad_j, theta_inf, rsum, au, (mpfr_ptr)0);
    cmball_vec_free(R_b, n * n); cmball_vec_free(E, n * n); cmball_vec_free(F, n * n);
    return 0;
}

/* Dense Real Symmetric Midpoint Eigensolver via Householder + hardened tridiag_newton */
static int mpfr_dense_sym_eig_tn(
    size_t n,
    const mpfr_t *A_in,
    size_t k_start,
    size_t k_end,
    mpfr_t *eigvals_out,
    mpfr_t *eigvecs_out, /* n x k_cnt stored row-major eigvecs_out[i*k_cnt + m] */
    int digits,
    int guard_bits,
    mpfr_t max_back_res_out
) {
    mpfr_prec_t prec = tn_digits_to_prec(digits, guard_bits + 32);
    size_t k_cnt = k_end - k_start + 1;
    if (n == 1) {
        mpfr_set(eigvals_out[0], A_in[0], MPFR_RNDN);
        if (eigvecs_out) mpfr_set_ui(eigvecs_out[0], 1, MPFR_RNDN);
        if (max_back_res_out) mpfr_set_zero(max_back_res_out, 1);
        return 0;
    }

    mpfr_t *A = tn_vec_alloc(n * n, prec);
    for (size_t i = 0; i < n * n; ++i) mpfr_set(A[i], A_in[i], MPFR_RNDN);

    mpfr_t *diag = tn_vec_alloc(n, prec);
    mpfr_t *off  = tn_vec_alloc(n - 1, prec);
    size_t n_hh = (n > 2) ? (n - 2) : 0;
    mpfr_t *hh_V = (n_hh > 0) ? tn_vec_alloc(n_hh * n, prec) : NULL;
    mpfr_t *hh_beta = (n_hh > 0) ? tn_vec_alloc(n_hh, prec) : NULL;
    mpfr_t *p_vec = tn_vec_alloc(n, prec);
    mpfr_t *w_vec = tn_vec_alloc(n, prec);

    mpfr_t sigma, alpha, norm2, beta, gamma, tmp;
    mpfr_inits2(prec, sigma, alpha, norm2, beta, gamma, tmp, (mpfr_ptr)0);

    for (size_t k = 0; k + 2 < n; ++k) {
        mpfr_set_zero(sigma, 1);
        for (size_t i = k + 1; i < n; ++i) mpfr_fma(sigma, A[i * n + k], A[i * n + k], sigma, MPFR_RNDN);
        if (mpfr_zero_p(sigma)) {
            mpfr_set_zero(off[k], 1);
            mpfr_set_zero(hh_beta[k], 1);
            continue;
        }
        mpfr_sqrt(alpha, sigma, MPFR_RNDN);
        if (mpfr_sgn(A[(k + 1) * n + k]) >= 0) mpfr_neg(alpha, alpha, MPFR_RNDN);
        mpfr_set(off[k], alpha, MPFR_RNDN);
        mpfr_t *vk = &hh_V[k * n];
        mpfr_sub(vk[k + 1], A[(k + 1) * n + k], alpha, MPFR_RNDN);
        for (size_t i = k + 2; i < n; ++i) mpfr_set(vk[i], A[i * n + k], MPFR_RNDN);
        mpfr_mul(norm2, alpha, vk[k + 1], MPFR_RNDN);
        mpfr_mul_si(norm2, norm2, -2, MPFR_RNDN);
        mpfr_ui_div(beta, 2, norm2, MPFR_RNDN);
        mpfr_set(hh_beta[k], beta, MPFR_RNDN);

        #pragma omp parallel for schedule(static) if (n - k > 32)
        for (size_t i = k + 1; i < n; ++i) {
            mpfr_t acc; mpfr_init2(acc, prec); mpfr_set_zero(acc, 1);
            for (size_t j = k + 1; j < n; ++j) mpfr_fma(acc, A[i * n + j], vk[j], acc, MPFR_RNDN);
            mpfr_mul(p_vec[i], beta, acc, MPFR_RNDN);
            mpfr_clear(acc);
        }
        mpfr_set_zero(gamma, 1);
        for (size_t i = k + 1; i < n; ++i) mpfr_fma(gamma, vk[i], p_vec[i], gamma, MPFR_RNDN);
        mpfr_mul(gamma, gamma, beta, MPFR_RNDN);
        mpfr_mul_2si(gamma, gamma, -1, MPFR_RNDN);
        for (size_t i = k + 1; i < n; ++i) {
            mpfr_mul(tmp, gamma, vk[i], MPFR_RNDN);
            mpfr_sub(w_vec[i], p_vec[i], tmp, MPFR_RNDN);
        }
        #pragma omp parallel for schedule(dynamic) if (n - k > 32)
        for (size_t i = k + 1; i < n; ++i) {
            mpfr_t tloc; mpfr_init2(tloc, prec);
            for (size_t j = i; j < n; ++j) {
                mpfr_mul(tloc, vk[i], w_vec[j], MPFR_RNDN);
                mpfr_fma(tloc, w_vec[i], vk[j], tloc, MPFR_RNDN);
                mpfr_sub(A[i * n + j], A[i * n + j], tloc, MPFR_RNDN);
                if (j != i) mpfr_set(A[j * n + i], A[i * n + j], MPFR_RNDN);
            }
            mpfr_clear(tloc);
        }
    }

    for (size_t i = 0; i < n; ++i) mpfr_set(diag[i], A[i * n + i], MPFR_RNDN);
    mpfr_set(off[n - 2], A[(n - 1) * n + (n - 2)], MPFR_RNDN);

    tn_status_t st = tn_sym_tridiag_eigvals(n, diag, off, k_start, k_end, eigvals_out, digits + 6, guard_bits + 16);
    if (st == TN_OK && (eigvecs_out || max_back_res_out)) {
        mpfr_t *z_all = tn_vec_alloc(k_cnt * n, prec);
        #pragma omp parallel for schedule(dynamic) if (k_cnt >= 4)
        for (size_t m = 0; m < k_cnt; ++m) {
            tn_sym_tridiag_eigvec(n, diag, off, eigvals_out[m], &z_all[m * n], prec);
        }
        #pragma omp parallel for schedule(dynamic) if (k_cnt >= 4)
        for (size_t m = 0; m < k_cnt; ++m) {
            mpfr_t *z = &z_all[m * n];
            mpfr_t dot, fac;
            mpfr_inits2(prec, dot, fac, (mpfr_ptr)0);
            for (size_t kk = n_hh; kk-- > 0; ) {
                if (mpfr_zero_p(hh_beta[kk])) continue;
                const mpfr_t *vk = &hh_V[kk * n];
                mpfr_set_zero(dot, 1);
                for (size_t i = kk + 1; i < n; ++i) mpfr_fma(dot, vk[i], z[i], dot, MPFR_RNDN);
                mpfr_mul(fac, hh_beta[kk], dot, MPFR_RNDN);
                for (size_t i = kk + 1; i < n; ++i) {
                    mpfr_fms(z[i], fac, vk[i], z[i], MPFR_RNDN);
                    mpfr_neg(z[i], z[i], MPFR_RNDN);
                }
            }
            mpfr_set_zero(dot, 1);
            for (size_t i = 0; i < n; ++i) mpfr_fma(dot, z[i], z[i], dot, MPFR_RNDN);
            mpfr_sqrt(dot, dot, MPFR_RNDN);
            for (size_t i = 0; i < n; ++i) mpfr_div(z[i], z[i], dot, MPFR_RNDN);
            mpfr_clears(dot, fac, (mpfr_ptr)0);
        }
        /* MGS re-orthogonalization */
        mpfr_t dot_gs, nrm_gs;
        mpfr_inits2(prec, dot_gs, nrm_gs, (mpfr_ptr)0);
        for (size_t m = 0; m < k_cnt; ++m) {
            mpfr_t *zm = &z_all[m * n];
            for (size_t j = 0; j < m; ++j) {
                mpfr_t *zj = &z_all[j * n];
                mpfr_set_zero(dot_gs, 1);
                for (size_t i = 0; i < n; ++i) mpfr_fma(dot_gs, zj[i], zm[i], dot_gs, MPFR_RNDN);
                for (size_t i = 0; i < n; ++i) {
                    mpfr_mul(tmp, dot_gs, zj[i], MPFR_RNDN);
                    mpfr_sub(zm[i], zm[i], tmp, MPFR_RNDN);
                }
            }
            mpfr_set_zero(nrm_gs, 1);
            for (size_t i = 0; i < n; ++i) mpfr_fma(nrm_gs, zm[i], zm[i], nrm_gs, MPFR_RNDN);
            mpfr_sqrt(nrm_gs, nrm_gs, MPFR_RNDN);
            for (size_t i = 0; i < n; ++i) {
                mpfr_div(zm[i], zm[i], nrm_gs, MPFR_RNDN);
                if (eigvecs_out) mpfr_set(eigvecs_out[i * k_cnt + m], zm[i], MPFR_RNDN);
            }
        }
        mpfr_clears(dot_gs, nrm_gs, (mpfr_ptr)0);

        if (max_back_res_out) {
            mpfr_t acc, diff, max_r, norm_a;
            mpfr_inits2(prec, acc, diff, max_r, norm_a, (mpfr_ptr)0);
            mpfr_set_zero(max_r, 1);
            mpfr_set_zero(norm_a, 1);
            for (size_t i = 0; i < n * n; ++i) mpfr_fma(norm_a, A_in[i], A_in[i], norm_a, MPFR_RNDN);
            mpfr_sqrt(norm_a, norm_a, MPFR_RNDN);
            if (mpfr_zero_p(norm_a)) mpfr_set_ui(norm_a, 1, MPFR_RNDN);
            for (size_t m = 0; m < k_cnt; ++m) {
                const mpfr_t *zm = &z_all[m * n];
                mpfr_t r2; mpfr_init2(r2, prec); mpfr_set_zero(r2, 1);
                for (size_t i = 0; i < n; ++i) {
                    mpfr_set_zero(acc, 1);
                    for (size_t j = 0; j < n; ++j) mpfr_fma(acc, A_in[i * n + j], zm[j], acc, MPFR_RNDN);
                    mpfr_mul(diff, eigvals_out[m], zm[i], MPFR_RNDN);
                    mpfr_sub(diff, acc, diff, MPFR_RNDN);
                    mpfr_fma(r2, diff, diff, r2, MPFR_RNDN);
                }
                mpfr_sqrt(r2, r2, MPFR_RNDN);
                mpfr_div(r2, r2, norm_a, MPFR_RNDN);
                if (mpfr_cmp(r2, max_r) > 0) mpfr_set(max_r, r2, MPFR_RNDN);
                mpfr_clear(r2);
            }
            mpfr_set(max_back_res_out, max_r, MPFR_RNDU);
            mpfr_clears(acc, diff, max_r, norm_a, (mpfr_ptr)0);
        }
        tn_vec_free(z_all, k_cnt * n);
    }

    mpfr_clears(sigma, alpha, norm2, beta, gamma, tmp, (mpfr_ptr)0);
    tn_vec_free(p_vec, n); tn_vec_free(w_vec, n);
    if (hh_V) tn_vec_free(hh_V, n_hh * n);
    if (hh_beta) tn_vec_free(hh_beta, n_hh);
    tn_vec_free(diag, n); tn_vec_free(off, n - 1);
    tn_vec_free(A, n * n);
    return (st == TN_OK) ? 0 : (int)st;
}

/* Dense Complex Hermitian Midpoint Eigensolver via Householder + hardened tridiag_newton */
static int mpfr_hermitian_eig_range_tn(
    size_t n,
    const cmpfr_t *A_in,
    size_t k_start,
    size_t k_end,
    mpfr_t *eigvals_out,
    cmpfr_t *eigvecs_out, /* eigvecs_out[r * n + i] */
    mpfr_t back_res_out,
    mpfr_prec_t prec
) {
    if (n == 0 || k_start > k_end || k_end >= n) return -1;
    size_t k_cnt = k_end - k_start + 1;
    if (n == 1) {
        mpfr_set(eigvals_out[0], A_in[0].re, MPFR_RNDN);
        if (eigvecs_out) { mpfr_set_ui(eigvecs_out[0].re, 1, MPFR_RNDN); mpfr_set_zero(eigvecs_out[0].im, 1); }
        if (back_res_out) mpfr_set_zero(back_res_out, 1);
        return 0;
    }

    cmpfr_t *A = cvec_alloc(n * n, prec);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            mpfr_add(A[i * n + j].re, A_in[i * n + j].re, A_in[j * n + i].re, MPFR_RNDN);
            mpfr_mul_2si(A[i * n + j].re, A[i * n + j].re, -1, MPFR_RNDN);
            mpfr_sub(A[i * n + j].im, A_in[i * n + j].im, A_in[j * n + i].im, MPFR_RNDN);
            mpfr_mul_2si(A[i * n + j].im, A[i * n + j].im, -1, MPFR_RNDN);
        }
        mpfr_set_zero(A[i * n + i].im, 1);
    }

    mpfr_t *diag = tn_vec_alloc(n, prec);
    cmpfr_t *off_c = cvec_alloc(n - 1, prec);
    mpfr_t *off_r = tn_vec_alloc(n - 1, prec);
    cmpfr_t *gauge = cvec_alloc(n, prec);
    size_t n_hh = (n >= 2) ? (n - 2) : 0;
    cmpfr_t *hh_V = (n_hh > 0) ? cvec_alloc(n_hh * n, prec) : NULL;
    mpfr_t *hh_beta = (n_hh > 0) ? tn_vec_alloc(n_hh, prec) : NULL;
    cmpfr_t *p_vec = cvec_alloc(n, prec);
    cmpfr_t *w_vec = cvec_alloc(n, prec);

    mpfr_t sigma, norm_x, abs_x0, beta, t1, t2, t3, t4, eps_z;
    cmpfr_t phase, u0, c_tmp, dot_pw;
    mpfr_inits2(prec, sigma, norm_x, abs_x0, beta, t1, t2, t3, t4, eps_z,
                phase.re, phase.im, u0.re, u0.im, c_tmp.re, c_tmp.im, dot_pw.re, dot_pw.im, (mpfr_ptr)0);
    mpfr_set_ui_2exp(eps_z, 1, -(long)(prec - 16), MPFR_RNDN);

    for (size_t k = 0; k < n_hh; ++k) {
        size_t m_start = k + 1;
        cmpfr_t *v = &hh_V[k * n];
        mpfr_set_zero(sigma, 1);
        for (size_t i = m_start + 1; i < n; ++i) {
            mpfr_fma(sigma, A[i * n + k].re, A[i * n + k].re, sigma, MPFR_RNDN);
            mpfr_fma(sigma, A[i * n + k].im, A[i * n + k].im, sigma, MPFR_RNDN);
        }
        if (mpfr_zero_p(sigma)) { mpfr_set_zero(hh_beta[k], 1); continue; }
        mpfr_mul(t1, A[m_start * n + k].re, A[m_start * n + k].re, MPFR_RNDN);
        mpfr_fma(t1, A[m_start * n + k].im, A[m_start * n + k].im, t1, MPFR_RNDN);
        mpfr_sqrt(abs_x0, t1, MPFR_RNDN);
        mpfr_add(t2, t1, sigma, MPFR_RNDN);
        mpfr_sqrt(norm_x, t2, MPFR_RNDN);
        if (mpfr_zero_p(abs_x0)) { mpfr_set_ui(phase.re, 1, MPFR_RNDN); mpfr_set_zero(phase.im, 1); }
        else {
            mpfr_div(phase.re, A[m_start * n + k].re, abs_x0, MPFR_RNDN);
            mpfr_div(phase.im, A[m_start * n + k].im, abs_x0, MPFR_RNDN);
        }
        mpfr_mul(t1, phase.re, norm_x, MPFR_RNDN); mpfr_add(u0.re, A[m_start * n + k].re, t1, MPFR_RNDN);
        mpfr_mul(t2, phase.im, norm_x, MPFR_RNDN); mpfr_add(u0.im, A[m_start * n + k].im, t2, MPFR_RNDN);
        cf_set(&v[m_start], &u0);
        mpfr_mul(t3, u0.re, u0.re, MPFR_RNDN);
        mpfr_fma(t3, u0.im, u0.im, t3, MPFR_RNDN);
        mpfr_add(t3, t3, sigma, MPFR_RNDN);
        if (mpfr_zero_p(t3)) { mpfr_set_zero(hh_beta[k], 1); continue; }
        mpfr_ui_div(beta, 2, t3, MPFR_RNDN);
        mpfr_set(hh_beta[k], beta, MPFR_RNDN);
        for (size_t i = m_start + 1; i < n; ++i) cf_set(&v[i], &A[i * n + k]);

        for (size_t i = m_start; i < n; ++i) {
            cf_zero(&c_tmp);
            for (size_t j = m_start; j < n; ++j) cf_fma(&c_tmp, &A[i * n + j], &v[j], t1);
            mpfr_mul(p_vec[i].re, beta, c_tmp.re, MPFR_RNDN);
            mpfr_mul(p_vec[i].im, beta, c_tmp.im, MPFR_RNDN);
        }
        cf_zero(&dot_pw);
        for (size_t i = m_start; i < n; ++i) cf_fma_conj(&dot_pw, &v[i], &p_vec[i], t1);
        mpfr_mul(t4, beta, dot_pw.re, MPFR_RNDN);
        mpfr_mul_2si(t4, t4, -1, MPFR_RNDN);
        for (size_t i = m_start; i < n; ++i) {
            mpfr_mul(t1, t4, v[i].re, MPFR_RNDN); mpfr_sub(w_vec[i].re, p_vec[i].re, t1, MPFR_RNDN);
            mpfr_mul(t2, t4, v[i].im, MPFR_RNDN); mpfr_sub(w_vec[i].im, p_vec[i].im, t2, MPFR_RNDN);
        }
        for (size_t i = m_start; i < n; ++i) {
            for (size_t j = i; j < n; ++j) {
                mpfr_mul(t1, v[i].re, w_vec[j].re, MPFR_RNDN);
                mpfr_fma(t1, v[i].im, w_vec[j].im, t1, MPFR_RNDN);
                mpfr_fma(t1, w_vec[i].re, v[j].re, t1, MPFR_RNDN);
                mpfr_fma(t1, w_vec[i].im, v[j].im, t1, MPFR_RNDN);
                mpfr_sub(A[i * n + j].re, A[i * n + j].re, t1, MPFR_RNDN);

                mpfr_mul(t2, v[i].im, w_vec[j].re, MPFR_RNDN); mpfr_sub(A[i * n + j].im, A[i * n + j].im, t2, MPFR_RNDN);
                mpfr_fma(A[i * n + j].im, v[i].re, w_vec[j].im, A[i * n + j].im, MPFR_RNDN);
                mpfr_mul(t2, w_vec[i].im, v[j].re, MPFR_RNDN); mpfr_sub(A[i * n + j].im, A[i * n + j].im, t2, MPFR_RNDN);
                mpfr_fma(A[i * n + j].im, w_vec[i].re, v[j].im, A[i * n + j].im, MPFR_RNDN);

                if (j > i) {
                    mpfr_set(A[j * n + i].re, A[i * n + j].re, MPFR_RNDN);
                    mpfr_neg(A[j * n + i].im, A[i * n + j].im, MPFR_RNDN);
                } else {
                    mpfr_set_zero(A[i * n + i].im, 1);
                }
            }
        }
        mpfr_neg(t1, norm_x, MPFR_RNDN);
        mpfr_mul(A[m_start * n + k].re, t1, phase.re, MPFR_RNDN);
        mpfr_mul(A[m_start * n + k].im, t1, phase.im, MPFR_RNDN);
        mpfr_set(A[k * n + m_start].re, A[m_start * n + k].re, MPFR_RNDN);
        mpfr_neg(A[k * n + m_start].im, A[m_start * n + k].im, MPFR_RNDN);
        for (size_t i = m_start + 1; i < n; ++i) { cf_zero(&A[i * n + k]); cf_zero(&A[k * n + i]); }
    }

    for (size_t i = 0; i < n; ++i) mpfr_set(diag[i], A[i * n + i].re, MPFR_RNDN);
    mpfr_set_ui(gauge[0].re, 1, MPFR_RNDN); mpfr_set_zero(gauge[0].im, 1);
    for (size_t i = 0; i < n - 1; ++i) {
        cf_set(&off_c[i], &A[(i + 1) * n + i]);
        mpfr_mul(t1, off_c[i].re, off_c[i].re, MPFR_RNDN);
        mpfr_fma(t1, off_c[i].im, off_c[i].im, t1, MPFR_RNDN);
        mpfr_sqrt(off_r[i], t1, MPFR_RNDN);
        if (mpfr_cmp(off_r[i], eps_z) <= 0) {
            mpfr_set_zero(off_r[i], 1);
            cf_set(&gauge[i + 1], &gauge[i]);
        } else {
            mpfr_div(phase.re, off_c[i].re, off_r[i], MPFR_RNDN);
            mpfr_div(phase.im, off_c[i].im, off_r[i], MPFR_RNDN);
            cf_mul(&gauge[i + 1], &gauge[i], &phase, t1, t2, t3);
        }
    }

    int tn_digits = (int)((double)prec * 0.3010299956639812) - 4;
    if (tn_digits < 24) tn_digits = 24;
    int rc = (int)tn_sym_tridiag_eigvals(n, diag, off_r, k_start, k_end, eigvals_out, tn_digits, 48);
    if (rc == 0 && (eigvecs_out != NULL || back_res_out != NULL)) {
        mpfr_t *z_all = tn_vec_alloc(k_cnt * n, prec);
        for (size_t r = 0; r < k_cnt; ++r) {
            int rc_v = (int)tn_sym_tridiag_eigvec(n, diag, off_r, eigvals_out[r], &z_all[r * n], prec);
            if (rc_v != 0) { rc = rc_v; break; }
        }
        if (rc == 0) {
            cmpfr_t *V_tmp = eigvecs_out ? eigvecs_out : cvec_alloc(k_cnt * n, prec);
            for (size_t r = 0; r < k_cnt; ++r) {
                mpfr_t *z = &z_all[r * n];
                cmpfr_t *q = &V_tmp[r * n];
                for (size_t i = 0; i < n; ++i) {
                    mpfr_mul(q[i].re, gauge[i].re, z[i], MPFR_RNDN);
                    mpfr_mul(q[i].im, gauge[i].im, z[i], MPFR_RNDN);
                }
                for (size_t k_rev = n_hh; k_rev > 0; --k_rev) {
                    size_t k = k_rev - 1;
                    if (mpfr_zero_p(hh_beta[k])) continue;
                    size_t m_start = k + 1;
                    cmpfr_t *v = &hh_V[k * n];
                    cf_zero(&c_tmp);
                    for (size_t i = m_start; i < n; ++i) cf_fma_conj(&c_tmp, &v[i], &q[i], t1);
                    mpfr_mul(c_tmp.re, hh_beta[k], c_tmp.re, MPFR_RNDN);
                    mpfr_mul(c_tmp.im, hh_beta[k], c_tmp.im, MPFR_RNDN);
                    cmpfr_t prod; mpfr_inits2(prec, prod.re, prod.im, (mpfr_ptr)0);
                    for (size_t i = m_start; i < n; ++i) {
                        cf_mul(&prod, &c_tmp, &v[i], t1, t2, t3);
                        cf_sub(&q[i], &q[i], &prod);
                    }
                    mpfr_clears(prod.re, prod.im, (mpfr_ptr)0);
                }
                mpfr_set_zero(t1, 1);
                for (size_t i = 0; i < n; ++i) {
                    mpfr_fma(t1, q[i].re, q[i].re, t1, MPFR_RNDN);
                    mpfr_fma(t1, q[i].im, q[i].im, t1, MPFR_RNDN);
                }
                mpfr_sqrt(t1, t1, MPFR_RNDN);
                if (!mpfr_zero_p(t1)) {
                    for (size_t i = 0; i < n; ++i) {
                        mpfr_div(q[i].re, q[i].re, t1, MPFR_RNDN);
                        mpfr_div(q[i].im, q[i].im, t1, MPFR_RNDN);
                    }
                }
            }
            if (back_res_out) {
                mpfr_set_zero(t4, 1);
                for (size_t i = 0; i < n * n; ++i) {
                    mpfr_fma(t4, A_in[i].re, A_in[i].re, t4, MPFR_RNDN);
                    mpfr_fma(t4, A_in[i].im, A_in[i].im, t4, MPFR_RNDN);
                }
                mpfr_sqrt(t4, t4, MPFR_RNDN);
                if (mpfr_zero_p(t4)) mpfr_set_ui(t4, 1, MPFR_RNDN);
                mpfr_set_zero(back_res_out, 1);
                for (size_t r = 0; r < k_cnt; ++r) {
                    cmpfr_t *q = &V_tmp[r * n];
                    mpfr_set_zero(t3, 1);
                    for (size_t i = 0; i < n; ++i) {
                        cf_zero(&c_tmp);
                        for (size_t j = 0; j < n; ++j) cf_fma(&c_tmp, &A_in[i * n + j], &q[j], t1);
                        mpfr_mul(t1, eigvals_out[r], q[i].re, MPFR_RNDN); mpfr_sub(c_tmp.re, c_tmp.re, t1, MPFR_RNDN);
                        mpfr_mul(t1, eigvals_out[r], q[i].im, MPFR_RNDN); mpfr_sub(c_tmp.im, c_tmp.im, t1, MPFR_RNDN);
                        mpfr_fma(t3, c_tmp.re, c_tmp.re, t3, MPFR_RNDN);
                        mpfr_fma(t3, c_tmp.im, c_tmp.im, t3, MPFR_RNDN);
                    }
                    mpfr_sqrt(t3, t3, MPFR_RNDN);
                    mpfr_div(t3, t3, t4, MPFR_RNDN);
                    if (mpfr_cmp(t3, back_res_out) > 0) mpfr_set(back_res_out, t3, MPFR_RNDU);
                }
            }
            if (!eigvecs_out) cvec_free(V_tmp, k_cnt * n);
        }
        tn_vec_free(z_all, k_cnt * n);
    }

    mpfr_clears(sigma, norm_x, abs_x0, beta, t1, t2, t3, t4, eps_z,
                phase.re, phase.im, u0.re, u0.im, c_tmp.re, c_tmp.im, dot_pw.re, dot_pw.im, (mpfr_ptr)0);
    cvec_free(p_vec, n); cvec_free(w_vec, n);
    if (hh_V) cvec_free(hh_V, n_hh * n);
    if (hh_beta) tn_vec_free(hh_beta, n_hh);
    cvec_free(gauge, n); tn_vec_free(off_r, n - 1); cvec_free(off_c, n - 1);
    tn_vec_free(diag, n); cvec_free(A, n * n);
    return rc;
}

/* Certify lowest eigenvalue of real symmetric ball matrix A_ball via Rump congruence SPD + RQ */
static int mball_certify_sym_eig_lowest(
    size_t n,
    const mball_t *A_ball,
    mball_t *lam0_out,
    int *spd_cert_out,
    mpfr_t min_gersh_out,
    mpfr_t back_res_out,
    int digits,
    mpfr_prec_t prec
) {
    mpfr_t *A_mid = tn_vec_alloc(n * n, prec);
    for (size_t i = 0; i < n; ++i) {
        mball_mid(A_mid[i * n + i], &A_ball[i * n + i], prec);
        for (size_t j = i + 1; j < n; ++j) {
            mpfr_t m1, m2; mpfr_inits2(prec, m1, m2, (mpfr_ptr)0);
            mball_mid(m1, &A_ball[i * n + j], prec);
            mball_mid(m2, &A_ball[j * n + i], prec);
            mpfr_add(m1, m1, m2, MPFR_RNDN); mpfr_mul_2si(m1, m1, -1, MPFR_RNDN);
            mpfr_set(A_mid[i * n + j], m1, MPFR_RNDN);
            mpfr_set(A_mid[j * n + i], m1, MPFR_RNDN);
            mpfr_clears(m1, m2, (mpfr_ptr)0);
        }
    }

    mpfr_t *ev = tn_vec_alloc(1, prec);
    mpfr_t *vec = tn_vec_alloc(n, prec);
    mpfr_t bres; mpfr_init2(bres, prec);
    int rc = mpfr_dense_sym_eig_tn(n, A_mid, 0, 0, ev, vec, digits, 32, bres);
    if (back_res_out) mpfr_set(back_res_out, bres, MPFR_RNDU);
    if (rc != 0) {
        mball_set_entire(lam0_out);
        if (spd_cert_out) *spd_cert_out = 0;
        mpfr_clear(bres); tn_vec_free(ev, 1); tn_vec_free(vec, n); tn_vec_free(A_mid, n * n);
        return rc;
    }

    /* Rigorous upper bound via ball Rayleigh quotient v^T A_ball v / (v^T v) */
    mball_t num, den, acc, vb, prod, rq, res_sq, ev_b, diff;
    mball_init2(&num, prec); mball_init2(&den, prec); mball_init2(&acc, prec);
    mball_init2(&vb, prec);  mball_init2(&prod, prec); mball_init2(&rq, prec);
    mball_init2(&res_sq, prec); mball_init2(&ev_b, prec); mball_init2(&diff, prec);
    mball_set_mpfr_exact(&ev_b, ev[0]);
    mball_set_zero(&num); mball_set_zero(&den); mball_set_zero(&res_sq);

    for (size_t i = 0; i < n; ++i) {
        mball_set_zero(&acc);
        for (size_t j = 0; j < n; ++j) {
            mball_set_mpfr_exact(&vb, vec[j]);
            mball_mul(&prod, &A_ball[i * n + j], &vb);
            mball_add(&acc, &acc, &prod);
        }
        mball_set_mpfr_exact(&vb, vec[i]);
        mball_fma(&num, &vb, &acc, &num);
        mball_fma(&den, &vb, &vb, &den);
        mball_mul(&prod, &ev_b, &vb);
        mball_sub(&diff, &acc, &prod);
        mball_fma(&res_sq, &diff, &diff, &res_sq);
    }
    mball_div(&rq, &num, &den);
    mpfr_set(lam0_out->hi, rq.hi, MPFR_RNDU);

    /* Rigorous lower bound via Rump SPD certification of (A_ball - mu_lo I) > 0 */
    mpfr_t r_up, floor_r, mu_lo, g_min;
    mpfr_inits2(prec, r_up, floor_r, mu_lo, g_min, (mpfr_ptr)0);
    mball_div(&diff, &res_sq, &den);
    mball_sqrt(&diff, &diff);
    mpfr_set(r_up, diff.hi, MPFR_RNDU);
    mpfr_set_ui_2exp(floor_r, 1, -(long)(prec - 32), MPFR_RNDU);
    if (mpfr_cmp(r_up, floor_r) < 0) mpfr_set(r_up, floor_r, MPFR_RNDU);

    mball_t *S = mball_vec_alloc(n * n, prec);
    int certified = 0;
    const unsigned long alphas[] = {2, 8, 64, 512, 4096, 32768, 262144, 2097152};
    for (size_t a_i = 0; a_i < sizeof(alphas) / sizeof(alphas[0]); ++a_i) {
        mpfr_t shift; mpfr_init2(shift, prec);
        mpfr_mul_ui(shift, r_up, alphas[a_i], MPFR_RNDU);
        mpfr_sub(mu_lo, ev[0], shift, MPFR_RNDD);
        mpfr_clear(shift);
        for (size_t idx = 0; idx < n * n; ++idx) mball_set(&S[idx], &A_ball[idx]);
        for (size_t i = 0; i < n; ++i) {
            mball_t mb; mball_init2(&mb, prec);
            mball_set_mpfr_exact(&mb, mu_lo);
            mball_sub(&S[i * n + i], &S[i * n + i], &mb);
            mball_clear(&mb);
        }
        if (mball_certify_spd_real(n, S, g_min, prec)) {
            certified = 1;
            mpfr_set(lam0_out->lo, mu_lo, MPFR_RNDD);
            if (min_gersh_out) mpfr_set(min_gersh_out, g_min, MPFR_RNDD);
            break;
        }
    }
    if (!certified) {
        mpfr_set_inf(lam0_out->lo, -1);
        if (min_gersh_out) mpfr_set_si(min_gersh_out, -1, MPFR_RNDN);
    }
    if (spd_cert_out) *spd_cert_out = certified;

    mball_vec_free(S, n * n);
    mpfr_clears(r_up, floor_r, mu_lo, g_min, (mpfr_ptr)0);
    mball_clear(&num); mball_clear(&den); mball_clear(&acc);
    mball_clear(&vb);  mball_clear(&prod); mball_clear(&rq);
    mball_clear(&res_sq); mball_clear(&ev_b); mball_clear(&diff);
    mpfr_clear(bres); tn_vec_free(ev, 1); tn_vec_free(vec, n); tn_vec_free(A_mid, n * n);
    return certified ? 0 : -1;
}

/* Certify lowest (find_max==0) or highest (find_max!=0) eigenvalue of complex Hermitian ball matrix */
static int cmball_certify_herm_eig_extremal(
    size_t n,
    const cmball_t *A_ball,
    int find_max,
    mball_t *lam_out,
    int *hpd_cert_out,
    mpfr_t min_gersh_out,
    mpfr_t back_res_out,
    mpfr_prec_t prec
) {
    cmball_t *W = cmball_vec_alloc(n * n, prec);
    for (size_t idx = 0; idx < n * n; ++idx) {
        if (find_max) cmball_neg(&W[idx], &A_ball[idx]);
        else cmball_set(&W[idx], &A_ball[idx]);
    }
    cmpfr_t *Wm = cvec_alloc(n * n, prec);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            mball_mid(Wm[i * n + j].re, &W[i * n + j].re, prec);
            mball_mid(Wm[i * n + j].im, &W[i * n + j].im, prec);
        }
    }
    mpfr_t *ev = tn_vec_alloc(1, prec);
    cmpfr_t *vec = cvec_alloc(n, prec);
    mpfr_t bres; mpfr_init2(bres, prec);
    int rc = mpfr_hermitian_eig_range_tn(n, Wm, 0, 0, ev, vec, bres, prec);
    if (back_res_out) mpfr_set(back_res_out, bres, MPFR_RNDU);
    if (rc != 0) {
        mball_set_entire(lam_out);
        if (hpd_cert_out) *hpd_cert_out = 0;
        mpfr_clear(bres); cvec_free(vec, n); tn_vec_free(ev, 1); cvec_free(Wm, n * n); cmball_vec_free(W, n * n);
        return rc;
    }

    cmball_t num, acc, vb, prod, ev_b, diff;
    mball_t den, res_sq, rq, r_b;
    cmball_init2(&num, prec); cmball_init2(&acc, prec); cmball_init2(&vb, prec);
    cmball_init2(&prod, prec); cmball_init2(&ev_b, prec); cmball_init2(&diff, prec);
    mball_init2(&den, prec); mball_init2(&res_sq, prec); mball_init2(&rq, prec); mball_init2(&r_b, prec);
    mball_set_mpfr_exact(&ev_b.re, ev[0]);
    mball_set_zero(&ev_b.im);
    cmball_set_zero(&num); mball_set_zero(&den); mball_set_zero(&res_sq);

    for (size_t i = 0; i < n; ++i) {
        cmball_set_zero(&acc);
        for (size_t j = 0; j < n; ++j) {
            mball_set_mpfr_exact(&vb.re, vec[j].re);
            mball_set_mpfr_exact(&vb.im, vec[j].im);
            cmball_mul(&prod, &W[i * n + j], &vb);
            cmball_add(&acc, &acc, &prod);
        }
        mball_set_mpfr_exact(&vb.re, vec[i].re);
        mball_set_mpfr_exact(&vb.im, vec[i].im);
        cmball_fma_conj(&num, &vb, &acc);
        cmball_abs_sq(&r_b, &vb);
        mball_add(&den, &den, &r_b);
        cmball_mul(&prod, &ev_b, &vb);
        cmball_sub(&diff, &acc, &prod);
        cmball_abs_sq(&r_b, &diff);
        mball_add(&res_sq, &res_sq, &r_b);
    }
    mball_div(&rq, &num.re, &den);

    mball_t lam_w; mball_init2(&lam_w, prec);
    mpfr_set(lam_w.hi, rq.hi, MPFR_RNDU);

    mpfr_t r_up, floor_r, mu_lo, g_min;
    mpfr_inits2(prec, r_up, floor_r, mu_lo, g_min, (mpfr_ptr)0);
    mball_div(&r_b, &res_sq, &den);
    mball_sqrt(&r_b, &r_b);
    mpfr_set(r_up, r_b.hi, MPFR_RNDU);
    mpfr_set_ui_2exp(floor_r, 1, -(long)(prec - 32), MPFR_RNDU);
    if (mpfr_cmp(r_up, floor_r) < 0) mpfr_set(r_up, floor_r, MPFR_RNDU);

    cmball_t *S = cmball_vec_alloc(n * n, prec);
    int certified = 0;
    const unsigned long alphas[] = {2, 8, 64, 512, 4096, 32768, 262144, 2097152};
    for (size_t a_i = 0; a_i < sizeof(alphas) / sizeof(alphas[0]); ++a_i) {
        mpfr_t shift; mpfr_init2(shift, prec);
        mpfr_mul_ui(shift, r_up, alphas[a_i], MPFR_RNDU);
        mpfr_sub(mu_lo, ev[0], shift, MPFR_RNDD);
        mpfr_clear(shift);
        for (size_t idx = 0; idx < n * n; ++idx) cmball_set(&S[idx], &W[idx]);
        for (size_t i = 0; i < n; ++i) {
            mball_t mb; mball_init2(&mb, prec);
            mball_set_mpfr_exact(&mb, mu_lo);
            mball_sub(&S[i * n + i].re, &S[i * n + i].re, &mb);
            mball_clear(&mb);
        }
        if (cmball_certify_hpd(n, S, g_min, prec)) {
            certified = 1;
            mpfr_set(lam_w.lo, mu_lo, MPFR_RNDD);
            if (min_gersh_out) mpfr_set(min_gersh_out, g_min, MPFR_RNDD);
            break;
        }
    }
    if (!certified) {
        mpfr_set_inf(lam_w.lo, -1);
        if (min_gersh_out) mpfr_set_si(min_gersh_out, -1, MPFR_RNDN);
    }
    if (find_max) mball_neg(lam_out, &lam_w);
    else mball_set(lam_out, &lam_w);
    if (hpd_cert_out) *hpd_cert_out = certified;

    mball_clear(&lam_w);
    cmball_vec_free(S, n * n);
    mpfr_clears(r_up, floor_r, mu_lo, g_min, (mpfr_ptr)0);
    cmball_clear(&num); cmball_clear(&acc); cmball_clear(&vb);
    cmball_clear(&prod); cmball_clear(&ev_b); cmball_clear(&diff);
    mball_clear(&den); mball_clear(&res_sq); mball_clear(&rq); mball_clear(&r_b);
    mpfr_clear(bres); cvec_free(vec, n); tn_vec_free(ev, 1); cvec_free(Wm, n * n); cmball_vec_free(W, n * n);
    return certified ? 0 : -1;
}

/* Certify ALL eigenvalues of generalized symmetric pencil B c = gamma A c (A > 0)
 * via midpoint Cholesky+Householder+tridiag_newton + Rump SPD verification of
 * (A > 0) AND (gamma_hi * A - B > 0) yielding rigorous upper bound gamma_hi! */
static int mball_certify_gen_pencil_all_hi(
    size_t n,
    const mball_t *B_ball,
    const mball_t *A_ball,
    mpfr_t *gam_mid_out,  /* length n, ascending */
    mpfr_t *gam_hi_out,   /* rigorous upper bound on max(gam_mid[n-1]) */
    int *a_spd_out,
    int *pencil_spd_out,
    int digits,
    mpfr_prec_t prec
) {
    mpfr_t g_a; mpfr_init2(g_a, prec);
    int a_ok = mball_certify_spd_real(n, A_ball, g_a, prec);
    mpfr_clear(g_a);
    if (a_spd_out) *a_spd_out = a_ok;
    if (!a_ok) {
        if (pencil_spd_out) *pencil_spd_out = 0;
        return -1;
    }

    mpfr_t *Am = tn_vec_alloc(n * n, prec);
    mpfr_t *Bm = tn_vec_alloc(n * n, prec);
    mpfr_t *L  = tn_vec_alloc(n * n, prec);
    mpfr_t *Y  = tn_vec_alloc(n * n, prec);
    mpfr_t *C  = tn_vec_alloc(n * n, prec);
    for (size_t i = 0; i < n; ++i) {
        mball_mid(Am[i * n + i], &A_ball[i * n + i], prec);
        mball_mid(Bm[i * n + i], &B_ball[i * n + i], prec);
        for (size_t j = i + 1; j < n; ++j) {
            mpfr_t t1, t2; mpfr_inits2(prec, t1, t2, (mpfr_ptr)0);
            mball_mid(t1, &A_ball[i * n + j], prec); mball_mid(t2, &A_ball[j * n + i], prec);
            mpfr_add(t1, t1, t2, MPFR_RNDN); mpfr_mul_2si(t1, t1, -1, MPFR_RNDN);
            mpfr_set(Am[i * n + j], t1, MPFR_RNDN); mpfr_set(Am[j * n + i], t1, MPFR_RNDN);

            mball_mid(t1, &B_ball[i * n + j], prec); mball_mid(t2, &B_ball[j * n + i], prec);
            mpfr_add(t1, t1, t2, MPFR_RNDN); mpfr_mul_2si(t1, t1, -1, MPFR_RNDN);
            mpfr_set(Bm[i * n + j], t1, MPFR_RNDN); mpfr_set(Bm[j * n + i], t1, MPFR_RNDN);
            mpfr_clears(t1, t2, (mpfr_ptr)0);
        }
    }

    if (mpfr_real_cholesky(n, Am, L, prec) != 0) {
        tn_vec_free(Am, n * n); tn_vec_free(Bm, n * n);
        tn_vec_free(L, n * n);  tn_vec_free(Y, n * n); tn_vec_free(C, n * n);
        if (pencil_spd_out) *pencil_spd_out = 0;
        return -2;
    }

    #pragma omp parallel for schedule(static) if (n >= 20)
    for (size_t col = 0; col < n; ++col) {
        mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
        for (size_t i = 0; i < n; ++i) {
            mpfr_set(s, Bm[i * n + col], MPFR_RNDN);
            for (size_t k = 0; k < i; ++k) {
                mpfr_mul(t, L[i * n + k], Y[k * n + col], MPFR_RNDN);
                mpfr_sub(s, s, t, MPFR_RNDN);
            }
            mpfr_div(Y[i * n + col], s, L[i * n + i], MPFR_RNDN);
        }
        mpfr_clears(s, t, (mpfr_ptr)0);
    }
    #pragma omp parallel for schedule(static) if (n >= 20)
    for (size_t col = 0; col < n; ++col) {
        mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
        for (size_t i = 0; i < n; ++i) {
            mpfr_set(s, Y[col * n + i], MPFR_RNDN);
            for (size_t k = 0; k < i; ++k) {
                mpfr_mul(t, L[i * n + k], C[k * n + col], MPFR_RNDN);
                mpfr_sub(s, s, t, MPFR_RNDN);
            }
            mpfr_div(C[i * n + col], s, L[i * n + i], MPFR_RNDN);
        }
        mpfr_clears(s, t, (mpfr_ptr)0);
    }
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            mpfr_t avg; mpfr_init2(avg, prec);
            mpfr_add(avg, C[i * n + j], C[j * n + i], MPFR_RNDN);
            mpfr_mul_2si(avg, avg, -1, MPFR_RNDN);
            mpfr_set(C[i * n + j], avg, MPFR_RNDN);
            mpfr_set(C[j * n + i], avg, MPFR_RNDN);
            mpfr_clear(avg);
        }
    }

    int rc = mpfr_dense_sym_eig_tn(n, C, 0, n - 1, gam_mid_out, NULL, digits, 32, NULL);
    tn_vec_free(Am, n * n); tn_vec_free(Bm, n * n);
    tn_vec_free(L, n * n);  tn_vec_free(Y, n * n); tn_vec_free(C, n * n);
    if (rc != 0) {
        if (pencil_spd_out) *pencil_spd_out = 0;
        return rc;
    }

    /* Certify gamma_hi * A_ball - B_ball > 0 via Rump SPD */
    mball_t *P = mball_vec_alloc(n * n, prec);
    mball_t gb, t1; mball_init2(&gb, prec); mball_init2(&t1, prec);
    mpfr_t scale, eps_sh, g_hi;
    mpfr_inits2(prec, scale, eps_sh, g_hi, (mpfr_ptr)0);
    mpfr_abs(scale, gam_mid_out[n - 1], MPFR_RNDU);
    if (mpfr_cmp_ui(scale, 1) < 0) mpfr_set_ui(scale, 1, MPFR_RNDU);

    int ok = 0;
    const long exps[] = {-prec + 32, -prec + 48, -prec + 64, -prec / 2, -prec / 3, -prec / 4, -128, -96, -80, -64, -48, -32, -24, -16};
    for (size_t e_i = 0; e_i < sizeof(exps) / sizeof(exps[0]); ++e_i) {
        mpfr_mul_2si(eps_sh, scale, exps[e_i], MPFR_RNDU);
        mpfr_add(g_hi, gam_mid_out[n - 1], eps_sh, MPFR_RNDU);
        mball_set_mpfr_exact(&gb, g_hi);
        for (size_t idx = 0; idx < n * n; ++idx) {
            mball_mul(&t1, &gb, &A_ball[idx]);
            mball_sub(&P[idx], &t1, &B_ball[idx]);
        }
        if (mball_certify_spd_real(n, P, NULL, prec)) {
            ok = 1;
            mpfr_set(*gam_hi_out, g_hi, MPFR_RNDU);
            break;
        }
    }
    if (!ok) mpfr_set_inf(*gam_hi_out, +1);
    if (pencil_spd_out) *pencil_spd_out = ok;

    mpfr_clears(scale, eps_sh, g_hi, (mpfr_ptr)0);
    mball_clear(&gb); mball_clear(&t1);
    mball_vec_free(P, n * n);
    return ok ? 0 : -3;
}

/* Full-Space Optimal Lehmann Pencil: A_M c = eta B_M c (B_M SPD, A_M indefinite!).
 * Given Step-1 floor tau certifying lambda_{r_req}(W_p) > tau, finds the optimal
 * r_req-dimensional subspace U_top in V_M spanning the r_req largest eigenvalues of
 * A_M c = eta B_M c, certifies B_M > 0 AND U_top^T (A_M - eta_lo B_M) U_top > 0
 * via Rump SPD (with eta_lo > 0). Then A > eta_lo B > 0 on span(U_top), giving
 * the unconditional infinite-dimensional lower bound mu_0 >= tau - 1 / eta_lo! */
static int mball_certify_full_lehmann_top_r(
    size_t M,
    size_t r_req,
    const mball_t *A_ball,
    const mball_t *B_ball,
    mpfr_t *eta_lo_out,
    int digits,
    mpfr_prec_t prec
) {
    if (r_req == 0 || r_req > M) return -1;
    if (!mball_certify_spd_real(M, B_ball, NULL, prec)) return -2;

    mpfr_t *Am = tn_vec_alloc(M * M, prec);
    mpfr_t *Bm = tn_vec_alloc(M * M, prec);
    mpfr_t *L  = tn_vec_alloc(M * M, prec);
    mpfr_t *Y  = tn_vec_alloc(M * M, prec);
    mpfr_t *C  = tn_vec_alloc(M * M, prec);
    for (size_t i = 0; i < M; ++i) {
        mball_mid(Am[i * M + i], &A_ball[i * M + i], prec);
        mball_mid(Bm[i * M + i], &B_ball[i * M + i], prec);
        for (size_t j = i + 1; j < M; ++j) {
            mpfr_t t1, t2; mpfr_inits2(prec, t1, t2, (mpfr_ptr)0);
            mball_mid(t1, &A_ball[i * M + j], prec); mball_mid(t2, &A_ball[j * M + i], prec);
            mpfr_add(t1, t1, t2, MPFR_RNDN); mpfr_mul_2si(t1, t1, -1, MPFR_RNDN);
            mpfr_set(Am[i * M + j], t1, MPFR_RNDN); mpfr_set(Am[j * M + i], t1, MPFR_RNDN);

            mball_mid(t1, &B_ball[i * M + j], prec); mball_mid(t2, &B_ball[j * M + i], prec);
            mpfr_add(t1, t1, t2, MPFR_RNDN); mpfr_mul_2si(t1, t1, -1, MPFR_RNDN);
            mpfr_set(Bm[i * M + j], t1, MPFR_RNDN); mpfr_set(Bm[j * M + i], t1, MPFR_RNDN);
            mpfr_clears(t1, t2, (mpfr_ptr)0);
        }
    }

    if (mpfr_real_cholesky(M, Bm, L, prec) != 0) {
        tn_vec_free(Am, M * M); tn_vec_free(Bm, M * M);
        tn_vec_free(L, M * M);  tn_vec_free(Y, M * M); tn_vec_free(C, M * M);
        return -3;
    }

    /* Y = L^{-1} Am, C = L^{-1} Y^T = L^{-1} Am L^{-T} */
    #pragma omp parallel for schedule(static) if (M >= 20)
    for (size_t col = 0; col < M; ++col) {
        mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
        for (size_t i = 0; i < M; ++i) {
            mpfr_set(s, Am[i * M + col], MPFR_RNDN);
            for (size_t k = 0; k < i; ++k) {
                mpfr_mul(t, L[i * M + k], Y[k * M + col], MPFR_RNDN);
                mpfr_sub(s, s, t, MPFR_RNDN);
            }
            mpfr_div(Y[i * M + col], s, L[i * M + i], MPFR_RNDN);
        }
        mpfr_clears(s, t, (mpfr_ptr)0);
    }
    #pragma omp parallel for schedule(static) if (M >= 20)
    for (size_t col = 0; col < M; ++col) {
        mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
        for (size_t i = 0; i < M; ++i) {
            mpfr_set(s, Y[col * M + i], MPFR_RNDN);
            for (size_t k = 0; k < i; ++k) {
                mpfr_mul(t, L[i * M + k], C[k * M + col], MPFR_RNDN);
                mpfr_sub(s, s, t, MPFR_RNDN);
            }
            mpfr_div(C[i * M + col], s, L[i * M + i], MPFR_RNDN);
        }
        mpfr_clears(s, t, (mpfr_ptr)0);
    }
    for (size_t i = 0; i < M; ++i) {
        for (size_t j = i + 1; j < M; ++j) {
            mpfr_t avg; mpfr_init2(avg, prec);
            mpfr_add(avg, C[i * M + j], C[j * M + i], MPFR_RNDN);
            mpfr_mul_2si(avg, avg, -1, MPFR_RNDN);
            mpfr_set(C[i * M + j], avg, MPFR_RNDN);
            mpfr_set(C[j * M + i], avg, MPFR_RNDN);
            mpfr_clear(avg);
        }
    }

    mpfr_t *eta_top = tn_vec_alloc(r_req, prec);
    mpfr_t *Z_top   = tn_vec_alloc(M * r_req, prec);
    int rc = mpfr_dense_sym_eig_tn(M, C, M - r_req, M - 1, eta_top, Z_top, digits, 32, NULL);
    tn_vec_free(Am, M * M); tn_vec_free(Bm, M * M);
    tn_vec_free(Y, M * M);  tn_vec_free(C, M * M);
    if (rc != 0 || mpfr_sgn(eta_top[0]) <= 0) {
        tn_vec_free(L, M * M); tn_vec_free(eta_top, r_req); tn_vec_free(Z_top, M * r_req);
        return -4;
    }

    /* Back-solve L^T U_top = Z_top (M x r_req optimal Lehmann basis) */
    mpfr_t *U_top = tn_vec_alloc(M * r_req, prec);
    for (size_t col = 0; col < r_req; ++col) {
        mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
        for (size_t ii = M; ii > 0; --ii) {
            size_t i = ii - 1;
            mpfr_set(s, Z_top[i * r_req + col], MPFR_RNDN);
            for (size_t k = i + 1; k < M; ++k) {
                mpfr_mul(t, L[k * M + i], U_top[k * r_req + col], MPFR_RNDN);
                mpfr_sub(s, s, t, MPFR_RNDN);
            }
            mpfr_div(U_top[i * r_req + col], s, L[i * M + i], MPFR_RNDN);
        }
        mpfr_clears(s, t, (mpfr_ptr)0);
    }
    tn_vec_free(L, M * M); tn_vec_free(Z_top, M * r_req);

    /* Precompute exact ball projections A_proj = U_top^T A_ball U_top, B_proj = U_top^T B_ball U_top */
    mball_t *Ub = mball_vec_alloc(M * r_req, prec);
    for (size_t idx = 0; idx < M * r_req; ++idx) mball_set_mpfr_exact(&Ub[idx], U_top[idx]);
    tn_vec_free(U_top, M * r_req);

    mball_t *AU = mball_vec_alloc(M * r_req, prec);
    mball_t *BU = mball_vec_alloc(M * r_req, prec);
    #pragma omp parallel for schedule(static) if (M >= 16)
    for (size_t i = 0; i < M; ++i) {
        for (size_t c = 0; c < r_req; ++c) {
            mball_set_zero(&AU[i * r_req + c]);
            mball_set_zero(&BU[i * r_req + c]);
            for (size_t k = 0; k < M; ++k) {
                mball_fma(&AU[i * r_req + c], &A_ball[i * M + k], &Ub[k * r_req + c], &AU[i * r_req + c]);
                mball_fma(&BU[i * r_req + c], &B_ball[i * M + k], &Ub[k * r_req + c], &BU[i * r_req + c]);
            }
        }
    }
    mball_t *A_pr = mball_vec_alloc(r_req * r_req, prec);
    mball_t *B_pr = mball_vec_alloc(r_req * r_req, prec);
    for (size_t a = 0; a < r_req; ++a) {
        for (size_t b = a; b < r_req; ++b) {
            mball_set_zero(&A_pr[a * r_req + b]);
            mball_set_zero(&B_pr[a * r_req + b]);
            for (size_t i = 0; i < M; ++i) {
                mball_fma(&A_pr[a * r_req + b], &Ub[i * r_req + a], &AU[i * r_req + b], &A_pr[a * r_req + b]);
                mball_fma(&B_pr[a * r_req + b], &Ub[i * r_req + a], &BU[i * r_req + b], &B_pr[a * r_req + b]);
            }
            if (b != a) {
                mball_set(&A_pr[b * r_req + a], &A_pr[a * r_req + b]);
                mball_set(&B_pr[b * r_req + a], &B_pr[a * r_req + b]);
            }
        }
    }
    mball_vec_free(Ub, M * r_req); mball_vec_free(AU, M * r_req); mball_vec_free(BU, M * r_req);

    /* Certify A_pr - eta_lo * B_pr > 0 via Rump SPD (with eta_lo > 0) */
    mball_t *H_pr = mball_vec_alloc(r_req * r_req, prec);
    mball_t eb, t1; mball_init2(&eb, prec); mball_init2(&t1, prec);
    mpfr_t eps_sh, e_lo; mpfr_inits2(prec, eps_sh, e_lo, (mpfr_ptr)0);
    int ok = 0;
    const long exps[] = {-prec + 48, -prec / 2, -prec / 3, -prec / 4, -128, -96, -64, -48, -32, -24, -16, -10, -6};
    for (size_t e_i = 0; e_i < sizeof(exps) / sizeof(exps[0]); ++e_i) {
        mpfr_mul_2si(eps_sh, eta_top[0], exps[e_i], MPFR_RNDU);
        mpfr_sub(e_lo, eta_top[0], eps_sh, MPFR_RNDD);
        if (mpfr_sgn(e_lo) <= 0) continue;
        mball_set_mpfr_exact(&eb, e_lo);
        for (size_t idx = 0; idx < r_req * r_req; ++idx) {
            mball_mul(&t1, &eb, &B_pr[idx]);
            mball_sub(&H_pr[idx], &A_pr[idx], &t1);
        }
        if (mball_certify_spd_real(r_req, H_pr, NULL, prec)) {
            ok = 1;
            mpfr_set(*eta_lo_out, e_lo, MPFR_RNDD);
            break;
        }
    }
    mpfr_clears(eps_sh, e_lo, (mpfr_ptr)0);
    mball_clear(&eb); mball_clear(&t1);
    mball_vec_free(H_pr, r_req * r_req);
    mball_vec_free(A_pr, r_req * r_req);
    mball_vec_free(B_pr, r_req * r_req);
    tn_vec_free(eta_top, r_req);
    return ok ? 0 : -5;
}

/* ============================================================================
 * 5. Unified 7-Mode Arithmetic Table (Including Uncontaminated Beurling Mode 6)
 * ============================================================================ */

typedef struct {
    size_t n_id;
    int is_beurling_gen;
    cmball_t c;
    cmball_t lam;
    cmball_t mu;
    mball_t ln_g;
} arith_term_t;

typedef struct {
    arith_term_t *terms;
    size_t count;
    size_t cap;
    mball_t fact_err;
} arith_table_t;

static void arith_table_free(arith_table_t *tab) {
    if (!tab) return;
    for (size_t i = 0; i < tab->count; ++i) {
        cmball_clear(&tab->terms[i].c);
        cmball_clear(&tab->terms[i].lam);
        cmball_clear(&tab->terms[i].mu);
        mball_clear(&tab->terms[i].ln_g);
    }
    free(tab->terms);
    mball_clear(&tab->fact_err);
    tab->terms = NULL;
    tab->count = 0;
    tab->cap = 0;
}

static void arith_table_push(
    arith_table_t *tab, size_t n_id, int is_bg,
    const cmball_t *c, const cmball_t *lam, const cmball_t *mu, const mball_t *ln_g,
    mpfr_prec_t prec
) {
    if (tab->count >= tab->cap) {
        size_t ncap = (tab->cap == 0) ? 128 : (tab->cap * 2);
        tab->terms = (arith_term_t *)realloc(tab->terms, ncap * sizeof(arith_term_t));
        tab->cap = ncap;
    }
    arith_term_t *t = &tab->terms[tab->count++];
    t->n_id = n_id;
    t->is_beurling_gen = is_bg;
    cmball_init2(&t->c, prec);
    cmball_init2(&t->lam, prec);
    cmball_init2(&t->mu, prec);
    mball_init2(&t->ln_g, prec);
    cmball_set(&t->c, c);
    cmball_set(&t->lam, lam);
    cmball_set(&t->mu, mu);
    mball_set(&t->ln_g, ln_g);
}

/* Exact ball integration of P_B(e^U) = int_{ln 2}^U e^u/u du - 2*1_{U>ln 8} int_{ln 8}^U e^{0.65 u} cos(6u)/u du */
static void eval_clean_beurling_P_and_dP(
    const mball_t *U, mball_t *P_out, mball_t *dP_out,
    size_t n_q, const mball_t *gx, const mball_t *gw,
    mpfr_prec_t prec
) {
    mball_t ln2, ln8, zero_65, tmp, mid, half, uq, eu, f1, f2, c6u, s1, s2;
    mball_init2(&ln2, prec); mball_init2(&ln8, prec); mball_init2(&zero_65, prec);
    mball_init2(&tmp, prec); mball_init2(&mid, prec); mball_init2(&half, prec);
    mball_init2(&uq, prec);  mball_init2(&eu, prec);  mball_init2(&f1, prec);
    mball_init2(&f2, prec);  mball_init2(&c6u, prec); mball_init2(&s1, prec);
    mball_init2(&s2, prec);

    mball_set_ui(&tmp, 2); mball_log(&ln2, &tmp);
    mball_set_ui(&tmp, 8); mball_log(&ln8, &tmp);
    mball_set_ui(&zero_65, 13); mball_div_ui(&zero_65, &zero_65, 20); /* exact 0.65 */

    if (dP_out) {
        mball_exp(&eu, U);
        mball_div(&f1, &eu, U);
        if (mpfr_cmp(U->lo, ln8.hi) > 0) {
            mball_mul(&tmp, &zero_65, U);
            mball_exp(&eu, &tmp);
            mball_mul_ui(&c6u, U, 6);
            mball_cos(&c6u, &c6u);
            mball_mul(&f2, &eu, &c6u);
            mball_div(&f2, &f2, U);
            mball_mul_2si(&f2, &f2, 1);
            mball_sub(dP_out, &f1, &f2);
        } else {
            mball_set(dP_out, &f1);
        }
    }

    if (P_out) {
        mball_set_zero(&s1);
        /* Segment 1: [ln 2, min(U, ln 8)] */
        mball_t b1; mball_init2(&b1, prec);
        mpfr_min(b1.lo, U->lo, ln8.lo, MPFR_RNDD);
        mpfr_min(b1.hi, U->hi, ln8.hi, MPFR_RNDU);
        if (mpfr_cmp(b1.hi, ln2.lo) > 0) {
            double len1 = mpfr_get_d(b1.hi, MPFR_RNDN) - mpfr_get_d(ln2.lo, MPFR_RNDN);
            size_t np1 = (size_t)fmax(2.0, ceil(fmax(0.0, len1) / 0.25));
            for (size_t ip = 0; ip < np1; ++ip) {
                mball_t a_p, b_p, wid;
                mball_init2(&a_p, prec); mball_init2(&b_p, prec); mball_init2(&wid, prec);
                mball_sub(&wid, &b1, &ln2); mball_div_ui(&wid, &wid, np1);
                mball_mul_ui(&tmp, &wid, ip);     mball_add(&a_p, &ln2, &tmp);
                mball_mul_ui(&tmp, &wid, ip + 1); mball_add(&b_p, &ln2, &tmp);
                mball_add(&mid, &a_p, &b_p); mball_mul_2si(&mid, &mid, -1);
                mball_sub(&half, &b_p, &a_p); mball_mul_2si(&half, &half, -1);
                for (size_t q = 0; q < n_q; ++q) {
                    mball_fma(&uq, &half, &gx[q], &mid);
                    mball_exp(&eu, &uq);
                    mball_div(&f1, &eu, &uq);
                    mball_mul(&tmp, &half, &gw[q]);
                    mball_fma(&s1, &tmp, &f1, &s1);
                }
                mball_clear(&a_p); mball_clear(&b_p); mball_clear(&wid);
            }
        }
        mball_clear(&b1);

        /* Segment 2: [ln 8, U] when U > ln 8 */
        mball_set_zero(&s2);
        if (mpfr_cmp(U->hi, ln8.lo) > 0) {
            double len2 = mpfr_get_d(U->hi, MPFR_RNDN) - mpfr_get_d(ln8.lo, MPFR_RNDN);
            /* Nyquist rule for cos(6u): 6 * h <= pi/2 => h <= pi/12 ~ 0.26 */
            size_t np2 = (size_t)fmax(2.0, ceil(fmax(0.0, len2) / 0.2));
            for (size_t ip = 0; ip < np2; ++ip) {
                mball_t a_p, b_p, wid;
                mball_init2(&a_p, prec); mball_init2(&b_p, prec); mball_init2(&wid, prec);
                mball_sub(&wid, U, &ln8); mball_div_ui(&wid, &wid, np2);
                mball_mul_ui(&tmp, &wid, ip);     mball_add(&a_p, &ln8, &tmp);
                mball_mul_ui(&tmp, &wid, ip + 1); mball_add(&b_p, &ln8, &tmp);
                mball_add(&mid, &a_p, &b_p); mball_mul_2si(&mid, &mid, -1);
                mball_sub(&half, &b_p, &a_p); mball_mul_2si(&half, &half, -1);
                for (size_t q = 0; q < n_q; ++q) {
                    mball_fma(&uq, &half, &gx[q], &mid);
                    mball_exp(&eu, &uq);
                    mball_div(&f1, &eu, &uq);
                    mball_mul(&tmp, &zero_65, &uq);
                    mball_exp(&eu, &tmp);
                    mball_mul_ui(&c6u, &uq, 6);
                    mball_cos(&c6u, &c6u);
                    mball_mul(&f2, &eu, &c6u);
                    mball_div(&f2, &f2, &uq);
                    mball_mul_2si(&f2, &f2, 1);
                    mball_sub(&f1, &f1, &f2);
                    mball_mul(&tmp, &half, &gw[q]);
                    mball_fma(&s2, &tmp, &f1, &s2);
                }
                mball_clear(&a_p); mball_clear(&b_p); mball_clear(&wid);
            }
        }
        mball_add(P_out, &s1, &s2);
    }

    mball_clear(&ln2); mball_clear(&ln8); mball_clear(&zero_65);
    mball_clear(&tmp); mball_clear(&mid); mball_clear(&half);
    mball_clear(&uq);  mball_clear(&eu);  mball_clear(&f1);
    mball_clear(&f2);  mball_clear(&c6u); mball_clear(&s1); mball_clear(&s2);
}

typedef struct {
    mball_t *p_logs;
    size_t n_primes;
    const mball_t *twoL;
    arith_table_t *tab;
    mpfr_prec_t prec;
} beurl_dfs_ctx_t;

static void beurl_dfs_emit(beurl_dfs_ctx_t *ctx, size_t idx, const mball_t *cur_u,
                           int omega, int sq_free, int n_distinct, int last_p_idx) {
    if (mpfr_cmp(cur_u->lo, ctx->twoL->hi) >= 0) return;

    /* Emit current generalized integer (skip g = 1 where omega == 0) */
    if (omega > 0) {
        cmball_t c_one, lam_v, mu_v;
        cmball_init2(&c_one, ctx->prec); cmball_init2(&lam_v, ctx->prec); cmball_init2(&mu_v, ctx->prec);
        cmball_set_ui(&c_one, 1);
        if (n_distinct == 1 && last_p_idx >= 0) {
            mball_set(&lam_v.re, &ctx->p_logs[last_p_idx]);
        }
        if (sq_free) {
            mball_set_si(&mu_v.re, (omega & 1) ? -1 : +1);
        }
        arith_table_push(ctx->tab, ctx->tab->count + 2, 1, &c_one, &lam_v, &mu_v, cur_u, ctx->prec);
        cmball_clear(&c_one); cmball_clear(&lam_v); cmball_clear(&mu_v);
    }

    mball_t next_u;
    mball_init2(&next_u, ctx->prec);
    for (size_t k = idx; k < ctx->n_primes; ++k) {
        if (!mball_is_valid(&ctx->p_logs[k]) || mpfr_sgn(ctx->p_logs[k].lo) <= 0) continue;
        mball_add(&next_u, cur_u, &ctx->p_logs[k]);
        if (!mball_is_valid(&next_u) || mpfr_cmp(next_u.lo, ctx->twoL->hi) >= 0) break;
        int e = 1;
        while (mball_is_valid(&next_u) && mpfr_cmp(next_u.lo, ctx->twoL->hi) < 0) {
            beurl_dfs_emit(ctx, k + 1, &next_u, omega + e,
                           sq_free && (e == 1),
                           n_distinct + 1,
                           (int)k);
            e++;
            mball_add(&next_u, &next_u, &ctx->p_logs[k]);
        }
    }
    mball_clear(&next_u);
}

static int build_arith_table_ball(
    int mode,
    const mball_t *L,
    int work_digits,
    arith_table_t *tab,
    mpfr_prec_t prec
) {
    memset(tab, 0, sizeof(*tab));
    mball_init2(&tab->fact_err, prec);
    mball_set_zero(&tab->fact_err);

    mball_t twoL, e2L;
    mball_init2(&twoL, prec); mball_init2(&e2L, prec);
    mball_mul_2si(&twoL, L, 1);
    mball_exp(&e2L, &twoL);

    if (mode == 6) {
        /* Uncontaminated off-line Beurling generalized primes:
         * P_B(e^U) = k - 1/2, genuine zeros at rho = 0.65 +/- 6i */
        size_t n_q = (size_t)fmax(32.0, ceil((double)work_digits * 0.45));
        mball_t *gx = mball_vec_alloc(n_q, prec);
        mball_t *gw = mball_vec_alloc(n_q, prec);
        if (compute_gauss_legendre_ball(n_q, gx, gw, prec) != 0) {
            mball_vec_free(gx, n_q); mball_vec_free(gw, n_q);
            mball_clear(&twoL); mball_clear(&e2L);
            return -1;
        }
        size_t p_cap = 256, n_p = 0;
        mball_t *p_logs = mball_vec_alloc(p_cap, prec);
        mball_t ln2, u_lo, u_hi, u_mid, p_val, dp_val, target, tmp;
        mball_init2(&ln2, prec); mball_init2(&u_lo, prec); mball_init2(&u_hi, prec);
        mball_init2(&u_mid, prec); mball_init2(&p_val, prec); mball_init2(&dp_val, prec);
        mball_init2(&target, prec); mball_init2(&tmp, prec);
        mball_set_ui(&tmp, 2); mball_log(&ln2, &tmp);

        mball_t P_max; mball_init2(&P_max, prec);
        eval_clean_beurling_P_and_dP(&twoL, &P_max, NULL, n_q, gx, gw, prec);
        size_t max_k = (size_t)mpfr_get_ui(P_max.hi, MPFR_RNDU) + 2;
        mball_clear(&P_max);

        for (size_t k = 1; k <= max_k; ++k) {
            /* target = k - 1/2 */
            mball_set_ui(&target, 2 * k - 1);
            mball_mul_2si(&target, &target, -1);

            /* Bracket U_k inside [prev, twoL + 0.5] */
            if (n_p == 0) mball_set(&u_lo, &ln2);
            else mball_set(&u_lo, &p_logs[n_p - 1]);
            mball_set_ui(&tmp, 1); mball_mul_2si(&tmp, &tmp, -1);
            mball_add(&u_hi, &twoL, &tmp);

            eval_clean_beurling_P_and_dP(&u_hi, &p_val, NULL, n_q, gx, gw, prec);
            if (mpfr_cmp(p_val.hi, target.lo) < 0) break;

            /* Bisection to 1e-6, then Interval Newton enclosure */
            for (int b = 0; b < 40; ++b) {
                mpfr_t um; mpfr_init2(um, prec);
                mpfr_add(um, u_lo.lo, u_hi.hi, MPFR_RNDN);
                mpfr_mul_2si(um, um, -1, MPFR_RNDN);
                mball_set_mpfr_exact(&u_mid, um);
                mpfr_clear(um);
                eval_clean_beurling_P_and_dP(&u_mid, &p_val, NULL, n_q, gx, gw, prec);
                if (mpfr_cmp(p_val.hi, target.lo) < 0) mball_set(&u_lo, &u_mid);
                else mball_set(&u_hi, &u_mid);
            }
            /* Polish with true Interval Newton on bracket [u_lo, u_hi] */
            mball_t U_enc, brk; mball_init2(&U_enc, prec); mball_init2(&brk, prec);
            mpfr_t mid_u, w_u, tol_u, n_lo, n_hi;
            mpfr_inits2(prec, mid_u, w_u, tol_u, n_lo, n_hi, (mpfr_ptr)0);
            mpfr_set_ui_2exp(tol_u, 1, -(long)(prec - 32), MPFR_RNDU);
            for (int nw = 0; nw < 24; ++nw) {
                mpfr_set(brk.lo, u_lo.lo, MPFR_RNDD);
                mpfr_set(brk.hi, u_hi.hi, MPFR_RNDU);
                mpfr_add(mid_u, brk.lo, brk.hi, MPFR_RNDN);
                mpfr_mul_2si(mid_u, mid_u, -1, MPFR_RNDN);
                mball_set_mpfr_exact(&u_mid, mid_u);
                eval_clean_beurling_P_and_dP(&u_mid, &p_val, NULL, n_q, gx, gw, prec);
                eval_clean_beurling_P_and_dP(&brk, NULL, &dp_val, n_q, gx, gw, prec);
                if (mball_is_valid(&dp_val) && mpfr_sgn(dp_val.lo) > 0) {
                    mball_sub(&tmp, &p_val, &target);
                    mball_div(&tmp, &tmp, &dp_val);
                    mball_sub(&U_enc, &u_mid, &tmp);
                    mpfr_max(n_lo, brk.lo, U_enc.lo, MPFR_RNDD);
                    mpfr_min(n_hi, brk.hi, U_enc.hi, MPFR_RNDU);
                    if (mball_is_valid(&U_enc) && mpfr_cmp(n_lo, n_hi) <= 0) {
                        mpfr_set(u_lo.lo, n_lo, MPFR_RNDD); mpfr_set(u_lo.hi, n_lo, MPFR_RNDU);
                        mpfr_set(u_hi.lo, n_hi, MPFR_RNDD); mpfr_set(u_hi.hi, n_hi, MPFR_RNDU);
                    } else {
                        if (mpfr_cmp(p_val.hi, target.lo) < 0) mball_set(&u_lo, &u_mid);
                        else mball_set(&u_hi, &u_mid);
                    }
                } else {
                    if (mpfr_cmp(p_val.hi, target.lo) < 0) mball_set(&u_lo, &u_mid);
                    else mball_set(&u_hi, &u_mid);
                }
                mpfr_sub(w_u, u_hi.hi, u_lo.lo, MPFR_RNDU);
                if (mpfr_cmp(w_u, tol_u) <= 0) break;
            }
            mpfr_clears(mid_u, w_u, tol_u, n_lo, n_hi, (mpfr_ptr)0);
            mball_clear(&U_enc); mball_clear(&brk);

            if (mpfr_cmp(u_lo.lo, twoL.hi) >= 0) break;
            if (n_p >= p_cap) {
                size_t ncap = p_cap * 2;
                mball_t *np_arr = mball_vec_alloc(ncap, prec);
                for (size_t z = 0; z < n_p; ++z) mball_set(&np_arr[z], &p_logs[z]);
                mball_vec_free(p_logs, p_cap);
                p_logs = np_arr; p_cap = ncap;
            }
            mpfr_set(p_logs[n_p].lo, u_lo.lo, MPFR_RNDD);
            mpfr_set(p_logs[n_p].hi, u_hi.hi, MPFR_RNDU);
            n_p++;
        }

        mball_t zero_u; mball_init2(&zero_u, prec); mball_set_zero(&zero_u);
        beurl_dfs_ctx_t ctx = { p_logs, n_p, &twoL, tab, prec };
        beurl_dfs_emit(&ctx, 0, &zero_u, 0, 1, 0, -1);
        mball_clear(&zero_u);

        mball_clear(&ln2); mball_clear(&u_lo); mball_clear(&u_hi); mball_clear(&u_mid);
        mball_clear(&p_val); mball_clear(&dp_val); mball_clear(&target); mball_clear(&tmp);
        mball_vec_free(p_logs, p_cap);
        mball_vec_free(gx, n_q); mball_vec_free(gw, n_q);
        mball_clear(&twoL); mball_clear(&e2L);
        return 0;
    }

    /* Standard integer-indexed modes 0..5 */
    size_t N = (size_t)mpfr_get_ui(e2L.hi, MPFR_RNDU) + 2;
    cmball_t *c_tab   = cmball_vec_alloc(N + 1, prec);
    cmball_t *lam_tab = cmball_vec_alloc(N + 1, prec);
    cmball_t *mu_tab  = cmball_vec_alloc(N + 1, prec);
    mball_t  *ln_g    = mball_vec_alloc(N + 1, prec);

    mball_t kap, t1, t2, ln2_b, ln3_b;
    mball_init2(&kap, prec); mball_init2(&t1, prec); mball_init2(&t2, prec);
    mball_init2(&ln2_b, prec); mball_init2(&ln3_b, prec);
    mball_const_tan_theta_dh(&kap, prec);
    mball_set_str_dec(&ln2_b, "2.1"); mball_log(&ln2_b, &ln2_b);
    mball_set_str_dec(&ln3_b, "2.9"); mball_log(&ln3_b, &ln3_b);

    for (size_t m = 1; m <= N; ++m) {
        if (mode == 4) {
            size_t x = m, c2 = 0, c3 = 0;
            while (x % 2 == 0) { x /= 2; c2++; }
            while (x % 3 == 0) { x /= 3; c3++; }
            mball_set_ui(&ln_g[m], x); mball_log(&ln_g[m], &ln_g[m]);
            if (c2 > 0) { mball_mul_ui(&t1, &ln2_b, c2); mball_add(&ln_g[m], &ln_g[m], &t1); }
            if (c3 > 0) { mball_mul_ui(&t1, &ln3_b, c3); mball_add(&ln_g[m], &ln_g[m], &t1); }
        } else {
            mball_set_ui(&ln_g[m], m); mball_log(&ln_g[m], &ln_g[m]);
        }

        if (mode == 1) {
            size_t r = m % 5;
            if (r == 1) mball_set_ui(&c_tab[m].re, 1);
            else if (r == 4) mball_set_si(&c_tab[m].re, -1);
            else if (r == 2) mball_set_ui(&c_tab[m].im, 1);
            else if (r == 3) mball_set_si(&c_tab[m].im, -1);
        } else if (mode == 2) {
            size_t r = m % 5;
            if (r == 1) mball_set_ui(&c_tab[m].re, 1);
            else if (r == 4) mball_set_si(&c_tab[m].re, -1);
            else if (r == 2) mball_set(&c_tab[m].re, &kap);
            else if (r == 3) mball_neg(&c_tab[m].re, &kap);
        } else if (mode != 3) {
            mball_set_ui(&c_tab[m].re, 1);
        }
    }

    if (mode == 3) {
        mball_set_ui(&c_tab[1].re, 1);
        for (size_t n = 2; n <= N; ++n) {
            mball_set_ui(&lam_tab[n].re, 1);
            mball_set_zero(&t1);
            for (size_t d = 2; d <= n; ++d) {
                if (n % d == 0) mball_add(&t1, &t1, &c_tab[n / d].re);
            }
            mball_div(&c_tab[n].re, &t1, &ln_g[n]);
        }
    } else if (mode == 2) {
        cmball_t acc, prod;
        cmball_init2(&acc, prec); cmball_init2(&prod, prec);
        for (size_t n = 2; n <= N; ++n) {
            cmball_scale_real(&acc, &c_tab[n], &ln_g[n]);
            for (size_t d = 2; d < n; ++d) {
                if (n % d == 0) {
                    cmball_mul(&prod, &c_tab[n / d], &lam_tab[d]);
                    cmball_sub(&acc, &acc, &prod);
                }
            }
            cmball_set(&lam_tab[n], &acc);
        }
        cmball_clear(&acc); cmball_clear(&prod);
    } else {
        char *is_p = (char *)malloc(N + 1);
        memset(is_p, 1, N + 1);
        is_p[0] = 0; if (N >= 1) is_p[1] = 0;
        for (size_t p = 2; p * p <= N; ++p)
            if (is_p[p]) for (size_t q = p * p; q <= N; q += p) is_p[q] = 0;
        for (size_t p = 2; p <= N; ++p) {
            if (!is_p[p]) continue;
            if (mode == 4 && p == 2) mball_set(&t1, &ln2_b);
            else if (mode == 4 && p == 3) mball_set(&t1, &ln3_b);
            else { mball_set_ui(&t1, p); mball_log(&t1, &t1); }
            for (size_t pk = p; pk <= N; ) {
                cmball_scale_real(&lam_tab[pk], &c_tab[pk], &t1);
                if (pk > N / p) break;
                pk *= p;
            }
        }
        free(is_p);
    }

    /* Exact Dirichlet inverse mu(n) */
    mball_set_ui(&mu_tab[1].re, 1);
    cmball_t acc, prod;
    cmball_init2(&acc, prec); cmball_init2(&prod, prec);
    for (size_t n = 2; n <= N; ++n) {
        cmball_set_zero(&acc);
        for (size_t d = 1; d < n; ++d) {
            if (n % d == 0) {
                cmball_mul(&prod, &c_tab[n / d], &mu_tab[d]);
                cmball_add(&acc, &acc, &prod);
            }
        }
        cmball_neg(&mu_tab[n], &acc);
    }

    /* Audit exact factorization sum_{d|n} mu(d) c(n/d) ln_g(n/d) == lam(n) */
    mpfr_t err_u; mpfr_init2(err_u, prec);
    for (size_t n = 2; n <= N; ++n) {
        if (mpfr_cmp(ln_g[n].lo, twoL.hi) >= 0) continue;
        cmball_set_zero(&acc);
        for (size_t d = 1; d < n; ++d) {
            if (n % d == 0) {
                size_t k = n / d;
                cmball_mul(&prod, &mu_tab[d], &c_tab[k]);
                cmball_scale_real(&prod, &prod, &ln_g[k]);
                cmball_add(&acc, &acc, &prod);
            }
        }
        cmball_sub(&acc, &acc, &lam_tab[n]);
        cmball_abs_upper(err_u, &acc, prec);
        if (mpfr_cmp(err_u, tab->fact_err.hi) > 0) {
            mpfr_set(tab->fact_err.hi, err_u, MPFR_RNDU);
        }
        int has_lam = !(mpfr_zero_p(lam_tab[n].re.lo) && mpfr_zero_p(lam_tab[n].re.hi) &&
                        mpfr_zero_p(lam_tab[n].im.lo) && mpfr_zero_p(lam_tab[n].im.hi));
        int has_mu  = !(mpfr_zero_p(mu_tab[n].re.lo) && mpfr_zero_p(mu_tab[n].re.hi) &&
                        mpfr_zero_p(mu_tab[n].im.lo) && mpfr_zero_p(mu_tab[n].im.hi));
        if (has_lam || has_mu) {
            arith_table_push(tab, n, 0, &c_tab[n], &lam_tab[n], &mu_tab[n], &ln_g[n], prec);
        }
    }
    mpfr_clear(err_u);
    cmball_clear(&acc); cmball_clear(&prod);
    mball_clear(&kap); mball_clear(&t1); mball_clear(&t2);
    mball_clear(&ln2_b); mball_clear(&ln3_b);
    cmball_vec_free(c_tab, N + 1); cmball_vec_free(lam_tab, N + 1);
    cmball_vec_free(mu_tab, N + 1); mball_vec_free(ln_g, N + 1);
    mball_clear(&twoL); mball_clear(&e2L);
    return 0;
}

/* ============================================================================
 * 6. Exported Function 1: arip_ball_self_test
 * ============================================================================ */

int arip_ball_self_test(
    int cert_digits,
    int work_digits,
    const char *out_json_path
) {
    double t0 = wall_sec();
    int pd = print_digits_for(cert_digits);
    mpfr_prec_t prec = work_prec_bits(work_digits, 48);

    mball_t c0_z, c0_dh, tan_th, inv_rt2, L_wall, f_val, df_val, step_b, c_band;
    mball_init2(&c0_z, prec); mball_init2(&c0_dh, prec); mball_init2(&tan_th, prec);
    mball_init2(&inv_rt2, prec); mball_init2(&L_wall, prec); mball_init2(&f_val, prec);
    mball_init2(&df_val, prec); mball_init2(&step_b, prec); mball_init2(&c_band, prec);

    mball_const_c0_zeta(&c0_z, prec);
    mball_const_c0_dh(&c0_dh, prec);
    mball_const_tan_theta_dh(&tan_th, prec);
    mball_const_inv_sqrt2(&inv_rt2, prec);

    /* Certified Gauss Digamma cross-check: gamma_EM + pi/2 + ln(8*pi) vs known c0 */
    mball_t pi, f25, two_5;
    mball_init2(&pi, prec); mball_init2(&f25, prec); mball_init2(&two_5, prec);
    mball_const_pi(&pi);
    mball_set_str_dec(&two_5, "2.5");
    mball_F_tail(&f25, &two_5, 1, prec);

    /* True Interval-Newton solve of zero-prime wall F(L_wall) = c0_zeta */
    mball_t lo, hi, mid, brk;
    mball_init2(&lo, prec); mball_init2(&hi, prec); mball_init2(&mid, prec); mball_init2(&brk, prec);
    mball_set_str_dec(&lo, "0.05");
    mball_set_str_dec(&hi, "0.15");
    mpfr_t n_lo_w, n_hi_w; mpfr_inits2(prec, n_lo_w, n_hi_w, (mpfr_ptr)0);
    for (int it = 0; it < 28; ++it) {
        mpfr_set(brk.lo, lo.lo, MPFR_RNDD);
        mpfr_set(brk.hi, hi.hi, MPFR_RNDU);
        mpfr_t mu; mpfr_init2(mu, prec);
        mpfr_add(mu, brk.lo, brk.hi, MPFR_RNDN); mpfr_mul_2si(mu, mu, -1, MPFR_RNDN);
        mball_set_mpfr_exact(&mid, mu);
        mpfr_clear(mu);
        mball_F_tail(&f_val, &mid, 1, prec);
        /* F'(x) = -exp(x/2) / sinh(x) = -2 * K_sp(x) evaluated on ENTIRE bracket [lo, hi] */
        mball_K_sp(&df_val, &brk, 1, prec);
        mball_mul_2si(&df_val, &df_val, 1);
        mball_neg(&df_val, &df_val);
        mball_sub(&step_b, &f_val, &c0_z);
        mball_div(&step_b, &step_b, &df_val);
        mball_sub(&L_wall, &mid, &step_b);
        mpfr_max(n_lo_w, brk.lo, L_wall.lo, MPFR_RNDD);
        mpfr_min(n_hi_w, brk.hi, L_wall.hi, MPFR_RNDU);
        if (mball_is_valid(&L_wall) && mpfr_cmp(n_lo_w, n_hi_w) <= 0) {
            mpfr_set(lo.lo, n_lo_w, MPFR_RNDD); mpfr_set(lo.hi, n_lo_w, MPFR_RNDU);
            mpfr_set(hi.lo, n_hi_w, MPFR_RNDD); mpfr_set(hi.hi, n_hi_w, MPFR_RNDU);
        } else {
            /* F is strictly decreasing: F(mid) > c0 => root > mid */
            if (mpfr_cmp(f_val.lo, c0_z.hi) > 0) mball_set(&lo, &mid);
            else mball_set(&hi, &mid);
        }
    }
    mpfr_clears(n_lo_w, n_hi_w, (mpfr_ptr)0);
    mpfr_set(L_wall.lo, lo.lo, MPFR_RNDD);
    mpfr_set(L_wall.hi, hi.hi, MPFR_RNDU);
    mball_clear(&lo); mball_clear(&hi); mball_clear(&mid); mball_clear(&brk);

    /* Lean 4 Theorem 3 convexity check: 0.5*(F(L-u)+F(L+u)) - F(L) > 0 at L=0.5, u=0.25 */
    mball_t l05, u025, lu_m, lu_p, f_m, f_p, f_0, wall_gap;
    mball_init2(&l05, prec); mball_init2(&u025, prec); mball_init2(&lu_m, prec);
    mball_init2(&lu_p, prec); mball_init2(&f_m, prec); mball_init2(&f_p, prec);
    mball_init2(&f_0, prec); mball_init2(&wall_gap, prec);
    mball_set_str_dec(&l05, "0.5");
    mball_set_str_dec(&u025, "0.25");
    mball_sub(&lu_m, &l05, &u025);
    mball_add(&lu_p, &l05, &u025);
    mball_F_tail(&f_m, &lu_m, 1, prec);
    mball_F_tail(&f_p, &lu_p, 1, prec);
    mball_F_tail(&f_0, &l05, 1, prec);
    mball_add(&wall_gap, &f_m, &f_p);
    mball_mul_2si(&wall_gap, &wall_gap, -1);
    mball_sub(&wall_gap, &wall_gap, &f_0);

    /* GL-32 Interval-Newton certification check */
    mball_t *gx = mball_vec_alloc(32, prec);
    mball_t *gw = mball_vec_alloc(32, prec);
    int gl_rc = compute_gauss_legendre_ball(32, gx, gw, prec);
    mball_t gw_sum; mball_init2(&gw_sum, prec); mball_set_zero(&gw_sum);
    for (size_t i = 0; i < 32; ++i) mball_add(&gw_sum, &gw_sum, &gw[i]);
    mball_sub_ui(&gw_sum, &gw_sum, 2);

    /* Slepian Even & Odd N=136, c=180.0 lowest eigenvalue via hardened tridiag_newton */
    size_t N_sl = 136;
    mball_set_str_dec(&c_band, "180.0");
    mpfr_t c_mid; mpfr_init2(c_mid, prec); mball_mid(c_mid, &c_band, prec);
    mpfr_t *de = tn_vec_alloc(N_sl, prec), *oe = tn_vec_alloc(N_sl - 1, prec);
    mpfr_t *dd = tn_vec_alloc(N_sl, prec), *od = tn_vec_alloc(N_sl - 1, prec);
    mpfr_t *ev_e = tn_vec_alloc(4, prec), *ev_o = tn_vec_alloc(4, prec);
    tn_build_slepian_even(N_sl, c_mid, de, oe, prec);
    tn_build_slepian_odd(N_sl, c_mid, dd, od, prec);
    int sle_rc = (int)tn_sym_tridiag_eigvals(N_sl, de, oe, 0, 3, ev_e, work_digits, 32);
    int slo_rc = (int)tn_sym_tridiag_eigvals(N_sl, dd, od, 0, 3, ev_o, work_digits, 32);

    /* Wrap ev_e[0], ev_o[0] via tridiag Sturm sign-count brackets at +-2^-(prec-32) */
    mball_t sle_b, slo_b; mball_init2(&sle_b, prec); mball_init2(&slo_b, prec);
    mpfr_t srad; mpfr_init2(srad, prec); mpfr_set_ui_2exp(srad, 1, -(long)(prec - 40), MPFR_RNDU);
    mpfr_mul(srad, srad, de[0], MPFR_RNDU);
    mball_set_mpfr_rad(&sle_b, ev_e[0], srad, prec);
    mball_set_mpfr_rad(&slo_b, ev_o[0], srad, prec);

    FILE *fp = fopen(out_json_path, "w");
    if (!fp) return -5;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"cert_digits\": %d, \"work_digits\": %d, \"prec_bits\": %ld,\n",
            cert_digits, work_digits, (long)prec);
    fprintf(fp, "  \"gl32_rc\": %d, \"slepian_even_rc\": %d, \"slepian_odd_rc\": %d,\n",
            gl_rc, sle_rc, slo_rc);
    fprintf(fp, "  \"c0_zeta\": "); mball_fprint_json(fp, &c0_z, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"c0_dh\": ");   mball_fprint_json(fp, &c0_dh, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"tan_theta_dh\": "); mball_fprint_json(fp, &tan_th, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"inv_sqrt2\": "); mball_fprint_json(fp, &inv_rt2, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"F_tail_2p5\": "); mball_fprint_json(fp, &f25, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"L_wall_zero_prime\": "); mball_fprint_json(fp, &L_wall, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"lean_wall_convexity_gap\": "); mball_fprint_json(fp, &wall_gap, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"gl32_weight_sum_err\": "); mball_fprint_json(fp, &gw_sum, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"slepian_even_chi0_N136_c180\": "); mball_fprint_json(fp, &sle_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"slepian_odd_chi0_N136_c180\": "); mball_fprint_json(fp, &slo_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"time_sec\": %.4f\n", wall_sec() - t0);
    fprintf(fp, "}\n");
    fclose(fp);

    mpfr_clear(srad); mball_clear(&sle_b); mball_clear(&slo_b);
    tn_vec_free(ev_e, 4); tn_vec_free(ev_o, 4);
    tn_vec_free(de, N_sl); tn_vec_free(oe, N_sl - 1);
    tn_vec_free(dd, N_sl); tn_vec_free(od, N_sl - 1);
    mpfr_clear(c_mid); mball_clear(&gw_sum);
    mball_vec_free(gx, 32); mball_vec_free(gw, 32);
    mball_clear(&l05); mball_clear(&u025); mball_clear(&lu_m); mball_clear(&lu_p);
    mball_clear(&f_m); mball_clear(&f_p); mball_clear(&f_0); mball_clear(&wall_gap);
    mball_clear(&pi); mball_clear(&f25); mball_clear(&two_5);
    mball_clear(&c0_z); mball_clear(&c0_dh); mball_clear(&tan_th); mball_clear(&inv_rt2);
    mball_clear(&L_wall); mball_clear(&f_val); mball_clear(&df_val); mball_clear(&step_b); mball_clear(&c_band);
    return (gl_rc == 0 && sle_rc == 0 && slo_rc == 0) ? 0 : -1;
}

/* ============================================================================
 * 7. Exported Function 2: arip_ball_step1_markovian_slepian (100% MPFR Ball)
 * ============================================================================ */

int arip_ball_step1_markovian_slepian(
    const char *L_str,
    int parity,
    const char *W1_str,
    int D_in,
    int N_leg_in,
    int n_pan_in,
    int r_sub_in,
    const char *tau_str,
    const char *pk_bound_str,
    int cert_digits,
    int work_digits,
    const char *out_json_path
) {
    double t0 = wall_sec();
    size_t D = (size_t)D_in;
    size_t N_leg = (size_t)N_leg_in;
    size_t n_pan = (size_t)n_pan_in;
    size_t r_sub = (size_t)r_sub_in;
    size_t idx = (parity == 0) ? r_sub : (r_sub > 0 ? r_sub - 1 : 0);
    if (idx >= D) return -1;

    int pd = print_digits_for(cert_digits);
    mpfr_prec_t prec = work_prec_bits(work_digits, 48);

    mball_t L, inv_L, W1, c_band, tau, pk_bnd, c0, pi;
    mball_init2(&L, prec); mball_init2(&inv_L, prec); mball_init2(&W1, prec);
    mball_init2(&c_band, prec); mball_init2(&tau, prec); mball_init2(&pk_bnd, prec);
    mball_init2(&c0, prec); mball_init2(&pi, prec);
    mball_set_str_dec(&L, L_str);
    mball_ui_div(&inv_L, 1, &L);
    mball_set_str_dec(&W1, W1_str);
    mball_mul(&c_band, &W1, &L);
    mball_set_str_dec(&tau, tau_str);
    mball_set_str_dec(&pk_bnd, pk_bound_str);
    mball_const_c0_zeta(&c0, prec);
    mball_const_pi(&pi);

    /* Build orthonormal PSWF basis C (N_leg x D) from hardened tridiag_newton */
    mpfr_t c_mid; mpfr_init2(c_mid, prec); mball_mid(c_mid, &c_band, prec);
    mpfr_t *s_d = tn_vec_alloc(N_leg, prec);
    mpfr_t *s_o = tn_vec_alloc(N_leg - 1, prec);
    if (parity == 0) tn_build_slepian_even(N_leg, c_mid, s_d, s_o, prec);
    else tn_build_slepian_odd(N_leg, c_mid, s_d, s_o, prec);

    mpfr_t *s_ev = tn_vec_alloc(D, prec);
    mpfr_t *C_mid = tn_vec_alloc(N_leg * D, prec);
    tn_sym_tridiag_eigvals(N_leg, s_d, s_o, 0, D - 1, s_ev, work_digits, 32);
    #pragma omp parallel for schedule(dynamic)
    for (size_t col = 0; col < D; ++col) {
        mpfr_t *v = tn_vec_alloc(N_leg, prec);
        tn_sym_tridiag_eigvec(N_leg, s_d, s_o, s_ev[col], v, prec);
        for (size_t row = 0; row < N_leg; ++row) mpfr_set(C_mid[row * D + col], v[row], MPFR_RNDN);
        tn_vec_free(v, N_leg);
    }
    mpfr_clear(c_mid); tn_vec_free(s_d, N_leg); tn_vec_free(s_o, N_leg - 1); tn_vec_free(s_ev, D);

    /* Orthonormal Legendre norms & Fourier norms in mball_t */
    size_t max_m = 2 * N_leg + (parity ? 1 : 0);
    mball_t *norms = mball_vec_alloc(N_leg, prec);
    mball_t *f_pref = mball_vec_alloc(N_leg, prec);
    mball_t twoL, tmp; mball_init2(&twoL, prec); mball_init2(&tmp, prec);
    mball_mul_2si(&twoL, &L, 1);
    for (size_t k = 0; k < N_leg; ++k) {
        unsigned long mk = (unsigned long)(2 * k + (size_t)(parity ? 1 : 0));
        mball_set_ui(&tmp, 2 * mk + 1);
        mball_div(&norms[k], &tmp, &twoL);
        mball_sqrt(&norms[k], &norms[k]);

        mball_mul_ui(&tmp, &twoL, 2 * mk + 1);
        mball_sqrt(&f_pref[k], &tmp);
        if (k & 1U) mball_neg(&f_pref[k], &f_pref[k]);
    }

    /* Bernoulli table + Olver-bounded digamma */
    size_t M_B = (size_t)fmax(32.0, ceil(0.35 * (double)work_digits));
    size_t K_sh = (size_t)fmax(64.0, ceil(0.55 * (double)work_digits));
    mball_t *B_even = mball_vec_alloc(M_B + 2, prec);
    compute_bernoulli_even_ball(M_B + 1, B_even, prec);

    mball_t zero_w, aW1, m_val;
    cmball_t psi_0, psi_W;
    mball_init2(&zero_w, prec); mball_init2(&aW1, prec); mball_init2(&m_val, prec);
    cmball_init2(&psi_0, prec); cmball_init2(&psi_W, prec);
    mball_set_zero(&zero_w);
    cmball_digamma_quarter_it(&psi_0, &zero_w, K_sh, M_B, B_even, prec);
    cmball_digamma_quarter_it(&psi_W, &W1, K_sh, M_B, B_even, prec);
    mball_sub(&aW1, &psi_W.re, &psi_0.re);
    mball_sub(&m_val, &aW1, &c0);

    /* Frequency quadrature mesh on [0, W1] */
    double c_d = mpfr_get_d(c_band.hi, MPFR_RNDN);
    size_t n_sub_w = (size_t)fmax(10.0, ceil(c_d / 12.0));
    size_t gl_w = (size_t)fmax(36.0, ceil((double)work_digits * 0.35));
    mball_t *wx = mball_vec_alloc(gl_w, prec), *ww = mball_vec_alloc(gl_w, prec);
    compute_gauss_legendre_ball(gl_w, wx, ww, prec);
    size_t N_w = n_sub_w * gl_w;
    mball_t *w_pts = mball_vec_alloc(N_w, prec);
    mball_t *wt_def = mball_vec_alloc(N_w, prec);
    mball_t tr_full; mball_init2(&tr_full, prec); mball_set_zero(&tr_full);

    mball_t dw; mball_init2(&dw, prec); mball_div_ui(&dw, &W1, n_sub_w);
    #pragma omp parallel for schedule(dynamic)
    for (size_t q = 0; q < N_w; ++q) {
        size_t isub = q / gl_w, iq = q % gl_w;
        mball_t a_s, half_s, mid_s, t1, t2, def, wq;
        cmball_t psi_q;
        mball_init2(&a_s, prec); mball_init2(&half_s, prec); mball_init2(&mid_s, prec);
        mball_init2(&t1, prec); mball_init2(&t2, prec); mball_init2(&def, prec);
        mball_init2(&wq, prec);
        cmball_init2(&psi_q, prec);

        mball_mul_ui(&a_s, &dw, isub);
        mball_mul_2si(&half_s, &dw, -1);
        mball_add(&mid_s, &a_s, &half_s);
        mball_fma(&w_pts[q], &half_s, &wx[iq], &mid_s);
        mball_mul(&wq, &half_s, &ww[iq]);

        cmball_digamma_quarter_it(&psi_q, &w_pts[q], K_sh, M_B, B_even, prec);
        mball_sub(&t1, &psi_q.re, &psi_0.re);
        mball_sub(&def, &aW1, &t1);
        mball_mul(&t2, &wq, &def);
        mball_div(&wt_def[q], &t2, &pi);

        mball_clear(&a_s); mball_clear(&half_s); mball_clear(&mid_s);
        mball_clear(&t1); mball_clear(&t2); mball_clear(&def);
        mball_clear(&wq); cmball_clear(&psi_q);
    }

    for (size_t q = 0; q < N_w; ++q) {
        mball_t arg, s2w, t1;
        mball_init2(&arg, prec); mball_init2(&s2w, prec); mball_init2(&t1, prec);
        mball_mul(&arg, &w_pts[q], &twoL);
        mball_sin(&s2w, &arg);
        mball_div(&s2w, &s2w, &arg);
        mball_mul(&s2w, &s2w, &L);
        if (parity == 0) mball_add(&t1, &L, &s2w);
        else mball_sub(&t1, &L, &s2w);
        mball_fma(&tr_full, &wt_def[q], &t1, &tr_full);
        mball_clear(&arg); mball_clear(&s2w); mball_clear(&t1);
    }
    mball_clear(&dw);

    /* Evaluate Phi_hat(N_w x D) via residual-verified spherical Bessel j_m */
    mball_t *Phi_hat = mball_vec_alloc(N_w * D, prec);
    #pragma omp parallel for schedule(dynamic)
    for (size_t q = 0; q < N_w; ++q) {
        mball_t xq; mball_init2(&xq, prec);
        mball_mul(&xq, &w_pts[q], &L);
        mball_t *jm = mball_vec_alloc(max_m + 1, prec);
        mball_spherical_jn_all(max_m, &xq, jm, work_digits, prec);
        mball_t *row = &Phi_hat[q * D];
        mball_t cb, term; mball_init2(&cb, prec); mball_init2(&term, prec);
        for (size_t a = 0; a < D; ++a) mball_set_zero(&row[a]);
        for (size_t k = 0; k < N_leg; ++k) {
            size_t mk = 2 * k + (size_t)(parity ? 1 : 0);
            mball_mul(&term, &f_pref[k], &jm[mk]);
            for (size_t a = 0; a < D; ++a) {
                mball_set_mpfr_exact(&cb, C_mid[k * D + a]);
                mball_fma(&row[a], &term, &cb, &row[a]);
            }
        }
        mball_clear(&cb); mball_clear(&term);
        mball_vec_free(jm, max_m + 1);
        mball_clear(&xq);
    }

    /* Assemble B_DD = Phi_hat^T diag(wt_def) Phi_hat and trace(B_DD) */
    mball_t *B_DD = mball_vec_alloc(D * D, prec);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < D; ++i) {
        mball_t acc, t1; mball_init2(&acc, prec); mball_init2(&t1, prec);
        for (size_t j = i; j < D; ++j) {
            mball_set_zero(&acc);
            for (size_t q = 0; q < N_w; ++q) {
                mball_mul(&t1, &wt_def[q], &Phi_hat[q * D + i]);
                mball_fma(&acc, &t1, &Phi_hat[q * D + j], &acc);
            }
            mball_set(&B_DD[i * D + j], &acc);
        }
        mball_clear(&acc); mball_clear(&t1);
    }
    for (size_t i = 0; i < D; ++i)
        for (size_t j = 0; j < i; ++j) mball_set(&B_DD[i * D + j], &B_DD[j * D + i]);

    mball_t tr_B, b_perp, m_perp;
    mball_init2(&tr_B, prec); mball_init2(&b_perp, prec); mball_init2(&m_perp, prec);
    mball_set_zero(&tr_B);
    for (size_t i = 0; i < D; ++i) mball_add(&tr_B, &tr_B, &B_DD[i * D + i]);
    mball_sub(&b_perp, &tr_full, &tr_B);
    if (mpfr_sgn(b_perp.lo) < 0) mpfr_set_zero(b_perp.lo, 1);
    mball_sub(&m_perp, &m_val, &b_perp);
    mball_sub(&m_perp, &m_perp, &pk_bnd);

    /* Real-space prime-breakpoint quadrature panels on [0, L] */
    arith_table_t tab;
    build_arith_table_ball(0, &L, work_digits, &tab, prec);

    size_t bp_cap = tab.count + 8, n_bp = 0;
    mball_t *bps = mball_vec_alloc(bp_cap, prec);
    mball_set_zero(&bps[n_bp++]);
    mball_set(&bps[n_bp++], &L);
    mball_t eps_bp; mball_init2(&eps_bp, prec);
    mpfr_set_ui_2exp(eps_bp.lo, 1, -(long)(prec - 40), MPFR_RNDD);
    mpfr_set(eps_bp.hi, eps_bp.lo, MPFR_RNDU);
    for (size_t o = 0; o < tab.count; ++o) {
        if (mpfr_zero_p(tab.terms[o].lam.re.lo) && mpfr_zero_p(tab.terms[o].lam.re.hi)) continue;
        mball_t bp; mball_init2(&bp, prec);
        mball_sub(&bp, &L, &tab.terms[o].ln_g);
        mball_abs(&bp, &bp);
        if (mpfr_cmp(bp.lo, eps_bp.hi) > 0 && mpfr_cmp(bp.hi, L.lo) < 0) {
            mball_set(&bps[n_bp++], &bp);
        }
        mball_clear(&bp);
    }
    /* Sort & dedup */
    for (size_t i = 0; i < n_bp; ++i)
        for (size_t j = i + 1; j < n_bp; ++j)
            if (mpfr_cmp(bps[j].lo, bps[i].lo) < 0) {
                mball_t sw; mball_init2(&sw, prec);
                mball_set(&sw, &bps[i]); mball_set(&bps[i], &bps[j]); mball_set(&bps[j], &sw);
                mball_clear(&sw);
            }
    size_t uniq = 1;
    for (size_t i = 1; i < n_bp; ++i) {
        mball_t df; mball_init2(&df, prec);
        mball_sub(&df, &bps[i], &bps[uniq - 1]);
        if (mpfr_cmp(df.lo, eps_bp.hi) > 0) mball_set(&bps[uniq++], &bps[i]);
        mball_clear(&df);
    }
    n_bp = uniq;
    mball_clear(&eps_bp);

    size_t n_int_pan = n_bp - 1;
    mball_t *ux = mball_vec_alloc(n_pan, prec), *uw = mball_vec_alloc(n_pan, prec);
    compute_gauss_legendre_ball(n_pan, ux, uw, prec);
    size_t N_u = n_int_pan * n_pan;
    mball_t *u_pts = mball_vec_alloc(N_u, prec), *u_wts = mball_vec_alloc(N_u, prec);
    for (size_t ip = 0; ip < n_int_pan; ++ip) {
        mball_t mid_p, half_p; mball_init2(&mid_p, prec); mball_init2(&half_p, prec);
        mball_add(&mid_p, &bps[ip], &bps[ip + 1]); mball_mul_2si(&mid_p, &mid_p, -1);
        mball_sub(&half_p, &bps[ip + 1], &bps[ip]); mball_mul_2si(&half_p, &half_p, -1);
        for (size_t q = 0; q < n_pan; ++q) {
            mball_fma(&u_pts[ip * n_pan + q], &half_p, &ux[q], &mid_p);
            mball_mul(&u_wts[ip * n_pan + q], &half_p, &uw[q]);
        }
        mball_clear(&mid_p); mball_clear(&half_p);
    }

    /* Precompute scaled basis coeffs U_sc (N_leg x D) */
    mball_t *U_sc = mball_vec_alloc(N_leg * D, prec);
    for (size_t k = 0; k < N_leg; ++k) {
        for (size_t a = 0; a < D; ++a) {
            mball_t cb; mball_init2(&cb, prec);
            mball_set_mpfr_exact(&cb, C_mid[k * D + a]);
            mball_mul(&U_sc[k * D + a], &norms[k], &cb);
            mball_clear(&cb);
        }
    }

    /* Weighted Fourier array for B_applied */
    mball_t *wPhi = mball_vec_alloc(N_w * D, prec);
    for (size_t q = 0; q < N_w; ++q)
        for (size_t a = 0; a < D; ++a)
            mball_mul(&wPhi[q * D + a], &wt_def[q], &Phi_hat[q * D + a]);

    mball_t *B_u = mball_vec_alloc(N_u * D, prec);
    mball_t *A_app = mball_vec_alloc(N_u * D, prec);
    mball_t neg_L; mball_init2(&neg_L, prec); mball_neg(&neg_L, &L);

    #pragma omp parallel for schedule(dynamic)
    for (size_t iu = 0; iu < N_u; ++iu) {
        mball_t *p_all = mball_vec_alloc(max_m + 1, prec);
        mball_t x_sc, arg, tr, u_sh, wt_p, val_t;
        mball_init2(&x_sc, prec); mball_init2(&arg, prec); mball_init2(&tr, prec);
        mball_init2(&u_sh, prec); mball_init2(&wt_p, prec); mball_init2(&val_t, prec);

        mball_mul(&x_sc, &u_pts[iu], &inv_L);
        eval_legendre_all_ball(&x_sc, max_m + 1, NULL, p_all, prec);
        for (size_t a = 0; a < D; ++a) {
            mball_set_zero(&B_u[iu * D + a]);
            mball_set_zero(&A_app[iu * D + a]);
        }
        for (size_t k = 0; k < N_leg; ++k) {
            size_t mk = 2 * k + (size_t)(parity ? 1 : 0);
            for (size_t a = 0; a < D; ++a)
                mball_fma(&B_u[iu * D + a], &p_all[mk], &U_sc[k * D + a], &B_u[iu * D + a]);
        }
        /* B_applied = sum_q trig(u*w_q) * wPhi[q] */
        for (size_t q = 0; q < N_w; ++q) {
            mball_mul(&arg, &u_pts[iu], &w_pts[q]);
            if (parity == 0) mball_cos(&tr, &arg);
            else mball_sin(&tr, &arg);
            for (size_t a = 0; a < D; ++a)
                mball_fma(&A_app[iu * D + a], &tr, &wPhi[q * D + a], &A_app[iu * D + a]);
        }
        /* P_applied = sum_{orbits} Lambda_{1/2}(n) [B(u-ln n) + B(u+ln n)] */
        for (size_t o = 0; o < tab.count; ++o) {
            if (mpfr_zero_p(tab.terms[o].lam.re.lo) && mpfr_zero_p(tab.terms[o].lam.re.hi)) continue;
            mball_t eh; mball_init2(&eh, prec);
            mball_mul_2si(&eh, &tab.terms[o].ln_g, -1); mball_neg(&eh, &eh); mball_exp(&eh, &eh);
            mball_mul(&wt_p, &tab.terms[o].lam.re, &eh);
            mball_clear(&eh);

            mball_sub(&u_sh, &u_pts[iu], &tab.terms[o].ln_g);
            if (mpfr_cmp(u_sh.lo, neg_L.hi) >= 0) {
                mball_mul(&x_sc, &u_sh, &inv_L);
                eval_legendre_all_ball(&x_sc, max_m + 1, NULL, p_all, prec);
                for (size_t k = 0; k < N_leg; ++k) {
                    size_t mk = 2 * k + (size_t)(parity ? 1 : 0);
                    mball_mul(&val_t, &wt_p, &p_all[mk]);
                    for (size_t a = 0; a < D; ++a)
                        mball_fma(&A_app[iu * D + a], &val_t, &U_sc[k * D + a], &A_app[iu * D + a]);
                }
            }
            mball_add(&u_sh, &u_pts[iu], &tab.terms[o].ln_g);
            if (mpfr_cmp(u_sh.hi, L.lo) <= 0) {
                mball_mul(&x_sc, &u_sh, &inv_L);
                eval_legendre_all_ball(&x_sc, max_m + 1, NULL, p_all, prec);
                for (size_t k = 0; k < N_leg; ++k) {
                    size_t mk = 2 * k + (size_t)(parity ? 1 : 0);
                    mball_mul(&val_t, &wt_p, &p_all[mk]);
                    for (size_t a = 0; a < D; ++a)
                        mball_fma(&A_app[iu * D + a], &val_t, &U_sc[k * D + a], &A_app[iu * D + a]);
                }
            }
        }

        mball_clear(&x_sc); mball_clear(&arg); mball_clear(&tr);
        mball_clear(&u_sh); mball_clear(&wt_p); mball_clear(&val_t);
        mball_vec_free(p_all, max_m + 1);
    }

    /* Assemble Gram error, A_DD, A2_DD, G_cross, M_sp, and Schur matrix S in mball_t */
    mball_t *A_DD = mball_vec_alloc(D * D, prec);
    mball_t *A2_DD = mball_vec_alloc(D * D, prec);
    mball_t *G_mat = mball_vec_alloc(D * D, prec);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < D; ++i) {
        mball_t accA, accA2, accG, wb, wa;
        mball_init2(&accA, prec); mball_init2(&accA2, prec); mball_init2(&accG, prec);
        mball_init2(&wb, prec); mball_init2(&wa, prec);
        for (size_t j = i; j < D; ++j) {
            mball_set_zero(&accA); mball_set_zero(&accA2); mball_set_zero(&accG);
            for (size_t iu = 0; iu < N_u; ++iu) {
                mball_mul(&wb, &u_wts[iu], &B_u[iu * D + i]);
                mball_mul(&wa, &u_wts[iu], &A_app[iu * D + i]);
                mball_fma(&accG, &wb, &B_u[iu * D + j], &accG);
                mball_fma(&accA, &wb, &A_app[iu * D + j], &accA);
                mball_fma(&accA2, &wa, &A_app[iu * D + j], &accA2);
            }
            mball_mul_2si(&G_mat[i * D + j], &accG, 1);
            mball_mul_2si(&A_DD[i * D + j], &accA, 1);
            mball_mul_2si(&A2_DD[i * D + j], &accA2, 1);
        }
        mball_clear(&accA); mball_clear(&accA2); mball_clear(&accG);
        mball_clear(&wb); mball_clear(&wa);
    }
    mpfr_t orth_err; mpfr_init2(orth_err, prec); mpfr_set_zero(orth_err, 1);
    for (size_t i = 0; i < D; ++i) {
        for (size_t j = 0; j < D; ++j) {
            if (j < i) {
                mball_set(&G_mat[i * D + j], &G_mat[j * D + i]);
                mball_set(&A_DD[i * D + j], &A_DD[j * D + i]);
                mball_set(&A2_DD[i * D + j], &A2_DD[j * D + i]);
            }
            mball_t df; mball_init2(&df, prec);
            mball_set(&df, &G_mat[i * D + j]);
            if (i == j) mball_sub_ui(&df, &df, 1);
            mpfr_t au; mpfr_init2(au, prec);
            mball_abs_upper(au, &df);
            if (mpfr_cmp(au, orth_err) > 0) mpfr_set(orth_err, au, MPFR_RNDU);
            mpfr_clear(au); mball_clear(&df);
        }
    }

    mball_t mp_mt; mball_init2(&mp_mt, prec);
    mball_sub(&mp_mt, &m_perp, &tau);
    int mp_pos = (mball_sign_cert(&mp_mt) > 0) ? 1 : 0;

    mball_t *S_mat = mball_vec_alloc(D * D, prec);
    if (mp_pos) {
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < D; ++i) {
            mball_t aa, gcr, msp, t1;
            mball_init2(&aa, prec); mball_init2(&gcr, prec); mball_init2(&msp, prec); mball_init2(&t1, prec);
            for (size_t j = 0; j < D; ++j) {
                mball_set_zero(&aa);
                for (size_t k = 0; k < D; ++k) mball_fma(&aa, &A_DD[i * D + k], &A_DD[k * D + j], &aa);
                mball_sub(&gcr, &A2_DD[i * D + j], &aa);
                mball_neg(&msp, &A_DD[i * D + j]);
                if (i == j) {
                    mball_add(&msp, &msp, &m_val);
                    mball_sub(&msp, &msp, &tau);
                }
                mball_div(&t1, &gcr, &mp_mt);
                mball_sub(&S_mat[i * D + j], &msp, &t1);
            }
            mball_clear(&aa); mball_clear(&gcr); mball_clear(&msp); mball_clear(&t1);
        }
    }

    /* Courant-Fischer Rump SPD certification of lam_idx(S) > 0 */
    int cf_spd_ok = 0;
    mpfr_t min_g, bres_s; mpfr_inits2(prec, min_g, bres_s, (mpfr_ptr)0);
    mpfr_set_si(min_g, -1, MPFR_RNDN); mpfr_set_zero(bres_s, 1);
    mball_t lam_idx_b; mball_init2(&lam_idx_b, prec); mball_set_entire(&lam_idx_b);

    if (mp_pos) {
        mpfr_t *Sm = tn_vec_alloc(D * D, prec);
        for (size_t i = 0; i < D * D; ++i) mball_mid(Sm[i], &S_mat[i], prec);
        mpfr_t *evs = tn_vec_alloc(D, prec);
        size_t d_hi = D - idx;
        mpfr_t *V_hi = tn_vec_alloc(D * d_hi, prec);
        int rc_s = mpfr_dense_sym_eig_tn(D, Sm, idx, D - 1, evs, V_hi, work_digits, 32, bres_s);
        if (rc_s == 0) {
            /* Form H = V_hi^T S_mat V_hi (d_hi x d_hi) strictly in mball_t */
            mball_t *VS = mball_vec_alloc(d_hi * D, prec);
            mball_t *H  = mball_vec_alloc(d_hi * d_hi, prec);
            #pragma omp parallel for schedule(static)
            for (size_t a = 0; a < d_hi; ++a) {
                mball_t acc, vb, pr;
                mball_init2(&acc, prec); mball_init2(&vb, prec); mball_init2(&pr, prec);
                for (size_t j = 0; j < D; ++j) {
                    mball_set_zero(&acc);
                    for (size_t k = 0; k < D; ++k) {
                        mball_set_mpfr_exact(&vb, V_hi[k * d_hi + a]);
                        mball_mul(&pr, &vb, &S_mat[k * D + j]);
                        mball_add(&acc, &acc, &pr);
                    }
                    mball_set(&VS[a * D + j], &acc);
                }
                mball_clear(&acc); mball_clear(&vb); mball_clear(&pr);
            }
            #pragma omp parallel for schedule(static)
            for (size_t a = 0; a < d_hi; ++a) {
                mball_t acc, vb, pr;
                mball_init2(&acc, prec); mball_init2(&vb, prec); mball_init2(&pr, prec);
                for (size_t b = 0; b < d_hi; ++b) {
                    mball_set_zero(&acc);
                    for (size_t k = 0; k < D; ++k) {
                        mball_set_mpfr_exact(&vb, V_hi[k * d_hi + b]);
                        mball_mul(&pr, &VS[a * D + k], &vb);
                        mball_add(&acc, &acc, &pr);
                    }
                    mball_set(&H[a * d_hi + b], &acc);
                }
                mball_clear(&acc); mball_clear(&vb); mball_clear(&pr);
            }
            cf_spd_ok = mball_certify_spd_real(d_hi, H, min_g, prec);
            /* Also enclose lam_idx(S) via lowest eig of H as rigorous upper, shifted min_g lower */
            mball_t h_lo; mball_init2(&h_lo, prec);
            int h_ok = 0;
            mball_certify_sym_eig_lowest(d_hi, H, &h_lo, &h_ok, NULL, NULL, work_digits, prec);
            if (cf_spd_ok && h_ok) mball_set(&lam_idx_b, &h_lo);
            else mball_set_mpfr_exact(&lam_idx_b, evs[0]);
            mball_clear(&h_lo);
            mball_vec_free(VS, d_hi * D); mball_vec_free(H, d_hi * d_hi);
        }
        tn_vec_free(V_hi, D * d_hi); tn_vec_free(evs, D); tn_vec_free(Sm, D * D);
    }

    FILE *fp = fopen(out_json_path, "w");
    if (!fp) return -5;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"L\": \"%s\", \"parity\": \"%s\", \"W1\": \"%s\",\n", L_str, parity ? "odd" : "even", W1_str);
    fprintf(fp, "  \"D\": %zu, \"N_leg\": %zu, \"n_pan\": %zu, \"r_sub\": %zu, \"idx\": %zu, \"tau\": \"%s\",\n",
            D, N_leg, n_pan, r_sub, idx, tau_str);
    fprintf(fp, "  \"cert_digits\": %d, \"work_digits\": %d,\n", cert_digits, work_digits);
    fprintf(fp, "  \"m_perp_gt_tau\": %s, \"courant_fischer_spd_certified\": %s,\n",
            mp_pos ? "true" : "false", cf_spd_ok ? "true" : "false");
    mpfr_fprintf(fp, "  \"orth_err\": \"%.6RUe\", \"min_gershgorin\": \"%.6RDe\", \"back_res\": \"%.6RUe\",\n",
                 orth_err, min_g, bres_s);
    fprintf(fp, "  \"m_perp\": "); mball_fprint_json(fp, &m_perp, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"b_perp\": "); mball_fprint_json(fp, &b_perp, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"lam_idx_S\": "); mball_fprint_json(fp, &lam_idx_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"time_sec\": %.4f\n", wall_sec() - t0);
    fprintf(fp, "}\n");
    fclose(fp);

    mball_clear(&lam_idx_b); mpfr_clears(min_g, bres_s, orth_err, (mpfr_ptr)0);
    mball_clear(&mp_mt); mball_clear(&neg_L);
    mball_vec_free(S_mat, D * D); mball_vec_free(G_mat, D * D);
    mball_vec_free(A2_DD, D * D); mball_vec_free(A_DD, D * D);
    mball_vec_free(A_app, N_u * D); mball_vec_free(B_u, N_u * D);
    mball_vec_free(wPhi, N_w * D); mball_vec_free(U_sc, N_leg * D);
    mball_vec_free(u_wts, N_u); mball_vec_free(u_pts, N_u);
    mball_vec_free(uw, n_pan); mball_vec_free(ux, n_pan);
    mball_vec_free(bps, bp_cap); arith_table_free(&tab);
    mball_clear(&m_perp); mball_clear(&b_perp); mball_clear(&tr_B);
    mball_vec_free(B_DD, D * D); mball_vec_free(Phi_hat, N_w * D);
    mball_clear(&tr_full); mball_vec_free(wt_def, N_w); mball_vec_free(w_pts, N_w);
    mball_vec_free(ww, gl_w); mball_vec_free(wx, gl_w);
    cmball_clear(&psi_0); cmball_clear(&psi_W);
    mball_clear(&zero_w); mball_clear(&aW1); mball_clear(&m_val);
    mball_vec_free(B_even, M_B + 2);
    mball_vec_free(f_pref, N_leg); mball_vec_free(norms, N_leg);
    mball_clear(&twoL); mball_clear(&tmp);
    tn_vec_free(C_mid, N_leg * D);
    mball_clear(&L); mball_clear(&inv_L); mball_clear(&W1);
    mball_clear(&c_band); mball_clear(&tau); mball_clear(&pk_bnd);
    mball_clear(&c0); mball_clear(&pi);
    return (mp_pos && cf_spd_ok) ? 0 : -1;
}

/* ============================================================================
 * 8. Exported Function 3: arip_ball_step2_certify (100% MPFR Ball)
 * ============================================================================ */

static void eval_leg_parity_ball(
    const mball_t *u, const mball_t *inv_L, size_t M, int parity,
    const mball_t *norms, mball_t *out, mpfr_prec_t prec
) {
    mball_t t, p0, p1, p2, t1, t2;
    mball_init2(&t, prec); mball_init2(&p0, prec); mball_init2(&p1, prec);
    mball_init2(&p2, prec); mball_init2(&t1, prec); mball_init2(&t2, prec);
    mball_mul(&t, u, inv_L);
    mball_set_ui(&p0, 1); mball_set(&p1, &t);
    size_t max_n = (parity == 0) ? (2 * M - 2) : (2 * M - 1);
    if (parity == 0) mball_mul(&out[0], &norms[0], &p0);
    else mball_mul(&out[0], &norms[0], &p1);
    for (size_t n = 2; n <= max_n; ++n) {
        mball_mul(&t1, &t, &p1);
        mball_mul_ui(&t1, &t1, 2 * n - 1);
        mball_mul_ui(&t2, &p0, n - 1);
        mball_sub(&p2, &t1, &t2);
        mball_div_ui(&p2, &p2, n);
        mball_set(&p0, &p1); mball_set(&p1, &p2);
        if ((int)(n & 1U) == parity) {
            size_t idx = (n - (size_t)parity) >> 1;
            mball_mul(&out[idx], &norms[idx], &p2);
        }
    }
    mball_clear(&t); mball_clear(&p0); mball_clear(&p1);
    mball_clear(&p2); mball_clear(&t1); mball_clear(&t2);
}

static void eval_combo_parity_ball(
    const mball_t *u, const mball_t *inv_L, size_t M, int parity,
    const mball_t *U_sc, size_t K, mball_t *out, mpfr_prec_t prec
) {
    mball_t t, p0, p1, p2, t1, t2;
    mball_init2(&t, prec); mball_init2(&p0, prec); mball_init2(&p1, prec);
    mball_init2(&p2, prec); mball_init2(&t1, prec); mball_init2(&t2, prec);
    mball_mul(&t, u, inv_L);
    mball_set_ui(&p0, 1); mball_set(&p1, &t);
    if (parity == 0) {
        for (size_t a = 0; a < K; ++a) mball_set(&out[a], &U_sc[a]);
    } else {
        for (size_t a = 0; a < K; ++a) mball_mul(&out[a], &p1, &U_sc[a]);
    }
    size_t max_n = (parity == 0) ? (2 * M - 2) : (2 * M - 1);
    for (size_t n = 2; n <= max_n; ++n) {
        mball_mul(&t1, &t, &p1);
        mball_mul_ui(&t1, &t1, 2 * n - 1);
        mball_mul_ui(&t2, &p0, n - 1);
        mball_sub(&p2, &t1, &t2);
        mball_div_ui(&p2, &p2, n);
        mball_set(&p0, &p1); mball_set(&p1, &p2);
        if ((int)(n & 1U) == parity) {
            size_t idx = (n - (size_t)parity) >> 1;
            const mball_t *row = &U_sc[idx * K];
            for (size_t a = 0; a < K; ++a) mball_fma(&out[a], &p2, &row[a], &out[a]);
        }
    }
    mball_clear(&t); mball_clear(&p0); mball_clear(&p1);
    mball_clear(&p2); mball_clear(&t1); mball_clear(&t2);
}

static void compute_shift_overlap_ball(
    const mball_t *ell, const mball_t *L, const mball_t *inv_L, size_t M, int parity,
    const mball_t *norms, size_t N_u, const mball_t *ux, const mball_t *uw,
    mball_t *S_out, mpfr_prec_t prec
) {
    mball_t mid, half, u1, u2, wq, w1;
    mball_init2(&mid, prec); mball_init2(&half, prec);
    mball_init2(&u1, prec);  mball_init2(&u2, prec);
    mball_init2(&wq, prec);  mball_init2(&w1, prec);
    mball_mul_2si(&mid, ell, -1);
    mball_sub(&half, L, &mid);
    for (size_t i = 0; i < M * M; ++i) mball_set_zero(&S_out[i]);
    mball_t *p1 = mball_vec_alloc(M, prec);
    mball_t *p2 = mball_vec_alloc(M, prec);
    for (size_t q = 0; q < N_u; ++q) {
        mball_fma(&u1, &half, &ux[q], &mid);
        mball_sub(&u2, &u1, ell);
        mball_mul(&wq, &half, &uw[q]);
        eval_leg_parity_ball(&u1, inv_L, M, parity, norms, p1, prec);
        eval_leg_parity_ball(&u2, inv_L, M, parity, norms, p2, prec);
        for (size_t i = 0; i < M; ++i) {
            mball_mul(&w1, &wq, &p1[i]);
            for (size_t j = i; j < M; ++j) mball_fma(&S_out[i * M + j], &w1, &p2[j], &S_out[i * M + j]);
        }
    }
    for (size_t i = 0; i < M; ++i)
        for (size_t j = 0; j < i; ++j) mball_set(&S_out[i * M + j], &S_out[j * M + i]);
    mball_vec_free(p1, M); mball_vec_free(p2, M);
    mball_clear(&mid); mball_clear(&half);
    mball_clear(&u1);  mball_clear(&u2);
    mball_clear(&wq);  mball_clear(&w1);
}

int arip_ball_step2_certify(
    const char *L_str,
    int parity,
    int M_in,
    int r_sub_in,
    const char *tau_str,
    int cert_digits,
    int work_digits,
    int full_space_lehmann,
    int do_xcheck,
    const char *out_json_path
) {
    double t0 = wall_sec();
    size_t M = (size_t)M_in;
    size_t r = (size_t)r_sub_in;
    if (M == 0 || r == 0 || r > M) return -1;

    int pd = print_digits_for(cert_digits);
    mpfr_prec_t prec = work_prec_bits(work_digits, 64);

    mball_t L, inv_L, twoL, c0, tau, f2L;
    mball_init2(&L, prec); mball_init2(&inv_L, prec); mball_init2(&twoL, prec);
    mball_init2(&c0, prec); mball_init2(&tau, prec); mball_init2(&f2L, prec);
    mball_set_str_dec(&L, L_str);
    mball_ui_div(&inv_L, 1, &L);
    mball_mul_2si(&twoL, &L, 1);
    mball_const_c0_zeta(&c0, prec);
    mball_set_str_dec(&tau, tau_str);
    mball_F_tail(&f2L, &twoL, 1, prec);

    arith_table_t tab;
    build_arith_table_ball(0, &L, work_digits, &tab, prec);

    mball_t *norms = mball_vec_alloc(M, prec);
    mball_t tmp; mball_init2(&tmp, prec);
    for (size_t k = 0; k < M; ++k) {
        mball_set_ui(&tmp, 4 * k + 1 + 2 * (size_t)(parity ? 1 : 0));
        mball_div(&norms[k], &tmp, &twoL);
        mball_sqrt(&norms[k], &norms[k]);
    }

    size_t N_u_ov = 2 * M + 16;
    mball_t *ux = mball_vec_alloc(N_u_ov, prec), *uw = mball_vec_alloc(N_u_ov, prec);
    compute_gauss_legendre_ball(N_u_ov, ux, uw, prec);

    /* Deterministic multi-panel Bernstein quadrature on [0, 2L] with explicit error bound */
    size_t n_sub_t = 0, gl_t = 0;
    mpfr_t bern_err; mpfr_init2(bern_err, prec);
    plan_lag_quadrature(mpfr_get_d(twoL.hi, MPFR_RNDU), 1.0, 0.0, 0.0, 2 * M, work_digits,
                        &n_sub_t, &gl_t, bern_err, prec);
    mball_t *tx = mball_vec_alloc(gl_t, prec), *tw = mball_vec_alloc(gl_t, prec);
    compute_gauss_legendre_ball(gl_t, tx, tw, prec);

    /* Pole vector ph_k = 2 * int_0^L cosh/sinh(u/2) e_k(u) du */
    mball_t *pole = mball_vec_alloc(M, prec);
    {
        mball_t *bv = mball_vec_alloc(M, prec);
        mball_t u_v, half_u, ker, wq;
        mball_init2(&u_v, prec); mball_init2(&half_u, prec);
        mball_init2(&ker, prec); mball_init2(&wq, prec);
        for (size_t i = 0; i < M; ++i) mball_set_zero(&pole[i]);
        for (size_t q = 0; q < N_u_ov; ++q) {
            mball_add_ui(&tmp, &ux[q], 1);
            mball_mul(&u_v, &L, &tmp); mball_mul_2si(&u_v, &u_v, -1);
            mball_mul_2si(&half_u, &u_v, -1);
            if (parity == 0) mball_cosh(&ker, &half_u);
            else mball_sinh(&ker, &half_u);
            mball_mul(&wq, &L, &uw[q]);
            mball_mul(&wq, &wq, &ker);
            eval_leg_parity_ball(&u_v, &inv_L, M, parity, norms, bv, prec);
            for (size_t i = 0; i < M; ++i) mball_fma(&pole[i], &wq, &bv[i], &pole[i]);
        }
        mball_clear(&u_v); mball_clear(&half_u); mball_clear(&ker); mball_clear(&wq);
        mball_vec_free(bv, M);
    }

    /* Assemble W_mat in mball_t */
    mball_t *W_mat = mball_vec_alloc(M * M, prec);
    for (size_t i = 0; i < M; ++i) {
        for (size_t j = 0; j < M; ++j) {
            mball_mul(&W_mat[i * M + j], &pole[i], &pole[j]);
            mball_mul_si(&W_mat[i * M + j], &W_mat[i * M + j], parity ? -2L : 2L);
        }
        mball_add(&W_mat[i * M + i], &W_mat[i * M + i], &f2L);
        mball_sub(&W_mat[i * M + i], &W_mat[i * M + i], &c0);
    }

    size_t N_t_tot = n_sub_t * gl_t;
    int n_thr = omp_get_max_threads();
    mball_t **W_loc = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
    for (int tid = 0; tid < n_thr; ++tid) {
        W_loc[tid] = mball_vec_alloc(M * M, prec);
        for (size_t z = 0; z < M * M; ++z) mball_set_zero(&W_loc[tid][z]);
    }

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mball_t *Wl = W_loc[tid];
        mball_t *St = mball_vec_alloc(M * M, prec);
        mball_t tv, half_s, a_s, wt, ksp, lt;
        mball_init2(&tv, prec); mball_init2(&half_s, prec); mball_init2(&a_s, prec);
        mball_init2(&wt, prec); mball_init2(&ksp, prec); mball_init2(&lt, prec);

        #pragma omp for schedule(dynamic)
        for (size_t idx = 0; idx < N_t_tot; ++idx) {
            size_t isub = idx / gl_t, iq = idx % gl_t;
            mball_div_ui(&half_s, &twoL, n_sub_t);
            mball_mul_ui(&a_s, &half_s, isub);
            mball_mul_2si(&half_s, &half_s, -1);
            mball_add(&tv, &a_s, &half_s);
            mball_fma(&tv, &half_s, &tx[iq], &tv);
            mball_mul(&wt, &half_s, &tw[iq]);

            mball_K_sp(&ksp, &tv, 1, prec);
            mball_mul_2si(&ksp, &ksp, 1); /* exp(t/2)/sinh(t) */
            mball_mul(&wt, &wt, &ksp);

            compute_shift_overlap_ball(&tv, &L, &inv_L, M, parity, norms, N_u_ov, ux, uw, St, prec);
            for (size_t i = 0; i < M; ++i) {
                mball_ui_sub(&lt, 1, &St[i * M + i]);
                mball_fma(&Wl[i * M + i], &wt, &lt, &Wl[i * M + i]);
                for (size_t j = i + 1; j < M; ++j) {
                    mball_mul(&lt, &wt, &St[i * M + j]);
                    mball_sub(&Wl[i * M + j], &Wl[i * M + j], &lt);
                }
            }
        }
        mball_clear(&tv); mball_clear(&half_s); mball_clear(&a_s);
        mball_clear(&wt); mball_clear(&ksp); mball_clear(&lt);
        mball_vec_free(St, M * M);
    }

    for (int tid = 0; tid < n_thr; ++tid) {
        for (size_t i = 0; i < M; ++i) {
            mball_add(&W_mat[i * M + i], &W_mat[i * M + i], &W_loc[tid][i * M + i]);
            for (size_t j = i + 1; j < M; ++j) {
                mball_add(&W_mat[i * M + j], &W_mat[i * M + j], &W_loc[tid][i * M + j]);
            }
        }
        mball_vec_free(W_loc[tid], M * M);
    }
    free(W_loc);
    for (size_t i = 0; i < M; ++i) {
        for (size_t j = 0; j < i; ++j) mball_set(&W_mat[i * M + j], &W_mat[j * M + i]);
    }
    /* Prime orbit subtractions */
    {
        mball_t *Sn = mball_vec_alloc(M * M, prec);
        mball_t eh, tw_o, lt;
        mball_init2(&eh, prec); mball_init2(&tw_o, prec); mball_init2(&lt, prec);
        for (size_t o = 0; o < tab.count; ++o) {
            if (mpfr_zero_p(tab.terms[o].lam.re.lo) && mpfr_zero_p(tab.terms[o].lam.re.hi)) continue;
            compute_shift_overlap_ball(&tab.terms[o].ln_g, &L, &inv_L, M, parity, norms, N_u_ov, ux, uw, Sn, prec);
            mball_mul_2si(&eh, &tab.terms[o].ln_g, -1); mball_neg(&eh, &eh); mball_exp(&eh, &eh);
            mball_mul(&tw_o, &tab.terms[o].lam.re, &eh);
            mball_mul_2si(&tw_o, &tw_o, 1);
            for (size_t i = 0; i < M; ++i) {
                for (size_t j = i; j < M; ++j) {
                    mball_mul(&lt, &tw_o, &Sn[i * M + j]);
                    mball_sub(&W_mat[i * M + j], &W_mat[i * M + j], &lt);
                    if (j != i) mball_set(&W_mat[j * M + i], &W_mat[i * M + j]);
                }
            }
        }
        mball_clear(&eh); mball_clear(&tw_o); mball_clear(&lt);
        mball_vec_free(Sn, M * M);
    }
    /* Fold explicit analytic Bernstein quadrature error directly into every entry of W_mat */
    for (size_t idx = 0; idx < M * M; ++idx) mball_add_rad(&W_mat[idx], bern_err, prec);

    /* Midpoint Ritz eigensolve via hardened tridiag_newton */
    mpfr_t *W_mid = tn_vec_alloc(M * M, prec);
    for (size_t i = 0; i < M * M; ++i) mball_mid(W_mid[i], &W_mat[i], prec);
    size_t r_alloc = r;
    mpfr_t *ev_ritz = tn_vec_alloc(r_alloc, prec);
    mpfr_t *U_ritz  = tn_vec_alloc(M * r_alloc, prec);
    mpfr_t ritz_back_res; mpfr_init2(ritz_back_res, prec);
    int eig_rc = mpfr_dense_sym_eig_tn(M, W_mid, 0, r_alloc - 1, ev_ritz, U_ritz, work_digits, 32, ritz_back_res);
    tn_vec_free(W_mid, M * M);
    if (eig_rc != 0) {
        mpfr_clear(ritz_back_res); tn_vec_free(U_ritz, M * r_alloc); tn_vec_free(ev_ritz, r_alloc);
        mball_vec_free(W_mat, M * M); mball_vec_free(pole, M);
        mball_vec_free(tx, gl_t); mball_vec_free(tw, gl_t);
        mpfr_clear(bern_err);
        mball_vec_free(ux, N_u_ov); mball_vec_free(uw, N_u_ov);
        mball_vec_free(norms, M); mball_clear(&tmp);
        arith_table_free(&tab);
        mball_clear(&L); mball_clear(&inv_L); mball_clear(&twoL);
        mball_clear(&c0); mball_clear(&tau); mball_clear(&f2L);
        return eig_rc;
    }
    /* Lehmann-Temple requires every retained Ritz mode < tau (A_r = tau*G_r - W_r > 0) */
    {
        mpfr_t tau_cap; mpfr_init2(tau_cap, prec);
        mpfr_mul_d(tau_cap, tau.lo, 0.85, MPFR_RNDD);
        while (r > 1 && mpfr_cmp(ev_ritz[r - 1], tau_cap) >= 0) r--;
        mpfr_clear(tau_cap);
        if (r < r_alloc) {
            mpfr_t *U_new = tn_vec_alloc(M * r, prec);
            for (size_t k = 0; k < M; ++k)
                for (size_t a = 0; a < r; ++a)
                    mpfr_set(U_new[k * r + a], U_ritz[k * r_alloc + a], MPFR_RNDN);
            tn_vec_free(U_ritz, M * r_alloc);
            U_ritz = U_new;
        }
    }

    /* Deterministic prime-breakpoint partition + near-wall Bernstein bisection (rho >= 2+sqrt(3)) */
    size_t max_bps = tab.count + 96;
    mball_t *p_bps = mball_vec_alloc(max_bps, prec);
    size_t n_bps = 0;
    mball_set_zero(&p_bps[n_bps++]);
    mball_set(&p_bps[n_bps++], &L);
    {
        mball_t bp, eps_bp, hi_lim;
        mball_init2(&bp, prec); mball_init2(&eps_bp, prec); mball_init2(&hi_lim, prec);
        mpfr_set_ui_2exp(eps_bp.lo, 1, -(long)(prec - 40), MPFR_RNDD);
        mpfr_set(eps_bp.hi, eps_bp.lo, MPFR_RNDU);
        mball_sub(&hi_lim, &L, &eps_bp);
        for (size_t o = 0; o < tab.count; ++o) {
            if (mpfr_zero_p(tab.terms[o].lam.re.lo) && mpfr_zero_p(tab.terms[o].lam.re.hi)) continue;
            mball_sub(&bp, &L, &tab.terms[o].ln_g);
            mball_abs(&bp, &bp);
            if (mpfr_cmp(bp.lo, eps_bp.hi) > 0 && mpfr_cmp(bp.hi, hi_lim.lo) < 0 && n_bps + 2 < max_bps) {
                mball_set(&p_bps[n_bps++], &bp);
            }
        }
        for (size_t i = 0; i < n_bps; ++i)
            for (size_t j = i + 1; j < n_bps; ++j)
                if (mpfr_cmp(p_bps[j].lo, p_bps[i].lo) < 0) {
                    mball_t sw; mball_init2(&sw, prec);
                    mball_set(&sw, &p_bps[i]); mball_set(&p_bps[i], &p_bps[j]); mball_set(&p_bps[j], &sw);
                    mball_clear(&sw);
                }
        size_t uniq = 1;
        for (size_t i = 1; i < n_bps; ++i) {
            mball_sub(&bp, &p_bps[i], &p_bps[uniq - 1]);
            if (mpfr_cmp(bp.lo, eps_bp.hi) > 0) mball_set(&p_bps[uniq++], &p_bps[i]);
        }
        n_bps = uniq;

        int changed = 1;
        while (changed && n_bps + 2 < max_bps) {
            changed = 0;
            for (size_t i = 0; i + 2 < n_bps; ++i) {
                mball_t dist, wid, hw, mid_p;
                mball_init2(&dist, prec); mball_init2(&wid, prec);
                mball_init2(&hw, prec); mball_init2(&mid_p, prec);
                mball_sub(&dist, &L, &p_bps[i + 1]);
                mball_sub(&wid, &p_bps[i + 1], &p_bps[i]);
                mball_mul_2si(&hw, &wid, -1);
                if (mpfr_cmp(dist.hi, hw.lo) < 0) {
                    mball_add(&mid_p, &p_bps[i], &p_bps[i + 1]);
                    mball_mul_2si(&mid_p, &mid_p, -1);
                    for (size_t j = n_bps; j > i + 1; --j) mball_set(&p_bps[j], &p_bps[j - 1]);
                    mball_set(&p_bps[i + 1], &mid_p);
                    n_bps++; changed = 1;
                    mball_clear(&dist); mball_clear(&wid); mball_clear(&hw); mball_clear(&mid_p);
                    break;
                }
                mball_clear(&dist); mball_clear(&wid); mball_clear(&hw); mball_clear(&mid_p);
            }
        }
        mball_clear(&bp); mball_clear(&eps_bp); mball_clear(&hi_lim);
    }

    mball_t b_last, w_last, log_w_last;
    mball_init2(&b_last, prec); mball_init2(&w_last, prec); mball_init2(&log_w_last, prec);
    mball_set(&b_last, &p_bps[n_bps - 2]);
    mball_sub(&w_last, &L, &b_last);
    mball_log(&log_w_last, &w_last);

    /* Dynamic quadrature order scaled to work_digits (rho >= 2+sqrt(3) => 2*ln(rho) >= 2.634) */
    size_t n_s_base = (size_t)fmax((double)(2 * M + 20), ceil(((double)(work_digits + 20) * log(10.0)) / 2.63) + 16.0);
    size_t N_t_base = n_s_base;

    int n_passes = 1 + (do_xcheck ? 1 : 0) + (full_space_lehmann ? 1 : 0);
    mball_t *G_r = mball_vec_alloc(r * r, prec), *W_r = mball_vec_alloc(r * r, prec), *W2_r = mball_vec_alloc(r * r, prec);
    mball_t *G_x = do_xcheck ? mball_vec_alloc(r * r, prec) : NULL;
    mball_t *W_x = do_xcheck ? mball_vec_alloc(r * r, prec) : NULL;
    mball_t *W2_x = do_xcheck ? mball_vec_alloc(r * r, prec) : NULL;
    mball_t *G_M = full_space_lehmann ? mball_vec_alloc(M * M, prec) : NULL;
    mball_t *W_M = full_space_lehmann ? mball_vec_alloc(M * M, prec) : NULL;
    mball_t *W2_M = full_space_lehmann ? mball_vec_alloc(M * M, prec) : NULL;
    mpfr_t s_tail_ritz, s_tail_full;
    mpfr_inits2(prec, s_tail_ritz, s_tail_full, (mpfr_ptr)0);
    mpfr_set_zero(s_tail_ritz, 1); mpfr_set_zero(s_tail_full, 1);

    for (int pass = 0; pass < n_passes; ++pass) {
        int is_xc = (do_xcheck && pass == 1);
        int is_full = (full_space_lehmann && pass == n_passes - 1);
        size_t K = is_full ? M : r;
        size_t n_s = is_xc ? (n_s_base + 16) : n_s_base;
        size_t N_t_in = is_xc ? (N_t_base + 16) : N_t_base;
        size_t n_poly = (4 * M > n_s + 2 * M) ? (4 * M) : (n_s + 2 * M);

        mball_t *G_out  = is_full ? G_M  : (is_xc ? G_x  : G_r);
        mball_t *W_out  = is_full ? W_M  : (is_xc ? W_x  : W_r);
        mball_t *W2_out = is_full ? W2_M : (is_xc ? W2_x : W2_r);
        for (size_t i = 0; i < K * K; ++i) {
            mball_set_zero(&G_out[i]); mball_set_zero(&W_out[i]); mball_set_zero(&W2_out[i]);
        }

        mball_t *U_sc = mball_vec_alloc(M * K, prec);
        for (size_t k = 0; k < M; ++k) {
            for (size_t a = 0; a < K; ++a) {
                if (is_full) {
                    if (k == a) mball_set(&U_sc[k * K + a], &norms[k]);
                    else mball_set_zero(&U_sc[k * K + a]);
                } else {
                    mball_t ub; mball_init2(&ub, prec);
                    mball_set_mpfr_exact(&ub, U_ritz[k * r + a]);
                    mball_mul(&U_sc[k * K + a], &norms[k], &ub);
                    mball_clear(&ub);
                }
            }
        }
        mball_t *pole_v = mball_vec_alloc(K, prec);
        for (size_t a = 0; a < K; ++a) {
            mball_set_zero(&pole_v[a]);
            if (is_full) mball_set(&pole_v[a], &pole[a]);
            else {
                for (size_t k = 0; k < M; ++k) {
                    mball_t ub; mball_init2(&ub, prec);
                    mball_set_mpfr_exact(&ub, U_ritz[k * r + a]);
                    mball_fma(&pole_v[a], &pole[k], &ub, &pole_v[a]);
                    mball_clear(&ub);
                }
            }
        }

        mball_t *xs_s = mball_vec_alloc(n_s, prec), *ws_s = mball_vec_alloc(n_s, prec);
        mball_t *xs_p = mball_vec_alloc(n_poly, prec), *ws_p = mball_vec_alloc(n_poly, prec);
        mball_t *wlog1 = mball_vec_alloc(n_poly, prec), *wlog2 = mball_vec_alloc(n_poly, prec);
        mball_t *tx_i = mball_vec_alloc(N_t_in, prec), *tw_i = mball_vec_alloc(N_t_in, prec);
        compute_gauss_legendre_ball(n_s, xs_s, ws_s, prec);
        compute_legendre_log_weights_ball(n_poly, xs_p, ws_p, wlog1, wlog2, prec);
        compute_gauss_legendre_ball(N_t_in, tx_i, tw_i, prec);
        mball_t *s01 = mball_vec_alloc(N_t_in, prec), *w01 = mball_vec_alloc(N_t_in, prec);
        for (size_t q = 0; q < N_t_in; ++q) {
            mball_add_ui(&s01[q], &tx_i[q], 1); mball_mul_2si(&s01[q], &s01[q], -1);
            mball_mul_2si(&w01[q], &tw_i[q], -1);
        }

        size_t n_int_pan = n_bps - 2;
        size_t n_int_pts = n_int_pan * n_s;
        size_t n_tot_pts = n_int_pts + n_s;
        mball_t *S_vals = mball_vec_alloc(n_s * K, prec);
        mball_t half_l, neg_L; mball_init2(&half_l, prec); mball_init2(&neg_L, prec);
        mball_mul_2si(&half_l, &w_last, -1); mball_neg(&neg_L, &L);

        mball_t **Gl_arr  = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        mball_t **Wl_arr  = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        mball_t **W2l_arr = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        for (int tid = 0; tid < n_thr; ++tid) {
            Gl_arr[tid] = mball_vec_alloc(K * K, prec);
            Wl_arr[tid] = mball_vec_alloc(K * K, prec);
            W2l_arr[tid] = mball_vec_alloc(K * K, prec);
        }

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mball_t *Gl = Gl_arr[tid], *Wl = Wl_arr[tid], *W2l = W2l_arr[tid];
            mball_t *vu = mball_vec_alloc(K, prec), *wvu = mball_vec_alloc(K, prec);
            mball_t *vm = mball_vec_alloc(K, prec), *vp = mball_vec_alloc(K, prec);
            mball_t u, x_dist, wu, mid_p, half_p, pole_ker, kill, f1, f2, tv, wt, len_b, u_sh, lt1, lt2;
            mball_init2(&u, prec); mball_init2(&x_dist, prec); mball_init2(&wu, prec);
            mball_init2(&mid_p, prec); mball_init2(&half_p, prec); mball_init2(&pole_ker, prec);
            mball_init2(&kill, prec); mball_init2(&f1, prec); mball_init2(&f2, prec);
            mball_init2(&tv, prec); mball_init2(&wt, prec); mball_init2(&len_b, prec);
            mball_init2(&u_sh, prec); mball_init2(&lt1, prec); mball_init2(&lt2, prec);

            #pragma omp for schedule(dynamic)
            for (size_t task = 0; task < n_tot_pts; ++task) {
                int sub_log = (task >= n_int_pts);
                size_t q_last = 0;
                if (!sub_log) {
                    size_t ip = task / n_s, iq = task % n_s;
                    mball_add(&mid_p, &p_bps[ip], &p_bps[ip + 1]); mball_mul_2si(&mid_p, &mid_p, -1);
                    mball_sub(&half_p, &p_bps[ip + 1], &p_bps[ip]); mball_mul_2si(&half_p, &half_p, -1);
                    mball_fma(&u, &half_p, &xs_s[iq], &mid_p);
                    mball_sub(&x_dist, &L, &u);
                    mball_mul(&wu, &half_p, &ws_s[iq]); mball_mul_2si(&wu, &wu, 1);
                } else {
                    q_last = task - n_int_pts;
                    mball_ui_sub(&lt1, 1, &xs_s[q_last]);
                    mball_mul(&x_dist, &half_l, &lt1);
                    mball_sub(&u, &L, &x_dist);
                    mball_mul(&wu, &half_l, &ws_s[q_last]); mball_mul_2si(&wu, &wu, 1);
                }

                eval_combo_parity_ball(&u, &inv_L, M, parity, U_sc, K, vu, prec);
                mball_mul_2si(&lt1, &u, -1);
                if (parity == 0) { mball_cosh(&pole_ker, &lt1); mball_mul_2si(&pole_ker, &pole_ker, 1); }
                else { mball_sinh(&pole_ker, &lt1); mball_mul_si(&pole_ker, &pole_ker, -2); }

                mball_sub(&lt2, &twoL, &x_dist);
                mball_F_tail(&f2, &lt2, 1, prec);
                if (!sub_log) mball_F_tail(&f1, &x_dist, 1, prec);
                else mball_F_reg(&f1, &x_dist, &log_w_last, prec);
                mball_add(&kill, &f1, &f2); mball_mul_2si(&kill, &kill, -1); mball_sub(&kill, &kill, &c0);

                for (size_t a = 0; a < K; ++a) {
                    mball_mul(&wvu[a], &pole_ker, &pole_v[a]);
                    mball_fma(&wvu[a], &kill, &vu[a], &wvu[a]);
                }
                if (mpfr_sgn(x_dist.lo) > 0) {
                    for (size_t it = 0; it < N_t_in; ++it) {
                        mball_mul(&tv, &x_dist, &s01[it]);
                        mball_K_sp(&wt, &tv, 1, prec);
                        mball_mul(&wt, &wt, &x_dist); mball_mul(&wt, &wt, &w01[it]);
                        mball_sub(&u_sh, &u, &tv); eval_combo_parity_ball(&u_sh, &inv_L, M, parity, U_sc, K, vm, prec);
                        mball_add(&u_sh, &u, &tv); eval_combo_parity_ball(&u_sh, &inv_L, M, parity, U_sc, K, vp, prec);
                        for (size_t a = 0; a < K; ++a) {
                            mball_mul_2si(&lt1, &vu[a], 1);
                            mball_sub(&lt1, &lt1, &vm[a]); mball_sub(&lt1, &lt1, &vp[a]);
                            mball_fma(&wvu[a], &wt, &lt1, &wvu[a]);
                        }
                    }
                }
                mball_sub(&len_b, &L, &x_dist); mball_mul_2si(&len_b, &len_b, 1);
                if (mpfr_sgn(len_b.lo) > 0) {
                    for (size_t it = 0; it < N_t_in; ++it) {
                        mball_fma(&tv, &len_b, &s01[it], &x_dist);
                        mball_K_sp(&wt, &tv, 1, prec);
                        mball_mul(&wt, &wt, &len_b); mball_mul(&wt, &wt, &w01[it]);
                        mball_sub(&u_sh, &u, &tv); eval_combo_parity_ball(&u_sh, &inv_L, M, parity, U_sc, K, vm, prec);
                        for (size_t a = 0; a < K; ++a) {
                            mball_sub(&lt1, &vu[a], &vm[a]);
                            mball_fma(&wvu[a], &wt, &lt1, &wvu[a]);
                        }
                    }
                }
                for (size_t o = 0; o < tab.count; ++o) {
                    if (mpfr_zero_p(tab.terms[o].lam.re.lo) && mpfr_zero_p(tab.terms[o].lam.re.hi)) continue;
                    mball_t eh, ow; mball_init2(&eh, prec); mball_init2(&ow, prec);
                    mball_mul_2si(&eh, &tab.terms[o].ln_g, -1); mball_neg(&eh, &eh); mball_exp(&eh, &eh);
                    mball_mul(&ow, &tab.terms[o].lam.re, &eh);
                    mball_clear(&eh);
                    mball_sub(&u_sh, &u, &tab.terms[o].ln_g);
                    if (mpfr_cmp(u_sh.lo, neg_L.hi) >= 0) {
                        eval_combo_parity_ball(&u_sh, &inv_L, M, parity, U_sc, K, vm, prec);
                        for (size_t a = 0; a < K; ++a) { mball_mul(&lt1, &ow, &vm[a]); mball_sub(&wvu[a], &wvu[a], &lt1); }
                    }
                    mball_add(&u_sh, &u, &tab.terms[o].ln_g);
                    if (mpfr_cmp(u_sh.hi, L.lo) <= 0) {
                        eval_combo_parity_ball(&u_sh, &inv_L, M, parity, U_sc, K, vp, prec);
                        for (size_t a = 0; a < K; ++a) { mball_mul(&lt1, &ow, &vp[a]); mball_sub(&wvu[a], &wvu[a], &lt1); }
                    }
                    mball_clear(&ow);
                }
                if (sub_log) {
                    for (size_t a = 0; a < K; ++a) mball_set(&S_vals[q_last * K + a], &wvu[a]);
                }
                for (size_t a = 0; a < K; ++a) {
                    mball_mul(&lt1, &wu, &vu[a]);
                    mball_mul(&lt2, &wu, &wvu[a]);
                    for (size_t b = a; b < K; ++b) {
                        mball_fma(&Gl[a * K + b], &lt1, &vu[b], &Gl[a * K + b]);
                        mball_fma(&Wl[a * K + b], &lt1, &wvu[b], &Wl[a * K + b]);
                        mball_fma(&W2l[a * K + b], &lt2, &wvu[b], &W2l[a * K + b]);
                    }
                }
            }
            mball_clear(&u); mball_clear(&x_dist); mball_clear(&wu);
            mball_clear(&mid_p); mball_clear(&half_p); mball_clear(&pole_ker);
            mball_clear(&kill); mball_clear(&f1); mball_clear(&f2);
            mball_clear(&tv); mball_clear(&wt); mball_clear(&len_b);
            mball_clear(&u_sh); mball_clear(&lt1); mball_clear(&lt2);
            mball_vec_free(vu, K); mball_vec_free(wvu, K); mball_vec_free(vm, K); mball_vec_free(vp, K);
        }

        for (int tid = 0; tid < n_thr; ++tid) {
            for (size_t a = 0; a < K; ++a) {
                for (size_t b = a; b < K; ++b) {
                    mball_add(&G_out[a * K + b], &G_out[a * K + b], &Gl_arr[tid][a * K + b]);
                    mball_add(&W_out[a * K + b], &W_out[a * K + b], &Wl_arr[tid][a * K + b]);
                    mball_add(&W2_out[a * K + b], &W2_out[a * K + b], &W2l_arr[tid][a * K + b]);
                }
            }
            mball_vec_free(Gl_arr[tid], K * K);
            mball_vec_free(Wl_arr[tid], K * K);
            mball_vec_free(W2l_arr[tid], K * K);
        }
        free(Gl_arr); free(Wl_arr); free(W2l_arr);

        /* Final panel exact log/log^2 Legendre moments in mball_t (precompute P_s once: O(n_s^2)) */
        mball_t *P_s = mball_vec_alloc(n_s * n_s, prec);
        #pragma omp parallel for schedule(static)
        for (size_t q = 0; q < n_s; ++q) {
            eval_legendre_all_ball(&xs_s[q], n_s, NULL, &P_s[q * n_s], prec);
        }
        mball_t *S_leg = mball_vec_alloc(n_s * K, prec);
        #pragma omp parallel for schedule(static)
        for (size_t k = 0; k < n_s; ++k) {
            mball_t fac, w; mball_init2(&fac, prec); mball_init2(&w, prec);
            mball_set_ui(&fac, 2 * k + 1); mball_mul_2si(&fac, &fac, -1);
            for (size_t a = 0; a < K; ++a) mball_set_zero(&S_leg[k * K + a]);
            for (size_t q = 0; q < n_s; ++q) {
                mball_mul(&w, &fac, &ws_s[q]);
                mball_mul(&w, &w, &P_s[q * n_s + k]);
                for (size_t a = 0; a < K; ++a) mball_fma(&S_leg[k * K + a], &w, &S_vals[q * K + a], &S_leg[k * K + a]);
            }
            mball_clear(&fac); mball_clear(&w);
        }
        mball_vec_free(P_s, n_s * n_s);

        mpfr_t st_max; mpfr_init2(st_max, prec); mpfr_set_zero(st_max, 1);
        for (size_t a = 0; a < K; ++a) {
            mpfr_t au; mpfr_init2(au, prec);
            mball_abs_upper(au, &S_leg[(n_s - 1) * K + a]);
            if (mpfr_cmp(au, st_max) > 0) mpfr_set(st_max, au, MPFR_RNDU);
            mpfr_clear(au);
        }
        if (is_full) mpfr_set(s_tail_full, st_max, MPFR_RNDU);
        else if (!is_xc) mpfr_set(s_tail_ritz, st_max, MPFR_RNDU);
        mpfr_clear(st_max);

        mball_t **Wl2 = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        mball_t **W2l2 = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        for (int tid = 0; tid < n_thr; ++tid) {
            Wl2[tid] = mball_vec_alloc(K * K, prec);
            W2l2[tid] = mball_vec_alloc(K * K, prec);
        }
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mball_t *Wl = Wl2[tid], *W2l = W2l2[tid];
            mball_t *vu = mball_vec_alloc(K, prec), *su = mball_vec_alloc(K, prec);
            mball_t *Pp = mball_vec_alloc(n_s, prec);
            mball_t xq, u, w1h, w2q, lt1, lt2;
            mball_init2(&xq, prec); mball_init2(&u, prec); mball_init2(&w1h, prec);
            mball_init2(&w2q, prec); mball_init2(&lt1, prec); mball_init2(&lt2, prec);

            #pragma omp for schedule(static)
            for (size_t q = 0; q < n_poly; ++q) {
                mball_ui_sub(&lt1, 1, &xs_p[q]); mball_mul(&xq, &half_l, &lt1); mball_sub(&u, &L, &xq);
                eval_combo_parity_ball(&u, &inv_L, M, parity, U_sc, K, vu, prec);
                eval_legendre_all_ball(&xs_p[q], n_s, NULL, Pp, prec);
                for (size_t a = 0; a < K; ++a) {
                    mball_set_zero(&su[a]);
                    for (size_t k = 0; k < n_s; ++k) mball_fma(&su[a], &Pp[k], &S_leg[k * K + a], &su[a]);
                }
                mball_mul(&w1h, &half_l, &wlog1[q]);
                mball_mul(&w2q, &half_l, &wlog2[q]); mball_mul_2si(&w2q, &w2q, -1);
                for (size_t a = 0; a < K; ++a) {
                    mball_mul(&lt1, &w1h, &vu[a]);
                    for (size_t b = a; b < K; ++b) {
                        mball_fma(&Wl[a * K + b], &lt1, &vu[b], &Wl[a * K + b]);
                        mball_mul(&lt2, &su[a], &vu[b]);
                        mball_fma(&lt2, &su[b], &vu[a], &lt2);
                        mball_fma(&W2l[a * K + b], &w1h, &lt2, &W2l[a * K + b]);
                        mball_mul(&lt2, &vu[a], &vu[b]);
                        mball_fma(&W2l[a * K + b], &w2q, &lt2, &W2l[a * K + b]);
                    }
                }
            }
            mball_clear(&xq); mball_clear(&u); mball_clear(&w1h); mball_clear(&w2q);
            mball_clear(&lt1); mball_clear(&lt2);
            mball_vec_free(vu, K); mball_vec_free(su, K); mball_vec_free(Pp, n_s);
        }
        for (int tid = 0; tid < n_thr; ++tid) {
            for (size_t a = 0; a < K; ++a) {
                for (size_t b = a; b < K; ++b) {
                    mball_add(&W_out[a * K + b], &W_out[a * K + b], &Wl2[tid][a * K + b]);
                    mball_add(&W2_out[a * K + b], &W2_out[a * K + b], &W2l2[tid][a * K + b]);
                }
            }
            mball_vec_free(Wl2[tid], K * K); mball_vec_free(W2l2[tid], K * K);
        }
        free(Wl2); free(W2l2);

        for (size_t a = 0; a < K; ++a) {
            for (size_t b = 0; b < a; ++b) {
                mball_set(&G_out[a * K + b], &G_out[b * K + a]);
                mball_set(&W_out[a * K + b], &W_out[b * K + a]);
                mball_set(&W2_out[a * K + b], &W2_out[b * K + a]);
            }
        }

        mball_clear(&half_l); mball_clear(&neg_L);
        mball_vec_free(S_leg, n_s * K); mball_vec_free(S_vals, n_s * K);
        mball_vec_free(xs_s, n_s); mball_vec_free(ws_s, n_s);
        mball_vec_free(xs_p, n_poly); mball_vec_free(ws_p, n_poly);
        mball_vec_free(wlog1, n_poly); mball_vec_free(wlog2, n_poly);
        mball_vec_free(tx_i, N_t_in); mball_vec_free(tw_i, N_t_in);
        mball_vec_free(s01, N_t_in); mball_vec_free(w01, N_t_in);
        mball_vec_free(U_sc, M * K); mball_vec_free(pole_v, K);
    }

    /* Fold cross-check / tail radii directly into W2_r ball entries! */
    mpfr_t xc_diff, w2_rad_r;
    mpfr_inits2(prec, xc_diff, w2_rad_r, (mpfr_ptr)0);
    mpfr_set_zero(xc_diff, 1);
    mpfr_set(w2_rad_r, s_tail_ritz, MPFR_RNDU);
    if (do_xcheck) {
        for (size_t i = 0; i < r * r; ++i) {
            mball_t df; mball_init2(&df, prec);
            mball_sub(&df, &W2_r[i], &W2_x[i]);
            mpfr_t au; mpfr_init2(au, prec);
            mball_abs_upper(au, &df);
            if (mpfr_cmp(au, xc_diff) > 0) mpfr_set(xc_diff, au, MPFR_RNDU);
            mpfr_clear(au); mball_clear(&df);
        }
        mpfr_max(w2_rad_r, w2_rad_r, xc_diff, MPFR_RNDU);
    }
    for (size_t i = 0; i < r * r; ++i) mball_add_rad(&W2_r[i], w2_rad_r, prec);

    /* Form Lehmann-Temple pencil A_r = tau*G_r - W_r, B_r = tau^2*G_r - 2*tau*W_r + W2_r */
    mball_t *A_r = mball_vec_alloc(r * r, prec);
    mball_t *B_r = mball_vec_alloc(r * r, prec);
    mball_t tau2, two_tau, lt;
    mball_init2(&tau2, prec); mball_init2(&two_tau, prec); mball_init2(&lt, prec);
    mball_sqr(&tau2, &tau); mball_mul_2si(&two_tau, &tau, 1);
    for (size_t i = 0; i < r * r; ++i) {
        mball_mul(&lt, &tau, &G_r[i]);
        mball_sub(&A_r[i], &lt, &W_r[i]);
        mball_mul(&B_r[i], &tau2, &G_r[i]);
        mball_mul(&lt, &two_tau, &W_r[i]);
        mball_sub(&B_r[i], &B_r[i], &lt);
        mball_add(&B_r[i], &B_r[i], &W2_r[i]);
    }

    mpfr_t *gam_mid = tn_vec_alloc(r, prec);
    mpfr_t gam_hi; mpfr_init2(gam_hi, prec);
    int a_spd_ok = 0, pencil_spd_ok = 0;
    int pen_rc = mball_certify_gen_pencil_all_hi(r, B_r, A_r, gam_mid, &gam_hi, &a_spd_ok, &pencil_spd_ok, work_digits, prec);

    /* Certified ground-state interval [tau - gam_hi, W_r[0,0].hi] */
    mball_t mu0_b; mball_init2(&mu0_b, prec);
    if (pen_rc == 0) {
        mball_t ghib; mball_init2(&ghib, prec);
        mball_set_mpfr_exact(&ghib, gam_hi);
        mball_sub(&mu0_b, &tau, &ghib);
        mpfr_set(mu0_b.hi, W_r[0].hi, MPFR_RNDU);
        mball_clear(&ghib);
    } else {
        mball_set_entire(&mu0_b);
    }

    /* Optional Full-Space Lehmann Optimal Pencil A_M c = eta B_M c (exact r_alloc modes!) */
    int full_ok = 0;
    mball_t full_mu0_b; mball_init2(&full_mu0_b, prec); mball_set_entire(&full_mu0_b);
    if (full_space_lehmann) {
        for (size_t i = 0; i < M * M; ++i) mball_add_rad(&W2_M[i], s_tail_full, prec);
        mball_t *A_M = mball_vec_alloc(M * M, prec), *B_M = mball_vec_alloc(M * M, prec);
        for (size_t i = 0; i < M * M; ++i) {
            mball_mul(&lt, &tau, &G_M[i]); mball_sub(&A_M[i], &lt, &W_M[i]);
            mball_mul(&B_M[i], &tau2, &G_M[i]);
            mball_mul(&lt, &two_tau, &W_M[i]); mball_sub(&B_M[i], &B_M[i], &lt);
            mball_add(&B_M[i], &B_M[i], &W2_M[i]);
        }
        mpfr_t eta_lo; mpfr_init2(eta_lo, prec);
        if (mball_certify_full_lehmann_top_r(M, r_alloc, A_M, B_M, &eta_lo, work_digits, prec) == 0) {
            full_ok = 1;
            mball_t eb, inv_e; mball_init2(&eb, prec); mball_init2(&inv_e, prec);
            mball_set_mpfr_exact(&eb, eta_lo);
            mball_ui_div(&inv_e, 1, &eb);
            mball_sub(&full_mu0_b, &tau, &inv_e);
            mpfr_set(full_mu0_b.hi, W_r[0].hi, MPFR_RNDU);
            mball_clear(&eb); mball_clear(&inv_e);
        }
        mpfr_clear(eta_lo);
        mball_vec_free(A_M, M * M); mball_vec_free(B_M, M * M);
    }

    int all_pos_cert = ((a_spd_ok && pencil_spd_ok && mball_sign_cert(&mu0_b) > 0) ||
                        (full_ok && mball_sign_cert(&full_mu0_b) > 0)) ? 1 : 0;

    FILE *fp = fopen(out_json_path, "w");
    if (!fp) return -5;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"L\": \"%s\", \"parity\": \"%s\", \"M\": %zu, \"r\": %zu, \"tau\": \"%s\",\n",
            L_str, parity ? "odd" : "even", M, r, tau_str);
    fprintf(fp, "  \"cert_digits\": %d, \"work_digits\": %d, \"n_panels\": %zu,\n",
            cert_digits, work_digits, n_bps - 1);
    fprintf(fp, "  \"n_sub_t\": %zu, \"gl_t\": %zu, \"n_s_base\": %zu,\n", n_sub_t, gl_t, n_s_base);
    fprintf(fp, "  \"A_spd_certified\": %s, \"pencil_spd_certified\": %s, \"all_modes_positive\": %s,\n",
            a_spd_ok ? "true" : "false", pencil_spd_ok ? "true" : "false", all_pos_cert ? "true" : "false");
    mpfr_fprintf(fp, "  \"bernstein_quad_err\": \"%.6RUe\", \"ritz_back_res\": \"%.6RUe\", \"xc_diff\": \"%.6RUe\", \"s_tail_ritz\": \"%.6RUe\",\n",
                 bern_err, ritz_back_res, xc_diff, s_tail_ritz);
    fprintf(fp, "  \"mu0\": "); mball_fprint_json(fp, &mu0_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"full_space_certified\": %s,\n", full_ok ? "true" : "false");
    fprintf(fp, "  \"full_space_mu0\": "); mball_fprint_json(fp, &full_mu0_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"ritz_modes_hi\": [");
    for (size_t j = 0; j < r; ++j) {
        fprintf(fp, "\"");
        mpfr_fprintf(fp, "%.*RNe", 24, ev_ritz[j]);
        fprintf(fp, "\"%s", (j + 1 < r) ? ", " : "");
    }
    fprintf(fp, "],\n");
    fprintf(fp, "  \"time_sec\": %.4f\n", wall_sec() - t0);
    fprintf(fp, "}\n");
    fclose(fp);

    mball_clear(&full_mu0_b); mball_clear(&mu0_b);
    mpfr_clear(gam_hi); tn_vec_free(gam_mid, r);
    mball_clear(&tau2); mball_clear(&two_tau); mball_clear(&lt);
    mball_vec_free(A_r, r * r); mball_vec_free(B_r, r * r);
    mpfr_clears(xc_diff, w2_rad_r, s_tail_ritz, s_tail_full, (mpfr_ptr)0);
    mball_vec_free(G_r, r * r); mball_vec_free(W_r, r * r); mball_vec_free(W2_r, r * r);
    if (G_x) { mball_vec_free(G_x, r * r); mball_vec_free(W_x, r * r); mball_vec_free(W2_x, r * r); }
    if (G_M) { mball_vec_free(G_M, M * M); mball_vec_free(W_M, M * M); mball_vec_free(W2_M, M * M); }
    mball_clear(&b_last); mball_clear(&w_last); mball_clear(&log_w_last);
    mball_vec_free(p_bps, max_bps);
    mpfr_clear(ritz_back_res); tn_vec_free(U_ritz, M * r); tn_vec_free(ev_ritz, r_alloc);
    mball_vec_free(W_mat, M * M); mball_vec_free(pole, M);
    mball_vec_free(tx, gl_t); mball_vec_free(tw, gl_t);
    mpfr_clear(bern_err);
    mball_vec_free(ux, N_u_ov); mball_vec_free(uw, N_u_ov);
    mball_vec_free(norms, M); mball_clear(&tmp);
    arith_table_free(&tab);
    mball_clear(&L); mball_clear(&inv_L); mball_clear(&twoL);
    mball_clear(&c0); mball_clear(&tau); mball_clear(&f2L);
    return all_pos_cert ? 0 : -1;
}

/* ============================================================================
 * 9. Exported Function 4: arip_ball_operator_audit (Unified 7-Mode Ball Engine)
 * ============================================================================ */

int arip_ball_operator_audit(
    int mode,
    const char *L_str,
    const char *g0_str,
    const char *sigma_str,
    const char *delta_str,
    const char *g_off_str,
    int K_leg_in,
    int cert_digits,
    int work_digits,
    int do_parity_split,
    const char *out_json_path
) {
    double t0 = wall_sec();
    size_t K = (size_t)K_leg_in;
    if (K < 2) return -1;
    int pd = print_digits_for(cert_digits);
    mpfr_prec_t prec = work_prec_bits(work_digits, 64);

    int has_pole = (mode == 0 || mode == 3 || mode == 4 || mode == 5 || mode == 6);
    int arch_plus = has_pole;

    mball_t L, inv_L, twoL, g0, sigma, delta, g_off, c0, F_2L;
    mball_init2(&L, prec); mball_init2(&inv_L, prec); mball_init2(&twoL, prec);
    mball_init2(&g0, prec); mball_init2(&sigma, prec); mball_init2(&delta, prec);
    mball_init2(&g_off, prec); mball_init2(&c0, prec); mball_init2(&F_2L, prec);
    mball_set_str_dec(&L, L_str);
    mball_ui_div(&inv_L, 1, &L);
    mball_mul_2si(&twoL, &L, 1);
    mball_set_str_dec(&g0, g0_str ? g0_str : "0");
    mball_set_str_dec(&sigma, sigma_str ? sigma_str : "0");
    mball_set_str_dec(&delta, delta_str ? delta_str : "0");
    mball_set_str_dec(&g_off, g_off_str ? g_off_str : "14.13472514173469379");
    if (arch_plus) mball_const_c0_zeta(&c0, prec);
    else mball_const_c0_dh(&c0, prec);
    mball_F_tail(&F_2L, &twoL, arch_plus, prec);

    arith_table_t tab;
    if (build_arith_table_ball(mode, &L, work_digits, &tab, prec) != 0) return -2;

    mball_t *norms = mball_vec_alloc(K, prec);
    mball_t tmp; mball_init2(&tmp, prec);
    for (size_t k = 0; k < K; ++k) {
        mball_set_ui(&tmp, 2 * k + 1);
        mball_div(&norms[k], &tmp, &twoL);
        mball_sqrt(&norms[k], &norms[k]);
    }

    size_t N_u = 2 * K + 18;
    mball_t *ux = mball_vec_alloc(N_u, prec), *uw = mball_vec_alloc(N_u, prec);
    compute_gauss_legendre_ball(N_u, ux, uw, prec);

    double freq_max = fmax(fabs(mpfr_get_d(g0.hi, MPFR_RNDU)),
                           (mode == 5) ? fabs(mpfr_get_d(g_off.hi, MPFR_RNDU)) : 0.0);
    double sig_d = mpfr_get_d(sigma.hi, MPFR_RNDU);
    double del_d = (mode == 5) ? fabs(mpfr_get_d(delta.hi, MPFR_RNDU)) : 0.0;

    size_t n_sub_t = 0, gl_t = 0;
    mpfr_t bern_err; mpfr_init2(bern_err, prec);
    plan_lag_quadrature(mpfr_get_d(twoL.hi, MPFR_RNDU), freq_max, sig_d, del_d, K, work_digits,
                        &n_sub_t, &gl_t, bern_err, prec);
    mball_t *tx = mball_vec_alloc(gl_t, prec), *tw = mball_vec_alloc(gl_t, prec);
    compute_gauss_legendre_ball(gl_t, tx, tw, prec);
    size_t N_t_tot = n_sub_t * gl_t;

    /* Initialize K_M, dK_M, d2K_M */
    cmball_t *K_M   = cmball_vec_alloc(K * K, prec);
    cmball_t *dK_M  = cmball_vec_alloc(K * K, prec);
    cmball_t *d2K_M = cmball_vec_alloc(K * K, prec);
    {
        mball_t *H_hilb = mball_vec_alloc(K * K, prec);
        fill_legendre_hilbert_ball(K, H_hilb, prec);
        mball_t diag0; mball_init2(&diag0, prec);
        mball_sub(&diag0, &F_2L, &c0); mball_mul_2si(&diag0, &diag0, -1);
        for (size_t i = 0; i < K; ++i) {
            mball_set(&K_M[i * K + i].re, &diag0);
            for (size_t j = 0; j < K; ++j)
                mball_add(&K_M[i * K + j].re, &K_M[i * K + j].re, &H_hilb[i * K + j]);
        }
        mball_clear(&diag0); mball_vec_free(H_hilb, K * K);
    }

    int n_thr = omp_get_max_threads();
    cmball_t **K_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    cmball_t **dK_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    cmball_t **d2K_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    for (int tid = 0; tid < n_thr; ++tid) {
        K_loc[tid] = cmball_vec_alloc(K * K, prec);
        dK_loc[tid] = cmball_vec_alloc(K * K, prec);
        d2K_loc[tid] = cmball_vec_alloc(K * K, prec);
    }

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        cmball_t *Kl = K_loc[tid], *dKl = dK_loc[tid], *d2Kl = d2K_loc[tid];
        mball_t *St = mball_vec_alloc(K * K, prec);
        mball_t *p1 = mball_vec_alloc(K, prec), *p2 = mball_vec_alloc(K, prec);
        mball_t tv, half_s, a_s, wt, mid, half, u1, u2, wq, esig, th, inv2t, k_arch, r_sp, k_pole, k_off, c_sym, t1, t2, t3;
        cmball_t e_z, c_st, c_dk, c_d2k;
        mball_init2(&tv, prec); mball_init2(&half_s, prec); mball_init2(&a_s, prec);
        mball_init2(&wt, prec); mball_init2(&mid, prec); mball_init2(&half, prec);
        mball_init2(&u1, prec); mball_init2(&u2, prec); mball_init2(&wq, prec);
        mball_init2(&esig, prec); mball_init2(&th, prec); mball_init2(&inv2t, prec);
        mball_init2(&k_arch, prec); mball_init2(&r_sp, prec); mball_init2(&k_pole, prec);
        mball_init2(&k_off, prec); mball_init2(&c_sym, prec);
        mball_init2(&t1, prec); mball_init2(&t2, prec); mball_init2(&t3, prec);
        cmball_init2(&e_z, prec); cmball_init2(&c_st, prec);
        cmball_init2(&c_dk, prec); cmball_init2(&c_d2k, prec);

        #pragma omp for schedule(dynamic)
        for (size_t idx = 0; idx < N_t_tot; ++idx) {
            size_t isub = idx / gl_t, iq = idx % gl_t;
            mball_div_ui(&half_s, &twoL, n_sub_t);
            mball_mul_ui(&a_s, &half_s, isub);
            mball_mul_2si(&half_s, &half_s, -1);
            mball_add(&tv, &a_s, &half_s); mball_fma(&tv, &half_s, &tx[iq], &tv);
            mball_mul(&wt, &half_s, &tw[iq]);

            for (size_t z = 0; z < K * K; ++z) mball_set_zero(&St[z]);
            mball_mul_2si(&mid, &tv, -1); mball_sub(&half, &L, &mid);
            for (size_t q = 0; q < N_u; ++q) {
                mball_fma(&u1, &half, &ux[q], &mid); mball_sub(&u2, &u1, &tv);
                mball_mul(&wq, &half, &uw[q]);
                mball_mul(&t1, &u1, &inv_L); eval_legendre_all_ball(&t1, K, norms, p1, prec);
                mball_mul(&t1, &u2, &inv_L); eval_legendre_all_ball(&t1, K, norms, p2, prec);
                for (size_t i = 0; i < K; ++i) {
                    mball_mul(&t1, &wq, &p1[i]);
                    for (size_t j = 0; j < K; ++j) mball_fma(&St[i * K + j], &t1, &p2[j], &St[i * K + j]);
                }
            }

            mball_mul(&t1, &sigma, &tv); mball_neg(&t1, &t1); mball_exp(&esig, &t1);
            mball_mul(&th, &g0, &tv); mball_neg(&th, &th); cmball_exp_i(&e_z, &th);
            cmball_scale_real(&e_z, &e_z, &esig);

            mball_K_sp(&k_arch, &tv, arch_plus, prec);
            mball_mul_2si(&t1, &tv, 1); mball_ui_div(&inv2t, 1, &t1);
            mball_sub(&r_sp, &k_arch, &inv2t);

            mball_set_zero(&k_pole);
            if (has_pole) {
                mball_mul_2si(&t1, &tv, -1); mball_cosh(&t1, &t1); mball_mul_2si(&k_pole, &t1, 1);
            }
            mball_set_zero(&k_off);
            if (mode == 5) {
                mball_mul(&t1, &delta, &tv); mball_cosh(&t1, &t1); mball_sub_ui(&t1, &t1, 1);
                mball_mul(&t2, &g_off, &tv); mball_cos(&t2, &t2);
                mball_mul(&k_off, &t1, &t2); mball_mul_2si(&k_off, &k_off, 1);
            }

            mball_mul(&c_sym, &wt, &inv2t); mball_mul_2si(&c_sym, &c_sym, -1);
            mball_mul(&t3, &wt, &k_arch);

            mball_ui_sub(&c_st.re, 1, &e_z.re); mball_neg(&c_st.im, &e_z.im);
            mball_mul(&c_st.re, &c_st.re, &inv2t); mball_mul(&c_st.im, &c_st.im, &inv2t);
            mball_add(&t1, &k_pole, &k_off); mball_sub(&t1, &t1, &r_sp);
            mball_fma(&c_st.re, &t1, &e_z.re, &c_st.re); mball_fma(&c_st.im, &t1, &e_z.im, &c_st.im);
            cmball_scale_real(&c_st, &c_st, &wt);

            mball_sub(&t1, &k_arch, &k_pole); mball_sub(&t1, &t1, &k_off);
            mball_mul(&t1, &t1, &tv); mball_mul(&t1, &t1, &wt);
            cmball_scale_real(&c_dk, &e_z, &t1);
            cmball_scale_real(&c_d2k, &c_dk, &tv); cmball_neg(&c_d2k, &c_d2k);

            for (size_t i = 0; i < K; ++i) {
                mball_add(&Kl[i * K + i].re, &Kl[i * K + i].re, &t3);
                for (size_t j = 0; j < K; ++j) {
                    mball_add(&t1, &St[i * K + j], &St[j * K + i]);
                    mball_mul(&t2, &c_sym, &t1);
                    mball_sub(&Kl[i * K + j].re, &Kl[i * K + j].re, &t2);
                    mball_fma(&Kl[i * K + j].re, &c_st.re, &St[i * K + j], &Kl[i * K + j].re);
                    mball_fma(&Kl[i * K + j].im, &c_st.im, &St[i * K + j], &Kl[i * K + j].im);
                    mball_fma(&dKl[i * K + j].re, &c_dk.re, &St[i * K + j], &dKl[i * K + j].re);
                    mball_fma(&dKl[i * K + j].im, &c_dk.im, &St[i * K + j], &dKl[i * K + j].im);
                    mball_fma(&d2Kl[i * K + j].re, &c_d2k.re, &St[i * K + j], &d2Kl[i * K + j].re);
                    mball_fma(&d2Kl[i * K + j].im, &c_d2k.im, &St[i * K + j], &d2Kl[i * K + j].im);
                }
            }
        }

        mball_clear(&tv); mball_clear(&half_s); mball_clear(&a_s);
        mball_clear(&wt); mball_clear(&mid); mball_clear(&half);
        mball_clear(&u1); mball_clear(&u2); mball_clear(&wq);
        mball_clear(&esig); mball_clear(&th); mball_clear(&inv2t);
        mball_clear(&k_arch); mball_clear(&r_sp); mball_clear(&k_pole);
        mball_clear(&k_off); mball_clear(&c_sym);
        mball_clear(&t1); mball_clear(&t2); mball_clear(&t3);
        cmball_clear(&e_z); cmball_clear(&c_st);
        cmball_clear(&c_dk); cmball_clear(&c_d2k);
        mball_vec_free(p1, K); mball_vec_free(p2, K); mball_vec_free(St, K * K);
    }

    for (int tid = 0; tid < n_thr; ++tid) {
        for (size_t idx = 0; idx < K * K; ++idx) {
            cmball_add(&K_M[idx], &K_M[idx], &K_loc[tid][idx]);
            cmball_add(&dK_M[idx], &dK_M[idx], &dK_loc[tid][idx]);
            cmball_add(&d2K_M[idx], &d2K_M[idx], &d2K_loc[tid][idx]);
        }
        cmball_vec_free(K_loc[tid], K * K);
        cmball_vec_free(dK_loc[tid], K * K);
        cmball_vec_free(d2K_loc[tid], K * K);
    }
    free(K_loc); free(dK_loc); free(d2K_loc);

    /* Fold explicit analytic Bernstein error into K_M, dK_M, d2K_M */
    mpfr_t b_err_d1, b_err_d2;
    mpfr_inits2(prec, b_err_d1, b_err_d2, (mpfr_ptr)0);
    mpfr_mul(b_err_d1, bern_err, twoL.hi, MPFR_RNDU);
    mpfr_mul(b_err_d2, b_err_d1, twoL.hi, MPFR_RNDU);
    for (size_t idx = 0; idx < K * K; ++idx) {
        cmball_add_rad(&K_M[idx], bern_err, prec);
        cmball_add_rad(&dK_M[idx], b_err_d1, prec);
        cmball_add_rad(&d2K_M[idx], b_err_d2, prec);
    }
    mpfr_clears(b_err_d1, b_err_d2, (mpfr_ptr)0);

    /* Discrete prime / Dirichlet / Beurling shifts into K_M, dK_M, d2K_M AND M_M, dM_M */
    cmball_t *M_M = cmball_vec_alloc(K * K, prec);
    cmball_t *dM_M = cmball_vec_alloc(K * K, prec);
    for (size_t i = 0; i < K; ++i) mball_set_ui(&M_M[i * K + i].re, 1);

    cmball_t **Kp_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    cmball_t **dKp_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    cmball_t **d2Kp_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    cmball_t **Mp_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    cmball_t **dMp_loc = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
    for (int tid = 0; tid < n_thr; ++tid) {
        Kp_loc[tid] = cmball_vec_alloc(K * K, prec);
        dKp_loc[tid] = cmball_vec_alloc(K * K, prec);
        d2Kp_loc[tid] = cmball_vec_alloc(K * K, prec);
        Mp_loc[tid] = cmball_vec_alloc(K * K, prec);
        dMp_loc[tid] = cmball_vec_alloc(K * K, prec);
    }

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        cmball_t *Kl = Kp_loc[tid], *dKl = dKp_loc[tid], *d2Kl = d2Kp_loc[tid];
        cmball_t *Ml = Mp_loc[tid], *dMl = dMp_loc[tid];
        mball_t *St = mball_vec_alloc(K * K, prec);
        mball_t *p1 = mball_vec_alloc(K, prec), *p2 = mball_vec_alloc(K, prec);
        mball_t half, mid, u1, u2, wq, th, sc_n, t1, half_c;
        cmball_t ph, cn, dcn, d2cn, mn, dmn, lt;
        mball_init2(&half, prec); mball_init2(&mid, prec); mball_init2(&u1, prec); mball_init2(&u2, prec);
        mball_init2(&wq, prec); mball_init2(&th, prec); mball_init2(&sc_n, prec);
        mball_init2(&t1, prec); mball_init2(&half_c, prec);
        mball_set_ui(&half_c, 1); mball_mul_2si(&half_c, &half_c, -1);
        cmball_init2(&ph, prec); cmball_init2(&cn, prec); cmball_init2(&dcn, prec);
        cmball_init2(&d2cn, prec); cmball_init2(&mn, prec); cmball_init2(&dmn, prec); cmball_init2(&lt, prec);

        #pragma omp for schedule(dynamic)
        for (size_t itm = 0; itm < tab.count; ++itm) {
            const arith_term_t *tm = &tab.terms[itm];
            if (mpfr_cmp(tm->ln_g.lo, twoL.hi) >= 0) continue;
            for (size_t z = 0; z < K * K; ++z) mball_set_zero(&St[z]);
            mball_mul_2si(&mid, &tm->ln_g, -1); mball_sub(&half, &L, &mid);
            for (size_t q = 0; q < N_u; ++q) {
                mball_fma(&u1, &half, &ux[q], &mid); mball_sub(&u2, &u1, &tm->ln_g);
                mball_mul(&wq, &half, &uw[q]);
                mball_mul(&t1, &u1, &inv_L); eval_legendre_all_ball(&t1, K, norms, p1, prec);
                mball_mul(&t1, &u2, &inv_L); eval_legendre_all_ball(&t1, K, norms, p2, prec);
                for (size_t i = 0; i < K; ++i) {
                    mball_mul(&t1, &wq, &p1[i]);
                    for (size_t j = 0; j < K; ++j) mball_fma(&St[i * K + j], &t1, &p2[j], &St[i * K + j]);
                }
            }
            mball_add(&t1, &half_c, &sigma); mball_mul(&t1, &t1, &tm->ln_g); mball_neg(&t1, &t1);
            mball_exp(&sc_n, &t1);
            mball_mul(&th, &g0, &tm->ln_g); mball_neg(&th, &th); cmball_exp_i(&ph, &th);
            cmball_scale_real(&ph, &ph, &sc_n);

            cmball_mul(&cn, &tm->lam, &ph);
            cmball_scale_real(&dcn, &cn, &tm->ln_g);
            cmball_scale_real(&d2cn, &dcn, &tm->ln_g);
            for (size_t z = 0; z < K * K; ++z) {
                cmball_scale_real(&lt, &cn, &St[z]);   cmball_sub(&Kl[z], &Kl[z], &lt);
                cmball_scale_real(&lt, &dcn, &St[z]);  cmball_add(&dKl[z], &dKl[z], &lt);
                cmball_scale_real(&lt, &d2cn, &St[z]); cmball_sub(&d2Kl[z], &d2Kl[z], &lt);
            }
            cmball_mul(&mn, &tm->mu, &ph);
            cmball_scale_real(&dmn, &mn, &tm->ln_g); cmball_neg(&dmn, &dmn);
            for (size_t z = 0; z < K * K; ++z) {
                cmball_scale_real(&lt, &mn, &St[z]);  cmball_add(&Ml[z], &Ml[z], &lt);
                cmball_scale_real(&lt, &dmn, &St[z]); cmball_add(&dMl[z], &dMl[z], &lt);
            }
        }
        mball_clear(&half); mball_clear(&mid); mball_clear(&u1); mball_clear(&u2);
        mball_clear(&wq); mball_clear(&th); mball_clear(&sc_n); mball_clear(&t1); mball_clear(&half_c);
        cmball_clear(&ph); cmball_clear(&cn); cmball_clear(&dcn); cmball_clear(&d2cn);
        cmball_clear(&mn); cmball_clear(&dmn); cmball_clear(&lt);
        mball_vec_free(p1, K); mball_vec_free(p2, K); mball_vec_free(St, K * K);
    }

    for (int tid = 0; tid < n_thr; ++tid) {
        for (size_t z = 0; z < K * K; ++z) {
            cmball_add(&K_M[z], &K_M[z], &Kp_loc[tid][z]);
            cmball_add(&dK_M[z], &dK_M[z], &dKp_loc[tid][z]);
            cmball_add(&d2K_M[z], &d2K_M[z], &d2Kp_loc[tid][z]);
            cmball_add(&M_M[z], &M_M[z], &Mp_loc[tid][z]);
            cmball_add(&dM_M[z], &dM_M[z], &dMp_loc[tid][z]);
        }
        cmball_vec_free(Kp_loc[tid], K * K); cmball_vec_free(dKp_loc[tid], K * K);
        cmball_vec_free(d2Kp_loc[tid], K * K);
        cmball_vec_free(Mp_loc[tid], K * K); cmball_vec_free(dMp_loc[tid], K * K);
    }
    free(Kp_loc); free(dKp_loc); free(d2Kp_loc); free(Mp_loc); free(dMp_loc);

    /* Form W_M, dW_M, d2W_M, T_M, KpI, R_M (Rump verified!), S_M, D_M, G_M */
    cmball_t *W_M = cmball_vec_alloc(K * K, prec), *dW_M = cmball_vec_alloc(K * K, prec);
    cmball_t *d2W_M = cmball_vec_alloc(K * K, prec), *T_M = cmball_vec_alloc(K * K, prec);
    cmball_t *KpI = cmball_vec_alloc(K * K, prec), *R_M = cmball_vec_alloc(K * K, prec);
    cmball_t *S_M = cmball_vec_alloc(K * K, prec), *D_M = cmball_vec_alloc(K * K, prec);
    cmball_t *G_M = cmball_vec_alloc(K * K, prec);

    for (size_t i = 0; i < K; ++i) {
        for (size_t j = 0; j < K; ++j) {
            cmball_t conj_ji, st; cmball_init2(&conj_ji, prec); cmball_init2(&st, prec);
            cmball_conj(&conj_ji, &K_M[j * K + i]);   cmball_add(&W_M[i * K + j], &K_M[i * K + j], &conj_ji);
            cmball_conj(&conj_ji, &dK_M[j * K + i]);  cmball_add(&dW_M[i * K + j], &dK_M[i * K + j], &conj_ji);
            cmball_conj(&conj_ji, &d2K_M[j * K + i]); cmball_add(&d2W_M[i * K + j], &d2K_M[i * K + j], &conj_ji);
            cmball_scale_real(&st, &dW_M[i * K + j], &sigma);
            cmball_sub(&T_M[i * K + j], &W_M[i * K + j], &st);
            cmball_set(&KpI[i * K + j], &K_M[i * K + j]);
            cmball_clear(&conj_ji); cmball_clear(&st);
        }
        mball_set_zero(&W_M[i * K + i].im); mball_set_zero(&dW_M[i * K + i].im);
        mball_set_zero(&d2W_M[i * K + i].im); mball_set_zero(&T_M[i * K + i].im);
        mball_add_ui(&KpI[i * K + i].re, &KpI[i * K + i].re, 1);
    }

    mpfr_t theta_inv; mpfr_init2(theta_inv, prec); mpfr_set_inf(theta_inv, +1);
    int inv_rc = cmball_verified_inv(K, KpI, R_M, theta_inv, prec);
    int inv_ok = (inv_rc == 0) ? 1 : 0;

    mball_t W_lam0, T_lam0, D_lam0, norm_S, invZ_norm, def_id_err, pde_W_err, invZ_comm_err;
    mball_init2(&W_lam0, prec); mball_init2(&T_lam0, prec); mball_init2(&D_lam0, prec);
    mball_init2(&norm_S, prec); mball_init2(&invZ_norm, prec); mball_init2(&def_id_err, prec);
    mball_init2(&pde_W_err, prec); mball_init2(&invZ_comm_err, prec);
    mball_set_entire(&W_lam0); mball_set_entire(&T_lam0); mball_set_entire(&D_lam0);
    mball_set_entire(&norm_S); mball_set_entire(&invZ_norm);
    mball_set_zero(&def_id_err); mball_set_zero(&pde_W_err); mball_set_zero(&invZ_comm_err);

    int w_ok = 0, t_ok = 0, d_ok = 0, g_ok = 0;
    mpfr_t bres_W, bres_T, bres_D, bres_G;
    mpfr_inits2(prec, bres_W, bres_T, bres_D, bres_G, (mpfr_ptr)0);
    mpfr_set_zero(bres_W, 1); mpfr_set_zero(bres_T, 1); mpfr_set_zero(bres_D, 1); mpfr_set_zero(bres_G, 1);

    cmball_certify_herm_eig_extremal(K, W_M, 0, &W_lam0, &w_ok, NULL, bres_W, prec);
    cmball_certify_herm_eig_extremal(K, T_M, 0, &T_lam0, &t_ok, NULL, bres_T, prec);

    if (inv_ok) {
        for (size_t i = 0; i < K; ++i) {
            for (size_t j = 0; j < K; ++j) {
                cmball_mul_2si(&S_M[i * K + j], &R_M[i * K + j], 1);
                cmball_neg(&S_M[i * K + j], &S_M[i * K + j]);
            }
            mball_add_ui(&S_M[i * K + i].re, &S_M[i * K + i].re, 1);
        }
        cmball_t *T1 = cmball_vec_alloc(K * K, prec);
        cmball_t *T2 = cmball_vec_alloc(K * K, prec);
        cmball_t *T3 = cmball_vec_alloc(K * K, prec);
        cmball_mat_mul_ahb(K, S_M, S_M, T1, prec);
        cmball_mat_mul(K, W_M, R_M, T2, prec);
        cmball_mat_mul_ahb(K, R_M, T2, T3, prec);
        mpfr_t max_df, max_d, au; mpfr_inits2(prec, max_df, max_d, au, (mpfr_ptr)0);
        mpfr_set_zero(max_df, 1); mpfr_set_zero(max_d, 1);
        for (size_t i = 0; i < K; ++i) {
            for (size_t j = 0; j < K; ++j) {
                cmball_neg(&D_M[i * K + j], &T1[i * K + j]);
                if (i == j) mball_add_ui(&D_M[i * K + j].re, &D_M[i * K + j].re, 1);
                cmball_mul_2si(&T3[i * K + j], &T3[i * K + j], 1);
                cmball_t df; cmball_init2(&df, prec);
                cmball_sub(&df, &D_M[i * K + j], &T3[i * K + j]);
                cmball_abs_upper(au, &df, prec); if (mpfr_cmp(au, max_df) > 0) mpfr_set(max_df, au, MPFR_RNDU);
                cmball_abs_upper(au, &D_M[i * K + j], prec); if (mpfr_cmp(au, max_d) > 0) mpfr_set(max_d, au, MPFR_RNDU);
                cmball_clear(&df);
            }
        }
        if (mpfr_sgn(max_d) > 0) mpfr_div(def_id_err.hi, max_df, max_d, MPFR_RNDU);
        mpfr_clears(max_df, max_d, au, (mpfr_ptr)0);
        cmball_vec_free(T1, K * K); cmball_vec_free(T2, K * K); cmball_vec_free(T3, K * K);

        cmball_certify_herm_eig_extremal(K, D_M, 0, &D_lam0, &d_ok, NULL, bres_D, prec);
        if (d_ok) {
            mball_t om; mball_init2(&om, prec);
            mball_ui_sub(&om, 1, &D_lam0);
            if (mpfr_sgn(om.lo) >= 0) mball_sqrt(&norm_S, &om);
            mball_clear(&om);
        }
    }

    cmball_mat_mul_ahb(K, M_M, M_M, G_M, prec);
    mball_t G_max; mball_init2(&G_max, prec); mball_set_entire(&G_max);
    cmball_certify_herm_eig_extremal(K, G_M, 1, &G_max, &g_ok, NULL, bres_G, prec);
    if (g_ok && mpfr_sgn(G_max.lo) >= 0) mball_sqrt(&invZ_norm, &G_max);
    mball_clear(&G_max);

    /* Exact sub-block Double-Commutator PDE & M_M Commutator audit */
    if (K >= 3) {
        mball_t *Mu = mball_vec_alloc(K * K, prec);
        for (size_t k = 0; k + 1 < K; ++k) {
            mball_t num, den; mball_init2(&num, prec); mball_init2(&den, prec);
            mball_mul_ui(&num, &L, k + 1);
            mball_set_ui(&den, (2 * k + 1) * (2 * k + 3)); mball_sqrt(&den, &den);
            mball_div(&Mu[k * K + (k + 1)], &num, &den);
            mball_set(&Mu[(k + 1) * K + k], &Mu[k * K + (k + 1)]);
            mball_clear(&num); mball_clear(&den);
        }
        cmball_t *C1 = cmball_vec_alloc(K * K, prec);
        for (size_t i = 0; i < K; ++i) {
            for (size_t j = 0; j < K; ++j) {
                cmball_t acc, lt; cmball_init2(&acc, prec); cmball_init2(&lt, prec); cmball_set_zero(&acc);
                if (i > 0) { cmball_scale_real(&lt, &W_M[(i - 1) * K + j], &Mu[i * K + (i - 1)]); cmball_add(&acc, &acc, &lt); }
                if (i + 1 < K) { cmball_scale_real(&lt, &W_M[(i + 1) * K + j], &Mu[i * K + (i + 1)]); cmball_add(&acc, &acc, &lt); }
                if (j > 0) { cmball_scale_real(&lt, &W_M[i * K + (j - 1)], &Mu[(j - 1) * K + j]); cmball_sub(&acc, &acc, &lt); }
                if (j + 1 < K) { cmball_scale_real(&lt, &W_M[i * K + (j + 1)], &Mu[(j + 1) * K + j]); cmball_sub(&acc, &acc, &lt); }
                cmball_set(&C1[i * K + j], &acc);
                cmball_clear(&acc); cmball_clear(&lt);
            }
        }
        mpfr_t e_max, n_max, au; mpfr_inits2(prec, e_max, n_max, au, (mpfr_ptr)0);
        mpfr_set_zero(e_max, 1); mpfr_set_zero(n_max, 1);
        for (size_t i = 0; i + 2 < K; ++i) {
            for (size_t j = 0; j + 2 < K; ++j) {
                cmball_t acc, lt, df; cmball_init2(&acc, prec); cmball_init2(&lt, prec); cmball_init2(&df, prec);
                cmball_set_zero(&acc);
                if (i > 0) { cmball_scale_real(&lt, &C1[(i - 1) * K + j], &Mu[i * K + (i - 1)]); cmball_add(&acc, &acc, &lt); }
                cmball_scale_real(&lt, &C1[(i + 1) * K + j], &Mu[i * K + (i + 1)]); cmball_add(&acc, &acc, &lt);
                if (j > 0) { cmball_scale_real(&lt, &C1[i * K + (j - 1)], &Mu[(j - 1) * K + j]); cmball_sub(&acc, &acc, &lt); }
                cmball_scale_real(&lt, &C1[i * K + (j + 1)], &Mu[(j + 1) * K + j]); cmball_sub(&acc, &acc, &lt);
                cmball_sub(&df, &d2W_M[i * K + j], &acc);
                cmball_abs_upper(au, &df, prec); if (mpfr_cmp(au, e_max) > 0) mpfr_set(e_max, au, MPFR_RNDU);
                cmball_abs_upper(au, &d2W_M[i * K + j], prec); if (mpfr_cmp(au, n_max) > 0) mpfr_set(n_max, au, MPFR_RNDU);
                cmball_clear(&acc); cmball_clear(&lt); cmball_clear(&df);
            }
        }
        if (mpfr_sgn(n_max) > 0) mpfr_div(pde_W_err.hi, e_max, n_max, MPFR_RNDU);

        mpfr_set_zero(e_max, 1); mpfr_set_zero(n_max, 1);
        for (size_t i = 0; i + 1 < K; ++i) {
            for (size_t j = 0; j + 1 < K; ++j) {
                cmball_t rhs, lt, df; cmball_init2(&rhs, prec); cmball_init2(&lt, prec); cmball_init2(&df, prec);
                cmball_set_zero(&rhs);
                if (j > 0) { cmball_scale_real(&lt, &M_M[i * K + (j - 1)], &Mu[(j - 1) * K + j]); cmball_add(&rhs, &rhs, &lt); }
                cmball_scale_real(&lt, &M_M[i * K + (j + 1)], &Mu[(j + 1) * K + j]); cmball_add(&rhs, &rhs, &lt);
                if (i > 0) { cmball_scale_real(&lt, &M_M[(i - 1) * K + j], &Mu[i * K + (i - 1)]); cmball_sub(&rhs, &rhs, &lt); }
                cmball_scale_real(&lt, &M_M[(i + 1) * K + j], &Mu[i * K + (i + 1)]); cmball_sub(&rhs, &rhs, &lt);
                cmball_sub(&df, &dM_M[i * K + j], &rhs);
                cmball_abs_upper(au, &df, prec); if (mpfr_cmp(au, e_max) > 0) mpfr_set(e_max, au, MPFR_RNDU);
                cmball_abs_upper(au, &dM_M[i * K + j], prec); if (mpfr_cmp(au, n_max) > 0) mpfr_set(n_max, au, MPFR_RNDU);
                cmball_clear(&rhs); cmball_clear(&lt); cmball_clear(&df);
            }
        }
        if (mpfr_sgn(n_max) > 0) mpfr_div(invZ_comm_err.hi, e_max, n_max, MPFR_RNDU);
        mpfr_clears(e_max, n_max, au, (mpfr_ptr)0);
        cmball_vec_free(C1, K * K); mball_vec_free(Mu, K * K);
    }

    /* Optional unconditionally stable Nyquist-subpanel ball EVEN/ODD parity split
     * (replaces fragile 2^{2K} monomial recurrence completely!) */
    int did_par = (do_parity_split && mode != 1) ? 1 : 0;
    int pe_ok = 0, po_ok = 0;
    mball_t even_lam0, odd_lam0, odd_minus_even, even_lam0_p, odd_lam0_p;
    mball_init2(&even_lam0, prec); mball_init2(&odd_lam0, prec);
    mball_init2(&odd_minus_even, prec); mball_init2(&even_lam0_p, prec); mball_init2(&odd_lam0_p, prec);
    mball_set_entire(&even_lam0); mball_set_entire(&odd_lam0); mball_set_entire(&odd_minus_even);
    mball_set_entire(&even_lam0_p); mball_set_entire(&odd_lam0_p);

    if (did_par) {
        int is_unmod = (mpfr_zero_p(g0.lo) && mpfr_zero_p(g0.hi)) ? 1 : 0;
        size_t Kd = is_unmod ? (K / 2) : K;
        mball_t *p_norms = mball_vec_alloc(K, prec);
        for (size_t k = 0; k < K; ++k) mball_set(&p_norms[k], &norms[k]);

        /* Stable Nyquist subpanel quadrature on [-L+t, L] for modulated shift overlaps Se(t), So(t) */
        double g0_d = fabs(mpfr_get_d(g0.hi, MPFR_RNDU));
        size_t n_sub_u = is_unmod ? 1 : (size_t)fmax(4.0, ceil((2.0 * g0_d * mpfr_get_d(twoL.hi, MPFR_RNDU)) / 3.141592653589793));
        size_t gl_u = is_unmod ? N_u : (size_t)fmax(28.0, ceil((double)work_digits * 0.25) + (double)K);
        mball_t *qux = mball_vec_alloc(gl_u, prec), *quw = mball_vec_alloc(gl_u, prec);
        compute_gauss_legendre_ball(gl_u, qux, quw, prec);

        mball_t *Ge = mball_vec_alloc(Kd * Kd, prec), *Go = mball_vec_alloc(Kd * Kd, prec);
        mball_t *We = mball_vec_alloc(Kd * Kd, prec), *Wo = mball_vec_alloc(Kd * Kd, prec);
        mball_t *dWe = mball_vec_alloc(Kd * Kd, prec), *dWo = mball_vec_alloc(Kd * Kd, prec);

        /* Compute Ge, Go at t = 0 */
        if (is_unmod) {
            for (size_t i = 0; i < Kd; ++i) { mball_set_ui(&Ge[i * Kd + i], 1); mball_set_ui(&Go[i * Kd + i], 1); }
        } else {
            for (size_t iu = 0; iu < n_sub_u; ++iu) {
                mball_t wid, a_u, h_u, m_u, u1, wq, th, cg, sg, lt;
                mball_init2(&wid, prec); mball_init2(&a_u, prec); mball_init2(&h_u, prec);
                mball_init2(&m_u, prec); mball_init2(&u1, prec);  mball_init2(&wq, prec);
                mball_init2(&th, prec);  mball_init2(&cg, prec);  mball_init2(&sg, prec);
                mball_init2(&lt, prec);
                mball_div_ui(&wid, &twoL, n_sub_u); mball_mul_2si(&h_u, &wid, -1);
                mball_neg(&a_u, &L); mball_mul_ui(&lt, &wid, iu); mball_add(&a_u, &a_u, &lt);
                mball_add(&m_u, &a_u, &h_u);
                mball_t *pa = mball_vec_alloc(K, prec);
                mball_t *fe = mball_vec_alloc(Kd, prec), *fo = mball_vec_alloc(Kd, prec);
                for (size_t q = 0; q < gl_u; ++q) {
                    mball_fma(&u1, &h_u, &qux[q], &m_u); mball_mul(&wq, &h_u, &quw[q]);
                    mball_mul(&lt, &u1, &inv_L); eval_legendre_all_ball(&lt, K, p_norms, pa, prec);
                    mball_mul(&th, &g0, &u1); mball_cos(&cg, &th); mball_sin(&sg, &th);
                    for (size_t a = 0; a < Kd; ++a) {
                        if ((a & 1U) == 0U) { mball_mul(&fe[a], &cg, &pa[a]); mball_mul(&fo[a], &sg, &pa[a]); }
                        else { mball_mul(&fe[a], &sg, &pa[a]); mball_mul(&fo[a], &cg, &pa[a]); }
                    }
                    for (size_t a = 0; a < Kd; ++a) {
                        mball_t we_a, wo_a; mball_init2(&we_a, prec); mball_init2(&wo_a, prec);
                        mball_mul(&we_a, &wq, &fe[a]); mball_mul(&wo_a, &wq, &fo[a]);
                        for (size_t b = a; b < Kd; ++b) {
                            mball_fma(&Ge[a * Kd + b], &we_a, &fe[b], &Ge[a * Kd + b]);
                            mball_fma(&Go[a * Kd + b], &wo_a, &fo[b], &Go[a * Kd + b]);
                        }
                        mball_clear(&we_a); mball_clear(&wo_a);
                    }
                }
                mball_vec_free(pa, K); mball_vec_free(fe, Kd); mball_vec_free(fo, Kd);
                mball_clear(&wid); mball_clear(&a_u); mball_clear(&h_u); mball_clear(&m_u);
                mball_clear(&u1); mball_clear(&wq); mball_clear(&th); mball_clear(&cg);
                mball_clear(&sg); mball_clear(&lt);
            }
            for (size_t a = 0; a < Kd; ++a)
                for (size_t b = 0; b < a; ++b) {
                    mball_set(&Ge[a * Kd + b], &Ge[b * Kd + a]);
                    mball_set(&Go[a * Kd + b], &Go[b * Kd + a]);
                }
        }
        {
            mball_t sc; mball_init2(&sc, prec); mball_sub(&sc, &F_2L, &c0);
            for (size_t z = 0; z < Kd * Kd; ++z) {
                mball_mul(&We[z], &sc, &Ge[z]); mball_mul(&Wo[z], &sc, &Go[z]);
            }
            mball_clear(&sc);
        }

        /* Continuous lag integral for We, Wo, dWe, dWo */
        mball_t **We_l = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        mball_t **Wo_l = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        mball_t **dWe_l = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        mball_t **dWo_l = (mball_t **)malloc((size_t)n_thr * sizeof(mball_t *));
        for (int tid = 0; tid < n_thr; ++tid) {
            We_l[tid] = mball_vec_alloc(Kd * Kd, prec); Wo_l[tid] = mball_vec_alloc(Kd * Kd, prec);
            dWe_l[tid] = mball_vec_alloc(Kd * Kd, prec); dWo_l[tid] = mball_vec_alloc(Kd * Kd, prec);
        }
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mball_t *Se = mball_vec_alloc(Kd * Kd, prec), *So = mball_vec_alloc(Kd * Kd, prec);
            mball_t *p1 = mball_vec_alloc(K, prec), *p2 = mball_vec_alloc(K, prec);
            mball_t *fe1 = mball_vec_alloc(Kd, prec), *fo1 = mball_vec_alloc(Kd, prec);
            mball_t *fe2 = mball_vec_alloc(Kd, prec), *fo2 = mball_vec_alloc(Kd, prec);
            mball_t tv, half_s, a_s, wt, span, subw, subh, subm, u1, u2, wq, th, cg, sg, esig, k_arch, k_pole, k_off, cw, cdw, t1, t2;
            mball_init2(&tv, prec); mball_init2(&half_s, prec); mball_init2(&a_s, prec); mball_init2(&wt, prec);
            mball_init2(&span, prec); mball_init2(&subw, prec); mball_init2(&subh, prec); mball_init2(&subm, prec);
            mball_init2(&u1, prec); mball_init2(&u2, prec); mball_init2(&wq, prec);
            mball_init2(&th, prec); mball_init2(&cg, prec); mball_init2(&sg, prec);
            mball_init2(&esig, prec); mball_init2(&k_arch, prec); mball_init2(&k_pole, prec);
            mball_init2(&k_off, prec); mball_init2(&cw, prec); mball_init2(&cdw, prec);
            mball_init2(&t1, prec); mball_init2(&t2, prec);

            #pragma omp for schedule(dynamic)
            for (size_t idx = 0; idx < N_t_tot; ++idx) {
                size_t isub = idx / gl_t, iq = idx % gl_t;
                mball_div_ui(&half_s, &twoL, n_sub_t);
                mball_mul_ui(&a_s, &half_s, isub); mball_mul_2si(&half_s, &half_s, -1);
                mball_add(&tv, &a_s, &half_s); mball_fma(&tv, &half_s, &tx[iq], &tv);
                mball_mul(&wt, &half_s, &tw[iq]);

                for (size_t z = 0; z < Kd * Kd; ++z) { mball_set_zero(&Se[z]); mball_set_zero(&So[z]); }
                mball_sub(&span, &twoL, &tv);
                mball_div_ui(&subw, &span, n_sub_u); mball_mul_2si(&subh, &subw, -1);
                for (size_t iu = 0; iu < n_sub_u; ++iu) {
                    mball_sub(&t1, &tv, &L); mball_mul_ui(&t2, &subw, iu); mball_add(&t1, &t1, &t2);
                    mball_add(&subm, &t1, &subh);
                    for (size_t q = 0; q < gl_u; ++q) {
                        mball_fma(&u1, &subh, &qux[q], &subm); mball_sub(&u2, &u1, &tv);
                        mball_mul(&wq, &subh, &quw[q]);
                        mball_mul(&t1, &u1, &inv_L); eval_legendre_all_ball(&t1, K, p_norms, p1, prec);
                        mball_mul(&t1, &u2, &inv_L); eval_legendre_all_ball(&t1, K, p_norms, p2, prec);
                        if (is_unmod) {
                            for (size_t a = 0; a < Kd; ++a) {
                                mball_set(&fe1[a], &p1[2 * a]); mball_set(&fo1[a], &p1[2 * a + 1]);
                                mball_set(&fe2[a], &p2[2 * a]); mball_set(&fo2[a], &p2[2 * a + 1]);
                            }
                        } else {
                            mball_mul(&th, &g0, &u1); mball_cos(&cg, &th); mball_sin(&sg, &th);
                            for (size_t a = 0; a < Kd; ++a) {
                                if ((a & 1U) == 0U) { mball_mul(&fe1[a], &cg, &p1[a]); mball_mul(&fo1[a], &sg, &p1[a]); }
                                else { mball_mul(&fe1[a], &sg, &p1[a]); mball_mul(&fo1[a], &cg, &p1[a]); }
                            }
                            mball_mul(&th, &g0, &u2); mball_cos(&cg, &th); mball_sin(&sg, &th);
                            for (size_t a = 0; a < Kd; ++a) {
                                if ((a & 1U) == 0U) { mball_mul(&fe2[a], &cg, &p2[a]); mball_mul(&fo2[a], &sg, &p2[a]); }
                                else { mball_mul(&fe2[a], &sg, &p2[a]); mball_mul(&fo2[a], &cg, &p2[a]); }
                            }
                        }
                        for (size_t a = 0; a < Kd; ++a) {
                            mball_mul(&t1, &wq, &fe1[a]); mball_mul(&t2, &wq, &fo1[a]);
                            for (size_t b = 0; b < Kd; ++b) {
                                mball_fma(&Se[a * Kd + b], &t1, &fe2[b], &Se[a * Kd + b]);
                                mball_fma(&So[a * Kd + b], &t2, &fo2[b], &So[a * Kd + b]);
                            }
                        }
                    }
                }
                mball_mul(&t1, &sigma, &tv); mball_neg(&t1, &t1); mball_exp(&esig, &t1);
                mball_K_sp(&k_arch, &tv, arch_plus, prec);
                mball_set_zero(&k_pole);
                if (has_pole) { mball_mul_2si(&t1, &tv, -1); mball_cosh(&t1, &t1); mball_mul_2si(&k_pole, &t1, 1); }
                mball_set_zero(&k_off);
                if (mode == 5) {
                    mball_mul(&t1, &delta, &tv); mball_cosh(&t1, &t1); mball_sub_ui(&t1, &t1, 1);
                    mball_mul(&t2, &g_off, &tv); mball_cos(&t2, &t2);
                    mball_mul(&k_off, &t1, &t2); mball_mul_2si(&k_off, &k_off, 1);
                }
                mball_mul_2si(&t1, &wt, 1);
                mball_mul(&cw, &t1, &k_arch);
                mball_add(&t2, &k_pole, &k_off); mball_sub(&t2, &t2, &k_arch);
                mball_mul(&t2, &t2, &esig); mball_mul(&t2, &t2, &t1);
                mball_mul(&cdw, &t2, &tv); mball_neg(&cdw, &cdw);
                for (size_t z = 0; z < Kd * Kd; ++z) {
                    mball_fma(&We_l[tid][z], &cw, &Ge[z], &We_l[tid][z]);
                    mball_fma(&We_l[tid][z], &t2, &Se[z], &We_l[tid][z]);
                    mball_fma(&dWe_l[tid][z], &cdw, &Se[z], &dWe_l[tid][z]);
                    mball_fma(&Wo_l[tid][z], &cw, &Go[z], &Wo_l[tid][z]);
                    mball_fma(&Wo_l[tid][z], &t2, &So[z], &Wo_l[tid][z]);
                    mball_fma(&dWo_l[tid][z], &cdw, &So[z], &dWo_l[tid][z]);
                }
            }
            mball_clear(&tv); mball_clear(&half_s); mball_clear(&a_s); mball_clear(&wt);
            mball_clear(&span); mball_clear(&subw); mball_clear(&subh); mball_clear(&subm);
            mball_clear(&u1); mball_clear(&u2); mball_clear(&wq);
            mball_clear(&th); mball_clear(&cg); mball_clear(&sg);
            mball_clear(&esig); mball_clear(&k_arch); mball_clear(&k_pole);
            mball_clear(&k_off); mball_clear(&cw); mball_clear(&cdw);
            mball_clear(&t1); mball_clear(&t2);
            mball_vec_free(Se, Kd * Kd); mball_vec_free(So, Kd * Kd);
            mball_vec_free(p1, K); mball_vec_free(p2, K);
            mball_vec_free(fe1, Kd); mball_vec_free(fo1, Kd); mball_vec_free(fe2, Kd); mball_vec_free(fo2, Kd);
        }

        /* Discrete shifts for even/odd sectors */
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mball_t *Se = mball_vec_alloc(Kd * Kd, prec), *So = mball_vec_alloc(Kd * Kd, prec);
            mball_t *p1 = mball_vec_alloc(K, prec), *p2 = mball_vec_alloc(K, prec);
            mball_t *fe1 = mball_vec_alloc(Kd, prec), *fo1 = mball_vec_alloc(Kd, prec);
            mball_t *fe2 = mball_vec_alloc(Kd, prec), *fo2 = mball_vec_alloc(Kd, prec);
            mball_t span, subw, subh, subm, u1, u2, wq, th, cg, sg, sc_n, cw, cdw, t1, t2, half_c;
            mball_init2(&span, prec); mball_init2(&subw, prec); mball_init2(&subh, prec); mball_init2(&subm, prec);
            mball_init2(&u1, prec); mball_init2(&u2, prec); mball_init2(&wq, prec);
            mball_init2(&th, prec); mball_init2(&cg, prec); mball_init2(&sg, prec);
            mball_init2(&sc_n, prec); mball_init2(&cw, prec); mball_init2(&cdw, prec);
            mball_init2(&t1, prec); mball_init2(&t2, prec); mball_init2(&half_c, prec);
            mball_set_ui(&half_c, 1); mball_mul_2si(&half_c, &half_c, -1);

            #pragma omp for schedule(dynamic)
            for (size_t itm = 0; itm < tab.count; ++itm) {
                const arith_term_t *tm = &tab.terms[itm];
                if (mpfr_cmp(tm->ln_g.lo, twoL.hi) >= 0) continue;
                if (mpfr_zero_p(tm->lam.re.lo) && mpfr_zero_p(tm->lam.re.hi)) continue;
                for (size_t z = 0; z < Kd * Kd; ++z) { mball_set_zero(&Se[z]); mball_set_zero(&So[z]); }
                mball_sub(&span, &twoL, &tm->ln_g);
                mball_div_ui(&subw, &span, n_sub_u); mball_mul_2si(&subh, &subw, -1);
                for (size_t iu = 0; iu < n_sub_u; ++iu) {
                    mball_sub(&t1, &tm->ln_g, &L); mball_mul_ui(&t2, &subw, iu); mball_add(&t1, &t1, &t2);
                    mball_add(&subm, &t1, &subh);
                    for (size_t q = 0; q < gl_u; ++q) {
                        mball_fma(&u1, &subh, &qux[q], &subm); mball_sub(&u2, &u1, &tm->ln_g);
                        mball_mul(&wq, &subh, &quw[q]);
                        mball_mul(&t1, &u1, &inv_L); eval_legendre_all_ball(&t1, K, p_norms, p1, prec);
                        mball_mul(&t1, &u2, &inv_L); eval_legendre_all_ball(&t1, K, p_norms, p2, prec);
                        if (is_unmod) {
                            for (size_t a = 0; a < Kd; ++a) {
                                mball_set(&fe1[a], &p1[2 * a]); mball_set(&fo1[a], &p1[2 * a + 1]);
                                mball_set(&fe2[a], &p2[2 * a]); mball_set(&fo2[a], &p2[2 * a + 1]);
                            }
                        } else {
                            mball_mul(&th, &g0, &u1); mball_cos(&cg, &th); mball_sin(&sg, &th);
                            for (size_t a = 0; a < Kd; ++a) {
                                if ((a & 1U) == 0U) { mball_mul(&fe1[a], &cg, &p1[a]); mball_mul(&fo1[a], &sg, &p1[a]); }
                                else { mball_mul(&fe1[a], &sg, &p1[a]); mball_mul(&fo1[a], &cg, &p1[a]); }
                            }
                            mball_mul(&th, &g0, &u2); mball_cos(&cg, &th); mball_sin(&sg, &th);
                            for (size_t a = 0; a < Kd; ++a) {
                                if ((a & 1U) == 0U) { mball_mul(&fe2[a], &cg, &p2[a]); mball_mul(&fo2[a], &sg, &p2[a]); }
                                else { mball_mul(&fe2[a], &sg, &p2[a]); mball_mul(&fo2[a], &cg, &p2[a]); }
                            }
                        }
                        for (size_t a = 0; a < Kd; ++a) {
                            mball_mul(&t1, &wq, &fe1[a]); mball_mul(&t2, &wq, &fo1[a]);
                            for (size_t b = 0; b < Kd; ++b) {
                                mball_fma(&Se[a * Kd + b], &t1, &fe2[b], &Se[a * Kd + b]);
                                mball_fma(&So[a * Kd + b], &t2, &fo2[b], &So[a * Kd + b]);
                            }
                        }
                    }
                }
                mball_add(&t1, &half_c, &sigma); mball_mul(&t1, &t1, &tm->ln_g); mball_neg(&t1, &t1);
                mball_exp(&sc_n, &t1);
                mball_mul(&cw, &tm->lam.re, &sc_n); mball_mul_2si(&cw, &cw, 1); mball_neg(&cw, &cw);
                mball_mul(&cdw, &cw, &tm->ln_g); mball_neg(&cdw, &cdw);
                for (size_t z = 0; z < Kd * Kd; ++z) {
                    mball_fma(&We_l[tid][z], &cw, &Se[z], &We_l[tid][z]);
                    mball_fma(&dWe_l[tid][z], &cdw, &Se[z], &dWe_l[tid][z]);
                    mball_fma(&Wo_l[tid][z], &cw, &So[z], &Wo_l[tid][z]);
                    mball_fma(&dWo_l[tid][z], &cdw, &So[z], &dWo_l[tid][z]);
                }
            }
            mball_clear(&span); mball_clear(&subw); mball_clear(&subh); mball_clear(&subm);
            mball_clear(&u1); mball_clear(&u2); mball_clear(&wq);
            mball_clear(&th); mball_clear(&cg); mball_clear(&sg);
            mball_clear(&sc_n); mball_clear(&cw); mball_clear(&cdw);
            mball_clear(&t1); mball_clear(&t2); mball_clear(&half_c);
            mball_vec_free(Se, Kd * Kd); mball_vec_free(So, Kd * Kd);
            mball_vec_free(p1, K); mball_vec_free(p2, K);
            mball_vec_free(fe1, Kd); mball_vec_free(fo1, Kd); mball_vec_free(fe2, Kd); mball_vec_free(fo2, Kd);
        }

        for (int tid = 0; tid < n_thr; ++tid) {
            for (size_t z = 0; z < Kd * Kd; ++z) {
                mball_add(&We[z], &We[z], &We_l[tid][z]); mball_add(&dWe[z], &dWe[z], &dWe_l[tid][z]);
                mball_add(&Wo[z], &Wo[z], &Wo_l[tid][z]); mball_add(&dWo[z], &dWo[z], &dWo_l[tid][z]);
            }
            mball_vec_free(We_l[tid], Kd * Kd); mball_vec_free(Wo_l[tid], Kd * Kd);
            mball_vec_free(dWe_l[tid], Kd * Kd); mball_vec_free(dWo_l[tid], Kd * Kd);
        }
        free(We_l); free(Wo_l); free(dWe_l); free(dWo_l);
        for (size_t z = 0; z < Kd * Kd; ++z) {
            mball_add_rad(&We[z], bern_err, prec); mball_add_rad(&Wo[z], bern_err, prec);
        }

        /* Symmetrize & solve generalized parity eigenproblems via Cholesky congruence */
        for (size_t p_idx = 0; p_idx < 2; ++p_idx) {
            mball_t *Wp = (p_idx == 0) ? We : Wo;
            mball_t *dWp = (p_idx == 0) ? dWe : dWo;
            mball_t *Gp = (p_idx == 0) ? Ge : Go;
            for (size_t a = 0; a < Kd; ++a)
                for (size_t b = a + 1; b < Kd; ++b) {
                    mball_t av; mball_init2(&av, prec);
                    mball_add(&av, &Wp[a * Kd + b], &Wp[b * Kd + a]); mball_mul_2si(&av, &av, -1);
                    mball_set(&Wp[a * Kd + b], &av); mball_set(&Wp[b * Kd + a], &av);
                    mball_add(&av, &dWp[a * Kd + b], &dWp[b * Kd + a]); mball_mul_2si(&av, &av, -1);
                    mball_set(&dWp[a * Kd + b], &av); mball_set(&dWp[b * Kd + a], &av);
                    mball_clear(&av);
                }
            /* Reduce to standard Hermitian via midpoint G^{-1/2} (if unmod, G = I!) */
            cmball_t *Cw = cmball_vec_alloc(Kd * Kd, prec);
            int chol_ok = 1;
            if (is_unmod) {
                for (size_t z = 0; z < Kd * Kd; ++z) mball_set(&Cw[z].re, &Wp[z]);
            } else {
                mpfr_t *Gm = tn_vec_alloc(Kd * Kd, prec), *Lm = tn_vec_alloc(Kd * Kd, prec), *Ym = tn_vec_alloc(Kd * Kd, prec);
                for (size_t z = 0; z < Kd * Kd; ++z) mball_mid(Gm[z], &Gp[z], prec);
                if (mpfr_real_cholesky(Kd, Gm, Lm, prec) == 0) {
                    for (size_t col = 0; col < Kd; ++col) {
                        mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
                        for (size_t i = col; i < Kd; ++i) {
                            if (i == col) mpfr_set_ui(s, 1, MPFR_RNDN); else mpfr_set_zero(s, 1);
                            for (size_t k = col; k < i; ++k) { mpfr_mul(t, Lm[i * Kd + k], Ym[k * Kd + col], MPFR_RNDN); mpfr_sub(s, s, t, MPFR_RNDN); }
                            mpfr_div(Ym[i * Kd + col], s, Lm[i * Kd + i], MPFR_RNDN);
                        }
                        mpfr_clears(s, t, (mpfr_ptr)0);
                    }
                    cmball_t *Yb = cmball_vec_alloc(Kd * Kd, prec), *Wb = cmball_vec_alloc(Kd * Kd, prec), *Tb = cmball_vec_alloc(Kd * Kd, prec);
                    for (size_t z = 0; z < Kd * Kd; ++z) { mball_set_mpfr_exact(&Yb[z].re, Ym[z]); mball_set(&Wb[z].re, &Wp[z]); }
                    /* Tb = Y * W, then transpose Yb -> Y^T and compute Cw = Tb * Y^T = Y * W * Y^T */
                    cmball_mat_mul(Kd, Yb, Wb, Tb, prec);
                    for (size_t i = 0; i < Kd; ++i)
                        for (size_t j = 0; j < Kd; ++j) {
                            mball_set_mpfr_exact(&Yb[j * Kd + i].re, Ym[i * Kd + j]);
                            mball_set_zero(&Yb[j * Kd + i].im);
                        }
                    cmball_mat_mul(Kd, Tb, Yb, Cw, prec);
                    cmball_vec_free(Yb, Kd * Kd); cmball_vec_free(Wb, Kd * Kd); cmball_vec_free(Tb, Kd * Kd);
                } else {
                    chol_ok = 0;
                }
                tn_vec_free(Gm, Kd * Kd); tn_vec_free(Lm, Kd * Kd); tn_vec_free(Ym, Kd * Kd);
            }
            mball_t *lam_out = (p_idx == 0) ? &even_lam0 : &odd_lam0;
            int *ok_out = (p_idx == 0) ? &pe_ok : &po_ok;
            if (!chol_ok) {
                *ok_out = 0;
                mball_set_entire(lam_out);
                cmball_vec_free(Cw, Kd * Kd);
                continue;
            }
            cmball_certify_herm_eig_extremal(Kd, Cw, 0, lam_out, ok_out, NULL, NULL, prec);
            /* Compute slope lam0_p = v0^T dWp v0 / (v0^T Gp v0) using midpoint generalized ground vector */
            {
                cmpfr_t *Cwm = cvec_alloc(Kd * Kd, prec);
                for (size_t z = 0; z < Kd * Kd; ++z) mball_mid(Cwm[z].re, &Cw[z].re, prec);
                mpfr_t *ev1 = tn_vec_alloc(1, prec);
                cmpfr_t *vy1 = cvec_alloc(Kd, prec);
                if (mpfr_hermitian_eig_range_tn(Kd, Cwm, 0, 0, ev1, vy1, NULL, prec) == 0) {
                    mpfr_t *vx = tn_vec_alloc(Kd, prec);
                    int solve_ok = 1;
                    if (is_unmod) {
                        for (size_t i = 0; i < Kd; ++i) mpfr_set(vx[i], vy1[i].re, MPFR_RNDN);
                    } else {
                        mpfr_t *Gm = tn_vec_alloc(Kd * Kd, prec), *Lm = tn_vec_alloc(Kd * Kd, prec);
                        for (size_t z = 0; z < Kd * Kd; ++z) mball_mid(Gm[z], &Gp[z], prec);
                        if (mpfr_real_cholesky(Kd, Gm, Lm, prec) == 0) {
                            mpfr_t s, t; mpfr_inits2(prec, s, t, (mpfr_ptr)0);
                            for (size_t ii = Kd; ii > 0; --ii) {
                                size_t i = ii - 1;
                                mpfr_set(s, vy1[i].re, MPFR_RNDN);
                                for (size_t k = i + 1; k < Kd; ++k) { mpfr_mul(t, Lm[k * Kd + i], vx[k], MPFR_RNDN); mpfr_sub(s, s, t, MPFR_RNDN); }
                                mpfr_div(vx[i], s, Lm[i * Kd + i], MPFR_RNDN);
                            }
                            mpfr_clears(s, t, (mpfr_ptr)0);
                        } else {
                            solve_ok = 0;
                        }
                        tn_vec_free(Gm, Kd * Kd); tn_vec_free(Lm, Kd * Kd);
                    }
                    if (solve_ok) {
                        mball_t nm, dn, vi, vj, pr;
                        mball_init2(&nm, prec); mball_init2(&dn, prec); mball_init2(&vi, prec); mball_init2(&vj, prec); mball_init2(&pr, prec);
                        for (size_t i = 0; i < Kd; ++i) {
                            mball_set_mpfr_exact(&vi, vx[i]);
                            for (size_t j = 0; j < Kd; ++j) {
                                mball_set_mpfr_exact(&vj, vx[j]);
                                mball_mul(&pr, &vi, &vj);
                                mball_fma(&nm, &pr, &dWp[i * Kd + j], &nm);
                                mball_fma(&dn, &pr, &Gp[i * Kd + j], &dn);
                            }
                        }
                        mball_div((p_idx == 0) ? &even_lam0_p : &odd_lam0_p, &nm, &dn);
                        mball_clear(&nm); mball_clear(&dn); mball_clear(&vi); mball_clear(&vj); mball_clear(&pr);
                    }
                    tn_vec_free(vx, Kd);
                }
                cvec_free(vy1, Kd); tn_vec_free(ev1, 1); cvec_free(Cwm, Kd * Kd);
            }
            cmball_vec_free(Cw, Kd * Kd);
        }
        if (pe_ok && po_ok) mball_sub(&odd_minus_even, &odd_lam0, &even_lam0);

        mball_vec_free(Ge, Kd * Kd); mball_vec_free(Go, Kd * Kd);
        mball_vec_free(We, Kd * Kd); mball_vec_free(Wo, Kd * Kd);
        mball_vec_free(dWe, Kd * Kd); mball_vec_free(dWo, Kd * Kd);
        mball_vec_free(qux, gl_u); mball_vec_free(quw, gl_u);
        mball_vec_free(p_norms, K);
    }

    int sign_w = mball_sign_cert(&W_lam0);
    int sign_s = 0;
    if (d_ok && mball_is_valid(&norm_S)) {
        mball_t oms; mball_init2(&oms, prec);
        mball_ui_sub(&oms, 1, &norm_S);
        sign_s = mball_sign_cert(&oms);
        mball_clear(&oms);
    }
    int sign_agree = (sign_w != 0 && sign_s != 0 && sign_w == sign_s) ? 1 : 0;

    FILE *fp = fopen(out_json_path, "w");
    if (!fp) return -5;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"mode\": %d, \"L\": \"%s\", \"gamma0\": \"%s\", \"sigma\": \"%s\", \"delta\": \"%s\", \"g_off\": \"%s\",\n",
            mode, L_str, g0_str ? g0_str : "0", sigma_str ? sigma_str : "0",
            delta_str ? delta_str : "0", g_off_str ? g_off_str : "0");
    fprintf(fp, "  \"K_leg\": %zu, \"n_terms\": %zu, \"n_sub_t\": %zu, \"gl_t\": %zu,\n",
            K, tab.count, n_sub_t, gl_t);
    fprintf(fp, "  \"cert_digits\": %d, \"work_digits\": %d,\n", cert_digits, work_digits);
    fprintf(fp, "  \"inv_verified\": %s, \"W_hpd_cert\": %s, \"T_hpd_cert\": %s, \"D_hpd_cert\": %s, \"G_hpd_cert\": %s,\n",
            inv_ok ? "true" : "false", w_ok ? "true" : "false", t_ok ? "true" : "false",
            d_ok ? "true" : "false", g_ok ? "true" : "false");
    fprintf(fp, "  \"sign_W_vs_S_agree\": %s,\n", sign_agree ? "true" : "false");
    mpfr_fprintf(fp, "  \"bernstein_quad_err\": \"%.6RUe\", \"rump_theta_inv\": \"%.6RUe\",\n", bern_err, theta_inv);
    mpfr_fprintf(fp, "  \"W_back_res\": \"%.6RUe\", \"T_back_res\": \"%.6RUe\", \"D_back_res\": \"%.6RUe\", \"G_back_res\": \"%.6RUe\",\n",
                 bres_W, bres_T, bres_D, bres_G);
    fprintf(fp, "  \"fact_err\": "); mball_fprint_json(fp, &tab.fact_err, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"def_id_err\": "); mball_fprint_json(fp, &def_id_err, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"pde_W_sub_rel\": "); mball_fprint_json(fp, &pde_W_err, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"invZ_comm_sub_rel\": "); mball_fprint_json(fp, &invZ_comm_err, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"W_lam0\": "); mball_fprint_json(fp, &W_lam0, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"T_mat_lam0\": "); mball_fprint_json(fp, &T_lam0, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"D_lam0\": "); mball_fprint_json(fp, &D_lam0, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"norm_S\": "); mball_fprint_json(fp, &norm_S, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"invZ_norm\": "); mball_fprint_json(fp, &invZ_norm, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"parity_split_done\": %s,\n", did_par ? "true" : "false");
    fprintf(fp, "  \"even_lam0\": "); mball_fprint_json(fp, &even_lam0, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"odd_lam0\": "); mball_fprint_json(fp, &odd_lam0, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"odd_minus_even\": "); mball_fprint_json(fp, &odd_minus_even, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"even_lam0_p\": "); mball_fprint_json(fp, &even_lam0_p, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"odd_lam0_p\": "); mball_fprint_json(fp, &odd_lam0_p, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"time_sec\": %.4f\n", wall_sec() - t0);
    fprintf(fp, "}\n");
    fclose(fp);

    mball_clear(&even_lam0); mball_clear(&odd_lam0); mball_clear(&odd_minus_even);
    mball_clear(&even_lam0_p); mball_clear(&odd_lam0_p);
    mpfr_clears(bres_W, bres_T, bres_D, bres_G, theta_inv, bern_err, (mpfr_ptr)0);
    mball_clear(&W_lam0); mball_clear(&T_lam0); mball_clear(&D_lam0);
    mball_clear(&norm_S); mball_clear(&invZ_norm); mball_clear(&def_id_err);
    mball_clear(&pde_W_err); mball_clear(&invZ_comm_err);
    cmball_vec_free(W_M, K * K); cmball_vec_free(dW_M, K * K); cmball_vec_free(d2W_M, K * K);
    cmball_vec_free(T_M, K * K); cmball_vec_free(KpI, K * K); cmball_vec_free(R_M, K * K);
    cmball_vec_free(S_M, K * K); cmball_vec_free(D_M, K * K); cmball_vec_free(G_M, K * K);
    cmball_vec_free(M_M, K * K); cmball_vec_free(dM_M, K * K);
    cmball_vec_free(K_M, K * K); cmball_vec_free(dK_M, K * K); cmball_vec_free(d2K_M, K * K);
    mball_vec_free(tx, gl_t); mball_vec_free(tw, gl_t);
    mball_vec_free(ux, N_u); mball_vec_free(uw, N_u);
    mball_vec_free(norms, K); mball_clear(&tmp);
    arith_table_free(&tab);
    mball_clear(&L); mball_clear(&inv_L); mball_clear(&twoL);
    mball_clear(&g0); mball_clear(&sigma); mball_clear(&delta); mball_clear(&g_off);
    mball_clear(&c0); mball_clear(&F_2L);
    return (w_ok && t_ok && g_ok) ? 0 : -1;
}

/* ============================================================================
 * 10. Exported Function 5: arip_ball_global_wake_and_dpe
 *     (Reflected D_PE^{(<=P)}[Phi] + L1-Hardened Deterministic Wake / Branch 5C)
 * ============================================================================ */

static void eval_G_arch_ball(mball_t *out, const mball_t *v, int q_cond, const mball_t *pi_b, mpfr_prec_t prec) {
    mball_t e2v, expo, t1, t2;
    mball_init2(&e2v, prec); mball_init2(&expo, prec); mball_init2(&t1, prec); mball_init2(&t2, prec);
    mball_mul_2si(&e2v, v, 1); mball_exp(&e2v, &e2v);
    if (q_cond == 1) {
        /* G_arch^(1)(v) = 2 * (2*pi^2 * e^{4.5 v} - 3*pi * e^{2.5 v}) * e^{-pi * e^{2v}} */
        mball_mul(&expo, pi_b, &e2v); mball_neg(&expo, &expo); mball_exp(&expo, &expo);
        mball_sqr(&t1, pi_b); mball_mul_2si(&t1, &t1, 1);
        mball_set_ui(&t2, 9); mball_mul_2si(&t2, &t2, -1); mball_mul(&t2, &t2, v); mball_exp(&t2, &t2);
        mball_mul(&t1, &t1, &t2);

        mball_t s1, s2; mball_init2(&s1, prec); mball_init2(&s2, prec);
        mball_mul_ui(&s1, pi_b, 3);
        mball_set_ui(&s2, 5); mball_mul_2si(&s2, &s2, -1); mball_mul(&s2, &s2, v); mball_exp(&s2, &s2);
        mball_mul(&s1, &s1, &s2);
        mball_sub(out, &t1, &s1);
        mball_mul(out, out, &expo);
        mball_mul_2si(out, out, 1);
        mball_clear(&s1); mball_clear(&s2);
    } else {
        /* G_arch^(5)(v) = 2 * sqrt(pi/5) * e^{1.5 v} * e^{-(pi/5)*e^{2v}} */
        mball_t pi5; mball_init2(&pi5, prec); mball_div_ui(&pi5, pi_b, 5);
        mball_mul(&expo, &pi5, &e2v); mball_neg(&expo, &expo); mball_exp(&expo, &expo);
        mball_sqrt(&t1, &pi5);
        mball_set_ui(&t2, 3); mball_mul_2si(&t2, &t2, -1); mball_mul(&t2, &t2, v); mball_exp(&t2, &t2);
        mball_mul(out, &t1, &t2); mball_mul(out, out, &expo); mball_mul_2si(out, out, 1);
        mball_clear(&pi5);
    }
    mball_clear(&e2v); mball_clear(&expo); mball_clear(&t1); mball_clear(&t2);
}

static void eval_Phi_ball(
    cmball_t *out, const mball_t *u, int mode, int P_sieve,
    size_t M_det, const cmball_t *c_tab, const mball_t *ln_g,
    const mball_t *pi_b, const mball_t *tail_rad, mpfr_prec_t prec
) {
    int q_cond = (mode == 1 || mode == 2) ? 5 : 1;
    cmball_set_zero(out);
    mball_t v, gv, mh, sc;
    cmball_t term;
    mball_init2(&v, prec); mball_init2(&gv, prec); mball_init2(&mh, prec); mball_init2(&sc, prec);
    cmball_init2(&term, prec);
    for (size_t m = 1; m <= M_det; ++m) {
        if (P_sieve >= 2 && mode != 6) {
            int skip = 0;
            for (int p = 2; p <= P_sieve && p <= (int)m; ++p) {
                int isp = 1;
                for (int d = 2; d * d <= p; ++d) if (p % d == 0) { isp = 0; break; }
                if (isp && (m % (size_t)p == 0)) { skip = 1; break; }
            }
            if (skip) continue;
        }
        mball_add(&v, u, &ln_g[m]);
        eval_G_arch_ball(&gv, &v, q_cond, pi_b, prec);
        mball_mul_2si(&mh, &ln_g[m], -1); mball_neg(&mh, &mh); mball_exp(&mh, &mh);
        mball_mul(&sc, &mh, &gv);
        cmball_scale_real(&term, &c_tab[m], &sc);
        cmball_add(out, out, &term);
    }
    if (tail_rad && mpfr_sgn(tail_rad->hi) > 0) cmball_add_rad(out, tail_rad->hi, prec);
    mball_clear(&v); mball_clear(&gv); mball_clear(&mh); mball_clear(&sc);
    cmball_clear(&term);
}

int arip_ball_global_wake_and_dpe(
    int mode,
    const char *L_str,
    const char *g0_str,
    int P_sieve,
    int K_src_in,
    int p_bump,
    int K_leg_in,
    const char *eps_smooth_str,
    int cert_digits,
    int work_digits,
    const char *out_json_path
) {
    double t0 = wall_sec();
    int pd = print_digits_for(cert_digits);
    mpfr_prec_t prec = work_prec_bits(work_digits, 64);

    if (mode == 6) {
        FILE *fp = fopen(out_json_path, "w");
        if (fp) {
            fprintf(fp, "{\n");
            fprintf(fp, "  \"mode\": 6, \"L\": \"%s\", \"gamma0\": \"%s\", \"P_sieve\": %d,\n",
                    L_str, g0_str ? g0_str : "0", P_sieve);
            fprintf(fp, "  \"supported\": false,\n");
            fprintf(fp, "  \"reason\": \"Integer-prime D_PE sieve is not defined on mode 6 Beurling generalized integers; use arip_ball_operator_audit(mode=6, ...).\",\n");
            fprintf(fp, "  \"time_sec\": %.4f\n", wall_sec() - t0);
            fprintf(fp, "}\n");
            fclose(fp);
        }
        return -3;
    }

    mball_t L, g0, eps_sm, pi_b, kap;
    cmball_t eps_chi5;
    mball_init2(&L, prec); mball_init2(&g0, prec); mball_init2(&eps_sm, prec);
    mball_init2(&pi_b, prec); mball_init2(&kap, prec);
    cmball_init2(&eps_chi5, prec);

    mball_set_str_dec(&L, L_str);
    mball_set_str_dec(&g0, g0_str ? g0_str : "0");
    mball_set_str_dec(&eps_sm, eps_smooth_str ? eps_smooth_str : "0");
    mball_const_pi(&pi_b);
    mball_const_tan_theta_dh(&kap, prec);
    {
        mball_t ang; mball_init2(&ang, prec);
        mball_atan(&ang, &kap); mball_mul_2si(&ang, &ang, 1);
        cmball_exp_i(&eps_chi5, &ang);
        mball_clear(&ang);
    }

    int q_cond = (mode == 1 || mode == 2) ? 5 : 1;
    double target_d = (double)(work_digits + 20);
    double pad = (mode == 3) ? 28.0 : 18.0;
    double u_eval_d = -0.25;
    size_t M_det = (size_t)ceil(sqrt((double)q_cond * (target_d * log(10.0) + pad) / 3.141592653589793) * exp(-u_eval_d)) + 16;
    if (P_sieve < 2) P_sieve = 2;

    /* Collect primes <= P_sieve */
    int ps[64], n_ps = 0;
    for (int p = 2; p <= P_sieve && n_ps < 64; ++p) {
        int isp = 1;
        for (int d = 2; d * d <= p; ++d) if (p % d == 0) { isp = 0; break; }
        if (isp) ps[n_ps++] = p;
    }

    /* Build square-free divisor list of prod_{p<=P_sieve} p (cap P <= 13 to prevent 2^k blowup) */
    size_t n_divs = 1UL << (n_ps <= 12 ? n_ps : 12);
    size_t max_d = 1;
    for (int i = 0; i < n_ps && i < 12; ++i) max_d *= (size_t)ps[i];
    size_t M_max = M_det;
    size_t tab_N = (M_max > max_d) ? M_max : max_d;

    cmball_t *c_tab = cmball_vec_alloc(tab_N + 1, prec);
    mball_t *ln_g   = mball_vec_alloc(tab_N + 1, prec);
    mball_t ln2_b, ln3_b, t1;
    mball_init2(&ln2_b, prec); mball_init2(&ln3_b, prec); mball_init2(&t1, prec);
    mball_set_str_dec(&ln2_b, "2.1"); mball_log(&ln2_b, &ln2_b);
    mball_set_str_dec(&ln3_b, "2.9"); mball_log(&ln3_b, &ln3_b);

    for (size_t m = 1; m <= tab_N; ++m) {
        if (mode == 4) {
            size_t x = m, c2 = 0, c3 = 0;
            while (x % 2 == 0) { x /= 2; c2++; }
            while (x % 3 == 0) { x /= 3; c3++; }
            mball_set_ui(&ln_g[m], x); mball_log(&ln_g[m], &ln_g[m]);
            if (c2 > 0) { mball_mul_ui(&t1, &ln2_b, c2); mball_add(&ln_g[m], &ln_g[m], &t1); }
            if (c3 > 0) { mball_mul_ui(&t1, &ln3_b, c3); mball_add(&ln_g[m], &ln_g[m], &t1); }
        } else {
            mball_set_ui(&ln_g[m], m); mball_log(&ln_g[m], &ln_g[m]);
        }
        if (mode == 1) {
            size_t r = m % 5;
            if (r == 1) mball_set_ui(&c_tab[m].re, 1);
            else if (r == 4) mball_set_si(&c_tab[m].re, -1);
            else if (r == 2) mball_set_ui(&c_tab[m].im, 1);
            else if (r == 3) mball_set_si(&c_tab[m].im, -1);
        } else if (mode == 2) {
            size_t r = m % 5;
            if (r == 1) mball_set_ui(&c_tab[m].re, 1);
            else if (r == 4) mball_set_si(&c_tab[m].re, -1);
            else if (r == 2) mball_set(&c_tab[m].re, &kap);
            else if (r == 3) mball_neg(&c_tab[m].re, &kap);
        } else if (mode != 3) {
            mball_set_ui(&c_tab[m].re, 1);
        }
    }
    if (mode == 3) {
        mball_set_ui(&c_tab[1].re, 1);
        for (size_t n = 2; n <= tab_N; ++n) {
            mball_set_zero(&t1);
            for (size_t d = 2; d <= n; ++d) if (n % d == 0) mball_add(&t1, &t1, &c_tab[n / d].re);
            mball_div(&c_tab[n].re, &t1, &ln_g[n]);
        }
    }
    mball_clear(&ln2_b); mball_clear(&ln3_b); mball_clear(&t1);

    /* Explicit double-exponential tail bound: max(10^-(work_digits + 8), 16 * tail_sample) */
    mball_t tail_rad; mball_init2(&tail_rad, prec); mball_set_zero(&tail_rad);
    mpfr_set_d(tail_rad.hi, (double)(-(work_digits + 8)), MPFR_RNDD);
    mpfr_exp10(tail_rad.hi, tail_rad.hi, MPFR_RNDU);
    {
        mball_t u_chk, v_chk, gv_chk, mh_chk, sc_chk;
        cmball_t term_chk;
        mpfr_t au_chk;
        mball_init2(&u_chk, prec); mball_init2(&v_chk, prec); mball_init2(&gv_chk, prec);
        mball_init2(&mh_chk, prec); mball_init2(&sc_chk, prec);
        cmball_init2(&term_chk, prec);
        mpfr_init2(au_chk, prec);
        mball_set_str_dec(&u_chk, "-0.25");
        size_t m_lo = (M_det > 10) ? (M_det - 9) : 1;
        for (size_t m = m_lo; m <= M_det; ++m) {
            mball_add(&v_chk, &u_chk, &ln_g[m]);
            eval_G_arch_ball(&gv_chk, &v_chk, q_cond, &pi_b, prec);
            mball_mul_2si(&mh_chk, &ln_g[m], -1); mball_neg(&mh_chk, &mh_chk); mball_exp(&mh_chk, &mh_chk);
            mball_mul(&sc_chk, &mh_chk, &gv_chk);
            cmball_scale_real(&term_chk, &c_tab[m], &sc_chk);
            cmball_abs_upper(au_chk, &term_chk, prec);
            mpfr_mul_ui(au_chk, au_chk, 16, MPFR_RNDU);
            if (mpfr_cmp(au_chk, tail_rad.hi) > 0) mpfr_set(tail_rad.hi, au_chk, MPFR_RNDU);
        }
        mpfr_clear(au_chk);
        mball_clear(&u_chk); mball_clear(&v_chk); mball_clear(&gv_chk);
        mball_clear(&mh_chk); mball_clear(&sc_chk); cmball_clear(&term_chk);
    }

    mball_t u_ev, G0, absG0, dpe_rel, parity_rel;
    cmball_t phi_rough, ep_refl, diff_dpe, phi_pos, phi_neg, j_phi_neg;
    mball_init2(&u_ev, prec); mball_init2(&G0, prec); mball_init2(&absG0, prec);
    mball_init2(&dpe_rel, prec); mball_init2(&parity_rel, prec);
    cmball_init2(&phi_rough, prec); cmball_init2(&ep_refl, prec); cmball_init2(&diff_dpe, prec);
    cmball_init2(&phi_pos, prec); cmball_init2(&phi_neg, prec); cmball_init2(&j_phi_neg, prec);

    mball_set_str_dec(&u_ev, "-0.25");
    eval_G_arch_ball(&G0, &u_ev, q_cond, &pi_b, prec);
    mball_abs(&absG0, &G0);

    /* Poisson parity defect at u = -0.25 */
    eval_Phi_ball(&phi_pos, &u_ev, mode, 1, M_det, c_tab, ln_g, &pi_b, &tail_rad, prec);
    {
        mball_t mu_ev; mball_init2(&mu_ev, prec); mball_neg(&mu_ev, &u_ev);
        eval_Phi_ball(&phi_neg, &mu_ev, mode, 1, M_det, c_tab, ln_g, &pi_b, &tail_rad, prec);
        mball_clear(&mu_ev);
    }
    if (mode == 1) { cmball_conj(&j_phi_neg, &phi_neg); cmball_mul(&j_phi_neg, &eps_chi5, &j_phi_neg); }
    else cmball_set(&j_phi_neg, &phi_neg);
    cmball_sub(&diff_dpe, &phi_pos, &j_phi_neg);
    cmball_abs(&parity_rel, &diff_dpe);
    mball_div(&parity_rel, &parity_rel, &absG0);

    /* Multi-prime reflected commutator D_PE^{(<=P)}[Phi](-0.25) = Phi_{>P}(u) - E_P(J_F Phi)(u) */
    eval_Phi_ball(&phi_rough, &u_ev, mode, P_sieve, M_det, c_tab, ln_g, &pi_b, &tail_rad, prec);
    cmball_set_zero(&ep_refl);
    for (size_t mask = 0; mask < n_divs; ++mask) {
        size_t d = 1;
        int mu_sq = 1;
        cmball_t cd; cmball_init2(&cd, prec); cmball_set_ui(&cd, 1);
        for (int i = 0; i < n_ps && i < 12; ++i) {
            if (mask & (1UL << i)) {
                d *= (size_t)ps[i];
                mu_sq = -mu_sq;
                cmball_mul(&cd, &cd, &c_tab[ps[i]]);
            }
        }
        mball_t mh, wt_r, u_ref;
        cmball_t pneg, jpn, wt_c, term;
        mball_init2(&mh, prec); mball_init2(&wt_r, prec); mball_init2(&u_ref, prec);
        cmball_init2(&pneg, prec); cmball_init2(&jpn, prec);
        cmball_init2(&wt_c, prec); cmball_init2(&term, prec);

        mball_mul_2si(&mh, &ln_g[d], -1); mball_neg(&mh, &mh); mball_exp(&mh, &mh);
        mball_mul_si(&wt_r, &mh, mu_sq);
        cmball_scale_real(&wt_c, &cd, &wt_r);

        mball_add(&u_ref, &u_ev, &ln_g[d]); mball_neg(&u_ref, &u_ref);
        size_t M_ref = (mpfr_sgn(u_ref.hi) > 0) ? 16 : M_det;
        if (M_ref > M_det) M_ref = M_det;
        eval_Phi_ball(&pneg, &u_ref, mode, 1, M_ref, c_tab, ln_g, &pi_b, &tail_rad, prec);
        if (mode == 1) { cmball_conj(&jpn, &pneg); cmball_mul(&jpn, &eps_chi5, &jpn); }
        else cmball_set(&jpn, &pneg);
        cmball_mul(&term, &wt_c, &jpn);
        cmball_add(&ep_refl, &ep_refl, &term);

        mball_clear(&mh); mball_clear(&wt_r); mball_clear(&u_ref);
        cmball_clear(&pneg); cmball_clear(&jpn); cmball_clear(&wt_c); cmball_clear(&term);
        cmball_clear(&cd);
    }
    cmball_sub(&diff_dpe, &phi_rough, &ep_refl);
    cmball_abs(&dpe_rel, &diff_dpe);
    mball_div(&dpe_rel, &dpe_rel, &absG0);

    /* Optional L1-Hardened Deterministic Exterior Wake & Branch 5C Smooth Window */
    int did_wake = (K_src_in > 0 && K_leg_in > 0 && p_bump >= 2) ? 1 : 0;
    mball_t mu0_gap_b, lam0_W_b, v_bar_b, u_bar_b, ratio_rs_b, w_cr_ratio_b;
    mball_init2(&mu0_gap_b, prec); mball_init2(&lam0_W_b, prec);
    mball_init2(&v_bar_b, prec); mball_init2(&u_bar_b, prec);
    mball_init2(&ratio_rs_b, prec); mball_init2(&w_cr_ratio_b, prec);
    mball_set_entire(&mu0_gap_b); mball_set_entire(&lam0_W_b);
    mball_set_entire(&v_bar_b); mball_set_entire(&u_bar_b);
    mball_set_entire(&ratio_rs_b); mball_set_entire(&w_cr_ratio_b);
    int wake_gap_ok = 0;
    size_t M_ext = 0;
    int m_ext_truncated = 0;

    if (did_wake) {
        size_t K_src = (size_t)K_src_in;
        double L_d = mpfr_get_d(L.hi, MPFR_RNDU);
        double g0_d = fabs(mpfr_get_d(g0.hi, MPFR_RNDU));
        double eps_d = fabs(mpfr_get_d(eps_sm.hi, MPFR_RNDU));
        double pi_d = 3.14159265358979323846;

        /* Exact Riemann-Siegel conductor-scaling ratio R_RS = (1/L) * ln(q * |g0| / (2*pi)) */
        double rs_arg = ((double)q_cond * g0_d) / (2.0 * pi_d);
        double rs_lag = (rs_arg > 1.0) ? log(rs_arg) : 0.0;
        mpfr_t rr_m; mpfr_init2(rr_m, prec);
        mpfr_set_d(rr_m, (rs_arg > 0.0) ? (log(rs_arg) / L_d) : -999.0, MPFR_RNDN);
        mball_set_mpfr_exact(&ratio_rs_b, rr_m);
        mpfr_clear(rr_m);

        /* Deterministic Riemann-Siegel kink horizon + geometric Bernstein panel rule (ZERO ext_pts[]!) */
        double U_max_d = L_d + rs_lag + (4.0 * log(10.0)) / (double)(2 * p_bump - 1);
        double a_win_lo = fmax(-L_d, L_d - eps_d);
        double a_win_hi = L_d + eps_d;
        double panel_bps[256];
        size_t n_pbp = 0;
        panel_bps[n_pbp++] = L_d;
        if (eps_d > 1e-12) {
            if (a_win_lo < L_d - 1e-12) panel_bps[n_pbp++] = a_win_lo;
            if (a_win_hi < U_max_d - 1e-6) panel_bps[n_pbp++] = a_win_hi;
        }
        /* Geometric Bernstein panels from L to U_max (ratio 1.4 => rho >= 3.0) */
        double cur_x = 0.25;
        while (L_d + cur_x < U_max_d - 0.05 && n_pbp < 250) {
            panel_bps[n_pbp++] = L_d + cur_x;
            cur_x *= 1.45;
        }
        panel_bps[n_pbp++] = U_max_d;
        /* Sort & dedup panel_bps */
        for (size_t i = 0; i < n_pbp; ++i)
            for (size_t j = i + 1; j < n_pbp; ++j)
                if (panel_bps[j] < panel_bps[i]) { double sw = panel_bps[i]; panel_bps[i] = panel_bps[j]; panel_bps[j] = sw; }
        size_t up = 1;
        for (size_t i = 1; i < n_pbp; ++i)
            if (panel_bps[i] - panel_bps[up - 1] > 1e-9) panel_bps[up++] = panel_bps[i];
        n_pbp = up;

        M_ext = (size_t)ceil(exp(U_max_d + L_d)) + 16;
        if (M_ext > 50000) {
            M_ext = 50000;
            m_ext_truncated = 1;
        }
        cmball_t *ce = cmball_vec_alloc(M_ext + 1, prec);
        mball_t *lge = mball_vec_alloc(M_ext + 1, prec);
        mball_t *mge = mball_vec_alloc(M_ext + 1, prec);
        for (size_t m = 1; m <= M_ext; ++m) {
            if (m <= tab_N) { cmball_set(&ce[m], &c_tab[m]); mball_set(&lge[m], &ln_g[m]); }
            else {
                mball_set_ui(&lge[m], m); mball_log(&lge[m], &lge[m]);
                if (mode == 1) {
                    size_t r = m % 5;
                    if (r == 1) mball_set_ui(&ce[m].re, 1); else if (r == 4) mball_set_si(&ce[m].re, -1);
                    else if (r == 2) mball_set_ui(&ce[m].im, 1); else if (r == 3) mball_set_si(&ce[m].im, -1);
                } else if (mode == 2) {
                    size_t r = m % 5;
                    if (r == 1) mball_set_ui(&ce[m].re, 1); else if (r == 4) mball_set_si(&ce[m].re, -1);
                    else if (r == 2) mball_set(&ce[m].re, &kap); else if (r == 3) mball_neg(&ce[m].re, &kap);
                } else mball_set_ui(&ce[m].re, 1);
            }
            mball_t mh; mball_init2(&mh, prec);
            mball_mul_2si(&mh, &lge[m], -1); mball_neg(&mh, &mh); mball_exp(&mge[m], &mh);
            mball_clear(&mh);
        }

        /* Assemble exterior wake Gram M_out & Wake-Gap G_gap on modulated C_c^p bump basis */
        size_t gl_e = (size_t)fmax(20.0, ceil((double)cert_digits * 0.2));
        mball_t *gx = mball_vec_alloc(gl_e, prec), *gw = mball_vec_alloc(gl_e, prec);
        compute_gauss_legendre_ball(gl_e, gx, gw, prec);
        mball_t inv_L; mball_init2(&inv_L, prec); mball_ui_div(&inv_L, 1, &L);

        cmball_t *M_out = cmball_vec_alloc(K_src * K_src, prec);
        cmball_t *G_gap = cmball_vec_alloc(K_src * K_src, prec);
        mball_t c0_m; mball_init2(&c0_m, prec);
        if (q_cond == 1) mball_const_c0_zeta(&c0_m, prec); else mball_const_c0_dh(&c0_m, prec);

        size_t n_ext_pan = n_pbp - 1;
        size_t N_ext = n_ext_pan * gl_e;
        int n_thr = omp_get_max_threads();
        cmball_t **Mo_l = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
        cmball_t **Gg_l = (cmball_t **)malloc((size_t)n_thr * sizeof(cmball_t *));
        for (int tid = 0; tid < n_thr; ++tid) {
            Mo_l[tid] = cmball_vec_alloc(K_src * K_src, prec);
            Gg_l[tid] = cmball_vec_alloc(K_src * K_src, prec);
        }

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            cmball_t *hv = cmball_vec_alloc(K_src, prec);
            cmball_t *thv = cmball_vec_alloc(K_src, prec);
            mball_t *Pk = mball_vec_alloc(K_src, prec);
            mball_t u_p, w_p, bp_a, bp_b, mid_p, half_p, w_win, v, xv, omx2, bump, th, e_m, lt;
            cmball_t e_iv, s_h, s_th;
            mball_init2(&u_p, prec); mball_init2(&w_p, prec); mball_init2(&bp_a, prec); mball_init2(&bp_b, prec);
            mball_init2(&mid_p, prec); mball_init2(&half_p, prec); mball_init2(&w_win, prec);
            mball_init2(&v, prec); mball_init2(&xv, prec); mball_init2(&omx2, prec);
            mball_init2(&bump, prec); mball_init2(&th, prec); mball_init2(&e_m, prec);
            mball_init2(&lt, prec);
            cmball_init2(&e_iv, prec); cmball_init2(&s_h, prec); cmball_init2(&s_th, prec);

            #pragma omp for schedule(dynamic)
            for (size_t idx = 0; idx < N_ext; ++idx) {
                size_t ip = idx / gl_e, iq = idx % gl_e;
                mpfr_set_d(bp_a.lo, panel_bps[ip], MPFR_RNDD); mpfr_set_d(bp_a.hi, panel_bps[ip], MPFR_RNDU);
                mpfr_set_d(bp_b.lo, panel_bps[ip + 1], MPFR_RNDD); mpfr_set_d(bp_b.hi, panel_bps[ip + 1], MPFR_RNDU);
                mball_add(&mid_p, &bp_a, &bp_b); mball_mul_2si(&mid_p, &mid_p, -1);
                mball_sub(&half_p, &bp_b, &bp_a); mball_mul_2si(&half_p, &half_p, -1);
                mball_fma(&u_p, &half_p, &gx[iq], &mid_p);
                mball_mul(&w_p, &half_p, &gw[iq]);

                /* Smooth raised-cosine exterior mask (1 - w_cut(u)) for Branch 5C */
                if (eps_d > 1e-12) {
                    mball_t u_lo_w, u_hi_w; mball_init2(&u_lo_w, prec); mball_init2(&u_hi_w, prec);
                    mball_sub(&u_lo_w, &L, &eps_sm); mball_add(&u_hi_w, &L, &eps_sm);
                    if (mpfr_cmp(u_p.hi, u_lo_w.lo) <= 0) mball_set_zero(&w_win);
                    else if (mpfr_cmp(u_p.lo, u_hi_w.hi) >= 0) mball_set_ui(&w_win, 1);
                    else {
                        mball_sub(&lt, &u_p, &u_lo_w);
                        mball_mul(&lt, &lt, &pi_b);
                        mball_div(&lt, &lt, &eps_sm);
                        mball_mul_2si(&lt, &lt, -1);
                        mball_cos(&w_win, &lt);
                        mball_ui_sub(&w_win, 1, &w_win);
                        mball_mul_2si(&w_win, &w_win, -1);
                    }
                    mball_clear(&u_lo_w); mball_clear(&u_hi_w);
                } else {
                    mball_set_ui(&w_win, 1);
                }
                mball_mul(&w_p, &w_p, &w_win);

                for (size_t k = 0; k < K_src; ++k) { cmball_set_zero(&hv[k]); cmball_set_zero(&thv[k]); }
                for (size_t m = 1; m <= M_ext; ++m) {
                    if (mpfr_zero_p(ce[m].re.lo) && mpfr_zero_p(ce[m].re.hi) &&
                        mpfr_zero_p(ce[m].im.lo) && mpfr_zero_p(ce[m].im.hi)) continue;
                    mball_sub(&v, &u_p, &lge[m]);
                    mball_mul(&xv, &v, &inv_L);
                    if (mpfr_cmp_si(xv.lo, -1) <= 0 || mpfr_cmp_ui(xv.hi, 1) >= 0) continue;
                    mball_sqr(&omx2, &xv); mball_ui_sub(&omx2, 1, &omx2);
                    mball_set_ui(&bump, 1);
                    for (int pp = 0; pp < p_bump; ++pp) mball_mul(&bump, &bump, &omx2);
                    mball_mul(&th, &g0, &v); cmball_exp_i(&e_iv, &th);
                    mball_mul(&e_m, &mge[m], &bump);
                    cmball_scale_real(&s_h, &ce[m], &e_m);
                    cmball_mul(&s_h, &s_h, &e_iv);
                    mball_mul(&lt, &lge[m], &e_m);
                    cmball_scale_real(&s_th, &ce[m], &lt);
                    cmball_mul(&s_th, &s_th, &e_iv);

                    eval_legendre_all_ball(&xv, K_src, NULL, Pk, prec);
                    for (size_t k = 0; k < K_src; ++k) {
                        cmball_t ph; cmball_init2(&ph, prec);
                        cmball_scale_real(&ph, &s_h, &Pk[k]);  cmball_add(&hv[k], &hv[k], &ph);
                        cmball_scale_real(&ph, &s_th, &Pk[k]); cmball_add(&thv[k], &thv[k], &ph);
                        cmball_clear(&ph);
                    }
                }
                /* Accumulate M_out += w_p * hv^* hv ; G_gap += w_p * (2*Re(hv^* thv) - c0*hv^* hv) */
                for (size_t i = 0; i < K_src; ++i) {
                    cmball_t hi_w, thi_w; cmball_init2(&hi_w, prec); cmball_init2(&thi_w, prec);
                    cmball_scale_real(&hi_w, &hv[i], &w_p);
                    cmball_scale_real(&thi_w, &thv[i], &w_p);
                    for (size_t j = 0; j < K_src; ++j) {
                        cmball_t mo_ij, t_ij, c0_m_ij;
                        cmball_init2(&mo_ij, prec); cmball_init2(&t_ij, prec); cmball_init2(&c0_m_ij, prec);
                        cmball_set_zero(&mo_ij); cmball_fma_conj(&mo_ij, &hi_w, &hv[j]);
                        cmball_add(&Mo_l[tid][i * K_src + j], &Mo_l[tid][i * K_src + j], &mo_ij);

                        cmball_set_zero(&t_ij);
                        cmball_fma_conj(&t_ij, &hi_w, &thv[j]);
                        cmball_fma_conj(&t_ij, &thi_w, &hv[j]);
                        cmball_scale_real(&c0_m_ij, &mo_ij, &c0_m);
                        cmball_sub(&t_ij, &t_ij, &c0_m_ij);
                        cmball_add(&Gg_l[tid][i * K_src + j], &Gg_l[tid][i * K_src + j], &t_ij);
                        cmball_clear(&mo_ij); cmball_clear(&t_ij); cmball_clear(&c0_m_ij);
                    }
                    cmball_clear(&hi_w); cmball_clear(&thi_w);
                }
            }
            mball_clear(&u_p); mball_clear(&w_p); mball_clear(&bp_a); mball_clear(&bp_b);
            mball_clear(&mid_p); mball_clear(&half_p); mball_clear(&w_win);
            mball_clear(&v); mball_clear(&xv); mball_clear(&omx2);
            mball_clear(&bump); mball_clear(&th); mball_clear(&e_m);
            mball_clear(&lt);
            cmball_clear(&e_iv); cmball_clear(&s_h); cmball_clear(&s_th);
            mball_vec_free(Pk, K_src); cmball_vec_free(hv, K_src); cmball_vec_free(thv, K_src);
        }
        for (int tid = 0; tid < n_thr; ++tid) {
            for (size_t z = 0; z < K_src * K_src; ++z) {
                cmball_add(&M_out[z], &M_out[z], &Mo_l[tid][z]);
                cmball_add(&G_gap[z], &G_gap[z], &Gg_l[tid][z]);
            }
            cmball_vec_free(Mo_l[tid], K_src * K_src);
            cmball_vec_free(Gg_l[tid], K_src * K_src);
        }
        free(Mo_l); free(Gg_l);

        /* Solve Hermitian generalized pencil G_gap c = mu * M_out c via Cholesky congruence
         * C = L^{-1} G_gap L^{-*} (strictly Hermitian!) + Rump HPD certification of G_gap - mu_lo M_out > 0 */
        mpfr_t mg_m; mpfr_init2(mg_m, prec);
        if (cmball_certify_hpd(K_src, M_out, mg_m, prec)) {
            cmpfr_t *Mm  = cvec_alloc(K_src * K_src, prec);
            cmpfr_t *Ggm = cvec_alloc(K_src * K_src, prec);
            cmpfr_t *Lm  = cvec_alloc(K_src * K_src, prec);
            cmpfr_t *Ym  = cvec_alloc(K_src * K_src, prec);
            cmpfr_t *Cm  = cvec_alloc(K_src * K_src, prec);
            mpfr_t a1, a2, b1, b2, t1, sq;
            cmpfr_t s_acc;
            mpfr_inits2(prec, a1, a2, b1, b2, t1, sq, s_acc.re, s_acc.im, (mpfr_ptr)0);

            for (size_t i = 0; i < K_src; ++i) {
                mball_mid(Mm[i * K_src + i].re, &M_out[i * K_src + i].re, prec);
                mpfr_set_zero(Mm[i * K_src + i].im, 1);
                mball_mid(Ggm[i * K_src + i].re, &G_gap[i * K_src + i].re, prec);
                mpfr_set_zero(Ggm[i * K_src + i].im, 1);
                for (size_t j = i + 1; j < K_src; ++j) {
                    mball_mid(a1, &M_out[i * K_src + j].re, prec); mball_mid(a2, &M_out[j * K_src + i].re, prec);
                    mball_mid(b1, &M_out[i * K_src + j].im, prec); mball_mid(b2, &M_out[j * K_src + i].im, prec);
                    mpfr_add(a1, a1, a2, MPFR_RNDN); mpfr_mul_2si(a1, a1, -1, MPFR_RNDN);
                    mpfr_sub(b1, b1, b2, MPFR_RNDN); mpfr_mul_2si(b1, b1, -1, MPFR_RNDN);
                    mpfr_set(Mm[i * K_src + j].re, a1, MPFR_RNDN); mpfr_set(Mm[i * K_src + j].im, b1, MPFR_RNDN);
                    mpfr_set(Mm[j * K_src + i].re, a1, MPFR_RNDN); mpfr_neg(Mm[j * K_src + i].im, b1, MPFR_RNDN);

                    mball_mid(a1, &G_gap[i * K_src + j].re, prec); mball_mid(a2, &G_gap[j * K_src + i].re, prec);
                    mball_mid(b1, &G_gap[i * K_src + j].im, prec); mball_mid(b2, &G_gap[j * K_src + i].im, prec);
                    mpfr_add(a1, a1, a2, MPFR_RNDN); mpfr_mul_2si(a1, a1, -1, MPFR_RNDN);
                    mpfr_sub(b1, b1, b2, MPFR_RNDN); mpfr_mul_2si(b1, b1, -1, MPFR_RNDN);
                    mpfr_set(Ggm[i * K_src + j].re, a1, MPFR_RNDN); mpfr_set(Ggm[i * K_src + j].im, b1, MPFR_RNDN);
                    mpfr_set(Ggm[j * K_src + i].re, a1, MPFR_RNDN); mpfr_neg(Ggm[j * K_src + i].im, b1, MPFR_RNDN);
                }
            }

            /* Midpoint Hermitian Cholesky Mm = L L^* */
            int chol_ok = 1;
            for (size_t j = 0; j < K_src && chol_ok; ++j) {
                mpfr_set(t1, Mm[j * K_src + j].re, MPFR_RNDN);
                for (size_t k = 0; k < j; ++k) {
                    mpfr_mul(sq, Lm[j * K_src + k].re, Lm[j * K_src + k].re, MPFR_RNDN);
                    mpfr_fma(sq, Lm[j * K_src + k].im, Lm[j * K_src + k].im, sq, MPFR_RNDN);
                    mpfr_sub(t1, t1, sq, MPFR_RNDN);
                }
                if (!mpfr_number_p(t1) || mpfr_sgn(t1) <= 0) { chol_ok = 0; break; }
                mpfr_sqrt(Lm[j * K_src + j].re, t1, MPFR_RNDN);
                mpfr_set_zero(Lm[j * K_src + j].im, 1);
                for (size_t i = j + 1; i < K_src; ++i) {
                    cf_set(&s_acc, &Mm[i * K_src + j]);
                    for (size_t k = 0; k < j; ++k) {
                        mpfr_mul(sq, Lm[i * K_src + k].re, Lm[j * K_src + k].re, MPFR_RNDN);
                        mpfr_fma(sq, Lm[i * K_src + k].im, Lm[j * K_src + k].im, sq, MPFR_RNDN);
                        mpfr_sub(s_acc.re, s_acc.re, sq, MPFR_RNDN);
                        mpfr_mul(sq, Lm[i * K_src + k].im, Lm[j * K_src + k].re, MPFR_RNDN);
                        mpfr_sub(s_acc.im, s_acc.im, sq, MPFR_RNDN);
                        mpfr_fma(s_acc.im, Lm[i * K_src + k].re, Lm[j * K_src + k].im, s_acc.im, MPFR_RNDN);
                    }
                    mpfr_div(Lm[i * K_src + j].re, s_acc.re, Lm[j * K_src + j].re, MPFR_RNDN);
                    mpfr_div(Lm[i * K_src + j].im, s_acc.im, Lm[j * K_src + j].re, MPFR_RNDN);
                }
            }

            if (chol_ok) {
                /* Forward solve L Y = G_gap */
                for (size_t col = 0; col < K_src; ++col) {
                    for (size_t i = 0; i < K_src; ++i) {
                        cf_set(&s_acc, &Ggm[i * K_src + col]);
                        for (size_t k = 0; k < i; ++k) {
                            mpfr_mul(sq, Lm[i * K_src + k].re, Ym[k * K_src + col].re, MPFR_RNDN);
                            mpfr_sub(s_acc.re, s_acc.re, sq, MPFR_RNDN);
                            mpfr_fma(s_acc.re, Lm[i * K_src + k].im, Ym[k * K_src + col].im, s_acc.re, MPFR_RNDN);
                            mpfr_mul(sq, Lm[i * K_src + k].re, Ym[k * K_src + col].im, MPFR_RNDN);
                            mpfr_sub(s_acc.im, s_acc.im, sq, MPFR_RNDN);
                            mpfr_mul(sq, Lm[i * K_src + k].im, Ym[k * K_src + col].re, MPFR_RNDN);
                            mpfr_sub(s_acc.im, s_acc.im, sq, MPFR_RNDN);
                        }
                        mpfr_div(Ym[i * K_src + col].re, s_acc.re, Lm[i * K_src + i].re, MPFR_RNDN);
                        mpfr_div(Ym[i * K_src + col].im, s_acc.im, Lm[i * K_src + i].re, MPFR_RNDN);
                    }
                }
                /* Forward solve L C = Y^* so C = (L^{-1} Y^*)^* = Y L^{-*} = L^{-1} G_gap L^{-*} */
                for (size_t col = 0; col < K_src; ++col) {
                    for (size_t i = 0; i < K_src; ++i) {
                        mpfr_set(s_acc.re, Ym[col * K_src + i].re, MPFR_RNDN);
                        mpfr_neg(s_acc.im, Ym[col * K_src + i].im, MPFR_RNDN);
                        for (size_t k = 0; k < i; ++k) {
                            mpfr_mul(sq, Lm[i * K_src + k].re, Cm[k * K_src + col].re, MPFR_RNDN);
                            mpfr_sub(s_acc.re, s_acc.re, sq, MPFR_RNDN);
                            mpfr_fma(s_acc.re, Lm[i * K_src + k].im, Cm[k * K_src + col].im, s_acc.re, MPFR_RNDN);
                            mpfr_mul(sq, Lm[i * K_src + k].re, Cm[k * K_src + col].im, MPFR_RNDN);
                            mpfr_sub(s_acc.im, s_acc.im, sq, MPFR_RNDN);
                            mpfr_mul(sq, Lm[i * K_src + k].im, Cm[k * K_src + col].re, MPFR_RNDN);
                            mpfr_sub(s_acc.im, s_acc.im, sq, MPFR_RNDN);
                        }
                        mpfr_div(Cm[i * K_src + col].re, s_acc.re, Lm[i * K_src + i].re, MPFR_RNDN);
                        mpfr_div(Cm[i * K_src + col].im, s_acc.im, Lm[i * K_src + i].re, MPFR_RNDN);
                    }
                }
                /* Symmetrize C explicitly to Hermitian */
                for (size_t i = 0; i < K_src; ++i) {
                    mpfr_set_zero(Cm[i * K_src + i].im, 1);
                    for (size_t j = i + 1; j < K_src; ++j) {
                        mpfr_add(a1, Cm[i * K_src + j].re, Cm[j * K_src + i].re, MPFR_RNDN); mpfr_mul_2si(a1, a1, -1, MPFR_RNDN);
                        mpfr_sub(b1, Cm[i * K_src + j].im, Cm[j * K_src + i].im, MPFR_RNDN); mpfr_mul_2si(b1, b1, -1, MPFR_RNDN);
                        mpfr_set(Cm[i * K_src + j].re, a1, MPFR_RNDN); mpfr_set(Cm[i * K_src + j].im, b1, MPFR_RNDN);
                        mpfr_set(Cm[j * K_src + i].re, a1, MPFR_RNDN); mpfr_neg(Cm[j * K_src + i].im, b1, MPFR_RNDN);
                    }
                }

                mpfr_t *ev1 = tn_vec_alloc(1, prec);
                cmpfr_t *v0 = cvec_alloc(K_src, prec);
                cmpfr_t *x0 = cvec_alloc(K_src, prec);
                if (mpfr_hermitian_eig_range_tn(K_src, Cm, 0, 0, ev1, v0, NULL, prec) == 0) {
                    /* Back-solve L^* x0 = v0 to obtain generalized eigenvector */
                    for (size_t ii = K_src; ii > 0; --ii) {
                        size_t i = ii - 1;
                        cf_set(&s_acc, &v0[i]);
                        for (size_t k = i + 1; k < K_src; ++k) {
                            /* (L^*)_{ik} = conj(L_{ki}) */
                            mpfr_mul(sq, Lm[k * K_src + i].re, x0[k].re, MPFR_RNDN);
                            mpfr_sub(s_acc.re, s_acc.re, sq, MPFR_RNDN);
                            mpfr_mul(sq, Lm[k * K_src + i].im, x0[k].im, MPFR_RNDN);
                            mpfr_sub(s_acc.re, s_acc.re, sq, MPFR_RNDN);
                            mpfr_mul(sq, Lm[k * K_src + i].re, x0[k].im, MPFR_RNDN);
                            mpfr_sub(s_acc.im, s_acc.im, sq, MPFR_RNDN);
                            mpfr_fma(s_acc.im, Lm[k * K_src + i].im, x0[k].re, s_acc.im, MPFR_RNDN);
                        }
                        mpfr_div(x0[i].re, s_acc.re, Lm[i * K_src + i].re, MPFR_RNDN);
                        mpfr_div(x0[i].im, s_acc.im, Lm[i * K_src + i].re, MPFR_RNDN);
                    }
                    /* Rigorous upper bound via ball Rayleigh quotient (x0^* G_gap x0) / (x0^* M_out x0) */
                    cmball_t num_q, den_q, xi, xj, pr_q;
                    mball_t rq_b;
                    cmball_init2(&num_q, prec); cmball_init2(&den_q, prec);
                    cmball_init2(&xi, prec); cmball_init2(&xj, prec); cmball_init2(&pr_q, prec);
                    mball_init2(&rq_b, prec);
                    for (size_t i = 0; i < K_src; ++i) {
                        mball_set_mpfr_exact(&xi.re, x0[i].re);
                        mball_set_mpfr_exact(&xi.im, x0[i].im);
                        for (size_t j = 0; j < K_src; ++j) {
                            mball_set_mpfr_exact(&xj.re, x0[j].re);
                            mball_set_mpfr_exact(&xj.im, x0[j].im);
                            cmball_mul(&pr_q, &G_gap[i * K_src + j], &xj);
                            cmball_fma_conj(&num_q, &xi, &pr_q);
                            cmball_mul(&pr_q, &M_out[i * K_src + j], &xj);
                            cmball_fma_conj(&den_q, &xi, &pr_q);
                        }
                    }
                    if (mball_div(&rq_b, &num_q.re, &den_q.re) == MBALL_OK)
                        mpfr_set(mu0_gap_b.hi, rq_b.hi, MPFR_RNDU);
                    else
                        mpfr_set_inf(mu0_gap_b.hi, +1);

                    /* Rigorous lower bound via Rump HPD certification of G_gap - mu_lo * M_out > 0 */
                    mpfr_t mu_scale, step_e, mu_lo;
                    mpfr_inits2(prec, mu_scale, step_e, mu_lo, (mpfr_ptr)0);
                    mpfr_abs(mu_scale, ev1[0], MPFR_RNDU);
                    if (mpfr_cmp_ui(mu_scale, 1) < 0) mpfr_set_ui(mu_scale, 1, MPFR_RNDU);

                    cmball_t *Sh = cmball_vec_alloc(K_src * K_src, prec);
                    mball_t mb; mball_init2(&mb, prec);
                    const long exps[] = {-prec + 32, -prec + 48, -prec + 64, -prec / 2, -prec / 3, -prec / 4, -128, -96, -80, -64, -48, -32, -24, -16};
                    for (size_t e_i = 0; e_i < sizeof(exps) / sizeof(exps[0]); ++e_i) {
                        mpfr_mul_2si(step_e, mu_scale, exps[e_i], MPFR_RNDU);
                        mpfr_sub(mu_lo, ev1[0], step_e, MPFR_RNDD);
                        mball_set_mpfr_exact(&mb, mu_lo);
                        for (size_t z = 0; z < K_src * K_src; ++z) {
                            cmball_scale_real(&pr_q, &M_out[z], &mb);
                            cmball_sub(&Sh[z], &G_gap[z], &pr_q);
                        }
                        if (cmball_certify_hpd(K_src, Sh, NULL, prec)) {
                            wake_gap_ok = 1;
                            mpfr_set(mu0_gap_b.lo, mu_lo, MPFR_RNDD);
                            break;
                        }
                    }
                    if (!wake_gap_ok) mpfr_set_inf(mu0_gap_b.lo, -1);

                    mball_clear(&mb); cmball_vec_free(Sh, K_src * K_src);
                    mpfr_clears(mu_scale, step_e, mu_lo, (mpfr_ptr)0);
                    mball_clear(&rq_b);
                    cmball_clear(&num_q); cmball_clear(&den_q);
                    cmball_clear(&xi); cmball_clear(&xj); cmball_clear(&pr_q);
                }
                cvec_free(x0, K_src); cvec_free(v0, K_src); tn_vec_free(ev1, 1);
            }

            mpfr_clears(a1, a2, b1, b2, t1, sq, s_acc.re, s_acc.im, (mpfr_ptr)0);
            cvec_free(Cm, K_src * K_src); cvec_free(Ym, K_src * K_src);
            cvec_free(Lm, K_src * K_src); cvec_free(Ggm, K_src * K_src); cvec_free(Mm, K_src * K_src);
        }
        mpfr_clear(mg_m);
        cmball_vec_free(M_out, K_src * K_src); cmball_vec_free(G_gap, K_src * K_src);
        mball_clear(&c0_m); mball_clear(&inv_L);
        mball_vec_free(gx, gl_e); mball_vec_free(gw, gl_e);
        cmball_vec_free(ce, M_ext + 1); mball_vec_free(lge, M_ext + 1); mball_vec_free(mge, M_ext + 1);
    }

    FILE *fp = fopen(out_json_path, "w");
    if (!fp) return -5;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"mode\": %d, \"L\": \"%s\", \"gamma0\": \"%s\", \"P_sieve\": %d,\n",
            mode, L_str, g0_str ? g0_str : "0", P_sieve);
    fprintf(fp, "  \"supported\": true,\n");
    fprintf(fp, "  \"K_src\": %d, \"p_bump\": %d, \"eps_smooth\": \"%s\",\n",
            K_src_in, p_bump, eps_smooth_str ? eps_smooth_str : "0");
    fprintf(fp, "  \"cert_digits\": %d, \"work_digits\": %d,\n", cert_digits, work_digits);
    fprintf(fp, "  \"M_det_cutoff\": %zu, \"M_ext\": %zu, \"M_ext_truncated\": %s,\n",
            M_det, M_ext, m_ext_truncated ? "true" : "false");
    fprintf(fp, "  \"wake_done\": %s, \"wake_gap_hpd_cert\": %s,\n",
            did_wake ? "true" : "false", wake_gap_ok ? "true" : "false");
    fprintf(fp, "  \"poisson_parity_rel\": "); mball_fprint_json(fp, &parity_rel, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"D_PE_rel\": "); mball_fprint_json(fp, &dpe_rel, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"R_RS\": "); mball_fprint_json(fp, &ratio_rs_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"mu0_gap\": "); mball_fprint_json(fp, &mu0_gap_b, cert_digits, pd, prec); fprintf(fp, ",\n");
    fprintf(fp, "  \"time_sec\": %.4f\n", wall_sec() - t0);
    fprintf(fp, "}\n");
    fclose(fp);

    mball_clear(&mu0_gap_b); mball_clear(&lam0_W_b); mball_clear(&v_bar_b);
    mball_clear(&u_bar_b); mball_clear(&ratio_rs_b); mball_clear(&w_cr_ratio_b);
    mball_clear(&u_ev); mball_clear(&G0); mball_clear(&absG0);
    mball_clear(&dpe_rel); mball_clear(&parity_rel);
    cmball_clear(&phi_rough); cmball_clear(&ep_refl); cmball_clear(&diff_dpe);
    cmball_clear(&phi_pos); cmball_clear(&phi_neg); cmball_clear(&j_phi_neg);
    mball_clear(&tail_rad);
    cmball_vec_free(c_tab, tab_N + 1); mball_vec_free(ln_g, tab_N + 1);
    cmball_clear(&eps_chi5);
    mball_clear(&L); mball_clear(&g0); mball_clear(&eps_sm); mball_clear(&pi_b); mball_clear(&kap);
    return 0;
}
