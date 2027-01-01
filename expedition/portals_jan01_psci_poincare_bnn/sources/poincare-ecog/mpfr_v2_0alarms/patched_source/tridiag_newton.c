#define _POSIX_C_SOURCE 200809L
#include "tridiag_newton.h"

#include <math.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Utility & Precision Helpers
 * ========================================================================= */

mpfr_prec_t tn_digits_to_prec(int digits, int guard_bits) {
    if (digits < 16) digits = 16;
    if (guard_bits < 0) guard_bits = 0;
    /* log2(10) = 3.32192809488736234787... */
    double bits = ceil((double)digits * 3.32192809488736234787) + (double)guard_bits;
    mpfr_prec_t p = (mpfr_prec_t)bits;
    if (p < MPFR_PREC_MIN) p = MPFR_PREC_MIN;
    return p;
}

mpfr_t *tn_vec_alloc(size_t n, mpfr_prec_t prec) {
    if (n == 0) return NULL;
    mpfr_t *v = (mpfr_t *)calloc(n, sizeof(mpfr_t));
    if (!v) return NULL;
    for (size_t i = 0; i < n; ++i) {
        mpfr_init2(v[i], prec);
        mpfr_set_zero(v[i], 1);
    }
    return v;
}

void tn_vec_free(mpfr_t *v, size_t n) {
    if (!v) return;
    for (size_t i = 0; i < n; ++i) {
        mpfr_clear(v[i]);
    }
    free(v);
}

void tn_free_string(char *s) {
    free(s);
}

void tn_free_strings(char **arr, size_t n) {
    if (!arr) return;
    for (size_t i = 0; i < n; ++i) {
        free(arr[i]);
    }
    free(arr);
}

static void tn_vec_l2_sq(size_t n, const mpfr_t *v, mpfr_t out, mpfr_prec_t prec) {
    mpfr_t tmp;
    mpfr_init2(tmp, prec);
    mpfr_set_zero(out, 1);
    for (size_t i = 0; i < n; ++i) {
        mpfr_mul(tmp, v[i], v[i], MPFR_RNDN);
        mpfr_add(out, out, tmp, MPFR_RNDN);
    }
    mpfr_clear(tmp);
}

/* =========================================================================
 * O(N) Tridiagonal Linear Solver with Partial Pivoting (LAPACK gtsv style)
 * ========================================================================= */

tn_status_t tn_tridiag_solve(
    size_t n,
    const mpfr_t *sub,
    const mpfr_t *diag,
    const mpfr_t *sup,
    const mpfr_t *rhs,
    mpfr_t *x,
    mpfr_prec_t prec
) {
    if (n == 0 || !diag || !rhs || !x) return TN_ERR_INVALID_ARG;
    if (n == 1) {
        if (mpfr_zero_p(diag[0])) return TN_ERR_SINGULAR;
        mpfr_div(x[0], rhs[0], diag[0], MPFR_RNDN);
        return TN_OK;
    }
    if (!sub || !sup) return TN_ERR_INVALID_ARG;

    mpfr_t *d   = tn_vec_alloc(n, prec);
    mpfr_t *du  = tn_vec_alloc(n, prec);
    mpfr_t *du2 = tn_vec_alloc(n, prec);
    mpfr_t *b   = tn_vec_alloc(n, prec);
    if (!d || !du || !du2 || !b) {
        tn_vec_free(d, n);
        tn_vec_free(du, n);
        tn_vec_free(du2, n);
        tn_vec_free(b, n);
        return TN_ERR_ALLOC;
    }

    for (size_t i = 0; i < n; ++i) {
        mpfr_set(d[i], diag[i], MPFR_RNDN);
        mpfr_set(b[i], rhs[i], MPFR_RNDN);
        if (i + 1 < n) mpfr_set(du[i], sup[i], MPFR_RNDN);
        else mpfr_set_zero(du[i], 1);
        mpfr_set_zero(du2[i], 1);
    }

    mpfr_t mult, tmp, a1, a2, old_d, old_du, old_du2;
    mpfr_inits2(prec, mult, tmp, a1, a2, old_d, old_du, old_du2, (mpfr_ptr)0);

    tn_status_t status = TN_OK;

    /* Forward elimination with partial pivoting */
    for (size_t i = 0; i + 1 < n; ++i) {
        mpfr_abs(a1, d[i], MPFR_RNDN);
        mpfr_abs(a2, sub[i + 1], MPFR_RNDN);

        if (mpfr_zero_p(a1) && mpfr_zero_p(a2)) {
            status = TN_ERR_SINGULAR;
            goto cleanup;
        }

        if (mpfr_cmp(a1, a2) >= 0) {
            if (mpfr_zero_p(sub[i + 1])) continue;
            mpfr_div(mult, sub[i + 1], d[i], MPFR_RNDN);
            mpfr_mul(tmp, mult, du[i], MPFR_RNDN);
            mpfr_sub(d[i + 1], d[i + 1], tmp, MPFR_RNDN);
            if (i + 2 < n && !mpfr_zero_p(du2[i])) {
                mpfr_mul(tmp, mult, du2[i], MPFR_RNDN);
                mpfr_sub(du[i + 1], du[i + 1], tmp, MPFR_RNDN);
            }
            mpfr_mul(tmp, mult, b[i], MPFR_RNDN);
            mpfr_sub(b[i + 1], b[i + 1], tmp, MPFR_RNDN);
        } else {
            mpfr_set(old_d, d[i], MPFR_RNDN);
            mpfr_set(old_du, du[i], MPFR_RNDN);
            mpfr_set(old_du2, du2[i], MPFR_RNDN);

            mpfr_set(d[i], sub[i + 1], MPFR_RNDN);
            mpfr_set(du[i], d[i + 1], MPFR_RNDN);
            if (i + 2 < n) {
                mpfr_set(du2[i], du[i + 1], MPFR_RNDN);
            } else {
                mpfr_set_zero(du2[i], 1);
            }

            mpfr_swap(b[i], b[i + 1]);

            mpfr_div(mult, old_d, d[i], MPFR_RNDN);
            mpfr_mul(tmp, mult, du[i], MPFR_RNDN);
            mpfr_sub(d[i + 1], old_du, tmp, MPFR_RNDN);
            if (i + 2 < n) {
                mpfr_mul(tmp, mult, du2[i], MPFR_RNDN);
                mpfr_sub(du[i + 1], old_du2, tmp, MPFR_RNDN);
            }
            mpfr_mul(tmp, mult, b[i], MPFR_RNDN);
            mpfr_sub(b[i + 1], b[i + 1], tmp, MPFR_RNDN);
        }
    }

    if (mpfr_zero_p(d[n - 1])) {
        status = TN_ERR_SINGULAR;
        goto cleanup;
    }

    /* Back substitution */
    mpfr_div(x[n - 1], b[n - 1], d[n - 1], MPFR_RNDN);
    if (n >= 2) {
        if (mpfr_zero_p(d[n - 2])) { status = TN_ERR_SINGULAR; goto cleanup; }
        mpfr_mul(tmp, du[n - 2], x[n - 1], MPFR_RNDN);
        mpfr_sub(tmp, b[n - 2], tmp, MPFR_RNDN);
        mpfr_div(x[n - 2], tmp, d[n - 2], MPFR_RNDN);
    }
    if (n >= 3) {
        for (size_t k = n - 2; k-- > 0; ) {
            if (mpfr_zero_p(d[k])) { status = TN_ERR_SINGULAR; goto cleanup; }
            mpfr_mul(tmp, du[k], x[k + 1], MPFR_RNDN);
            mpfr_sub(a1, b[k], tmp, MPFR_RNDN);
            if (!mpfr_zero_p(du2[k])) {
                mpfr_mul(tmp, du2[k], x[k + 2], MPFR_RNDN);
                mpfr_sub(a1, a1, tmp, MPFR_RNDN);
            }
            mpfr_div(x[k], a1, d[k], MPFR_RNDN);
        }
    }

cleanup:
    mpfr_clears(mult, tmp, a1, a2, old_d, old_du, old_du2, (mpfr_ptr)0);
    tn_vec_free(d, n);
    tn_vec_free(du, n);
    tn_vec_free(du2, n);
    tn_vec_free(b, n);
    return status;
}

/* =========================================================================
 * O(N) Periodic / Cyclic Tridiagonal Solver (Sherman-Morrison)
 * ========================================================================= */

tn_status_t tn_tridiag_solve_periodic(
    size_t n,
    const mpfr_t *sub,
    const mpfr_t *diag,
    const mpfr_t *sup,
    const mpfr_t *rhs,
    mpfr_t *x,
    mpfr_prec_t prec
) {
    if (n == 0 || !sub || !diag || !sup || !rhs || !x) return TN_ERR_INVALID_ARG;
    if (n == 1) {
        mpfr_t s;
        mpfr_init2(s, prec);
        mpfr_add(s, diag[0], sub[0], MPFR_RNDN);
        mpfr_add(s, s, sup[0], MPFR_RNDN);
        if (mpfr_zero_p(s)) { mpfr_clear(s); return TN_ERR_SINGULAR; }
        mpfr_div(x[0], rhs[0], s, MPFR_RNDN);
        mpfr_clear(s);
        return TN_OK;
    }
    if (n == 2) {
        mpfr_t a01, a10, det, t1, t2;
        mpfr_inits2(prec, a01, a10, det, t1, t2, (mpfr_ptr)0);
        mpfr_add(a01, sup[0], sub[0], MPFR_RNDN);
        mpfr_add(a10, sub[1], sup[1], MPFR_RNDN);
        mpfr_mul(t1, diag[0], diag[1], MPFR_RNDN);
        mpfr_mul(t2, a01, a10, MPFR_RNDN);
        mpfr_sub(det, t1, t2, MPFR_RNDN);
        if (mpfr_zero_p(det)) {
            mpfr_clears(a01, a10, det, t1, t2, (mpfr_ptr)0);
            return TN_ERR_SINGULAR;
        }
        mpfr_mul(t1, diag[1], rhs[0], MPFR_RNDN);
        mpfr_mul(t2, a01, rhs[1], MPFR_RNDN);
        mpfr_sub(t1, t1, t2, MPFR_RNDN);
        mpfr_div(x[0], t1, det, MPFR_RNDN);

        mpfr_mul(t1, diag[0], rhs[1], MPFR_RNDN);
        mpfr_mul(t2, a10, rhs[0], MPFR_RNDN);
        mpfr_sub(t1, t1, t2, MPFR_RNDN);
        mpfr_div(x[1], t1, det, MPFR_RNDN);

        mpfr_clears(a01, a10, det, t1, t2, (mpfr_ptr)0);
        return TN_OK;
    }

    if (mpfr_zero_p(sub[0]) && mpfr_zero_p(sup[n - 1])) {
        return tn_tridiag_solve(n, sub, diag, sup, rhs, x, prec);
    }

    mpfr_t *d_mod = tn_vec_alloc(n, prec);
    mpfr_t *u     = tn_vec_alloc(n, prec);
    mpfr_t *y     = tn_vec_alloc(n, prec);
    mpfr_t *z     = tn_vec_alloc(n, prec);
    if (!d_mod || !u || !y || !z) {
        tn_vec_free(d_mod, n);
        tn_vec_free(u, n);
        tn_vec_free(y, n);
        tn_vec_free(z, n);
        return TN_ERR_ALLOC;
    }

    mpfr_t gamma, tmp, vy, vz, fact;
    mpfr_inits2(prec, gamma, tmp, vy, vz, fact, (mpfr_ptr)0);

    for (size_t i = 0; i < n; ++i) mpfr_set(d_mod[i], diag[i], MPFR_RNDN);

    if (mpfr_zero_p(diag[0])) {
        mpfr_set_si(gamma, 1, MPFR_RNDN);
    } else {
        mpfr_neg(gamma, diag[0], MPFR_RNDN);
    }

    mpfr_sub(d_mod[0], diag[0], gamma, MPFR_RNDN);
    mpfr_mul(tmp, sub[0], sup[n - 1], MPFR_RNDN);
    mpfr_div(tmp, tmp, gamma, MPFR_RNDN);
    mpfr_sub(d_mod[n - 1], diag[n - 1], tmp, MPFR_RNDN);

    mpfr_set(u[0], gamma, MPFR_RNDN);
    mpfr_set(u[n - 1], sup[n - 1], MPFR_RNDN);

    tn_status_t st = tn_tridiag_solve(n, sub, d_mod, sup, rhs, y, prec);
    if (st == TN_OK) {
        st = tn_tridiag_solve(n, sub, d_mod, sup, u, z, prec);
    }
    if (st == TN_OK) {
        mpfr_div(tmp, sub[0], gamma, MPFR_RNDN);
        mpfr_mul(vy, tmp, y[n - 1], MPFR_RNDN);
        mpfr_add(vy, vy, y[0], MPFR_RNDN);

        mpfr_mul(vz, tmp, z[n - 1], MPFR_RNDN);
        mpfr_add(vz, vz, z[0], MPFR_RNDN);
        mpfr_add_ui(vz, vz, 1, MPFR_RNDN);

        if (mpfr_zero_p(vz)) {
            st = TN_ERR_SINGULAR;
        } else {
            mpfr_div(fact, vy, vz, MPFR_RNDN);
            for (size_t i = 0; i < n; ++i) {
                mpfr_mul(tmp, fact, z[i], MPFR_RNDN);
                mpfr_sub(x[i], y[i], tmp, MPFR_RNDN);
            }
        }
    }

    mpfr_clears(gamma, tmp, vy, vz, fact, (mpfr_ptr)0);
    tn_vec_free(d_mod, n);
    tn_vec_free(u, n);
    tn_vec_free(y, n);
    tn_vec_free(z, n);
    return st;
}

/* =========================================================================
 * Hardened 130+ Digit Sturm-Newton Symmetric Tridiagonal Eigensolver
 * ========================================================================= */

static size_t sturm_count_lt(
    size_t n,
    const mpfr_t *diag,
    const mpfr_t *e2,
    const mpfr_t lambda,
    mpfr_prec_t prec
) {
    mpfr_t q, tmp, tiny;
    mpfr_inits2(prec, q, tmp, tiny, (mpfr_ptr)0);
    mpfr_set_ui_2exp(tiny, 1, -(long)(prec * 2), MPFR_RNDN);

    size_t count = 0;
    mpfr_sub(q, diag[0], lambda, MPFR_RNDN);
    if (mpfr_sgn(q) < 0) count++;

    for (size_t i = 1; i < n; ++i) {
        if (mpfr_zero_p(e2[i - 1])) {
            mpfr_sub(q, diag[i], lambda, MPFR_RNDN);
        } else {
            if (mpfr_zero_p(q)) {
                mpfr_neg(q, tiny, MPFR_RNDN);
            }
            mpfr_div(tmp, e2[i - 1], q, MPFR_RNDN);
            mpfr_sub(q, diag[i], lambda, MPFR_RNDN);
            mpfr_sub(q, q, tmp, MPFR_RNDN);
        }
        if (mpfr_sgn(q) < 0) count++;
    }

    mpfr_clears(q, tmp, tiny, (mpfr_ptr)0);
    return count;
}

static int sturm_newton_ratio(
    size_t n,
    const mpfr_t *diag,
    const mpfr_t *e2,
    const mpfr_t lambda,
    mpfr_t out_ratio,
    mpfr_prec_t prec
) {
    mpfr_t pm2, pm1, pk, dpm2, dpm1, dpk, diff, t1, t2;
    mpfr_inits2(prec, pm2, pm1, pk, dpm2, dpm1, dpk, diff, t1, t2, (mpfr_ptr)0);

    mpfr_set_ui(pm2, 1, MPFR_RNDN);
    mpfr_set_zero(dpm2, 1);

    mpfr_sub(pm1, diag[0], lambda, MPFR_RNDN);
    mpfr_set_si(dpm1, -1, MPFR_RNDN);

    for (size_t k = 2; k <= n; ++k) {
        mpfr_sub(diff, diag[k - 1], lambda, MPFR_RNDN);

        mpfr_mul(t1, diff, pm1, MPFR_RNDN);
        mpfr_mul(t2, e2[k - 2], pm2, MPFR_RNDN);
        mpfr_sub(pk, t1, t2, MPFR_RNDN);

        mpfr_mul(t1, diff, dpm1, MPFR_RNDN);
        mpfr_sub(t1, t1, pm1, MPFR_RNDN);
        mpfr_mul(t2, e2[k - 2], dpm2, MPFR_RNDN);
        mpfr_sub(dpk, t1, t2, MPFR_RNDN);

        /* Exact power-of-2 rescaling to prevent exponent overflow/underflow */
        if (!mpfr_zero_p(pk) && mpfr_number_p(pk)) {
            mpfr_exp_t e = mpfr_get_exp(pk);
            if (e > 200 || e < -200) {
                mpfr_mul_2si(pk, pk, -e, MPFR_RNDN);
                mpfr_mul_2si(pm1, pm1, -e, MPFR_RNDN);
                mpfr_mul_2si(dpk, dpk, -e, MPFR_RNDN);
                mpfr_mul_2si(dpm1, dpm1, -e, MPFR_RNDN);
            }
        }

        mpfr_set(pm2, pm1, MPFR_RNDN);
        mpfr_set(pm1, pk, MPFR_RNDN);
        mpfr_set(dpm2, dpm1, MPFR_RNDN);
        mpfr_set(dpm1, dpk, MPFR_RNDN);
    }

    int ok = 1;
    if (mpfr_zero_p(dpm1) || !mpfr_number_p(dpm1) || !mpfr_number_p(pm1)) {
        ok = 0;
    } else {
        mpfr_div(out_ratio, pm1, dpm1, MPFR_RNDN);
        if (!mpfr_number_p(out_ratio)) ok = 0;
    }

    mpfr_clears(pm2, pm1, pk, dpm2, dpm1, dpk, diff, t1, t2, (mpfr_ptr)0);
    return ok;
}

tn_status_t tn_sym_tridiag_eigvals(
    size_t n,
    const mpfr_t *diag,
    const mpfr_t *offdiag,
    size_t k_start,
    size_t k_end,
    mpfr_t *eigvals,
    int digits,
    int guard_bits
) {
    if (n == 0 || !diag || !eigvals || k_start > k_end || k_end >= n) return TN_ERR_INVALID_ARG;
    if (n > 1 && !offdiag) return TN_ERR_INVALID_ARG;

    mpfr_prec_t prec = tn_digits_to_prec(digits, guard_bits + 32);
    if (n == 1) {
        mpfr_set(eigvals[0], diag[0], MPFR_RNDN);
        return TN_OK;
    }

    mpfr_t *e2 = tn_vec_alloc(n - 1, prec);
    if (!e2) return TN_ERR_ALLOC;
    for (size_t i = 0; i + 1 < n; ++i) {
        mpfr_mul(e2[i], offdiag[i], offdiag[i], MPFR_RNDN);
    }

    mpfr_t g_lo, g_hi, rad, lo_i, hi_i, lo, hi, mid, ratio, cand, tol, width, tmp;
    mpfr_inits2(prec, g_lo, g_hi, rad, lo_i, hi_i, lo, hi, mid, ratio, cand, tol, width, tmp, (mpfr_ptr)0);

    for (size_t i = 0; i < n; ++i) {
        mpfr_set_zero(rad, 1);
        if (i > 0) {
            mpfr_abs(tmp, offdiag[i - 1], MPFR_RNDN);
            mpfr_add(rad, rad, tmp, MPFR_RNDN);
        }
        if (i + 1 < n) {
            mpfr_abs(tmp, offdiag[i], MPFR_RNDN);
            mpfr_add(rad, rad, tmp, MPFR_RNDN);
        }
        mpfr_sub(lo_i, diag[i], rad, MPFR_RNDN);
        mpfr_add(hi_i, diag[i], rad, MPFR_RNDN);
        if (i == 0 || mpfr_cmp(lo_i, g_lo) < 0) mpfr_set(g_lo, lo_i, MPFR_RNDN);
        if (i == 0 || mpfr_cmp(hi_i, g_hi) > 0) mpfr_set(g_hi, hi_i, MPFR_RNDN);
    }

    /* Pad global Gershgorin bounds generously in binary arithmetic */
    mpfr_sub(width, g_hi, g_lo, MPFR_RNDN);
    mpfr_mul_2si(tmp, width, -6, MPFR_RNDN); /* width / 64 */
    mpfr_add_ui(tmp, tmp, 1, MPFR_RNDN);
    mpfr_sub(g_lo, g_lo, tmp, MPFR_RNDN);
    mpfr_add(g_hi, g_hi, tmp, MPFR_RNDN);

    /* Pure binary tolerance: tol = 2^-(prec - 16) (zero float64 underflow floor) */
    mpfr_set_ui_2exp(tol, 1, -(long)(prec - 16), MPFR_RNDN);

    /* Dynamic bisection cap scaled to working binary precision */
    int max_bisect = (int)prec + 128;
    tn_status_t st = TN_OK;

    for (size_t k = k_start; k <= k_end; ++k) {
        if (k > k_start && sturm_count_lt(n, diag, e2, eigvals[k - 1 - k_start], prec) <= k) {
            mpfr_set(lo, eigvals[k - 1 - k_start], MPFR_RNDN);
        } else {
            mpfr_set(lo, g_lo, MPFR_RNDN);
        }
        mpfr_set(hi, g_hi, MPFR_RNDN);
        mpfr_add(mid, lo, hi, MPFR_RNDN);
        mpfr_mul_2si(mid, mid, -1, MPFR_RNDN);

        int converged = 0;
        for (int b = 0; b < max_bisect; ++b) {
            mpfr_add(mid, lo, hi, MPFR_RNDN);
            mpfr_mul_2si(mid, mid, -1, MPFR_RNDN);

            size_t cnt_lo = sturm_count_lt(n, diag, e2, lo, prec);
            size_t cnt_hi = sturm_count_lt(n, diag, e2, hi, prec);
            size_t cnt_mid = sturm_count_lt(n, diag, e2, mid, prec);

            if (cnt_mid <= k) mpfr_set(lo, mid, MPFR_RNDN);
            else mpfr_set(hi, mid, MPFR_RNDN);

            mpfr_sub(width, hi, lo, MPFR_RNDN);
            mpfr_abs(tmp, mid, MPFR_RNDN);
            mpfr_add_ui(tmp, tmp, 1, MPFR_RNDN);
            mpfr_mul(tmp, tmp, tol, MPFR_RNDN);
            if (mpfr_cmp(width, tmp) <= 0) {
                converged = 1;
                break;
            }

            /* Once bracket isolates strictly ONE simple eigenvalue, polish via safeguarded Newton */
            if (cnt_lo == k && cnt_hi == k + 1 && b >= 6) {
                mpfr_add(mid, lo, hi, MPFR_RNDN);
                mpfr_mul_2si(mid, mid, -1, MPFR_RNDN);
                for (int nw = 0; nw < 64; ++nw) {
                    if (sturm_newton_ratio(n, diag, e2, mid, ratio, prec)) {
                        mpfr_sub(cand, mid, ratio, MPFR_RNDN);
                        if (mpfr_cmp(cand, lo) > 0 && mpfr_cmp(cand, hi) < 0) {
                            size_t cc = sturm_count_lt(n, diag, e2, cand, prec);
                            if (cc <= k) mpfr_set(lo, cand, MPFR_RNDN);
                            else mpfr_set(hi, cand, MPFR_RNDN);

                            mpfr_abs(width, ratio, MPFR_RNDN);
                            mpfr_abs(tmp, cand, MPFR_RNDN);
                            mpfr_add_ui(tmp, tmp, 1, MPFR_RNDN);
                            mpfr_mul(tmp, tmp, tol, MPFR_RNDN);
                            mpfr_set(mid, cand, MPFR_RNDN);
                            if (mpfr_cmp(width, tmp) <= 0) {
                                converged = 1;
                                goto converged_eig;
                            }
                            continue;
                        }
                    }
                    mpfr_add(mid, lo, hi, MPFR_RNDN);
                    mpfr_mul_2si(mid, mid, -1, MPFR_RNDN);
                    size_t cc = sturm_count_lt(n, diag, e2, mid, prec);
                    if (cc <= k) mpfr_set(lo, mid, MPFR_RNDN);
                    else mpfr_set(hi, mid, MPFR_RNDN);

                    mpfr_sub(width, hi, lo, MPFR_RNDN);
                    mpfr_abs(tmp, mid, MPFR_RNDN);
                    mpfr_add_ui(tmp, tmp, 1, MPFR_RNDN);
                    mpfr_mul(tmp, tmp, tol, MPFR_RNDN);
                    if (mpfr_cmp(width, tmp) <= 0) {
                        converged = 1;
                        goto converged_eig;
                    }
                }
            }
        }
    converged_eig:
        if (!converged) {
            /* Final midpoint check: still store tightest bracket midpoint, flag status */
            mpfr_add(mid, lo, hi, MPFR_RNDN);
            mpfr_mul_2si(mid, mid, -1, MPFR_RNDN);
            st = TN_ERR_NO_CONVERGENCE;
        }
        mpfr_set(eigvals[k - k_start], mid, MPFR_RNDN);
    }

    mpfr_clears(g_lo, g_hi, rad, lo_i, hi_i, lo, hi, mid, ratio, cand, tol, width, tmp, (mpfr_ptr)0);
    tn_vec_free(e2, n - 1);
    return st;
}

/* Scale-adaptive shifted inverse iteration for eigenvector of symmetric tridiagonal T */
tn_status_t tn_sym_tridiag_eigvec(
    size_t n,
    const mpfr_t *diag,
    const mpfr_t *offdiag,
    const mpfr_t lambda,
    mpfr_t *vec,
    mpfr_prec_t prec
) {
    if (n == 0 || !diag || !vec) return TN_ERR_INVALID_ARG;
    if (n == 1) { mpfr_set_ui(vec[0], 1, MPFR_RNDN); return TN_OK; }
    if (!offdiag) return TN_ERR_INVALID_ARG;

    mpfr_t *sub = tn_vec_alloc(n, prec);
    mpfr_t *d   = tn_vec_alloc(n, prec);
    mpfr_t *sup = tn_vec_alloc(n, prec);
    mpfr_t *rhs = tn_vec_alloc(n, prec);
    if (!sub || !d || !sup || !rhs) {
        tn_vec_free(sub, n);
        tn_vec_free(d, n);
        tn_vec_free(sup, n);
        tn_vec_free(rhs, n);
        return TN_ERR_ALLOC;
    }

    mpfr_t scale, row_sum, eps, res_tol, res_sq, norm, acc, tmp;
    mpfr_inits2(prec, scale, row_sum, eps, res_tol, res_sq, norm, acc, tmp, (mpfr_ptr)0);

    /* Compute matrix infinity-norm scale S = max(1, max_i (|diag[i]| + |off_{i-1}| + |off_i|)) */
    mpfr_set_ui(scale, 1, MPFR_RNDN);
    for (size_t i = 0; i < n; ++i) {
        mpfr_abs(row_sum, diag[i], MPFR_RNDN);
        if (i > 0) {
            mpfr_abs(tmp, offdiag[i - 1], MPFR_RNDN);
            mpfr_add(row_sum, row_sum, tmp, MPFR_RNDN);
        }
        if (i + 1 < n) {
            mpfr_abs(tmp, offdiag[i], MPFR_RNDN);
            mpfr_add(row_sum, row_sum, tmp, MPFR_RNDN);
        }
        if (mpfr_cmp(row_sum, scale) > 0) mpfr_set(scale, row_sum, MPFR_RNDN);
    }

    /* Scale-adaptive shift perturbation: eps = S * 2^-(prec - 16) */
    mpfr_mul_2si(eps, scale, -(long)(prec - 16), MPFR_RNDN);
    mpfr_mul_2si(res_tol, scale, -(long)(prec - 32), MPFR_RNDN);

    for (size_t i = 0; i < n; ++i) {
        mpfr_sub(d[i], diag[i], lambda, MPFR_RNDN);
        mpfr_add(d[i], d[i], eps, MPFR_RNDN);
        if (i > 0) mpfr_set(sub[i], offdiag[i - 1], MPFR_RNDN);
        if (i + 1 < n) mpfr_set(sup[i], offdiag[i], MPFR_RNDN);
        /* Deterministic non-orthogonal starting vector */
        mpfr_set_d(rhs[i], 1.0 + 0.1 * sin((double)(i + 1) * 1.234567890123), MPFR_RNDN);
    }

    tn_status_t st = TN_OK;
    for (int it = 0; it < 4; ++it) {
        st = tn_tridiag_solve(n, sub, d, sup, rhs, vec, prec);
        if (st != TN_OK) break;
        tn_vec_l2_sq(n, vec, norm, prec);
        mpfr_sqrt(norm, norm, MPFR_RNDN);
        if (mpfr_zero_p(norm)) { st = TN_ERR_SINGULAR; break; }
        for (size_t i = 0; i < n; ++i) {
            mpfr_div(vec[i], vec[i], norm, MPFR_RNDN);
            mpfr_set(rhs[i], vec[i], MPFR_RNDN);
        }
        /* Early exit once ||T v - lambda v||_2 <= S * 2^-(prec - 32) */
        mpfr_set_zero(res_sq, 1);
        for (size_t i = 0; i < n; ++i) {
            mpfr_sub(tmp, diag[i], lambda, MPFR_RNDN);
            mpfr_mul(acc, tmp, vec[i], MPFR_RNDN);
            if (i > 0) {
                mpfr_fma(acc, offdiag[i - 1], vec[i - 1], acc, MPFR_RNDN);
            }
            if (i + 1 < n) {
                mpfr_fma(acc, offdiag[i], vec[i + 1], acc, MPFR_RNDN);
            }
            mpfr_fma(res_sq, acc, acc, res_sq, MPFR_RNDN);
        }
        mpfr_sqrt(res_sq, res_sq, MPFR_RNDN);
        if (mpfr_cmp(res_sq, res_tol) <= 0) break;
    }

    mpfr_clears(scale, row_sum, eps, res_tol, res_sq, norm, acc, tmp, (mpfr_ptr)0);
    tn_vec_free(sub, n);
    tn_vec_free(d, n);
    tn_vec_free(sup, n);
    tn_vec_free(rhs, n);
    return st;
}

/* =========================================================================
 * Exact Even & Odd Slepian / Prolate Tridiagonal Builders
 * ========================================================================= */

static tn_status_t tn_build_slepian_parity(
    size_t n,
    int parity, /* 0 = even (m = 2k), 1 = odd (m = 2k+1) */
    const mpfr_t c_band,
    mpfr_t *diag,
    mpfr_t *offdiag,
    mpfr_prec_t prec
) {
    if (n == 0 || !diag || (n > 1 && !offdiag)) return TN_ERR_INVALID_ARG;
    mpfr_t c2, m_val, mp_val, mn_val, a_prev2, a_cur2, a_next2, num, den, t1, t2;
    mpfr_inits2(prec, c2, m_val, mp_val, mn_val, a_prev2, a_cur2, a_next2, num, den, t1, t2, (mpfr_ptr)0);
    mpfr_mul(c2, c_band, c_band, MPFR_RNDN);

    for (size_t k = 0; k < n; ++k) {
        unsigned long m = (unsigned long)(2 * k + (size_t)(parity ? 1 : 0));
        mpfr_set_ui(m_val, m, MPFR_RNDN);

        /* a_m^2 = (m+1)^2 / ((2m+1)(2m+3)) */
        mpfr_add_ui(num, m_val, 1, MPFR_RNDN);
        mpfr_mul(num, num, num, MPFR_RNDN);
        mpfr_mul_2si(t1, m_val, 1, MPFR_RNDN);
        mpfr_add_ui(t2, t1, 1, MPFR_RNDN);
        mpfr_add_ui(t1, t1, 3, MPFR_RNDN);
        mpfr_mul(den, t1, t2, MPFR_RNDN);
        mpfr_div(a_cur2, num, den, MPFR_RNDN);

        if (m == 0) {
            mpfr_set_zero(a_prev2, 1);
        } else {
            mpfr_sub_ui(mp_val, m_val, 1, MPFR_RNDN);
            mpfr_add_ui(num, mp_val, 1, MPFR_RNDN);
            mpfr_mul(num, num, num, MPFR_RNDN);
            mpfr_mul_2si(t1, mp_val, 1, MPFR_RNDN);
            mpfr_add_ui(t2, t1, 1, MPFR_RNDN);
            mpfr_add_ui(t1, t1, 3, MPFR_RNDN);
            mpfr_mul(den, t1, t2, MPFR_RNDN);
            mpfr_div(a_prev2, num, den, MPFR_RNDN);
        }

        mpfr_add(t1, a_cur2, a_prev2, MPFR_RNDN);
        mpfr_mul(t1, t1, c2, MPFR_RNDN);
        mpfr_add_ui(t2, m_val, 1, MPFR_RNDN);
        mpfr_mul(t2, t2, m_val, MPFR_RNDN);
        mpfr_add(diag[k], t1, t2, MPFR_RNDN);

        if (k + 1 < n) {
            mpfr_add_ui(mn_val, m_val, 1, MPFR_RNDN);
            mpfr_add_ui(num, mn_val, 1, MPFR_RNDN);
            mpfr_mul(num, num, num, MPFR_RNDN);
            mpfr_mul_2si(t1, mn_val, 1, MPFR_RNDN);
            mpfr_add_ui(t2, t1, 1, MPFR_RNDN);
            mpfr_add_ui(t1, t1, 3, MPFR_RNDN);
            mpfr_mul(den, t1, t2, MPFR_RNDN);
            mpfr_div(a_next2, num, den, MPFR_RNDN);

            mpfr_mul(t1, a_cur2, a_next2, MPFR_RNDN);
            mpfr_sqrt(t1, t1, MPFR_RNDN);
            mpfr_mul(offdiag[k], c2, t1, MPFR_RNDN);
        }
    }

    mpfr_clears(c2, m_val, mp_val, mn_val, a_prev2, a_cur2, a_next2, num, den, t1, t2, (mpfr_ptr)0);
    return TN_OK;
}

tn_status_t tn_build_slepian_even(
    size_t n,
    const mpfr_t c_band,
    mpfr_t *diag,
    mpfr_t *offdiag,
    mpfr_prec_t prec
) {
    return tn_build_slepian_parity(n, 0, c_band, diag, offdiag, prec);
}

tn_status_t tn_build_slepian_odd(
    size_t n,
    const mpfr_t c_band,
    mpfr_t *diag,
    mpfr_t *offdiag,
    mpfr_prec_t prec
) {
    return tn_build_slepian_parity(n, 1, c_band, diag, offdiag, prec);
}
