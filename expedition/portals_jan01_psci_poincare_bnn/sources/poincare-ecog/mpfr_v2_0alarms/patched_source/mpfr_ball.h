#ifndef MPFR_BALL_H
#define MPFR_BALL_H

/*
 * Header-Only Outward-Rounded MPFR Interval / Ball Arithmetic (C99 + MPFR)
 * ========================================================================
 * Every real ball is represented as a rigorously enclosing closed interval:
 *   x in [b->lo, b->hi], with lo ALWAYS rounded DOWN (MPFR_RNDD)
 *   and hi ALWAYS rounded UP (MPFR_RNDU).
 *
 * Guarantees:
 *   - 100% aliasing-safe: every operation writes to local rlo/rhi before out.
 *   - Domain/zero-division/NaN/Inf propagate [-Inf, +Inf] with status flags.
 *   - Exact decimal parsing via dual RNDD/RNDU mpfr_set_str (zero input loss).
 *   - Exact JSON serialization using MPFR %.*RDe / %.*RUe rounding modifiers.
 */

#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <mpfr.h>

#define MBALL_OK          0
#define MBALL_DOMAIN_ERR  1
#define MBALL_ZERO_DIV    2
#define MBALL_NAN_INF     4

typedef struct {
    mpfr_t lo;
    mpfr_t hi;
} mball_t;

typedef struct {
    mball_t re;
    mball_t im;
} cmball_t;

/* =========================================================================
 * Allocation, Initialization, & Validity
 * ========================================================================= */

static inline void mball_init2(mball_t *b, mpfr_prec_t prec) {
    mpfr_init2(b->lo, prec);
    mpfr_init2(b->hi, prec);
    mpfr_set_zero(b->lo, 1);
    mpfr_set_zero(b->hi, 1);
}

static inline void mball_clear(mball_t *b) {
    mpfr_clear(b->lo);
    mpfr_clear(b->hi);
}

static inline void cmball_init2(cmball_t *z, mpfr_prec_t prec) {
    mball_init2(&z->re, prec);
    mball_init2(&z->im, prec);
}

static inline void cmball_clear(cmball_t *z) {
    mball_clear(&z->re);
    mball_clear(&z->im);
}

static inline mball_t *mball_vec_alloc(size_t n, mpfr_prec_t prec) {
    if (n == 0) return NULL;
    mball_t *v = (mball_t *)malloc(n * sizeof(mball_t));
    if (!v) return NULL;
    for (size_t i = 0; i < n; ++i) mball_init2(&v[i], prec);
    return v;
}

static inline void mball_vec_free(mball_t *v, size_t n) {
    if (!v) return;
    for (size_t i = 0; i < n; ++i) mball_clear(&v[i]);
    free(v);
}

static inline cmball_t *cmball_vec_alloc(size_t n, mpfr_prec_t prec) {
    if (n == 0) return NULL;
    cmball_t *v = (cmball_t *)malloc(n * sizeof(cmball_t));
    if (!v) return NULL;
    for (size_t i = 0; i < n; ++i) cmball_init2(&v[i], prec);
    return v;
}

static inline void cmball_vec_free(cmball_t *v, size_t n) {
    if (!v) return;
    for (size_t i = 0; i < n; ++i) cmball_clear(&v[i]);
    free(v);
}

static inline void mball_set_entire(mball_t *out) {
    mpfr_set_inf(out->lo, -1);
    mpfr_set_inf(out->hi, +1);
}

static inline void cmball_set_entire(cmball_t *out) {
    mball_set_entire(&out->re);
    mball_set_entire(&out->im);
}

static inline int mball_is_valid(const mball_t *b) {
    return mpfr_number_p(b->lo) && mpfr_number_p(b->hi) && mpfr_cmp(b->lo, b->hi) <= 0;
}

static inline int cmball_is_valid(const cmball_t *z) {
    return mball_is_valid(&z->re) && mball_is_valid(&z->im);
}

/* =========================================================================
 * Setters, Rounding, & Inflation
 * ========================================================================= */

static inline void mball_set(mball_t *out, const mball_t *a) {
    if (out == a) return;
    mpfr_set(out->lo, a->lo, MPFR_RNDD);
    mpfr_set(out->hi, a->hi, MPFR_RNDU);
}

static inline void mball_set_zero(mball_t *out) {
    mpfr_set_zero(out->lo, 1);
    mpfr_set_zero(out->hi, 1);
}

static inline void mball_set_ui(mball_t *out, unsigned long u) {
    mpfr_set_ui(out->lo, u, MPFR_RNDD);
    mpfr_set_ui(out->hi, u, MPFR_RNDU);
}

static inline void mball_set_si(mball_t *out, long s) {
    mpfr_set_si(out->lo, s, MPFR_RNDD);
    mpfr_set_si(out->hi, s, MPFR_RNDU);
}

static inline void mball_set_mpfr_exact(mball_t *out, const mpfr_t x) {
    mpfr_set(out->lo, x, MPFR_RNDD);
    mpfr_set(out->hi, x, MPFR_RNDU);
}

static inline void mball_set_mpfr_rad(mball_t *out, const mpfr_t mid, const mpfr_t r_up, mpfr_prec_t prec) {
    mpfr_t rlo, rhi;
    mpfr_inits2(prec, rlo, rhi, (mpfr_ptr)0);
    mpfr_sub(rlo, mid, r_up, MPFR_RNDD);
    mpfr_add(rhi, mid, r_up, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
}

/* Parse decimal string with exact dual directed rounding (zero input loss) */
static inline int mball_set_str_dec(mball_t *out, const char *s) {
    int rc1 = mpfr_set_str(out->lo, s, 10, MPFR_RNDD);
    int rc2 = mpfr_set_str(out->hi, s, 10, MPFR_RNDU);
    if (rc1 != 0 || rc2 != 0 || !mball_is_valid(out)) {
        mball_set_entire(out);
        return MBALL_NAN_INF;
    }
    return MBALL_OK;
}

static inline void mball_add_rad(mball_t *b, const mpfr_t r_up, mpfr_prec_t prec) {
    if (!mball_is_valid(b)) return;
    if (!mpfr_number_p(r_up) || mpfr_sgn(r_up) < 0) {
        mball_set_entire(b);
        return;
    }
    mpfr_t rlo, rhi;
    mpfr_inits2(prec, rlo, rhi, (mpfr_ptr)0);
    mpfr_sub(rlo, b->lo, r_up, MPFR_RNDD);
    mpfr_add(rhi, b->hi, r_up, MPFR_RNDU);
    mpfr_set(b->lo, rlo, MPFR_RNDD);
    mpfr_set(b->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
}

static inline void mball_hull(mball_t *out, const mball_t *a, const mball_t *b) {
    if (!mball_is_valid(a) || !mball_is_valid(b)) {
        mball_set_entire(out);
        return;
    }
    mpfr_t rlo, rhi;
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_min(rlo, a->lo, b->lo, MPFR_RNDD);
    mpfr_max(rhi, a->hi, b->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
}

static inline int mball_contains_zero(const mball_t *b) {
    if (!mball_is_valid(b)) return 1;
    return mpfr_sgn(b->lo) <= 0 && mpfr_sgn(b->hi) >= 0;
}

static inline int mball_sign_cert(const mball_t *b) {
    if (!mball_is_valid(b)) return 0;
    if (mpfr_sgn(b->lo) > 0) return +1;
    if (mpfr_sgn(b->hi) < 0) return -1;
    return 0;
}

static inline void mball_mid(mpfr_t out, const mball_t *b, mpfr_prec_t prec) {
    mpfr_t s;
    mpfr_init2(s, prec);
    mpfr_add(s, b->lo, b->hi, MPFR_RNDN);
    mpfr_mul_2si(out, s, -1, MPFR_RNDN);
    mpfr_clear(s);
}

static inline void mball_width(mpfr_t out, const mball_t *b) {
    if (!mball_is_valid(b)) {
        mpfr_set_inf(out, +1);
        return;
    }
    mpfr_sub(out, b->hi, b->lo, MPFR_RNDU);
}

static inline void mball_rad(mpfr_t out, const mball_t *b, mpfr_prec_t prec) {
    if (!mball_is_valid(b)) {
        mpfr_set_inf(out, +1);
        return;
    }
    mpfr_t mid, d1, d2;
    mpfr_inits2(prec, mid, d1, d2, (mpfr_ptr)0);
    mpfr_add(mid, b->lo, b->hi, MPFR_RNDN);
    mpfr_mul_2si(mid, mid, -1, MPFR_RNDN);
    mpfr_sub(d1, b->hi, mid, MPFR_RNDU);
    mpfr_sub(d2, mid, b->lo, MPFR_RNDU);
    mpfr_max(out, d1, d2, MPFR_RNDU);
    mpfr_clears(mid, d1, d2, (mpfr_ptr)0);
}

static inline void mball_abs_upper(mpfr_t out, const mball_t *b) {
    if (!mball_is_valid(b)) {
        mpfr_set_inf(out, +1);
        return;
    }
    mpfr_prec_t p = mpfr_get_prec(out);
    mpfr_t a1, a2;
    mpfr_inits2(p, a1, a2, (mpfr_ptr)0);
    mpfr_abs(a1, b->lo, MPFR_RNDU);
    mpfr_abs(a2, b->hi, MPFR_RNDU);
    mpfr_max(out, a1, a2, MPFR_RNDU);
    mpfr_clears(a1, a2, (mpfr_ptr)0);
}

static inline void mball_abs_lower(mpfr_t out, const mball_t *b) {
    if (!mball_is_valid(b) || mball_contains_zero(b)) {
        mpfr_set_zero(out, 1);
        return;
    }
    mpfr_prec_t p = mpfr_get_prec(out);
    mpfr_t a1, a2;
    mpfr_inits2(p, a1, a2, (mpfr_ptr)0);
    mpfr_abs(a1, b->lo, MPFR_RNDD);
    mpfr_abs(a2, b->hi, MPFR_RNDD);
    mpfr_min(out, a1, a2, MPFR_RNDD);
    mpfr_clears(a1, a2, (mpfr_ptr)0);
}

/* Certified absolute & relative decimal digits (immune to float64 underflow at 1e-400) */
static inline void mball_certified_digits(
    const mball_t *b,
    double *abs_dig_out,
    double *rel_dig_out,
    mpfr_prec_t prec
) {
    if (!mball_is_valid(b)) {
        if (abs_dig_out) *abs_dig_out = -1.0;
        if (rel_dig_out) *rel_dig_out = -1.0;
        return;
    }
    mpfr_t w, al, q, lg;
    mpfr_inits2(prec, w, al, q, lg, (mpfr_ptr)0);
    mpfr_sub(w, b->hi, b->lo, MPFR_RNDU);
    if (mpfr_zero_p(w)) {
        double max_d = (double)prec * 0.3010299956639812;
        if (abs_dig_out) *abs_dig_out = max_d;
        if (rel_dig_out) *rel_dig_out = max_d;
        mpfr_clears(w, al, q, lg, (mpfr_ptr)0);
        return;
    }
    mpfr_log10(lg, w, MPFR_RNDU);
    double ad = -mpfr_get_d(lg, MPFR_RNDU);
    if (!isfinite(ad)) ad = -1.0;
    if (abs_dig_out) *abs_dig_out = ad;

    if (rel_dig_out) {
        mball_abs_lower(al, b);
        if (mpfr_zero_p(al)) {
            *rel_dig_out = 0.0;
        } else {
            mpfr_div(q, w, al, MPFR_RNDU);
            if (mpfr_zero_p(q)) {
                *rel_dig_out = (double)prec * 0.3010299956639812;
            } else {
                mpfr_log10(lg, q, MPFR_RNDU);
                double rd = -mpfr_get_d(lg, MPFR_RNDU);
                *rel_dig_out = isfinite(rd) ? rd : -1.0;
            }
        }
    }
    mpfr_clears(w, al, q, lg, (mpfr_ptr)0);
}

/* =========================================================================
 * Real Directed-Rounding Arithmetic (Aliasing-Safe)
 * ========================================================================= */

static inline int mball_neg(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_neg(rlo, a->hi, MPFR_RNDD);
    mpfr_neg(rhi, a->lo, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_abs(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi, a1, a2;
    mpfr_inits2(p, rlo, rhi, a1, a2, (mpfr_ptr)0);
    mpfr_abs(a1, a->lo, MPFR_RNDU);
    mpfr_abs(a2, a->hi, MPFR_RNDU);
    mpfr_max(rhi, a1, a2, MPFR_RNDU);
    if (mpfr_sgn(a->lo) <= 0 && mpfr_sgn(a->hi) >= 0) {
        mpfr_set_zero(rlo, 1);
    } else if (mpfr_sgn(a->lo) > 0) {
        mpfr_set(rlo, a->lo, MPFR_RNDD);
    } else {
        mpfr_neg(rlo, a->hi, MPFR_RNDD);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, a1, a2, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_add(mball_t *out, const mball_t *a, const mball_t *b) {
    if (!mball_is_valid(a) || !mball_is_valid(b)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_add(rlo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(rhi, a->hi, b->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_sub(mball_t *out, const mball_t *a, const mball_t *b) {
    if (!mball_is_valid(a) || !mball_is_valid(b)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_sub(rlo, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(rhi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_add_ui(mball_t *out, const mball_t *a, unsigned long u) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_add_ui(rlo, a->lo, u, MPFR_RNDD);
    mpfr_add_ui(rhi, a->hi, u, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_sub_ui(mball_t *out, const mball_t *a, unsigned long u) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_sub_ui(rlo, a->lo, u, MPFR_RNDD);
    mpfr_sub_ui(rhi, a->hi, u, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_ui_sub(mball_t *out, unsigned long u, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_ui_sub(rlo, u, a->hi, MPFR_RNDD);
    mpfr_ui_sub(rhi, u, a->lo, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_mul_2si(mball_t *out, const mball_t *a, long e) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_mul_2si(rlo, a->lo, e, MPFR_RNDD);
    mpfr_mul_2si(rhi, a->hi, e, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_mul_ui(mball_t *out, const mball_t *a, unsigned long u) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_mul_ui(rlo, a->lo, u, MPFR_RNDD);
    mpfr_mul_ui(rhi, a->hi, u, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_mul_si(mball_t *out, const mball_t *a, long s) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    if (s >= 0) {
        mpfr_mul_si(rlo, a->lo, s, MPFR_RNDD);
        mpfr_mul_si(rhi, a->hi, s, MPFR_RNDU);
    } else {
        mpfr_mul_si(rlo, a->hi, s, MPFR_RNDD);
        mpfr_mul_si(rhi, a->lo, s, MPFR_RNDU);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_div_ui(mball_t *out, const mball_t *a, unsigned long u) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    if (u == 0) { mball_set_entire(out); return MBALL_ZERO_DIV; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_div_ui(rlo, a->lo, u, MPFR_RNDD);
    mpfr_div_ui(rhi, a->hi, u, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_mul(mball_t *out, const mball_t *a, const mball_t *b) {
    if (!mball_is_valid(a) || !mball_is_valid(b)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    int as0 = mpfr_sgn(a->lo), as1 = mpfr_sgn(a->hi);
    int bs0 = mpfr_sgn(b->lo), bs1 = mpfr_sgn(b->hi);

    if (as0 >= 0 && bs0 >= 0) {
        mpfr_mul(rlo, a->lo, b->lo, MPFR_RNDD);
        mpfr_mul(rhi, a->hi, b->hi, MPFR_RNDU);
    } else if (as1 <= 0 && bs1 <= 0) {
        mpfr_mul(rlo, a->hi, b->hi, MPFR_RNDD);
        mpfr_mul(rhi, a->lo, b->lo, MPFR_RNDU);
    } else if (as0 >= 0 && bs1 <= 0) {
        mpfr_mul(rlo, a->hi, b->lo, MPFR_RNDD);
        mpfr_mul(rhi, a->lo, b->hi, MPFR_RNDU);
    } else if (as1 <= 0 && bs0 >= 0) {
        mpfr_mul(rlo, a->lo, b->hi, MPFR_RNDD);
        mpfr_mul(rhi, a->hi, b->lo, MPFR_RNDU);
    } else {
        mpfr_t p1, p2, p3, p4;
        mpfr_inits2(p, p1, p2, p3, p4, (mpfr_ptr)0);
        mpfr_mul(p1, a->lo, b->lo, MPFR_RNDD);
        mpfr_mul(p2, a->lo, b->hi, MPFR_RNDD);
        mpfr_mul(p3, a->hi, b->lo, MPFR_RNDD);
        mpfr_mul(p4, a->hi, b->hi, MPFR_RNDD);
        mpfr_min(rlo, p1, p2, MPFR_RNDD);
        mpfr_min(rlo, rlo, p3, MPFR_RNDD);
        mpfr_min(rlo, rlo, p4, MPFR_RNDD);

        mpfr_mul(p1, a->lo, b->lo, MPFR_RNDU);
        mpfr_mul(p2, a->lo, b->hi, MPFR_RNDU);
        mpfr_mul(p3, a->hi, b->lo, MPFR_RNDU);
        mpfr_mul(p4, a->hi, b->hi, MPFR_RNDU);
        mpfr_max(rhi, p1, p2, MPFR_RNDU);
        mpfr_max(rhi, rhi, p3, MPFR_RNDU);
        mpfr_max(rhi, rhi, p4, MPFR_RNDU);
        mpfr_clears(p1, p2, p3, p4, (mpfr_ptr)0);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_sqr(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    if (mpfr_sgn(a->lo) >= 0) {
        mpfr_mul(rlo, a->lo, a->lo, MPFR_RNDD);
        mpfr_mul(rhi, a->hi, a->hi, MPFR_RNDU);
    } else if (mpfr_sgn(a->hi) <= 0) {
        mpfr_mul(rlo, a->hi, a->hi, MPFR_RNDD);
        mpfr_mul(rhi, a->lo, a->lo, MPFR_RNDU);
    } else {
        mpfr_t u1, u2;
        mpfr_inits2(p, u1, u2, (mpfr_ptr)0);
        mpfr_mul(u1, a->lo, a->lo, MPFR_RNDU);
        mpfr_mul(u2, a->hi, a->hi, MPFR_RNDU);
        mpfr_set_zero(rlo, 1);
        mpfr_max(rhi, u1, u2, MPFR_RNDU);
        mpfr_clears(u1, u2, (mpfr_ptr)0);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

/* d = a * b + c (aliasing-safe) */
static inline int mball_fma(mball_t *d, const mball_t *a, const mball_t *b, const mball_t *c) {
    mpfr_prec_t p = mpfr_get_prec(d->lo);
    mball_t t;
    mball_init2(&t, p);
    int rc = mball_mul(&t, a, b);
    rc |= mball_add(d, &t, c);
    mball_clear(&t);
    return rc;
}

static inline int mball_div(mball_t *out, const mball_t *a, const mball_t *b) {
    if (!mball_is_valid(a) || !mball_is_valid(b)) { mball_set_entire(out); return MBALL_NAN_INF; }
    if (mball_contains_zero(b)) { mball_set_entire(out); return MBALL_ZERO_DIV; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t ilo, ihi;
    mpfr_inits2(p, ilo, ihi, (mpfr_ptr)0);
    /* Since 0 not in [b.lo, b.hi], 1/b = [RNDD(1/b.hi), RNDU(1/b.lo)] */
    mpfr_ui_div(ilo, 1, b->hi, MPFR_RNDD);
    mpfr_ui_div(ihi, 1, b->lo, MPFR_RNDU);
    mball_t inv_b;
    mball_init2(&inv_b, p);
    mpfr_set(inv_b.lo, ilo, MPFR_RNDD);
    mpfr_set(inv_b.hi, ihi, MPFR_RNDU);
    int rc = mball_mul(out, a, &inv_b);
    mball_clear(&inv_b);
    mpfr_clears(ilo, ihi, (mpfr_ptr)0);
    return rc;
}

static inline int mball_ui_div(mball_t *out, unsigned long u, const mball_t *b) {
    if (!mball_is_valid(b)) { mball_set_entire(out); return MBALL_NAN_INF; }
    if (mball_contains_zero(b)) { mball_set_entire(out); return MBALL_ZERO_DIV; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_ui_div(rlo, u, b->hi, MPFR_RNDD);
    mpfr_ui_div(rhi, u, b->lo, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

/* =========================================================================
 * Real Directed-Rounding Elementary & Special Functions
 * ========================================================================= */

static inline int mball_sqrt(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    if (mpfr_sgn(a->lo) < 0) { mball_set_entire(out); return MBALL_DOMAIN_ERR; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_sqrt(rlo, a->lo, MPFR_RNDD);
    mpfr_sqrt(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_exp(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_exp(rlo, a->lo, MPFR_RNDD);
    mpfr_exp(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_expm1(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_expm1(rlo, a->lo, MPFR_RNDD);
    mpfr_expm1(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_log(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    if (mpfr_sgn(a->lo) <= 0) { mball_set_entire(out); return MBALL_DOMAIN_ERR; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_log(rlo, a->lo, MPFR_RNDD);
    mpfr_log(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_log1p(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    if (mpfr_cmp_si(a->lo, -1) <= 0) { mball_set_entire(out); return MBALL_DOMAIN_ERR; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_log1p(rlo, a->lo, MPFR_RNDD);
    mpfr_log1p(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_sinh(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_sinh(rlo, a->lo, MPFR_RNDD);
    mpfr_sinh(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_cosh(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi, amx;
    mpfr_inits2(p, rlo, rhi, amx, (mpfr_ptr)0);
    if (mpfr_sgn(a->lo) >= 0) {
        mpfr_cosh(rlo, a->lo, MPFR_RNDD);
        mpfr_cosh(rhi, a->hi, MPFR_RNDU);
    } else if (mpfr_sgn(a->hi) <= 0) {
        mpfr_cosh(rlo, a->hi, MPFR_RNDD);
        mpfr_cosh(rhi, a->lo, MPFR_RNDU);
    } else {
        mball_abs_upper(amx, a);
        mpfr_set_ui(rlo, 1, MPFR_RNDD);
        mpfr_cosh(rhi, amx, MPFR_RNDU);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, amx, (mpfr_ptr)0);
    return mball_is_valid(out) ? MBALL_OK : MBALL_NAN_INF;
}

static inline int mball_atan(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t rlo, rhi;
    mpfr_inits2(p, rlo, rhi, (mpfr_ptr)0);
    mpfr_atan(rlo, a->lo, MPFR_RNDD);
    mpfr_atan(rhi, a->hi, MPFR_RNDU);
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

/* Exact Mean-Value-Theorem bound for sin/cos (1-Lipschitz everywhere, clamped to [-1,1]) */
static inline int mball_sin(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t mid, rad, pi, fl, fh, rlo, rhi;
    mpfr_inits2(p, mid, rad, pi, fl, fh, rlo, rhi, (mpfr_ptr)0);
    mpfr_const_pi(pi, MPFR_RNDD);
    mball_mid(mid, a, p);
    mball_rad(rad, a, p);
    if (mpfr_cmp(rad, pi) >= 0) {
        mpfr_set_si(rlo, -1, MPFR_RNDD);
        mpfr_set_si(rhi, +1, MPFR_RNDU);
    } else {
        mpfr_sin(fl, mid, MPFR_RNDD);
        mpfr_sin(fh, mid, MPFR_RNDU);
        mpfr_sub(rlo, fl, rad, MPFR_RNDD);
        mpfr_add(rhi, fh, rad, MPFR_RNDU);
        if (mpfr_cmp_si(rlo, -1) < 0) mpfr_set_si(rlo, -1, MPFR_RNDD);
        if (mpfr_cmp_si(rhi, +1) > 0) mpfr_set_si(rhi, +1, MPFR_RNDU);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(mid, rad, pi, fl, fh, rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

static inline int mball_cos(mball_t *out, const mball_t *a) {
    if (!mball_is_valid(a)) { mball_set_entire(out); return MBALL_NAN_INF; }
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mpfr_t mid, rad, pi, fl, fh, rlo, rhi;
    mpfr_inits2(p, mid, rad, pi, fl, fh, rlo, rhi, (mpfr_ptr)0);
    mpfr_const_pi(pi, MPFR_RNDD);
    mball_mid(mid, a, p);
    mball_rad(rad, a, p);
    if (mpfr_cmp(rad, pi) >= 0) {
        mpfr_set_si(rlo, -1, MPFR_RNDD);
        mpfr_set_si(rhi, +1, MPFR_RNDU);
    } else {
        mpfr_cos(fl, mid, MPFR_RNDD);
        mpfr_cos(fh, mid, MPFR_RNDU);
        mpfr_sub(rlo, fl, rad, MPFR_RNDD);
        mpfr_add(rhi, fh, rad, MPFR_RNDU);
        if (mpfr_cmp_si(rlo, -1) < 0) mpfr_set_si(rlo, -1, MPFR_RNDD);
        if (mpfr_cmp_si(rhi, +1) > 0) mpfr_set_si(rhi, +1, MPFR_RNDU);
    }
    mpfr_set(out->lo, rlo, MPFR_RNDD);
    mpfr_set(out->hi, rhi, MPFR_RNDU);
    mpfr_clears(mid, rad, pi, fl, fh, rlo, rhi, (mpfr_ptr)0);
    return MBALL_OK;
}

/* =========================================================================
 * Exact Directed-Rounding Mathematical Constants
 * ========================================================================= */

static inline void mball_const_pi(mball_t *out) {
    mpfr_const_pi(out->lo, MPFR_RNDD);
    mpfr_const_pi(out->hi, MPFR_RNDU);
}

static inline void mball_const_euler(mball_t *out) {
    mpfr_const_euler(out->lo, MPFR_RNDD);
    mpfr_const_euler(out->hi, MPFR_RNDU);
}

static inline void mball_const_inv_sqrt2(mball_t *out, mpfr_prec_t prec) {
    mball_t two, s2;
    mball_init2(&two, prec);
    mball_init2(&s2, prec);
    mball_set_ui(&two, 2);
    mball_sqrt(&s2, &two);
    mball_ui_div(out, 1, &s2);
    mball_clear(&two);
    mball_clear(&s2);
}

/* c_0(zeta) = ln(pi) - psi(1/4) = gamma_EM + pi/2 + ln(8*pi) */
static inline void mball_const_c0_zeta(mball_t *out, mpfr_prec_t prec) {
    mball_t eu, pi, t1, t2;
    mball_init2(&eu, prec);
    mball_init2(&pi, prec);
    mball_init2(&t1, prec);
    mball_init2(&t2, prec);
    mball_const_euler(&eu);
    mball_const_pi(&pi);
    mball_mul_ui(&t1, &pi, 8);
    mball_log(&t1, &t1);
    mball_mul_2si(&t2, &pi, -1);
    mball_add(out, &eu, &t2);
    mball_add(out, out, &t1);
    mball_clear(&eu);
    mball_clear(&pi);
    mball_clear(&t1);
    mball_clear(&t2);
}

/* c_0(chi_5 / f_DH) = ln(pi/5) - psi(3/4) = gamma_EM - pi/2 + ln(8*pi/5) */
static inline void mball_const_c0_dh(mball_t *out, mpfr_prec_t prec) {
    mball_t eu, pi, t1, t2;
    mball_init2(&eu, prec);
    mball_init2(&pi, prec);
    mball_init2(&t1, prec);
    mball_init2(&t2, prec);
    mball_const_euler(&eu);
    mball_const_pi(&pi);
    mball_mul_ui(&t1, &pi, 8);
    mball_div_ui(&t1, &t1, 5);
    mball_log(&t1, &t1);
    mball_mul_2si(&t2, &pi, -1);
    mball_sub(out, &eu, &t2);
    mball_add(out, out, &t1);
    mball_clear(&eu);
    mball_clear(&pi);
    mball_clear(&t1);
    mball_clear(&t2);
}

/* tan(theta_DH) = (sqrt(10 - 2*sqrt(5)) - 2) / (sqrt(5) - 1) */
static inline void mball_const_tan_theta_dh(mball_t *out, mpfr_prec_t prec) {
    mball_t five, s5, num, den;
    mball_init2(&five, prec);
    mball_init2(&s5, prec);
    mball_init2(&num, prec);
    mball_init2(&den, prec);
    mball_set_ui(&five, 5);
    mball_sqrt(&s5, &five);
    mball_mul_2si(&num, &s5, 1);
    mball_ui_sub(&num, 10, &num);
    mball_sqrt(&num, &num);
    mball_sub_ui(&num, &num, 2);
    mball_sub_ui(&den, &s5, 1);
    mball_div(out, &num, &den);
    mball_clear(&five);
    mball_clear(&s5);
    mball_clear(&num);
    mball_clear(&den);
}

/* Exact closed-form continuum tail F(x) = ln((1+e^{-x/2})/(1-e^{-x/2})) +/- 2*atan(e^{-x/2}) */
static inline int mball_F_tail(mball_t *out, const mball_t *x, int arch_plus, mpfr_prec_t prec) {
    mball_t mx2, y, t1, t2, t3;
    mball_init2(&mx2, prec);
    mball_init2(&y, prec);
    mball_init2(&t1, prec);
    mball_init2(&t2, prec);
    mball_init2(&t3, prec);
    int rc = MBALL_OK;
    rc |= mball_mul_2si(&mx2, x, -1);
    rc |= mball_neg(&mx2, &mx2);
    rc |= mball_exp(&y, &mx2);
    rc |= mball_log1p(&t1, &y);
    rc |= mball_expm1(&t2, &mx2);
    rc |= mball_neg(&t2, &t2);
    rc |= mball_log(&t2, &t2);
    rc |= mball_atan(&t3, &y);
    rc |= mball_mul_2si(&t3, &t3, 1);
    rc |= mball_sub(out, &t1, &t2);
    if (arch_plus) rc |= mball_add(out, out, &t3);
    else rc |= mball_sub(out, out, &t3);
    mball_clear(&mx2);
    mball_clear(&y);
    mball_clear(&t1);
    mball_clear(&t2);
    mball_clear(&t3);
    return rc;
}

/* Regularized F_reg(x) = F(x) - ln(w_last / x) (arch_plus = 1 for zeta) */
static inline int mball_F_reg(mball_t *out, const mball_t *x, const mball_t *log_w_last, mpfr_prec_t prec) {
    mball_t mx2, y, t1, t2, t3;
    mball_init2(&mx2, prec);
    mball_init2(&y, prec);
    mball_init2(&t1, prec);
    mball_init2(&t2, prec);
    mball_init2(&t3, prec);
    int rc = MBALL_OK;
    rc |= mball_mul_2si(&mx2, x, -1);
    rc |= mball_neg(&mx2, &mx2);
    rc |= mball_exp(&y, &mx2);
    rc |= mball_log1p(&t1, &y);
    rc |= mball_expm1(&t2, &mx2);
    rc |= mball_neg(&t2, &t2);
    rc |= mball_div(&t2, &t2, x);
    rc |= mball_log(&t2, &t2);
    rc |= mball_atan(&t3, &y);
    rc |= mball_mul_2si(&t3, &t3, 1);
    rc |= mball_sub(out, &t1, &t2);
    rc |= mball_sub(out, out, log_w_last);
    rc |= mball_add(out, out, &t3);
    mball_clear(&mx2);
    mball_clear(&y);
    mball_clear(&t1);
    mball_clear(&t2);
    mball_clear(&t3);
    return rc;
}

/* Continuum spring kernel K_sp(t) = exp(+/- t/2) / (2 * sinh(t)) */
static inline int mball_K_sp(mball_t *out, const mball_t *t, int arch_plus, mpfr_prec_t prec) {
    mball_t num, den;
    mball_init2(&num, prec);
    mball_init2(&den, prec);
    int rc = MBALL_OK;
    rc |= mball_mul_2si(&num, t, -1);
    if (!arch_plus) rc |= mball_neg(&num, &num);
    rc |= mball_exp(&num, &num);
    rc |= mball_sinh(&den, t);
    rc |= mball_mul_2si(&den, &den, 1);
    rc |= mball_div(out, &num, &den);
    mball_clear(&num);
    mball_clear(&den);
    return rc;
}

/* =========================================================================
 * Complex Ball Arithmetic (Aliasing-Safe)
 * ========================================================================= */

static inline void cmball_set(cmball_t *out, const cmball_t *a) {
    if (out == a) return;
    mball_set(&out->re, &a->re);
    mball_set(&out->im, &a->im);
}

static inline void cmball_set_zero(cmball_t *out) {
    mball_set_zero(&out->re);
    mball_set_zero(&out->im);
}

static inline void cmball_set_ui(cmball_t *out, unsigned long u) {
    mball_set_ui(&out->re, u);
    mball_set_zero(&out->im);
}

static inline void cmball_set_real(cmball_t *out, const mball_t *r) {
    mball_set(&out->re, r);
    mball_set_zero(&out->im);
}

static inline int cmball_conj(cmball_t *out, const cmball_t *a) {
    mball_set(&out->re, &a->re);
    return mball_neg(&out->im, &a->im);
}

static inline int cmball_neg(cmball_t *out, const cmball_t *a) {
    return mball_neg(&out->re, &a->re) | mball_neg(&out->im, &a->im);
}

static inline int cmball_add(cmball_t *out, const cmball_t *a, const cmball_t *b) {
    return mball_add(&out->re, &a->re, &b->re) | mball_add(&out->im, &a->im, &b->im);
}

static inline int cmball_sub(cmball_t *out, const cmball_t *a, const cmball_t *b) {
    return mball_sub(&out->re, &a->re, &b->re) | mball_sub(&out->im, &a->im, &b->im);
}

static inline int cmball_scale_real(cmball_t *out, const cmball_t *a, const mball_t *s) {
    return mball_mul(&out->re, &a->re, s) | mball_mul(&out->im, &a->im, s);
}

static inline int cmball_mul_2si(cmball_t *out, const cmball_t *a, long e) {
    return mball_mul_2si(&out->re, &a->re, e) | mball_mul_2si(&out->im, &a->im, e);
}

static inline int cmball_mul(cmball_t *out, const cmball_t *a, const cmball_t *b) {
    mpfr_prec_t p = mpfr_get_prec(out->re.lo);
    mball_t t1, t2, rr, ri;
    mball_init2(&t1, p);
    mball_init2(&t2, p);
    mball_init2(&rr, p);
    mball_init2(&ri, p);
    int rc = MBALL_OK;
    rc |= mball_mul(&t1, &a->re, &b->re);
    rc |= mball_mul(&t2, &a->im, &b->im);
    rc |= mball_sub(&rr, &t1, &t2);
    rc |= mball_mul(&t1, &a->re, &b->im);
    rc |= mball_mul(&t2, &a->im, &b->re);
    rc |= mball_add(&ri, &t1, &t2);
    mball_set(&out->re, &rr);
    mball_set(&out->im, &ri);
    mball_clear(&t1);
    mball_clear(&t2);
    mball_clear(&rr);
    mball_clear(&ri);
    return rc;
}

/* d += a * b */
static inline int cmball_fma(cmball_t *d, const cmball_t *a, const cmball_t *b) {
    mpfr_prec_t p = mpfr_get_prec(d->re.lo);
    cmball_t prod;
    cmball_init2(&prod, p);
    int rc = cmball_mul(&prod, a, b);
    rc |= cmball_add(d, d, &prod);
    cmball_clear(&prod);
    return rc;
}

/* d += conj(a) * b */
static inline int cmball_fma_conj(cmball_t *d, const cmball_t *a, const cmball_t *b) {
    mpfr_prec_t p = mpfr_get_prec(d->re.lo);
    cmball_t ca, prod;
    cmball_init2(&ca, p);
    cmball_init2(&prod, p);
    int rc = cmball_conj(&ca, a);
    rc |= cmball_mul(&prod, &ca, b);
    rc |= cmball_add(d, d, &prod);
    cmball_clear(&ca);
    cmball_clear(&prod);
    return rc;
}

static inline int cmball_abs_sq(mball_t *out, const cmball_t *z) {
    mpfr_prec_t p = mpfr_get_prec(out->lo);
    mball_t s1, s2;
    mball_init2(&s1, p);
    mball_init2(&s2, p);
    int rc = mball_sqr(&s1, &z->re) | mball_sqr(&s2, &z->im);
    rc |= mball_add(out, &s1, &s2);
    mball_clear(&s1);
    mball_clear(&s2);
    return rc;
}

static inline int cmball_abs(mball_t *out, const cmball_t *z) {
    int rc = cmball_abs_sq(out, z);
    return rc | mball_sqrt(out, out);
}

static inline void cmball_abs_upper(mpfr_t out, const cmball_t *z, mpfr_prec_t prec) {
    if (!cmball_is_valid(z)) {
        mpfr_set_inf(out, +1);
        return;
    }
    mpfr_t ar, ai, sr, si, s;
    mpfr_inits2(prec, ar, ai, sr, si, s, (mpfr_ptr)0);
    mball_abs_upper(ar, &z->re);
    mball_abs_upper(ai, &z->im);
    mpfr_mul(sr, ar, ar, MPFR_RNDU);
    mpfr_mul(si, ai, ai, MPFR_RNDU);
    mpfr_add(s, sr, si, MPFR_RNDU);
    mpfr_sqrt(out, s, MPFR_RNDU);
    mpfr_clears(ar, ai, sr, si, s, (mpfr_ptr)0);
}

static inline int cmball_div(cmball_t *out, const cmball_t *a, const cmball_t *b) {
    mpfr_prec_t p = mpfr_get_prec(out->re.lo);
    mball_t denom, t1, t2, rr, ri;
    mball_init2(&denom, p);
    mball_init2(&t1, p);
    mball_init2(&t2, p);
    mball_init2(&rr, p);
    mball_init2(&ri, p);
    int rc = cmball_abs_sq(&denom, b);
    if (mball_contains_zero(&denom)) {
        cmball_set_entire(out);
        rc |= MBALL_ZERO_DIV;
    } else {
        rc |= mball_mul(&t1, &a->re, &b->re);
        rc |= mball_mul(&t2, &a->im, &b->im);
        rc |= mball_add(&rr, &t1, &t2);
        rc |= mball_div(&rr, &rr, &denom);

        rc |= mball_mul(&t1, &a->im, &b->re);
        rc |= mball_mul(&t2, &a->re, &b->im);
        rc |= mball_sub(&ri, &t1, &t2);
        rc |= mball_div(&ri, &ri, &denom);

        mball_set(&out->re, &rr);
        mball_set(&out->im, &ri);
    }
    mball_clear(&denom);
    mball_clear(&t1);
    mball_clear(&t2);
    mball_clear(&rr);
    mball_clear(&ri);
    return rc;
}

static inline int cmball_exp_i(cmball_t *out, const mball_t *theta) {
    return mball_cos(&out->re, theta) | mball_sin(&out->im, theta);
}

static inline void cmball_add_rad(cmball_t *z, const mpfr_t r_up, mpfr_prec_t prec) {
    mball_add_rad(&z->re, r_up, prec);
    mball_add_rad(&z->im, r_up, prec);
}

/* =========================================================================
 * Strict Full-Precision JSON Serialization of Certified Balls
 * ========================================================================= */

static inline void mball_fprint_json(
    FILE *fp,
    const mball_t *b,
    int cert_digits,
    int print_digits,
    mpfr_prec_t prec
) {
    if (!mball_is_valid(b)) {
        fprintf(fp,
                "{\"lo\": \"-inf\", \"hi\": \"+inf\", \"mid\": \"nan\", \"rad\": \"+inf\", "
                "\"sign\": 0, \"abs_digits\": -1.00, \"rel_digits\": -1.00, "
                "\"certified_abs\": false, \"certified_rel\": false}");
        return;
    }
    mpfr_t mid, rad;
    mpfr_inits2(prec, mid, rad, (mpfr_ptr)0);
    mball_mid(mid, b, prec);
    mball_rad(rad, b, prec);
    double ad = 0.0, rd = 0.0;
    mball_certified_digits(b, &ad, &rd, prec);
    int sgn = mball_sign_cert(b);
    int ok_abs = (ad >= (double)cert_digits) ? 1 : 0;
    int ok_rel = (rd >= (double)cert_digits) ? 1 : 0;

    fprintf(fp, "{\"lo\": \"");
    mpfr_fprintf(fp, "%.*RDe", print_digits, b->lo);
    fprintf(fp, "\", \"hi\": \"");
    mpfr_fprintf(fp, "%.*RUe", print_digits, b->hi);
    fprintf(fp, "\", \"mid\": \"");
    mpfr_fprintf(fp, "%.*RNe", print_digits, mid);
    fprintf(fp, "\", \"rad\": \"");
    mpfr_fprintf(fp, "%.6RUe", rad);
    fprintf(fp, "\", \"sign\": %d, \"abs_digits\": %.2f, \"rel_digits\": %.2f, "
                "\"certified_abs\": %s, \"certified_rel\": %s}",
            sgn, ad, rd, ok_abs ? "true" : "false", ok_rel ? "true" : "false");

    mpfr_clears(mid, rad, (mpfr_ptr)0);
}

#endif /* MPFR_BALL_H */
