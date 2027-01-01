#ifndef TRIDIAG_NEWTON_H
#define TRIDIAG_NEWTON_H

#include <stddef.h>
#include <mpfr.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * Hardened 130+ Digit Tridiagonal & Sturm-Newton Spectral Core (C99 + MPFR/GMP)
 * =============================================================================
 * Lean, audit-friendly extraction of the workspace `tridiag_newton` engine
 * hardened for flat 130-250+ decimal digit certification:
 *   - Dynamic Sturm bisection cap: max_bisect = prec_bits + 128
 *   - Pure binary tolerance: tol = 2^-(prec_bits - 16) (zero float64 floors)
 *   - Scale-adaptive inverse-iteration shift perturbation: eps = S * 2^-(prec - 16)
 *   - Exact even AND odd Slepian / Prolate tridiagonal matrix builders
 */

typedef enum {
    TN_OK = 0,
    TN_ERR_INVALID_ARG = -1,
    TN_ERR_SINGULAR = -2,
    TN_ERR_NO_CONVERGENCE = -3,
    TN_ERR_ALLOC = -4
} tn_status_t;

/* Convert decimal digits + guard bits to MPFR binary precision */
mpfr_prec_t tn_digits_to_prec(int digits, int guard_bits);

/* Allocate / free zero-initialized arrays of mpfr_t values */
mpfr_t *tn_vec_alloc(size_t n, mpfr_prec_t prec);
void tn_vec_free(mpfr_t *v, size_t n);

/* O(N) Tridiagonal linear solver with partial pivoting (LAPACK gtsv style).
 * Solves A * x = rhs where:
 *   sub[1..n-1]  = A[i, i-1]
 *   diag[0..n-1] = A[i, i]
 *   sup[0..n-2]  = A[i, i+1]
 * Does NOT overwrite input arrays. */
tn_status_t tn_tridiag_solve(
    size_t n,
    const mpfr_t *sub,
    const mpfr_t *diag,
    const mpfr_t *sup,
    const mpfr_t *rhs,
    mpfr_t *x,
    mpfr_prec_t prec
);

/* O(N) Periodic / Cyclic Tridiagonal linear solver via Sherman-Morrison + pivoted LU.
 * sub[0] = A[0, n-1], sup[n-1] = A[n-1, 0]. Does NOT overwrite input arrays. */
tn_status_t tn_tridiag_solve_periodic(
    size_t n,
    const mpfr_t *sub,
    const mpfr_t *diag,
    const mpfr_t *sup,
    const mpfr_t *rhs,
    mpfr_t *x,
    mpfr_prec_t prec
);

/* Hardened Sturm-Newton symmetric tridiagonal eigensolver at arbitrary MPFR precision.
 * Computes sorted eigenvalues with 0-based indices k in [k_start, k_end] inclusive
 * into eigvals[0 .. k_end - k_start]. */
tn_status_t tn_sym_tridiag_eigvals(
    size_t n,
    const mpfr_t *diag,
    const mpfr_t *offdiag,
    size_t k_start,
    size_t k_end,
    mpfr_t *eigvals,
    int digits,
    int guard_bits
);

/* Scale-adaptive shifted inverse iteration for eigenvector of symmetric tridiagonal T
 * given an accurate eigenvalue lambda (returns unit-norm vec[0..n-1]). */
tn_status_t tn_sym_tridiag_eigvec(
    size_t n,
    const mpfr_t *diag,
    const mpfr_t *offdiag,
    const mpfr_t lambda,
    mpfr_t *vec,
    mpfr_prec_t prec
);

/* Exact even Slepian / Prolate Spheroidal symmetric tridiagonal operator
 * L_c^{even} = -d/dt((1-t^2) d/dt) + c^2 t^2 in orthonormal even Legendre basis
 * e_k(t) = sqrt((4k+1)/2) P_{2k}(t), k = 0..n-1. */
tn_status_t tn_build_slepian_even(
    size_t n,
    const mpfr_t c_band,
    mpfr_t *diag,
    mpfr_t *offdiag,
    mpfr_prec_t prec
);

/* Exact odd Slepian / Prolate Spheroidal symmetric tridiagonal operator
 * L_c^{odd} = -d/dt((1-t^2) d/dt) + c^2 t^2 in orthonormal odd Legendre basis
 * o_k(t) = sqrt((4k+3)/2) P_{2k+1}(t), k = 0..n-1. */
tn_status_t tn_build_slepian_odd(
    size_t n,
    const mpfr_t c_band,
    mpfr_t *diag,
    mpfr_t *offdiag,
    mpfr_prec_t prec
);

/* Free string allocated by C API */
void tn_free_string(char *s);
void tn_free_strings(char **arr, size_t n);

#ifdef __cplusplus
}
#endif

#endif /* TRIDIAG_NEWTON_H */
