#ifndef ARIP_BALL_SOLVER_H
#define ARIP_BALL_SOLVER_H

/*
 * Unified 130+ Digit Ball-Verified MPFR Spectral & Arithmetic Solver
 * ===================================================================
 * Exports 5 strictly outward-rounded C ABI entry points powered by:
 *   - mpfr_ball.h        (directed-rounding MPFR intervals, zero float64)
 *   - tridiag_newton.h   (hardened Sturm-Newton tridiagonal solver)
 *   - Rump verified inversion & preconditioned congruence SPD certificates
 *   - Interval Newton Gauss-Legendre nodes + analytic Bernstein error bounds
 *
 * Honest scope:
 *   All functions produce finite-L / finite-P / finite-N machine-auditable
 *   enclosures. Nothing here claims or assumes L -> infinity.
 */

#ifdef __cplusplus
extern "C" {
#endif

/*
 * 1. Self-test & foundational constants / Slepian certification.
 *    Verifies c0_zeta, c0_dh, tan_theta_dh, inv_sqrt2, tailF convexity,
 *    Interval-Newton zero-prime L_wall, Gauss-Legendre node enclosure,
 *    and Even/Odd Slepian eigenvalues (N=136, c=180.0, k=0..3).
 */
int arip_ball_self_test(
    int cert_digits,
    int work_digits,
    const char *out_json_path
);

/*
 * 2. Step 1 Pure Markovian Slepian-Schur Parity Certification (100% MPFR Ball).
 *    Replaces float64 step1_markovian_schur_parity with directed-rounding
 *    ball arithmetic, Olver-bounded complex digamma, Miller+residual spherical
 *    Bessel j_m, and Courant-Fischer Rump SPD certification of lam_idx(S) > 0.
 *      parity: 0 = even (idx = r_sub), 1 = odd (idx = r_sub - 1)
 */
int arip_ball_step1_markovian_slepian(
    const char *L_str,
    int parity,
    const char *W1_str,
    int D,
    int N_leg,
    int n_pan,
    int r_sub,
    const char *tau_str,
    const char *pk_bound_str,
    int cert_digits,
    int work_digits,
    const char *out_json_path
);

/*
 * 3. Step 2 Parity-Complete Lehmann-Temple Certification (100% MPFR Ball).
 *    Certifies all r lowest modes mu_0 .. mu_{r-1} via deterministic multi-panel
 *    Bernstein quadrature, deterministic near-wall bisection (rho >= 2+sqrt(3)),
 *    exact rational Legendre log-moments, optional Full-Space Lehmann pencil,
 *    and Rump SPD generalized pencil certification.
 */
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
);

/*
 * 4. Unified 7-Mode Ball-Verified Operator & Dual-Descent Audit.
 *    Modes:
 *      0 = TRUE zeta(s)              (q=1, Pole YES, Euler YES, FuncEq YES)
 *      1 = Dirichlet L(s, chi_5)     (q=5, Pole NO,  Euler YES, FuncEq YES)
 *      2 = Authentic f_DH(s)         (q=5, Pole NO,  Euler NO,  FuncEq YES)
 *      3 = Gate 1a (Lambda -> 1)     (q=1, Pole YES, Euler NO,  FuncEq NO; 1/F_1a entire)
 *      4 = Gate 1b-toy (2.1, 2.9)    (q=1, Pole YES, Euler YES, FuncEq NO; shares zeta zeros)
 *      5 = Gate 2a (off-line zero)   (q=1, Pole YES, injected quartet 1/2 +/- delta +/- i*g_off)
 *      6 = Gate 1b-clean Beurling    (q=1, Pole YES, Euler YES, FuncEq NO; genuine rho=0.65+/-6i)
 *    When do_parity_split != 0 (real modes 0,2,3,4,5,6), also computes exact
 *    two-sided real-modulated even/odd operators using unconditionally stable
 *    Nyquist-subpanel Gauss-Legendre in mball_t (zero monomial recurrence).
 */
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
);

/*
 * 5. Global-Line Reflected Commutator D_PE^{(<=P)}[Phi] & L1-Hardened Exterior Wake.
 *    Always computes ball-certified Jacobi-theta kernel Phi(-0.25), Poisson parity
 *    defect, and D_PE^{(<=P)}[Phi](-0.25) / |G_arch(-0.25)| (with explicit tail bound).
 *    When K_src > 0, also executes the deterministic Riemann-Siegel kink-horizon
 *    + geometric Bernstein exterior wake & sub-saddle eigensolve (zero ext_pts[]).
 *    eps_smooth_str == "0" -> sharp wall cut at u = +L.
 *    eps_smooth_str  >  0  -> raised-cosine smooth window on [L-eps, L+eps] (Branch 5C).
 */
int arip_ball_global_wake_and_dpe(
    int mode,
    const char *L_str,
    const char *g0_str,
    int P_sieve,
    int K_src,
    int p_bump,
    int K_leg,
    const char *eps_smooth_str,
    int cert_digits,
    int work_digits,
    const char *out_json_path
);

#ifdef __cplusplus
}
#endif

#endif /* ARIP_BALL_SOLVER_H */
