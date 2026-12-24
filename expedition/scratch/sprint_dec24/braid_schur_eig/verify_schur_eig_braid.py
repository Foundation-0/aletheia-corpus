#!/usr/bin/env python3
"""Exact-Q verification oracle for SOP-22b Braid:
Continuous Answer-Directed Schur-EIG
(Strike 3A Answer-Directed Bayes x Strike 1 Woodbury/Ridge x Direction 5 Schur PSD).

Zero floats, zero bare asserts, 100% stdlib fractions.Fraction,
deterministic output verified across 3 R4 modes (-I -B, -I -O -B, -I -B -W error).
"""

from fractions import Fraction
import sys


def F(x, y=1):
    return Fraction(x, y)


# ---------------------------------------------------------------------------
# Exact rational linear algebra & Schur/Woodbury operators (zero floats)
# ---------------------------------------------------------------------------

def mat_zero(m, n):
    return [[F(0) for _ in range(n)] for _ in range(m)]


def mat_eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_T(A):
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum((A[i][p] * B[p][j] for p in range(k)), F(0)) for j in range(n)]
        for i in range(m)
    ]


def mat_vec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), F(0)) for i in range(len(A))]


def vec_dot(u, v):
    return sum((u[i] * v[i] for i in range(len(u))), F(0))


def vec_outer(u, v):
    return [[u[i] * v[j] for j in range(len(v))] for i in range(len(u))]


def quad(A, v):
    return vec_dot(v, mat_vec(A, v))


def det_exact(A):
    n = len(A)
    M = [row[:] for row in A]
    sign = F(1)
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n):
                M[r][c] -= fac * M[col][c]
    return sign * det


def inv_exact(A):
    n = len(A)
    M = [A[i][:] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(2 * n)]
    return [row[n:] for row in M]


def is_psd_exact(A):
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return (False, False, -1)
    M = [row[:] for row in A]
    active = list(range(n))
    rank = 0
    while active:
        for idx in active:
            if M[idx][idx] < 0:
                return (False, False, rank)
        piv = None
        for idx in active:
            if M[idx][idx] > 0:
                piv = idx
                break
        if piv is None:
            for i in active:
                for j in active:
                    if M[i][j] != 0:
                        return (False, False, rank)
            break
        d = M[piv][piv]
        rank += 1
        nxt = [idx for idx in active if idx != piv]
        for i in nxt:
            fac = M[i][piv] / d
            for j in nxt:
                M[i][j] -= fac * M[piv][j]
        active = nxt
    return (True, rank == n, rank)


def block_mat(A, B, C, D):
    m, n = len(A), len(D)
    out = mat_zero(m + n, m + n)
    for i in range(m):
        for j in range(m):
            out[i][j] = A[i][j]
        for j in range(n):
            out[i][m + j] = B[i][j]
    for i in range(n):
        for j in range(m):
            out[m + i][j] = C[i][j]
        for j in range(n):
            out[m + i][m + j] = D[i][j]
    return out


def submat(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def schur_complement(Sig_XX, Sig_XY, Sig_YY):
    """Exact Sigma_{X|Y} = Sigma_XX - Sigma_XY Sigma_YY^{-1} Sigma_YX and B = Sigma_XX - Sigma_{X|Y}."""
    inv_YY = inv_exact(Sig_YY)
    B = mat_mul(mat_mul(Sig_XY, inv_YY), mat_T(Sig_XY))
    return mat_sub(Sig_XX, B), B


def woodbury_downdate(Sig, a, sigma2):
    """Exact rank-1 Gaussian conditioning downdate:
    Sig' = Sig - (Sig a)(Sig a)^T / (a^T Sig a + sigma2).
    """
    Sa = mat_vec(Sig, a)
    denom = vec_dot(a, Sa) + sigma2
    return mat_sub(Sig, mat_scale(F(1) / denom, vec_outer(Sa, Sa)))


def schur_snr(a, Sig_XX, Sig_X_given_Y, sigma2):
    """Exact rational Schur-SNR:
    S(a) = (a^T B a) / (a^T Sigma_{X|Y} a + sigma2 * ||a||^2)
    so that exp(2 I(Y; o)) = 1 + S(a) = (a^T Sigma_XX a + sigma2 ||a||^2) / (a^T Sigma_{X|Y} a + sigma2 ||a||^2).
    """
    B = mat_sub(Sig_XX, Sig_X_given_Y)
    aa = vec_dot(a, a)
    num = quad(B, a)
    den = quad(Sig_X_given_Y, a) + sigma2 * aa
    return num / den


def eig_ratio(a, Sig_XX, Sig_X_given_Y, sigma2):
    """Exact exp(2 I(Y; o)) = (a^T Sigma_XX a + sigma2 ||a||^2) / (a^T Sigma_{X|Y} a + sigma2 ||a||^2)."""
    aa = vec_dot(a, a)
    return (quad(Sig_XX, a) + sigma2 * aa) / (quad(Sig_X_given_Y, a) + sigma2 * aa)


# ---------------------------------------------------------------------------
# Verification harness (ZERO bare asserts)
# ---------------------------------------------------------------------------

class Verifier:
    def __init__(self):
        self.passed = 0
        self.failed = 0
        self.logs = []

    def check(self, name, cond, detail=""):
        if cond:
            self.passed += 1
            self.logs.append(f"PASS [{name}] {detail}".rstrip())
        else:
            self.failed += 1
            self.logs.append(f"FAIL [{name}] {detail}".rstrip())
        return bool(cond)


def run_all():
    V = Verifier()

    # =======================================================================
    # PART 1 (SEIG-1): Woodbury-Schur Commutation & Multi-Step Telescoping Chain Rule
    # =======================================================================
    # 3D sensor X (d=3) + 2D target Y (k=2) with correlated nuisance U (5x5 joint PD matrix!)
    # Construct joint covariance from exact integer factor L: W = (X_0, X_1, X_2, Y_0, Y_1) = L z
    L_joint = [
        [F(2), F(1), F(0), F(3), F(1)],
        [F(1), F(2), F(1), F(-2), F(2)],
        [F(0), F(1), F(2), F(1), F(-3)],
        [F(1), F(0), F(0), F(1), F(0)],
        [F(0), F(1), F(0), F(0), F(1)],
    ]
    Sig_joint_0 = mat_mul(L_joint, mat_T(L_joint))
    _, pd_j0, _ = is_psd_exact(Sig_joint_0)
    Sig_XX_0 = submat(Sig_joint_0, [0, 1, 2], [0, 1, 2])
    Sig_XY_0 = submat(Sig_joint_0, [0, 1, 2], [3, 4])
    Sig_YY_0 = submat(Sig_joint_0, [3, 4], [3, 4])
    Sig_XgY_0, B_0 = schur_complement(Sig_XX_0, Sig_XY_0, Sig_YY_0)
    psd_s0, _, _ = is_psd_exact(Sig_XgY_0)
    V.check("SEIG1_joint_PD_and_Schur_PSD", pd_j0 and psd_s0, f"5x5 joint PD, det(Sig_YY_0)={det_exact(Sig_YY_0)}")

    # Apply 3 sequential probes (a_0, a_1, a_2) with distinct noise variances (sigma_t^2)
    # Compare Path 1 (joint 5x5 Woodbury on (a_t, 0, 0) -> Schur complement)
    # vs Path 2 (independent 3x3 Woodbury on Sig_XX and Sig_X|Y) AND verify telescoping determinant ratio!
    probes = [
        ([F(1), F(-1), F(2)], F(1, 2)),
        ([F(2), F(1), F(-1)], F(1, 3)),
        ([F(-1), F(3), F(1)], F(2, 5)),
    ]
    Sig_j = [row[:] for row in Sig_joint_0]
    Sig_XX = [row[:] for row in Sig_XX_0]
    Sig_XgY = [row[:] for row in Sig_XgY_0]
    prod_gain = F(1)
    commute_ok = True
    psd_pres_ok = True

    for t_idx, (a_t, sig2_t) in enumerate(probes):
        # Single-step gain ratio BEFORE downdate (NOTE: unnormalized probes use raw sigma2_t, not sigma2*||a||^2!)
        g_t = (quad(Sig_XX, a_t) + sig2_t) / (quad(Sig_XgY, a_t) + sig2_t)
        prod_gain *= g_t

        # Path 1: 5x5 joint Woodbury with augmented probe (a_t, 0, 0)
        a_aug = a_t + [F(0), F(0)]
        Sig_j = woodbury_downdate(Sig_j, a_aug, sig2_t)
        j_XX = submat(Sig_j, [0, 1, 2], [0, 1, 2])
        j_XY = submat(Sig_j, [0, 1, 2], [3, 4])
        j_YY = submat(Sig_j, [3, 4], [3, 4])
        j_XgY, _ = schur_complement(j_XX, j_XY, j_YY)

        # Path 2: Independent 3x3 Woodbury downdates on Sig_XX and Sig_XgY
        Sig_XX = woodbury_downdate(Sig_XX, a_t, sig2_t)
        Sig_XgY = woodbury_downdate(Sig_XgY, a_t, sig2_t)

        if Sig_XX != j_XX or Sig_XgY != j_XgY:
            commute_ok = False
        if not (is_psd_exact(Sig_XX)[0] and is_psd_exact(Sig_XgY)[0]):
            psd_pres_ok = False

    det_YY_ratio = det_exact(Sig_YY_0) / det_exact(submat(Sig_j, [3, 4], [3, 4]))
    # Batch 3x3 determinant ratio: det(D_sig + A Sig_XX_0 A^T) / det(D_sig + A Sig_XgY_0 A^T)
    A_mat = [p[0] for p in probes]
    D_sig = [[probes[i][1] if i == j else F(0) for j in range(3)] for i in range(3)]
    batch_num = det_exact(mat_add(D_sig, mat_mul(mat_mul(A_mat, Sig_XX_0), mat_T(A_mat))))
    batch_den = det_exact(mat_add(D_sig, mat_mul(mat_mul(A_mat, Sig_XgY_0), mat_T(A_mat))))
    batch_ratio = batch_num / batch_den
    V.check("SEIG1_woodbury_schur_commutation", commute_ok and psd_pres_ok, "3-step Path1(joint->Schur) == Path2(parallel 3x3 Woodbury) bit-exact")
    V.check(
        "SEIG1_multistep_telescoping_chain_rule",
        prod_gain == det_YY_ratio and prod_gain == batch_ratio,
        f"prod(1+S_t) == det(Sig_YY0)/det(Sig_YY3) == batch_det_ratio == {prod_gain}",
    )

    # =======================================================================
    # PART 2 (SEIG-2 / Theorem 1): Correlated Nuisance Domination Collapse
    # =======================================================================
    # Model: X_1 = Y + rho*M*U, X_2 = M*U (Y, U iid N(0,1)), noise sigma2
    # Exact matrices: Sig_XX = [[1 + rho^2 M^2, rho M^2], [rho M^2, M^2]],
    # B = [[1, 0], [0, 0]], Sig_X|Y = M^2 [[rho^2, rho], [rho, 1]]
    def make_corr_nuis(rho, M):
        Sig_XX = [[F(1) + rho * rho * M * M, rho * M * M], [rho * M * M, M * M]]
        Sig_XY = [[F(1)], [F(0)]]
        Sig_YY = [[F(1)]]
        Sig_XgY, B = schur_complement(Sig_XX, Sig_XY, Sig_YY)
        return Sig_XX, Sig_XY, Sig_YY, Sig_XgY, B

    # Test across multiple exact rational (rho, M, sigma2) regimes
    t1_cases = [
        ("rho=1_M=10_sig2=1/10", F(1), F(10), F(1, 10)),
        ("rho=4/5_M=20_sig2=1/10", F(4, 5), F(20), F(1, 10)),
        ("rho=2_M=50_sig2=1/4", F(2), F(50), F(1, 4)),
    ]
    for label, rho, M, sig2 in t1_cases:
        Sig_XX, Sig_XY, Sig_YY, Sig_XgY, B = make_corr_nuis(rho, M)
        # Exact optimal Schur-EIG probe: a* = (sig2 + M^2, -rho*M^2)
        a_opt = [sig2 + M * M, -rho * M * M]
        a_naive = [F(1), F(0)]
        a_world = [rho, F(1)]  # exact nuisance direction / asymptotic top eigenvector of Sig_XX!

        # Verify a_opt satisfies exact generalized eigen-equation (Sig_X|Y + sig2 I) a_opt == c * e_1
        lhs_vec = mat_vec(mat_add(Sig_XgY, mat_scale(sig2, mat_eye(2))), a_opt)
        eig_ok = (lhs_vec[1] == 0 and lhs_vec[0] > 0)

        s_opt = schur_snr(a_opt, Sig_XX, Sig_XgY, sig2)
        s_naive = schur_snr(a_naive, Sig_XX, Sig_XgY, sig2)
        s_world = schur_snr(a_world, Sig_XX, Sig_XgY, sig2)

        # Closed-form identities:
        exp_opt = (sig2 + M * M) / (sig2 * (sig2 + M * M * (F(1) + rho * rho)))
        exp_naive = F(1) / (rho * rho * M * M + sig2)
        exp_world = (rho * rho) / (M * M * (F(1) + rho * rho) ** 2 + sig2 * (F(1) + rho * rho))
        exp_ratio = F(1) + (rho * rho * (M ** 4)) / (sig2 * (sig2 + M * M * (F(1) + rho * rho)))

        # Verify global optimality of a_opt against dense rational probe sweep
        sweep_ok = True
        for k_num in range(-10, 11):
            a_test = [F(1), F(k_num, 5)]
            if schur_snr(a_test, Sig_XX, Sig_XgY, sig2) > s_opt:
                sweep_ok = False
        if schur_snr([F(0), F(1)], Sig_XX, Sig_XgY, sig2) > s_opt:
            sweep_ok = False

        ok = (
            eig_ok and sweep_ok
            and s_opt == exp_opt and s_naive == exp_naive and s_world == exp_world
            and (s_opt / s_naive) == exp_ratio
            and s_opt > F(100) * s_naive and s_opt > F(100) * s_world
        )
        V.check(
            f"SEIG2_T1_{label}",
            ok,
            f"S_opt={s_opt}, S_naive={s_naive}, S_world={s_world}, opt/naive={s_opt/s_naive}",
        )

    # =======================================================================
    # PART 3 (SEIG-3 / Theorem 2): Exact Counterfactual Reversal & Zero Sham Shift
    # =======================================================================
    rho_r, M_r, sig2_r = F(1), F(10), F(1, 10)
    Sig_XX_r, Sig_XY_r, Sig_YY_r, Sig_XgY_r, B_Y = make_corr_nuis(rho_r, M_r)
    # 3a. Target sham invariance: transform 2D target Y -> T_Y Y on 5x5 joint model (any invertible T_Y)
    T_Y = [[F(3), F(-2)], [F(1), F(5)]]  # det = 17 != 0
    Sig_XY_sham = mat_mul(Sig_XY_0, mat_T(T_Y))
    Sig_YY_sham = mat_mul(mat_mul(T_Y, Sig_YY_0), mat_T(T_Y))
    Sig_XgY_sham, B_sham = schur_complement(Sig_XX_0, Sig_XY_sham, Sig_YY_sham)
    sham_2d_ok = (Sig_XgY_sham == Sig_XgY_0 and B_sham == B_0)
    for a_t, s2_t in probes:
        if schur_snr(a_t, Sig_XX_0, Sig_XgY_sham, s2_t) != schur_snr(a_t, Sig_XX_0, Sig_XgY_0, s2_t):
            sham_2d_ok = False
    V.check("SEIG3_T2_GL2_target_sham_invariance", sham_2d_ok, "T_Y=[[3,-2],[1,5]] (det=17) leaves Sig_{X|Y}, B, and all SNRs identically invariant")

    # 3b. Orthogonal sensor coordinate sham invariance: X -> Q X, a -> Q a (Q orthogonal rational matrix!)
    # Rational orthogonal matrix Q = (1/5) [[3, -4], [4, 3]] (exact 3-4-5 Pythagorean rotation!)
    Q_rot = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    Sig_XX_rot = mat_mul(mat_mul(Q_rot, Sig_XX_r), mat_T(Q_rot))
    Sig_XY_rot = mat_mul(Q_rot, Sig_XY_r)
    Sig_XgY_rot, _ = schur_complement(Sig_XX_rot, Sig_XY_rot, Sig_YY_r)
    a_opt_r = [sig2_r + M_r * M_r, -rho_r * M_r * M_r]
    a_opt_rot = mat_vec(Q_rot, a_opt_r)
    rot_ok = (
        mat_mul(Q_rot, mat_T(Q_rot)) == mat_eye(2)
        and schur_snr(a_opt_rot, Sig_XX_rot, Sig_XgY_rot, sig2_r) == schur_snr(a_opt_r, Sig_XX_r, Sig_XgY_r, sig2_r)
    )
    V.check("SEIG3_T2_orthogonal_sensor_invariance", rot_ok, "Pythagorean Q=(1/5)[[3,-4],[4,3]] preserves exact Schur-SNR")

    # 3c. Invertible nuisance reparameterization U -> c*U (c = -7/3 != 0) keeping sensor X = (Y + rho*M*U, M*U) fixed
    # Observe: Sigma_{X, U'} = c Sigma_{XU}, Sigma_{U'U'} = c^2 -> B_U and Sigma_{X|Y} both unchanged!
    c_nuis = F(-7, 3)
    Sig_XU = [[rho_r * M_r], [M_r]]
    Sig_UU = [[F(1)]]
    Sig_XgU, B_U = schur_complement(Sig_XX_r, Sig_XU, Sig_UU)
    Sig_XgU_sham, B_U_sham = schur_complement(Sig_XX_r, mat_scale(c_nuis, Sig_XU), mat_scale(c_nuis * c_nuis, Sig_UU))
    V.check("SEIG3_T2_nuisance_reparam_invariance", Sig_XgU == Sig_XgU_sham and B_U == B_U_sham, "U -> (-7/3)U leaves Sig_{X|U} and B_U identical")

    # 3d. Exact Counterfactual Target Reversal (Target Y vs Target U on identical world Sig_XX_r!)
    # Discrete 2-probe deck: p1 = (1, -1) [whitening target probe], p2 = (0, 1) [pure nuisance probe]
    p1 = [F(1), -rho_r]
    p2 = [F(0), F(1)]
    # Target Y:
    sY_p1 = schur_snr(p1, Sig_XX_r, Sig_XgY_r, sig2_r)
    sY_p2 = schur_snr(p2, Sig_XX_r, Sig_XgY_r, sig2_r)
    # Target U (same world Sig_XX_r!):
    sU_p1 = schur_snr(p1, Sig_XX_r, Sig_XgU, sig2_r)
    sU_p2 = schur_snr(p2, Sig_XX_r, Sig_XgU, sig2_r)
    # Continuous optimal probe for U: a*(U) = (rho*sig2, 1 + sig2)
    a_opt_U = [rho_r * sig2_r, F(1) + sig2_r]
    lhs_U = mat_vec(mat_add(Sig_XgU, mat_scale(sig2_r, mat_eye(2))), a_opt_U)
    # Check exact generalized eigen-equation: (Sig_{X|U} + sig2 I) a*(U) propto Sig_XU = (rho M, M)
    eig_U_ok = (lhs_U[0] * Sig_XU[1][0] == lhs_U[1] * Sig_XU[0][0])
    sU_opt = schur_snr(a_opt_U, Sig_XX_r, Sig_XgU, sig2_r)
    V.check(
        "SEIG3_T2_exact_counterfactual_reversal",
        sY_p1 == F(5) and sY_p2 == 0 and sU_p1 == 0 and sU_p2 == F(1000) and eig_U_ok and sU_opt > sU_p2,
        f"Target Y: S(p1)={sY_p1} > S(p2)={sY_p2}; Target U: S(p1)={sU_p1} < S(p2)={sU_p2} < S*(U)={sU_opt}",
    )

    # =======================================================================
    # PART 4 (SEIG-4 / Theorem 3): Exact Noise-Misspecification Sensitivity Bound
    # =======================================================================
    # True noise sig2, assumed hat_sig2 = kappa * sig2 -> probe hat_a = (hat_sig2 + M^2, -rho M^2)
    # Verify exact relative loss identity:
    # 1 - S_true(hat_a)/S* == rho^2 M^4 sig2 (hat_sig2 - sig2)^2 / [(sig2 + M^2) * (rho^2 M^2 hat_sig2^2 + sig2*((hat_sig2 + M^2)^2 + rho^2 M^4))]
    rho_m, M_m, sig2_m = F(1), F(10), F(1, 10)
    Sig_XX_m, _, _, Sig_XgY_m, _ = make_corr_nuis(rho_m, M_m)
    a_star_m = [sig2_m + M_m * M_m, -rho_m * M_m * M_m]
    s_star_m = schur_snr(a_star_m, Sig_XX_m, Sig_XgY_m, sig2_m)

    misspec_ok = True
    losses = {}
    for k_label, kappa in [
        ("under_100x", F(1, 100)),
        ("under_10x", F(1, 10)),
        ("exact_1x", F(1)),
        ("over_10x", F(10)),
        ("over_100x", F(100)),
        ("collapse_10000x", F(10000)),
    ]:
        hs2 = kappa * sig2_m
        a_hat = [hs2 + M_m * M_m, -rho_m * M_m * M_m]
        s_hat = schur_snr(a_hat, Sig_XX_m, Sig_XgY_m, sig2_m)
        rel_loss = F(1) - s_hat / s_star_m
        # Exact closed-form identity (no extra sig2 factor in numerator!):
        # 1 - S_true(hat_a)/S* == rho^2 M^4 (hat_sig2 - sig2)^2 / [(sig2 + M^2)*(rho^2 M^2 hat_sig2^2 + sig2*((hat_sig2+M^2)^2 + rho^2 M^4))]
        num = (rho_m ** 2) * (M_m ** 4) * ((hs2 - sig2_m) ** 2)
        den = (sig2_m + M_m * M_m) * (
            (rho_m ** 2) * (M_m ** 2) * (hs2 ** 2)
            + sig2_m * ((hs2 + M_m * M_m) ** 2 + (rho_m ** 2) * (M_m ** 4))
        )
        if rel_loss != num / den:
            misspec_ok = False
        losses[k_label] = rel_loss

    V.check("SEIG4_T3_exact_misspec_identity", misspec_ok, "6/6 kappa values match closed-form quadratic-in-(hat_sig2 - sig2) loss identically")
    V.check(
        "SEIG4_T3_asymmetric_self_shielding",
        losses["under_100x"] < F(1, 2000)
        and losses["under_10x"] < F(1, 2000)
        and losses["exact_1x"] == 0
        and losses["over_10x"] < F(1, 25)
        and losses["over_100x"] > F(3, 4)
        and losses["collapse_10000x"] > F(99, 100),
        f"under_100x={losses['under_100x']} (<5e-4), over_10x={losses['over_10x']} (<4%), over_100x={losses['over_100x']} (>75%), over_10000x={losses['collapse_10000x']} (>99%!)",
    )

    # =======================================================================
    # PART 5 (SEIG-5 / Theorem 4): Partial-Covariance Minimax Probe (Direction 5 Bridge!)
    # =======================================================================
    # Sensors (X_1, X_2) with known target correlations r = (4/5, 3/5) (s = (3/5, 4/5)), noise sig2 = 1/25.
    # Unobserved cross-sensor correlation c = Corr(X_1, X_2).
    # By Direction 5 (K_3 - e): PSD iff c in [r1*r2 - s1*s2, r1*r2 + s1*s2] = [0, 24/25].
    r1, r2 = F(4, 5), F(3, 5)
    s1, s2 = F(3, 5), F(4, 5)
    sig2_p = F(1, 25)
    c_lo_k3 = r1 * r2 - s1 * s2  # 0
    c_hi_k3 = r1 * r2 + s1 * s2  # 24/25

    def sig_xgy_c(c_val):
        return [[F(1) - r1 * r1, c_val - r1 * r2], [c_val - r1 * r2, F(1) - r2 * r2]]

    def sig_xx_c(c_val):
        return [[F(1), c_val], [c_val, F(1)]]

    def worst_snr_interval(a, c_lo, c_hi):
        # Since a^T Sig_{X|Y}(c) a is affine in c, minimum SNR over [c_lo, c_hi] is attained at an endpoint!
        s_lo = schur_snr(a, sig_xx_c(c_lo), sig_xgy_c(c_lo), sig2_p)
        s_hi = schur_snr(a, sig_xx_c(c_hi), sig_xgy_c(c_hi), sig2_p)
        return s_lo if s_lo <= s_hi else s_hi

    # Verify PSD endpoints of [0, 24/25] (and non-PSD outside!)
    psd_lo, _, rnk_lo = is_psd_exact(sig_xgy_c(c_lo_k3))
    psd_hi, _, rnk_hi = is_psd_exact(sig_xgy_c(c_hi_k3))
    psd_out, _, _ = is_psd_exact(sig_xgy_c(F(25, 25)))
    V.check("SEIG5_K3_PSD_interval_exact", psd_lo and psd_hi and rnk_lo == 1 and rnk_hi == 1 and not psd_out, "Sig_{X|Y}(c) PSD iff c in [0, 24/25]")

    # Regime 1 (Unconstrained K_3 - e, c in [0, 24/25]):
    # Single sensor e_1 = (1, 0) has exact constant SNR 8/5; naive c=0 probe a_+ = (1, 1) collapses to 49/51 < 8/5!
    e1_p = [F(1), F(0)]
    a_plus = [F(1), F(1)]
    s_e1 = worst_snr_interval(e1_p, c_lo_k3, c_hi_k3)
    s_naive_c0 = schur_snr(a_plus, sig_xx_c(F(0)), sig_xgy_c(F(0)), sig2_p)  # optimistic 49/3
    s_naive_wc = worst_snr_interval(a_plus, c_lo_k3, c_hi_k3)               # collapses to 49/51!
    # Verify e_1 is exact global minimax optimum across a grid of rational probes (a_1, a_2)
    # Proof via exact directional derivatives at a_2 = 0:
    # d/da_2 S((1, a_2); 24/25)|_{a_2=0} = -36/25 < 0; d/da_2 S((1, a_2); 0)|_{a_2=0} = +156/25 > 0!
    k3_saddle_ok = True
    for num in range(-20, 21):
        a_cand = [F(1), F(num, 10)]
        if worst_snr_interval(a_cand, c_lo_k3, c_hi_k3) > s_e1:
            k3_saddle_ok = False
    if worst_snr_interval([F(0), F(1)], c_lo_k3, c_hi_k3) > s_e1:
        k3_saddle_ok = False
    V.check(
        "SEIG5_T4_Regime1_K3_minimax_saddle",
        s_e1 == F(8, 5) and s_naive_c0 == F(49, 3) and s_naive_wc == F(49, 51) and k3_saddle_ok,
        f"c in [0,24/25]: e1 minimax S*={s_e1}; naive a_+=(1,1) looks {s_naive_c0} at c=0 but collapses to {s_naive_wc}!",
    )

    # Regime 2 (C_4 PSD-Constrained by 4th Anchor Z with d = (3/5, -3/5) -> c in [-1, 7/25] cap [0, 24/25] = [0, 7/25]!):
    d1, d2 = F(3, 5), F(-3, 5)
    c_hi_c4 = d1 * d2 + F(4, 5) * F(4, 5)  # -9/25 + 16/25 = 7/25!
    # Verify 4x4 C_4 anchor completion at c = 7/25 IS PSD!
    X_c4_7_25 = [
        [F(1), r1, r2, (r1 * d1 + r2 * d2 - (r1 * d2 + r2 * d1) * c_hi_c4) / (F(1) - c_hi_c4 * c_hi_c4)],
        [r1, F(1), c_hi_c4, d1],
        [r2, c_hi_c4, F(1), d2],
        [(r1 * d1 + r2 * d2 - (r1 * d2 + r2 * d1) * c_hi_c4) / (F(1) - c_hi_c4 * c_hi_c4), d1, d2, F(1)],
    ]
    psd_c4_7_25, _, _ = is_psd_exact(X_c4_7_25)
    # Exact interior saddle point on [0, 7/25]: a* = (Sig_{X|Y}(7/25) + sig2 I)^{-1} r = (83, 50) (both > 0!)
    a_c4_opt = [F(83), F(50)]
    lhs_c4 = mat_vec(mat_add(sig_xgy_c(c_hi_c4), mat_scale(sig2_p, mat_eye(2))), a_c4_opt)
    eig_c4_ok = (lhs_c4[0] * r2 == lhs_c4[1] * r1)
    s_c4_opt = worst_snr_interval(a_c4_opt, c_lo_k3, c_hi_c4)
    s_c4_plus = worst_snr_interval(a_plus, c_lo_k3, c_hi_c4)
    # Verify global minimax optimality of a_c4_opt over [0, 7/25]:
    # Since a_c4_opt > 0, its worst c is 7/25, AND it maximizes S(a; 7/25) globally over ALL a in R^2!
    # Therefore for ANY a in R^2: min_{c in [0, 7/25]} S(a; c) <= S(a; 7/25) <= S(a_c4_opt; 7/25) = min_{c in [0, 7/25]} S(a_c4_opt; c)!
    c4_saddle_ok = (
        s_c4_opt == schur_snr(a_c4_opt, sig_xx_c(c_hi_c4), sig_xgy_c(c_hi_c4), sig2_p)
        and s_c4_opt == F(482, 145)
        and s_c4_plus == F(49, 17)
        and s_c4_opt > F(2) * s_e1
    )
    V.check(
        "SEIG5_T4_Regime2_C4_superadditive_saddle",
        psd_c4_7_25 and c_hi_c4 == F(7, 25) and eig_c4_ok and c4_saddle_ok,
        f"C_4 anchor tightens c in [0,7/25]: exact interior saddle a*=(83,50) gives S*={s_c4_opt} (>2x e1={s_e1}!), a_+={s_c4_plus}",
    )

    # Regime 3 (Direction 5 PCC-6 Mandatory-Negativity Super-Additive Boost: c in [-11/15, -1/3]):
    # Pair r1 = r2 = 2/3 (path 0-1-2-3 with X_{01}=X_{12}=X_{23}=2/3, X_{02}=X_{13}=0 forces c = X_{03} <= -1/3!)
    # Compare single sensor e_1 vs combined a_+ = (1, 1) when target correlates with X_1, X_2 at r = (1/2, 1/2), sig2 = 1/10!
    r_m = F(1, 2)
    sig2_mn = F(1, 10)
    def snr_sym(a, c_val):
        S_xgy = [[F(1) - r_m * r_m, c_val - r_m * r_m], [c_val - r_m * r_m, F(1) - r_m * r_m]]
        S_xx = [[F(1), c_val], [c_val, F(1)]]
        return schur_snr(a, S_xx, S_xgy, sig2_mn)
    # Without mandatory negativity (c in [-1/2, 1]): worst c for a_+ is c = 1
    s_mn_e1 = snr_sym([F(1), F(0)], F(0))        # (1/4)/(3/4 + 1/10) = 5/17
    s_mn_uncon = snr_sym([F(1), F(1)], F(1))     # 1/(3 + 1/5) = 5/16
    # With Direction 5 PCC-6 mandatory negativity (c <= -1/3, verified PSD at c=-1/3 since -1/2 <= -1/3 <= 1):
    s_mn_forced = snr_sym([F(1), F(1)], F(-1, 3))  # 1/(3/2 + 2*(-1/3 - 1/4) + 1/5) = 1/(3/2 - 7/6 + 1/5) = 1/(16/30) = 15/8!
    V.check(
        "SEIG5_T4_Regime3_PCC6_mandatory_negativity_boost",
        s_mn_e1 == F(5, 17) and s_mn_uncon == F(5, 16) and s_mn_forced == F(15, 8) and s_mn_forced == F(6) * s_mn_uncon,
        f"PCC-6 forced c<=-1/3 boosts worst-case S(1,1) by EXACT 6x ({s_mn_uncon} -> {s_mn_forced}, vs e1={s_mn_e1})!",
    )

    # =======================================================================
    # PART 6: 7 Planted Faults (Oracle Must Catch Every Single Corruption)
    # =======================================================================
    faults_caught = 0

    # FAULT-1: Use wrong sign (+) in Woodbury downdate -> breaks commutation with joint Schur!
    Sa0 = mat_vec(Sig_XX_0, probes[0][0])
    Sig_XX_bad = mat_add(Sig_XX_0, mat_scale(F(1) / (vec_dot(probes[0][0], Sa0) + probes[0][1]), vec_outer(Sa0, Sa0)))
    Sig_j_good = woodbury_downdate(Sig_joint_0, probes[0][0] + [F(0), F(0)], probes[0][1])
    if Sig_XX_bad != submat(Sig_j_good, [0, 1, 2], [0, 1, 2]):
        faults_caught += 1
        V.check("FAULT_1_woodbury_sign_flip_caught", True, "caught + instead of - in Woodbury downdate")
    else:
        V.check("FAULT_1_woodbury_sign_flip_caught", False, "missed fault 1")

    # FAULT-2: Replace exact Schur-EIG probe with Naive Target Projection (1, 0) on Theorem 1 -> SNR collapses >500x!
    Sig_XX_1, _, _, Sig_XgY_1, _ = make_corr_nuis(F(1), F(10))
    if schur_snr([F(1), F(0)], Sig_XX_1, Sig_XgY_1, F(1, 10)) < F(1, 50) * schur_snr([F(1001, 10), F(-100)], Sig_XX_1, Sig_XgY_1, F(1, 10)):
        faults_caught += 1
        V.check("FAULT_2_naive_projection_collapse_caught", True, "caught >500x SNR collapse of unwhitened target projection")
    else:
        V.check("FAULT_2_naive_projection_collapse_caught", False, "missed fault 2")

    # FAULT-3: Non-orthogonal sensor transform A = diag(1, 2) does NOT preserve unit-norm fixed-sigma^2 SNR!
    A_nonorth = [[F(1), F(0)], [F(0), F(2)]]
    Sig_XX_no = mat_mul(mat_mul(A_nonorth, Sig_XX_r), mat_T(A_nonorth))
    Sig_XY_no = mat_mul(A_nonorth, Sig_XY_r)
    Sig_XgY_no, _ = schur_complement(Sig_XX_no, Sig_XY_no, Sig_YY_r)
    if schur_snr(mat_vec(A_nonorth, a_opt_r), Sig_XX_no, Sig_XgY_no, sig2_r) != schur_snr(a_opt_r, Sig_XX_r, Sig_XgY_r, sig2_r):
        faults_caught += 1
        V.check("FAULT_3_nonorthogonal_sensor_break_caught", True, "caught non-invariance under anisotropic diag(1,2) sensor scaling")
    else:
        V.check("FAULT_3_nonorthogonal_sensor_break_caught", False, "missed fault 3")

    # FAULT-4: Keep target-Y probe p1 = (1, -1) after counterfactual reversal to target U -> scores 0!
    if schur_snr(p1, Sig_XX_r, Sig_XgU, sig2_r) == 0:
        faults_caught += 1
        V.check("FAULT_4_stale_probe_after_reversal_caught", True, "caught zero SNR of un-reversed probe p1 under target U")
    else:
        V.check("FAULT_4_stale_probe_after_reversal_caught", False, "missed fault 4")

    # FAULT-5: Overestimate noise past M^2 (kappa = 10000) -> collapses >80% of optimal SNR!
    if losses["collapse_10000x"] > F(4, 5):
        faults_caught += 1
        V.check("FAULT_5_noise_overestimation_collapse_caught", True, f"caught >80% SNR collapse ({losses['collapse_10000x']}) when hat_sig2 >> M^2")
    else:
        V.check("FAULT_5_noise_overestimation_collapse_caught", False, "missed fault 5")

    # FAULT-6: Use naive plug-in c=0 probe a_+ = (1, 1) on unconstrained K_3-e -> fails minimax gate against e_1!
    if worst_snr_interval(a_plus, c_lo_k3, c_hi_k3) < s_e1:
        faults_caught += 1
        V.check("FAULT_6_naive_plugin_minimax_failure_caught", True, f"caught c=0 plug-in collapse ({s_naive_wc} < e1={s_e1})")
    else:
        V.check("FAULT_6_naive_plugin_minimax_failure_caught", False, "missed fault 6")

    # FAULT-7: Corrupt C_4 anchor outside PSD interval (c = 1 > 24/25) -> fails PSD check!
    if not is_psd_exact(sig_xgy_c(F(1)))[0]:
        faults_caught += 1
        V.check("FAULT_7_non_psd_cross_corr_caught", True, "caught non-PSD cross-correlation c=1 outside [0, 24/25]")
    else:
        V.check("FAULT_7_non_psd_cross_corr_caught", False, "missed fault 7")

    V.check("SUMMARY_FAULTS_ALL_CAUGHT", faults_caught == 7, f"planted faults caught = {faults_caught}/7")

    for line in V.logs:
        print(line)
    print(f"TOTAL_CHECKS={V.passed + V.failed} PASSED={V.passed} FAILED={V.failed} FAULTS_CAUGHT={faults_caught}/7")
    return 0 if V.failed == 0 else 1


if __name__ == "__main__":
    sys.exit(run_all())
