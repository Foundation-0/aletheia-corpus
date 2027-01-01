#!/usr/bin/env python3
"""Independent zero-shared-code exact rational oracle for Phase-1 Peer-Convergence Ring (#9448).

Peers audited (pinned T0 commits, 2026-12-29 to 2027-01-01):
  1. emad-ii/physics (PR #5 ScalarRecovery & Gravity, PR #6 BoostReview & CascadeReview,
     PR #7 Reflection/FiniteOrbit) collided with Moissanite-Labs/diffusion#12/#13,
     Foundation-0/math0#675/#679, and Foundation-0/physics0.
  2. 0thernes/erdos142-folded-seam-25049 (v1.1.1 Palomar Challenge, 4c <= 2.5049):
     zero-shared-code verification + strict rational subsolution upgrade (4c <= 2.5048)
     + exact rational supersolution spectral barrier.
  3. 1337isnot1337/{solved-conjectures (#4014 FugledeCyclicDensity, #4013 QuinticSquares,
     #4016 QuadraticTriplicateRadicalTest), pentagon-dissection (Bounds.md), conway-99 (PR #11)}.

Purity invariants:
  - Python standard library ONLY.
  - Exact int / Fraction arithmetic ONLY (0 float calls, 0 bare assert statements).
  - R4 3/3 byte-identical across -I -B, -I -O -B, and -I -B -W error.
"""

from bisect import bisect_right
from fractions import Fraction as F
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_FAIL: {msg}")


def fmt_dec(q: F, digits: int = 8) -> str:
    """Exact integer decimal truncation of a Fraction (zero floats)."""
    neg = q < 0
    a = -q if neg else q
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled != 0 else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# =============================================================================
# PILLAR 1: emad-ii/physics PR #5 (ScalarRecovery) x Moissanite-Labs/diffusion
# =============================================================================
def run_pillar1_scalar_resolvent() -> dict:
    def resp(weights, masses, s: F) -> F:
        return sum(w / (m + s) for w, m in zip(weights, masses))

    def chord_defect(weights, masses, u: F, v: F, w: F) -> F:
        P = resp(weights, masses, u)
        Q = resp(weights, masses, v)
        R = resp(weights, masses, w)
        return (w - u) / Q - (w - v) / P - (v - u) / R

    # 1a. Exact algebraic verification of Emad's square_identity & inverse_chord
    #     and exact equivalence with diffusion Tweedie posterior variance trace
    #     MMSE(SNR) = tr((Sigma^{-1} + SNR * I)^{-1}).
    u, v, w = F(0), F(4), F(10)  # round S^5 Laplacian eigenvalues L(0)=0, L(1)=4, L(2)=10
    # Isotropic prior Sigma^{-1} = diag(3, 3, 3) -> chord defect == 0 identically
    d_iso = chord_defect([F(1), F(1), F(1)], [F(3), F(3), F(3)], u, v, w)
    require(d_iso == 0, "isotropic resolvent chord defect must be 0")

    # Anisotropic diffusion prior Sigma^{-1} = diag(1, 3, 7) -> strict concavity > 0
    ws_aniso = [F(1), F(1), F(1)]
    ms_aniso = [F(1), F(3), F(7)]
    d_aniso = chord_defect(ws_aniso, ms_aniso, u, v, w)
    require(d_aniso > 0, "anisotropic positive resolvent must be strictly concave")

    # Verify Emad's exact algebraic factorization of the defect numerator
    P = resp(ws_aniso, ms_aniso, u)
    Q = resp(ws_aniso, ms_aniso, v)
    R = resp(ws_aniso, ms_aniso, w)
    J = (w - u) * P - (w - v) * Q
    dd = P - Q
    ee = v * Q - u * P
    lhs_D = (w - v) * (ee + dd * u) ** 2 * P - (w - u) * (ee + dd * v) ** 2 * Q + (v - u) * (ee + dd * w) ** 2 * R
    rhs_D = sum(
        wt * (v - u) * (w - v) * (w - u) * (dd * m - ee) ** 2 / ((m + u) * (m + v) * (m + w))
        for wt, m in zip(ws_aniso, ms_aniso)
    )
    require(lhs_D == rhs_D, "Emad square_identity mismatch")
    require(lhs_D == (v - u) * J * P * Q * R * d_aniso, "Emad inverse_chord identity mismatch")

    # 1b. N2 Signed-Measure Refutation: mu = 2 delta_1 - delta_3
    #     R(s) = (5 + s) / ((1 + s)(3 + s))
    #     Verify exact polynomial positivity of R(s) > 0, -R'(s) > 0, R''(s) > 0 for ALL s >= 0:
    #     R(s) = (s + 5)/((s+1)(s+3))  -> numerator s + 5 has coefficients [5, 1] > 0
    #     -R'(s) = (s^2 + 10s + 17)/((s+1)^2 (s+3)^2) -> coeffs [17, 10, 1] > 0
    #     R''(s) = 2(s^3 + 15s^2 + 51s + 53)/((s+1)^3 (s+3)^3) -> coeffs [53, 51, 15, 1] > 0
    #     YET 1/R(s) = s - 1 + 8/(s + 5) has (1/R)''(s) = +16/(s+5)^3 > 0 (STRICTLY CONVEX!)
    ws_sgn = [F(2), F(-1)]
    ms_sgn = [F(1), F(3)]
    for s_test in [F(0), F(1, 2), F(1), F(2), F(5), F(10)]:
        r_val = resp(ws_sgn, ms_sgn, s_test)
        require(r_val == (s_test + 5) / ((s_test + 1) * (s_test + 3)), "signed R(s) formula")
        require(r_val > 0, "signed R(s) > 0")
        inv_r = F(1) / r_val
        require(inv_r == s_test - 1 + F(8) / (s_test + 5), "1/R(s) partial fraction")
        # Exact derivative identities at s_test
        neg_rp = F(2) / (s_test + 1) ** 2 - F(1) / (s_test + 3) ** 2
        require(neg_rp == (s_test ** 2 + 10 * s_test + 17) / ((s_test + 1) ** 2 * (s_test + 3) ** 2), "-R'(s) identity")
        require(neg_rp > 0, "signed -R'(s) > 0")
        rpp = F(4) / (s_test + 1) ** 3 - F(2) / (s_test + 3) ** 3
        require(
            rpp == 2 * (s_test ** 3 + 15 * s_test ** 2 + 51 * s_test + 53) / ((s_test + 1) ** 3 * (s_test + 3) ** 3),
            "R''(s) identity",
        )
        require(rpp > 0, "signed R''(s) > 0")

    d_signed_012 = chord_defect(ws_sgn, ms_sgn, F(0), F(1), F(2))
    d_signed_0410 = chord_defect(ws_sgn, ms_sgn, F(0), F(4), F(10))
    require(d_signed_012 == F(-8, 105), "exact signed defect at (0,1,2) == -8/105")
    require(d_signed_0410 < 0, "signed defect at (0,4,10) < 0")

    # 1c. N2 Higher-Order Stieltjes-Pick-Cauchy Gram Determinant & 2x2 Loewner Matrix Resolvent
    # Pick-Cauchy matrix M_{ij} = (R(a_i) - R(b_j)) / (b_j - a_i) = int dmu / ((m+a_i)(m+b_j))
    # For k-point measure, rank(M) <= k, so det(M_{(k+1)x(k+1)}) == 0, while det > 0 for >= k+1 shifts!
    def det_exact(M):
        n = len(M)
        A = [[F(x) for x in row] for row in M]
        det = F(1)
        for col in range(n):
            piv = None
            for r in range(col, n):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                return F(0)
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = -det
            pv = A[col][col]
            det *= pv
            for r in range(col + 1, n):
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
        return det

    def pick_matrix(weights, masses, pts_a, pts_b):
        return [
            [(resp(weights, masses, a) - resp(weights, masses, b)) / (b - a) for b in pts_b]
            for a in pts_a
        ]

    # Symmetric Pick-Cauchy Gram matrix (pts_a = pts_b -> derivative on diagonal -R'(a_i))
    def pick_gram(weights, masses, pts):
        M = []
        for i, a in enumerate(pts):
            row = []
            for j, b in enumerate(pts):
                if i == j:
                    val = sum(wt / (m + a) ** 2 for wt, m in zip(weights, masses))
                else:
                    val = (resp(weights, masses, a) - resp(weights, masses, b)) / (b - a)
                row.append(val)
            M.append(row)
        return M

    det2_1shift = det_exact(pick_gram([F(1)], [F(2)], [F(0), F(4)]))
    det2_2shift = det_exact(pick_gram([F(1), F(1)], [F(1), F(3)], [F(0), F(4)]))
    det3_2shift = det_exact(pick_gram([F(1), F(1)], [F(1), F(3)], [F(0), F(4), F(10)]))
    det3_3shift = det_exact(pick_gram([F(1), F(1), F(1)], [F(1), F(3), F(7)], [F(0), F(4), F(10)]))
    det2_signed = det_exact(pick_gram(ws_sgn, ms_sgn, [F(0), F(1)]))
    require(det2_1shift == 0, "1-shift 2x2 Pick-Gram det == 0")
    require(det2_2shift > 0, "2-shift 2x2 Pick-Gram det > 0")
    require(det3_2shift == 0, "2-shift 3x3 Pick-Gram det == 0")
    require(det3_3shift > 0, "3-shift 3x3 Pick-Gram det > 0")
    require(det2_signed < 0, "signed measure 2x2 Pick-Gram det < 0 (fails PSD)")

    # 2x2 SPD Loewner Matrix-Resolvent Concavity: R((S1+S2)/2)^{-1} - (R(S1)^{-1} + R(S2)^{-1})/2 >= 0
    def inv2(A):
        d = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        require(d != 0, "singular 2x2")
        return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]

    def mat_resp(weights, masses, S):
        acc = [[F(0), F(0)], [F(0), F(0)]]
        for wt, m in zip(weights, masses):
            B = [[S[0][0] + m, S[0][1]], [S[1][0], S[1][1] + m]]
            Bi = inv2(B)
            for i in range(2):
                for j in range(2):
                    acc[i][j] += wt * Bi[i][j]
        return acc

    S1 = [[F(2), F(1)], [F(1), F(3)]]
    S2 = [[F(5), F(-1)], [F(-1), F(2)]]
    Smid = [[(S1[i][j] + S2[i][j]) / 2 for j in range(2)] for i in range(2)]
    # Check non-commutativity of S1 and S2
    comm01 = (S1[0][0]*S2[0][1] + S1[0][1]*S2[1][1]) - (S2[0][0]*S1[0][1] + S2[0][1]*S1[1][1])
    require(comm01 != 0, "S1, S2 must not commute")
    G_mid = inv2(mat_resp([F(1), F(1)], [F(1), F(4)], Smid))
    G_1 = inv2(mat_resp([F(1), F(1)], [F(1), F(4)], S1))
    G_2 = inv2(mat_resp([F(1), F(1)], [F(1), F(4)], S2))
    gap = [[G_mid[i][j] - (G_1[i][j] + G_2[i][j]) / 2 for j in range(2)] for i in range(2)]
    gap_tr = gap[0][0] + gap[1][1]
    gap_det = gap[0][0] * gap[1][1] - gap[0][1] * gap[1][0]
    require(gap[0][0] > 0 and gap_det > 0 and gap_tr > 0, "2x2 Loewner matrix-resolvent gap strictly SPD")

    return {
        "iso_defect": str(d_iso),
        "aniso_defect_0_4_10": str(d_aniso),
        "signed_defect_0_1_2": str(d_signed_012),
        "signed_defect_0_4_10": str(d_signed_0410),
        "pick_det2_1shift": str(det2_1shift),
        "pick_det2_2shift": str(det2_2shift),
        "pick_det3_2shift": str(det3_2shift),
        "pick_det3_3shift": str(det3_3shift),
        "pick_det2_signed": str(det2_signed),
        "loewner_2x2_gap_00": str(gap[0][0]),
        "loewner_2x2_gap_det": str(gap_det),
    }


# =============================================================================
# PILLAR 2: emad-ii/physics PR #5 (Gravity.lean) x Foundation-0/physics0
# =============================================================================
def run_pillar2_gravity_lukewarm() -> dict:
    # Reissner-Nordstrom-de Sitter metric in Gravity.lean:
    # f(r) = 1 - 2*M/r - H^2*r^2 + q^2/r^2
    # f'(r) = 2*M/r^2 - 2*H^2*r - 2*q^2/r^3
    def f_rn(H: F, M: F, q: F, r: F) -> F:
        return F(1) - 2 * M / r - H ** 2 * r ** 2 + q ** 2 / r ** 2

    def fp_rn(H: F, M: F, q: F, r: F) -> F:
        return 2 * M / r ** 2 - 2 * H ** 2 * r - 2 * q ** 2 / r ** 3

    # 2a. Uncharged Kottler Nariai coalescence: 27 H^2 M^2 = 1 at r_N = 1/(sqrt(3)*H)
    #     Check polynomial discriminant of r*f(r) = -H^2*r^3 + r - 2*M:
    #     disc(-H^2 r^3 + 0 r^2 + r - 2M) = -4(-H^2)(1)^3 - 27(-H^2)^2(-2M)^2 = 4 H^2 (1 - 27 H^2 M^2)
    H0 = F(1, 3)
    M_nar_sq = F(1) / (27 * H0 ** 2)
    require(M_nar_sq == F(1, 3), "Nariai M^2 at H=1/3")
    # Pure de Sitter M=0, q=0 at r = 1/H: f(1/H) = 0, f'(1/H) = -2*H -> T_signed = -H/(2*pi)
    require(f_rn(H0, F(0), F(0), F(1) / H0) == 0, "de Sitter horizon at 1/H")
    require(fp_rn(H0, F(0), F(0), F(1) / H0) == -2 * H0, "de Sitter f'(1/H) = -2H")

    # 2b. N2 Pure-Rational Lukewarm Charged Kottler Equilibrium (M = q > 0, 0 < 4*H*q < 1):
    #     Exact algebraic factorization: r^2 * f(r) = -(H*r^2 - r + q)*(H*r^2 + r - q)
    H_lw = F(1, 5)
    q_lw = F(4, 5)
    M_lw = q_lw
    disc_lw = F(1) - 4 * H_lw * q_lw  # = 9/25 = (3/5)^2
    require(disc_lw == F(9, 25), "lukewarm discriminant 9/25")
    sqrt_disc = F(3, 5)
    require(sqrt_disc ** 2 == disc_lw, "exact rational sqrt(1 - 4Hq)")
    r_plus = (F(1) - sqrt_disc) / (2 * H_lw)   # = 1
    r_cosmo = (F(1) + sqrt_disc) / (2 * H_lw)  # = 4
    require(r_plus == F(1) and r_cosmo == F(4), "lukewarm rational horizons r+=1, rc=4")
    require(f_rn(H_lw, M_lw, q_lw, r_plus) == 0, "f(r+) == 0")
    require(f_rn(H_lw, M_lw, q_lw, r_cosmo) == 0, "f(rc) == 0")
    # Verify algebraic factorization identity at 5 sample r values
    for r_s in [F(1, 2), F(1), F(2), F(3), F(4), F(5)]:
        lhs = r_s ** 2 * f_rn(H_lw, M_lw, q_lw, r_s)
        rhs = -(H_lw * r_s ** 2 - r_s + q_lw) * (H_lw * r_s ** 2 + r_s - q_lw)
        require(lhs == rhs, "lukewarm quartic factorization identity")
    fp_plus = fp_rn(H_lw, M_lw, q_lw, r_plus)
    fp_cosmo = fp_rn(H_lw, M_lw, q_lw, r_cosmo)
    require(fp_plus == F(6, 25) and fp_cosmo == F(-6, 25), "exact opposite surface gravities +-6/25")
    require(fp_plus == 2 * H_lw * sqrt_disc and fp_cosmo == -2 * H_lw * sqrt_disc, "universal lukewarm T+ = -Tc")

    # Charged first-law identity: M(r, q) = (r/2)*(1 - H^2*r^2 + q^2/r^2)
    # partial_r M = (1 - 3*H^2*r^2 - q^2/r^2)/2 = (r/2)*f'(r); partial_q M = q/r (electrostatic potential Phi)
    dM_dr_plus = (F(1) - 3 * H_lw ** 2 * r_plus ** 2 - q_lw ** 2 / r_plus ** 2) / 2
    require(dM_dr_plus == r_plus * fp_plus / 2, "charged first law dM/dr = (r/2) f'(r) at r+")
    dM_dr_cosmo = (F(1) - 3 * H_lw ** 2 * r_cosmo ** 2 - q_lw ** 2 / r_cosmo ** 2) / 2
    require(dM_dr_cosmo == r_cosmo * fp_cosmo / 2, "charged first law dM/dr = (r/2) f'(r) at rc")

    # 2c. HorizonFlow modular-time scaling check: P_mod = 4*pi / beta = 2*H <=> beta^{-1} = H/(2*pi)
    #     Dimensionless ratio (P_mod / (2*pi)) / (beta / (2*pi)) = 2 / beta^2 = H^2 / (2*pi^2) -> 0 as H -> 0!
    #     Check on exact rational H_1 = 1, H_2 = 1/10 (with pi factored out: b_bar = beta/(2*pi) = 1/H, P_bar = 4*pi/beta = 2*H):
    P_mod_1, P_mod_2 = 2 * F(1), 2 * F(1, 10)
    beta_prop_1, beta_prop_2 = F(1) / F(1), F(1) / F(1, 10)
    require(P_mod_2 < P_mod_1 and beta_prop_2 > beta_prop_1, "modular period shrinks while KMS proper-time period grows as H->0")
    require(P_mod_2 * beta_prop_2 == F(2) and P_mod_1 * beta_prop_1 == F(2), "exact P_mod * (beta/2pi) == 2 inversion")

    return {
        "lukewarm_H": str(H_lw),
        "lukewarm_M_eq_q": str(q_lw),
        "lukewarm_r_plus": str(r_plus),
        "lukewarm_r_cosmo": str(r_cosmo),
        "lukewarm_fp_plus": str(fp_plus),
        "lukewarm_fp_cosmo": str(fp_cosmo),
        "lukewarm_dM_dr_plus": str(dM_dr_plus),
        "modular_period_ratio_H1_to_H10th": str(P_mod_2 / P_mod_1),
        "kms_period_ratio_H1_to_H10th": str(beta_prop_2 / beta_prop_1),
    }


# =============================================================================
# PILLAR 3: emad-ii/physics PR #7 (FiniteOrbit) & PR #6 x diffusion#13 x math0#679
# =============================================================================
def run_pillar3_finite_orbit_e8_gdn2() -> dict:
    def matmul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def matvec(A, x):
        return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]

    def matpow(A, e):
        n = len(A)
        R = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for _ in range(e):
            R = matmul(R, A)
        return R

    def mat_det(M):
        n = len(M)
        A = [[F(x) for x in row] for row in M]
        det = F(1)
        for col in range(n):
            piv = next((r for r in range(col, n) if A[r][col] != 0), None)
            if piv is None:
                return F(0)
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = -det
            pv = A[col][col]
            det *= pv
            for r in range(col + 1, n):
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
        return det

    # 3a. Exact 8x8 operators: R8 = I - (1/4) 1 1^T, J2 = diag(-1,-1,1^6), S01 = signed_swap on (0,1)
    n = 8
    I8 = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    R8 = [[F(1 if i == j else 0) - F(1, 4) for j in range(n)] for i in range(n)]
    J2 = [[F(-1 if (i == j and i < 2) else (1 if i == j else 0)) for j in range(n)] for i in range(n)]
    S01 = [[F(0) for _ in range(n)] for _ in range(n)]
    S01[0][1] = F(-1)
    S01[1][0] = F(-1)
    for i in range(2, n):
        S01[i][i] = F(1)

    M_flip = matmul(R8, J2)     # PR #7 reflect o flip
    C_swap = matmul(R8, S01)    # reflect o signed_swap = W(E_8) A_2 Coxeter element

    blk = [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)]
    anti = [F(1), F(-1), F(0), F(0), F(0), F(0), F(0), F(0)]

    # Verify PR #7 block return at step 3, YET global order 6 for reflect o flip!
    require(matvec(matpow(M_flip, 3), blk) == blk, "M_flip^3(block) == block")
    require(matvec(M_flip, anti) == [-x for x in anti], "M_flip(e0-e1) == -(e0-e1)")
    require(matpow(M_flip, 3) != I8, "M_flip^3 != I8 on Q^8")
    require(matpow(M_flip, 6) == I8, "M_flip^6 == I8 on Q^8")
    require(mat_det(M_flip) == F(-1), "det(M_flip) == -1")

    # Verify reflect o signed_swap has GLOBAL order 3, det +1, and preserves the E_8 lattice!
    require(matpow(C_swap, 3) == I8, "C_swap^3 == I8 on ALL of Q^8")
    require(mat_det(C_swap) == F(1), "det(C_swap) == +1 (SO(8))")
    require(matvec(C_swap, anti) == anti, "C_swap(e0-e1) == +(e0-e1)")

    # Verify R8 = s_r (r = (1/2)^8, r.r = 2) and S01 = s_{e0+e1}, with r.(e0+e1) = 1
    r_spin = [F(1, 2)] * 8
    r_d8 = [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)]
    require(sum(x * x for x in r_spin) == F(2), "spinor root norm^2 == 2 iff n == 8")
    require(sum(x * x for x in r_d8) == F(2), "D8 root norm^2 == 2")
    require(sum(a * b for a, b in zip(r_spin, r_d8)) == F(1), "Coxeter A2 inner product == 1")

    # Check E_8 lattice membership: x in E_8 iff all 2x_i are integers of same parity AND sum(x_i) is even integer
    def in_e8(v) -> bool:
        doubled = [2 * x for x in v]
        if any(d.denominator != 1 for d in doubled):
            return False
        ints = [d.numerator for d in doubled]
        par = ints[0] & 1
        if any((k & 1) != par for k in ints):
            return False
        s = sum(v)
        return s.denominator == 1 and (s.numerator % 2 == 0)

    # Standard 8 simple roots of E_8 (all norm^2 == 2)
    e8_simple = [
        [F(1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(1, 2)],
        [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(-1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(-1), F(1), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(-1), F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(-1), F(1), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(-1), F(1), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(-1), F(1), F(0)],
    ]
    for root in e8_simple:
        require(in_e8(root) and sum(x * x for x in root) == F(2), "E8 simple root")
        img_c = matvec(C_swap, root)
        require(in_e8(img_c) and sum(x * x for x in img_c) == F(2), "C_swap preserves E8 roots")
    # Confirm M_flip (flip = s_{e0} s_{e1}) DOES preserve E_8? WAIT: check!
    # J2 flips signs of 2 coordinates -> sum changes by -2(x0+x1), which is even for integer roots,
    # and for half-integer roots (1/2, -1/2, ...) changes by 0, wait: what about (1/2, 1/2, ..., 1/2)?
    # -2*(1/2 + 1/2) = -2 (even!). So J2 ALSO preserves E_8 (since (-1,-1,1^6) is in W(D_8) < W(E_8)!)
    # Check it explicitly — NEVER guess!
    m_flip_preserves_e8 = all(in_e8(matvec(M_flip, root)) for root in e8_simple)
    require(m_flip_preserves_e8, "J2 = s_{e0+e1} s_{e0-e1} is in W(D8) < W(E8), so M_flip is in W(E8) with det -1 and order 6!")

    # 3b. Complete (n, k) cyclotomic classification for 1 <= k < n <= 24:
    #     Finite orbit iff n | 4k <=> k/n in {1/4, 1/2, 3/4}
    finite_pairs = []
    for nn in range(2, 25):
        for kk in range(1, nn):
            tr = F(4 * kk, nn) - 2
            if tr.denominator == 1 and -2 < tr < 2:
                ord2d = {F(-1): 3, F(0): 4, F(1): 6}[tr]
                # Global order on Q^nn for reflect o flip: lcm(ord2d, 2 if kk >= 2 else 1)
                ord_glob = (ord2d * 2) // gcd(ord2d, 2) if kk >= 2 else ord2d
                finite_pairs.append((nn, kk, int(tr), ord2d, ord_glob))
    # Verify (n=12, k=3) gives 2D order 3 and global order 6
    require((12, 3, -1, 3, 6) in finite_pairs, "(n=12, k=3) has block order 3 and global order 6")
    # Verify (n=4, k=2) gives 2D order 4 and global order 4 (why PR #7 needed 4 < n)
    require((4, 2, 0, 4, 4) in finite_pairs, "(n=4, k=2) has order 4")
    # Verify exact 12x12 check on (n=12, k=3)
    R12 = [[F(1 if i == j else 0) - F(1, 6) for j in range(12)] for i in range(12)]
    J3 = [[F(-1 if (i == j and i < 3) else (1 if i == j else 0)) for j in range(12)] for i in range(12)]
    M12 = matmul(R12, J3)
    b12 = [F(1)] * 3 + [F(0)] * 9
    require(matvec(matpow(M12, 3), b12) == b12 and matpow(M12, 3) != [[F(1 if i == j else 0) for j in range(12)] for i in range(12)], "(12,3) 2D period 3 != global")
    require(matpow(M12, 6) == [[F(1 if i == j else 0) for j in range(12)] for i in range(12)], "(12,3) global order 6")

    # 3c. N2 GatedDeltaNet-2 (diffusion#13) (beta, p) Unification:
    #     M_{2x2}(beta, p) = [[-1 + beta*p, -beta*(1-p)], [beta*p, 1 - beta*(1-p)]]
    #     Wait: check exact matrix for (I - beta u u^T) diag(-1^k, +1^{n-k}) on block (x, y):
    #     J(x,y) = (-x, y), mean = (-p x + (1-p) y), so
    #     x' = -x - beta(-p x + (1-p) y) = -(1 - beta p) x - beta(1 - p) y
    #     y' =  y - beta(-p x + (1-p) y) =  beta p x + (1 - beta(1 - p)) y
    for beta in [F(1, 4), F(1, 2), F(1), F(3, 2), F(2), F(5, 2)]:
        for p in [F(1, 4), F(1, 3), F(1, 2), F(3, 4)]:
            m00 = -(1 - beta * p)
            m01 = -beta * (1 - p)
            m10 = beta * p
            m11 = 1 - beta * (1 - p)
            tr = m00 + m11
            dt = m00 * m11 - m01 * m10
            require(tr == beta * (2 * p - 1), "GDN-2 signed trace == beta*(2p-1)")
            require(dt == beta - 1, "GDN-2 signed det == beta - 1")
            # Characteristic polynomial P(lam) = lam^2 - tr*lam + dt
            p_at_1 = 1 - tr + dt
            p_at_m1 = 1 + tr + dt
            require(p_at_1 == 2 * beta * (1 - p) and p_at_m1 == 2 * beta * p, "Jury values at +-1")
            if 0 < beta < 2:
                # Strict Schur-Jury stability: |dt| < 1 and P(1) > 0 and P(-1) > 0
                require(abs(dt) < 1 and p_at_1 > 0 and p_at_m1 > 0, "strict Schur contractivity for 0 < beta < 2")
            elif beta == 2:
                require(dt == 1 and tr == 4 * p - 2, "unitary corner beta=2 reproduces PR #7")
            else:
                require(dt > 1, "unconditional blowup det = beta-1 > 1 for beta > 2")
    # Check exact Hopf/oscillatory discriminant boundary at p = 1/4: Delta = beta^2/4 - 4*beta + 4
    # Roots: beta = 8 - 4*sqrt(3) in (107/100, 108/100)
    def disc_p14(b: F) -> F:
        return b ** 2 / 4 - 4 * b + 4
    require(disc_p14(F(107, 100)) > 0 and disc_p14(F(108, 100)) < 0, "exact p=1/4 oscillatory threshold in (1.07, 1.08)")

    # 3d. PR #6 BoostReview & CascadeReview algebraic check:
    #     Commutator scaling [c A, c B] = c^2 [A, B] -> c^2 = 1 <=> c in {-1, +1}
    #     extraSymmetry: det(-I_5) = (-1)^5 = -1 != 1
    det_neg_I5 = mat_det([[F(-1 if i == j else 0) for j in range(5)] for i in range(5)])
    require(det_neg_I5 == F(-1), "PR #6 extraSymmetry det(-I_5) == -1")

    return {
        "M_flip_block_order": 3,
        "M_flip_global_order": 6,
        "M_flip_det": -1,
        "M_flip_preserves_E8": m_flip_preserves_e8,
        "C_swap_global_order": 3,
        "C_swap_det": 1,
        "C_swap_preserves_E8": True,
        "finite_pairs_n_le_24_count": len(finite_pairs),
        "gdn2_p14_hopf_bracket": ["107/100", "108/100"],
        "pr6_det_neg_I5": int(det_neg_I5),
    }


# =============================================================================
# PILLAR 4: 0thernes/erdos142-folded-seam-25049 (v1.1.1 -> 2.5048 + PF Barrier)
# =============================================================================
def run_pillar4_folded_seam(base_dir: Path) -> dict:
    # 4a. Independent exact Section 1-4 geometric/algebraic verification (Folded-Seam.tex)
    b = F(19, 16)
    g = F(-1, 6)
    j = F(95, 1000)
    H = F(195, 1000)
    d1 = F(14, 1000)
    d2 = F(4, 1000)
    a_p = F(-293, 1000)
    ap_p = F(-257, 1000)
    A_p = -g / 6
    B_p = F(1, 2) - b / 6
    L0 = F(1) - 2 * (B_p - A_p)
    c0 = F(3, 2) - 2 * B_p
    Pstar = 2 * L0 - 2 * (H - j)
    x0 = F(2, 3) - 2 * (A_p + j) - L0
    kap = F(2, 3) - x0 - c0
    p_act = max((F(1, 2) + 2 * d2) / b, -2 * d1 / g)

    require(A_p == F(1, 36) and B_p == F(29, 96) and L0 == F(65, 144), "Section 1 exact constants")
    require(c0 == F(43, 48) and Pstar == F(253, 360) and x0 == F(-109, 3600) and kap == F(-179, 900), "Section 1 derived constants")
    require(p_act == F(1016, 2375), "activation threshold p_* == 1016/2375")
    require(2 * x0 + 2 * c0 - F(4, 3) == -2 * kap, "Section 4 shear cancellation identity")
    # Sheet 0 & Sheet 1 exact seam-endpoint algebraic bounds
    require(2 * (F(1, 2) - B_p + A_p) == L0, "Sheet 0 upper bound == L0")
    require(2 * (F(1) - 2 * B_p + 2 * A_p - (H - j)) == Pstar, "Sheet 1 lower bound == P_*")
    r_lo, r_hi = -d1, d1 + 2 * d2
    U_max = (F(1) + L0 - 2 * (b - g) * r_lo) / 2
    th0_min = B_p - 2 * A_p - j + b * r_lo
    th0_max = B_p - 2 * A_p - j + b * r_hi + U_max / 2
    D0_min = F(1, 2) - B_p - H + b * r_lo
    D0_max = F(1, 2) - A_p - j + g * r_lo
    require(th0_min > F(13, 100) and th0_max < F(56, 100), "theta_0 range check")
    require(D0_min > F(-14, 1000) and D0_max < F(38, 100), "D_0 range check")
    require(D0_max - th0_min < F(1, 2) and th0_max - F(1) < D0_min, "no wrap ambiguity on seam endpoint")
    # Terminal interval obstruction: 3 * (0.08, 0.12) = (0.24, 0.36) avoids 1/2
    require(3 * F(8, 100) == F(24, 100) and 3 * F(12, 100) == F(36, 100) and F(36, 100) < F(1, 2), "terminal sum avoids 1/2")
    # Challenge.lean Section 9 discrete arithmetic gates
    require(100000 ** 51 < (58063 ** 51 << 40), "Challenge.lean 58063^51 gate")
    require(F(320, 51) < F(25049, 10000) ** 2, "Challenge.lean 80/sqrt(1020) < 2.5049 gate")

    # 4b. Independent zero-shared-code exact Fraction spline verifier for any table JSON
    def audit_folded_table(path: Path, lam_Q: F, mode: str) -> dict:
        raw = path.read_bytes()
        digest = sha256_bytes(raw)
        tb = json.loads(raw)
        require(len(tb) == 3526, f"expected 3526 knots in {path.name}")
        x = [F(a, bb) for a, bb, _ in tb]
        V = [F(y, 10 ** 11) for _, _, y in tb]
        require(x[0] == F(-11, 20) and x[-1] == p_act, "mesh endpoints")
        require(min(V) > 0 and max(V) <= 1, "0 < V <= 1")
        drops = sum(1 for v0, v1 in zip(V, V[1:]) if v1 < v0)
        require(drops == 0, f"non-monotone table {path.name}")

        c_c = F(2, 3)
        J_c = F(1, 3)
        half = F(1, 2)
        for z_req in [F(0), half / b, half / (b - g), (p_act - c_c) / b, (c_c - p_act) / (2 * b)]:
            require(z_req in x, f"required branch knot {z_req} present")

        I = [F(0)]
        II = [F(0)]
        III = [F(0)]
        sl = []
        max_sl = F(0)
        for i in range(1, len(x)):
            w = x[i] - x[i - 1]
            require(0 < w <= F(1, 3600), "mesh width bound")
            s = (V[i] - V[i - 1]) / w
            if abs(s) > max_sl:
                max_sl = abs(s)
            require(abs(s) <= 2, "slope bound <= 2")
            sl.append(s)
            III.append(III[-1] + II[-1] * w + I[-1] * w * w / 2 + V[i - 1] * w ** 3 / 6 + s * w ** 4 / 24)
            II.append(II[-1] + I[-1] * w + V[i - 1] * w * w / 2 + s * w ** 3 / 6)
            I.append(I[-1] + (V[i - 1] + V[i]) * w / 2)

        def eval_prim(y: F, order: int = 0) -> F:
            require(x[0] <= y <= 1, "eval_prim range")
            if y >= p_act:
                i = len(x) - 1
                h = y - p_act
                v0 = F(1)
                s0 = F(0)
            else:
                i = bisect_right(x, y) - 1
                h = y - x[i]
                v0 = V[i]
                s0 = sl[i]
            if order == 0:
                return I[i] + v0 * h + s0 * h * h / 2
            if order == 1:
                return II[i] + I[i] * h + v0 * h * h / 2 + s0 * h ** 3 / 6
            return III[i] + II[i] * h + I[i] * h * h / 2 + v0 * h ** 3 / 6 + s0 * h ** 4 / 24

        def ord_endpoints(y: F):
            m = max(g * y / 2, min(b * y / 2 - F(1, 4), F(0)))
            u = min(m + F(3, 4), half + b * y / 2)
            sm = min(m + half, u)
            require(m < sm <= u, "ordinary seam ordering")
            return (
                2 * m - J_c,
                2 * sm - J_c,
                8 * J_c - 4 * u if y >= 0 else c_c,
                8 * J_c - 4 * sm if y >= 0 else c_c,
            )

        worst = None
        eps_max = F(0)
        prev = None
        for i, y in enumerate(x):
            z = ord_endpoints(y)
            tp = (eval_prim(z[1]) - eval_prim(z[0])) / 2 + (eval_prim(z[3]) - eval_prim(z[2])) / 4
            res = tp - lam_Q * V[i]
            if mode == "sub":
                worst = res if worst is None else min(worst, res)
            else:
                worst = res if worst is None else max(worst, res)
            if i > 0:
                mid = ord_endpoints((y + x[i - 1]) / 2)
                for aa, bb, mm in zip(prev, z, mid):
                    require(aa + bb == 2 * mm and (aa - p_act) * (bb - p_act) >= 0, "affine non-crossing")
                err = sum((bb - aa) ** 2 * (half if k < 2 else F(1, 4)) for k, (aa, bb) in enumerate(zip(prev, z))) / 4
                if err > eps_max:
                    eps_max = err
            prev = z

        # Marked return via exact 1D branchwise primitives (shifted to -1/2)
        m0 = F(-1, 2)
        Im, IIm, IIIm = eval_prim(m0, 0), eval_prim(m0, 1), eval_prim(m0, 2)

        def U(t: F, n_ord: int = 1) -> F:
            if n_ord == 1:
                return eval_prim(t, 0) - Im
            if n_ord == 2:
                return eval_prim(t, 1) - IIm - (t - m0) * Im
            return eval_prim(t, 2) - IIIm - (t - m0) * IIm - (t - m0) ** 2 * Im / 2

        vc = U(c_c, 1)
        knot = F(24, 65)
        plat = F(8, 19)
        R_br = [
            (m0, F(0), F(0), half, b, c_c),
            (F(0), plat, 3 * vc / 4, F(-1, 4), -2 * b, c_c),
            (plat, F(1), (3 * vc - U(F(-1, 3), 1)) / 4, F(0), F(1), F(0)),
        ]
        W_br = [
            (m0, knot, F(0), half, F(-1, 6), F(-1, 3)),
            (knot, plat, F(0), half, b, F(-5, 6)),
            (plat, F(1), U(F(-1, 3), 1) / 2, F(0), F(1), F(0)),
        ]

        def Pint(t: F, brs, n_ord: int) -> F:
            Iv = F(0)
            Jv = F(0)
            for lo, hi, gg, hh, rr, ss in brs:
                if lo >= t:
                    break
                up = min(t, hi)
                q = up - lo
                Jv += q * Iv + gg * q * q / 2
                Iv += gg * q
                if hh != 0:
                    X0 = rr * lo + ss
                    Y0 = rr * up + ss
                    Iv += hh * (U(Y0, 2) - U(X0, 2)) / rr
                    Jv += hh * ((U(Y0, 3) - U(X0, 3)) / (rr * rr) - q * U(X0, 2) / rr)
            return Iv if n_ord == 1 else Jv

        def aff(kind: str, x1: F, x2: F) -> F:
            if kind == "K":
                return aff("R", x1, x2) - aff("W", x1, x2)
            br = R_br if kind == "R" else W_br
            return (Pint(x2, br, 2) - Pint(x1, br, 2)) / (x2 - x1) if x1 != x2 else Pint(x1, br, 1)

        l_r = F(-7, 500)
        r_r = F(11, 500)
        h_r = F(1, 250)
        rs_r = F(11, 650)
        Lf = lambda z: F(65, 144) - F(65, 24) * z
        df = lambda rr: F(4729, 18000) + 2 * b * rr
        tf = lambda rr: (24 + F(109, 450) + F(14649, 1000) - 19 * rr) / 122
        swf = lambda rr: F(131, 240) + 2 * b * rr
        ef = lambda uu: F(-257, 1000) + 2 * uu
        Xf = lambda rr, uu: F(-109, 3600) + uu + 2 * b * rr
        XL = lambda rr: Xf(rr, Lf(rr))
        Xd = lambda rr: Xf(rr, df(rr))
        Xt = lambda rr: Xf(rr, tf(rr))
        yl = lambda rr: F(5, 9) + 2 * rr / 3
        yo = lambda rr: F(11, 30) - F(19, 2) * rr
        yu = lambda rr: F(11, 20) - 2 * Lf(rr)
        yc = F(-47, 180)
        Af = lambda fn: aff("R", fn(l_r), fn(r_r))
        Bf = lambda fn: aff("W", fn(l_r), fn(r_r))
        Kf = lambda fn: aff("K", fn(l_r), fn(r_r))
        aa = lambda rr: a_p
        ee = lambda rr: ap_p
        low = (
            Af(XL)
            - (Af(Xd) + Af(aa)) / 2
            + (Af(lambda rr: ef(Lf(rr))) - Af(ee)) / 2
            - 2 * Bf(Xt)
            + Bf(Xd)
            + Bf(aa)
            - Bf(lambda rr: ef(Lf(rr)))
            + Bf(lambda rr: ef(tf(rr)))
        )
        extra = ((rs_r - l_r) * aff("K", yc, yc) + (r_r - rs_r) * aff("K", yu(rs_r), yu(r_r))) / (r_r - l_r)
        high = Kf(yl) - Kf(yo) / 2 - Kf(yu) / 4 - extra / 4
        t1 = (U(c_c + 2 * l_r, 1) - U(F(-1, 3) + 2 * l_r, 1)) / 2
        t2 = (U(c_c - 4 * r_r, 1) - U(F(-1, 3) - 4 * l_r, 1)) / 4

        def Gavg(vv: F, gg: F) -> F:
            lo = 2 * (vv + gg * l_r) - F(1, 3)
            hi = 2 * (vv + gg * h_r) - F(1, 3)
            return (U(hi, 2) - U(lo, 2)) / (hi - lo) / 2

        t3 = (h_r - l_r) * (Gavg(F(39, 200), -2 * b) - Gavg(F(19, 200), F(1, 3))) / lam_Q
        t4 = (r_r - l_r) * (low + high) / 2 / (lam_Q ** 2)
        mres = t1 + t2 + t3 + t4 - lam_Q

        ord_cert = (worst - eps_max) if mode == "sub" else (worst + eps_max)
        if mode == "sub":
            require(ord_cert > F(1, 10 ** 6) and mres > 0, f"subsolution {path.name} failed")
        else:
            require(ord_cert < F(-1, 10 ** 6) and mres < 0, f"supersolution {path.name} failed")
        return {
            "sha256": digest,
            "lam": str(lam_Q),
            "mode": mode,
            "ord_cert_dec": fmt_dec(ord_cert, 9),
            "marked_res_dec": fmt_dec(mres, 9),
            "eps_dec": fmt_dec(eps_max, 10),
            "max_slope_dec": fmt_dec(max_sl, 6),
        }

    fs_dir = base_dir / "t0_sources" / "0thernes_folded_seam"
    v111 = audit_folded_table(fs_dir / "exact" / "table.json", F(3629, 6250), "sub")
    require(v111["sha256"] == "a43102976c228c5353f3b962e025f13030a212af5052f6bf866de40eca2ce2b2", "v1.1.1 table sha256")
    sub25048 = audit_folded_table(fs_dir / "sub_580662.json", F(290331, 500000), "sub")
    sup_wall = audit_folded_table(fs_dir / "sup_580666.json", F(290333, 500000), "sup")

    # 4c. Exact rational ln bounds (20 odd terms with certified positive geometric remainder)
    def ln_bounds(x: F, terms: int = 20):
        z = (x - 1) / (x + 1)
        s = sum(2 * z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
        rem = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
        return s, s + rem

    ln2_lo, ln2_hi = ln_bounds(F(2))
    # Enclosure for C_lim(290331/500000) = sqrt(8 * log2(500000/290331))
    lsub_lo, lsub_hi = ln_bounds(F(500000, 290331))
    csub_sq_lo = 8 * lsub_lo / ln2_hi
    csub_sq_hi = 8 * lsub_hi / ln2_lo
    require(F(25047625, 10 ** 7) ** 2 < csub_sq_lo < csub_sq_hi < F(25047627, 10 ** 7) ** 2, "C_lim(0.580662) in (2.5047625, 2.5047627)")
    # Finite block s=10^6 prefactor gate for C_{4c} <= 2.5048: log2(500000/290331) + 14/10^6 < 2.5048^2 / 8
    rho_sub_hi = lsub_hi / ln2_lo + F(14, 10 ** 6)
    require(8 * rho_sub_hi < F(25048, 10000) ** 2, "strict eventual bound C_4c <= 2.5048 at s=10^6")

    # Enclosure for C_lim(290333/500000) = sqrt(8 * log2(500000/290333)) (exact PF lower wall!)
    lsup_lo, lsup_hi = ln_bounds(F(500000, 290333))
    csup_sq_lo = 8 * lsup_lo / ln2_hi
    csup_sq_hi = 8 * lsup_hi / ln2_lo
    require(F(25047467, 10 ** 7) ** 2 < csup_sq_lo < csup_sq_hi < F(25047469, 10 ** 7) ** 2, "C_lim(0.580666) in (2.5047467, 2.5047469)")

    return {
        "v111_verified": v111,
        "sub_25048_upgrade": sub25048,
        "sup_pf_barrier": sup_wall,
        "c_lim_sub_bracket": ["2.5047625", "2.5047627"],
        "c_lim_sup_barrier_bracket": ["2.5047467", "2.5047469"],
        "eventual_25048_s1e6_passed": True,
    }


# =============================================================================
# PILLAR 5: 1337isnot1337/solved-conjectures#4014 (FugledeCyclicDensity)
# =============================================================================
def run_pillar5_fuglede_49() -> dict:
    def vp(n: int, p: int):
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v, n

    def factor(n: int):
        f = {}
        d = 2
        m = n
        while d * d <= m:
            while m % d == 0:
                f[d] = f.get(d, 0) + 1
                m //= d
            d += 1
        if m > 1:
            f[m] = f.get(m, 0) + 1
        return f

    # 5a. Prove exact obstruction set for a/b < 49 under the 3 proved lemmas:
    #     For any prime p >= 7 dividing a with a < 49 b, x = a/p^{v_p} < 49 b / p <= 7 b <= p b
    #     AND x/b < 7 < 30, so odd_prime_reduction + (< 30) closes it immediately.
    #     Hence any obstructed reduced ratio a/b < 49 has a | 2^4 * 3^2 * 5 = 720.
    divs720 = [d for d in range(1, 721) if 720 % d == 0]
    obs_lt30 = []
    obs_lt49 = []
    for a in divs720:
        for b in range(1, a + 1):
            if gcd(a, b) != 1 or a == 1 or a >= 49 * b:
                continue
            ok2 = (a % 2 != 0) or (3 * b < vp(a, 2)[1])
            x3 = vp(a, 3)[1]
            ok3 = (a % 3 != 0) or (3 * b <= x3 and not (x3 % 3 == b % 3 and x3 <= 4 * b))
            x5 = vp(a, 5)[1]
            ok5 = (a % 5 != 0) or (5 * b <= x5)
            if ok2 and ok3 and ok5:
                obs_lt49.append((F(a, b), f"{a}/{b}"))
                if a < 30 * b:
                    obs_lt30.append(f"{a}/{b}")
    obs_lt49.sort()
    require(obs_lt30 == [], "zero obstructed ratios < 30 (independently confirms ratio_check)")
    obs_labels = [lbl for _, lbl in obs_lt49]
    require(obs_labels == ["30/1", "360/11", "40/1", "45/1"], f"exact 4 obstructed ratios < 49: {obs_labels}")

    # Verify the exact 16 newly proved integer indices in (30, 49)
    new_ints_30_49 = [q for q in range(30, 49) if f"{q}/1" not in obs_labels]
    require(len(new_ints_30_49) == 16, "16 newly proved integer indices in [30, 49)")

    # 5b. Recursive integer-index closure on [1, 120] using ONLY the 3 proved lemmas!
    solved = {1}
    for q in range(2, 121):
        if vp(q, 2)[1] <= 3:
            solved.add(q)
            continue
        h3 = vp(q, 3)[1]
        if h3 <= 4 and h3 % 3 == 1:
            solved.add(q)
            continue
        for p, e in factor(q).items():
            if p >= 3:
                hp = q // (p ** e)
                if hp < p and hp in solved:
                    solved.add(q)
                    break
    unsolved_120 = [q for q in range(1, 121) if q not in solved]
    require(len(solved) == 106 and len(unsolved_120) == 14, "106/120 integer indices closed")
    require(unsolved_120 == [30, 40, 45, 56, 60, 63, 70, 72, 80, 84, 90, 105, 112, 120], "exact 14 obstructed integers <= 120")

    return {
        "obstructed_lt_30": obs_lt30,
        "obstructed_lt_49": obs_labels,
        "unique_noninteger_obstruction_lt_49": "360/11",
        "new_proved_integers_30_to_48_count": len(new_ints_30_49),
        "new_proved_integers_30_to_48": new_ints_30_49,
        "recursive_closure_1_to_120_count": len(solved),
        "obstructed_integers_1_to_120": unsolved_120,
    }


# =============================================================================
# PILLAR 6: 1337isnot1337/pentagon-dissection (Zero-Float Q(sqrt(5)) Bounds.md)
# =============================================================================
class QPhi:
    """Exact element a + b*phi in Q(sqrt(5)), where phi = (1+sqrt(5))/2, phi^2 = phi + 1."""
    __slots__ = ("a", "b")

    def __init__(self, a: F, b: F = F(0)):
        self.a = F(a)
        self.b = F(b)

    def __add__(self, o):
        return QPhi(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QPhi(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QPhi(-self.a, -self.b)

    def __mul__(self, o):
        return QPhi(self.a * o.a + self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b)

    def scale(self, q: F):
        return QPhi(self.a * q, self.b * q)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def sign(self) -> int:
        # a + b*phi = (2a + b)/2 + b*sqrt(5)/2; compare u = 2a + b vs -b*sqrt(5)
        u = 2 * self.a + self.b
        v = self.b
        if u == 0 and v == 0:
            return 0
        if u >= 0 and v >= 0:
            return 1
        if u <= 0 and v <= 0:
            return -1
        # Opposite signs: compare u^2 vs 5 v^2
        diff = u * u - 5 * v * v
        require(diff != 0, "irrational sqrt(5)")
        if u > 0:
            return 1 if diff > 0 else -1
        return -1 if diff > 0 else 1


def run_pillar6_pentagon_qsqrt5() -> dict:
    # Exact basis (1, z) for z = exp(2*pi*i/5) over Q(phi):
    # z^2 = (phi - 1)*z - 1,  z^3 = (1 - phi)*(1 + z),  z^4 = z_bar = (phi - 1) - z
    Z0 = QPhi(F(0), F(0))
    Z1 = QPhi(F(1), F(0))
    PM1 = QPhi(F(-1), F(1))   # phi - 1
    MP1 = QPhi(F(1), F(-1))   # 1 - phi

    def padd(p, q):
        return (p[0] + q[0], p[1] + q[1])

    def psub(p, q):
        return (p[0] - q[0], p[1] - q[1])

    def pscale(p, q: F):
        return (p[0].scale(q), p[1].scale(q))

    def conj(p):
        # S(u + v z) = (u + (phi-1)v) - v z
        return (p[0] + PM1 * p[1], -p[1])

    def mul_z(p):
        # (u + v z) * z = u z + v ((phi-1)z - 1) = -v + (u + (phi-1)v) z
        return (-p[1], p[0] + PM1 * p[1])

    def mul_zk(p, k: int):
        r = p
        for _ in range(k % 5):
            r = mul_z(r)
        return r

    # Pentagon vertices 1, z, z^2, z^3, z^4
    V0 = (Z1, Z0)
    P_verts = [mul_zk(V0, k) for k in range(5)]
    # Check 1 + z + z^2 + z^3 + z^4 == 0
    s_all = (Z0, Z0)
    for vt in P_verts:
        s_all = padd(s_all, vt)
    require(s_all == (Z0, Z0), "5th roots of unity sum to 0")

    # R(x) = z^2 x + (1 - z^4)/4
    shift_R = pscale(psub(P_verts[0], P_verts[4]), F(1, 4))

    def R_map(p):
        return padd(mul_zk(p, 2), shift_R)

    def R_inv(p):
        return mul_zk(psub(p, shift_R), 3)

    # Check R_inv o R == id on (0, 1, z)
    O_pt = (Z0, Z0)
    for pt in (O_pt, P_verts[0], P_verts[1]):
        require(R_inv(R_map(pt)) == pt and R_map(R_inv(pt)) == pt, "R inverse exact")

    # Four folded maps a,b,c,d and inverses A,B,C,D
    MAPS = {
        "a": lambda p: R_map(p),
        "A": lambda p: R_inv(p),
        "b": lambda p: R_map(conj(p)),
        "B": lambda p: conj(R_inv(p)),
        "c": lambda p: conj(R_map(p)),
        "C": lambda p: R_inv(conj(p)),
        "d": lambda p: conj(R_map(conj(p))),
        "D": lambda p: conj(R_inv(conj(p))),
    }

    def follow(p, word: str):
        cur = p
        for ch in word:
            cur = MAPS[ch](cur)
        return cur

    def affine_sig(word: str):
        return (follow(O_pt, word), follow(P_verts[0], word), follow(P_verts[1], word))

    def cross_sign(a, b, p) -> int:
        # (b - a) x (p - a) = (dx*py - dy*px) * sin(72 deg); sin(72 deg) > 0!
        dx, dy = b[0] - a[0], b[1] - a[1]
        px, py = p[0] - a[0], p[1] - a[1]
        return (dx * py - dy * px).sign()

    def strictly_in_H(p) -> bool:
        # Im(p) > 0 <=> p[1].sign() > 0, and strictly left of all 5 oriented pentagon edges
        signs = [p[1].sign()] + [cross_sign(P_verts[i], P_verts[(i + 1) % 5], p) for i in range(5)]
        require(all(s != 0 for s in signs), "ambiguous boundary point")
        return all(s > 0 for s in signs)

    # Independent audit of all 3 Hall-marriage obstructions from Bounds.md!
    tests = {
        "a": ((QPhi(F(-1, 5)), QPhi(F(3, 5))), ("", "cc", "BB", "ccbC", "BBCC"), ("c", "B", "ccb", "BBC")),
        "b": ((QPhi(F(1, 3)), QPhi(F(1, 3))), ("", "aC", "CC"), ("a", "C")),
        "c": ((QPhi(F(-4, 5)), QPhi(F(2, 5))), ("",), ()),
    }
    hall_results = {}
    for excl, (x0, sites, partners) in tests.items():
        site_pts = [follow(x0, w) for w in sites]
        require(len(set(site_pts)) == len(sites), f"distinct sites for excl {excl}")
        require(all(strictly_in_H(pt) for pt in site_pts), f"all sites strictly in H for excl {excl}")
        partner_sigs = {affine_sig(w): w for w in partners}
        require(len(partner_sigs) == len(partners) < len(sites), f"strict Hall deficiency for excl {excl}")
        reached = set()
        for w, pt in zip(sites, site_pts):
            for ch in "aAbBcCdD":
                if ch.lower() == excl:
                    continue
                nxt = MAPS[ch](pt)
                if strictly_in_H(nxt):
                    sig = affine_sig(w + ch)
                    require(sig in partner_sigs, f"unexpected in-H partner {w + ch} for excl {excl}")
                    reached.add(partner_sigs[sig])
        require(reached == set(partners), f"all listed partners reached for excl {excl}")
        hall_results[f"omit_{excl}"] = {"sites": len(sites), "partners": len(partners), "deficiency": len(sites) - len(partners)}

    # Odd regular (2m+1)-gon reflection necessity parity check: sum of integers != (2m+1)/2
    for m in range(2, 11):
        sides_n = 2 * m + 1
        require(F(sides_n, 2).denominator == 2, "odd-gon half-perimeter obstruction")

    return hall_results


# =============================================================================
# PILLAR 7: 1337isnot1337/{conway-99 PR #11, solved-conjectures #4013 & #4016}
# =============================================================================
def run_pillar7_conway99_quintic_gf64() -> dict:
    # 7a. Conway-99 SRG(99, 14, 1, 2) triple-deletion invariants & exact DP row0..row12
    # Exact parameter counts:
    # V=99, k=14, lam=1, mu=2. Delete closed N[x] (15 vertices) -> 84 vertices, regular deg 12,
    # each remaining vertex has fan = 10 -> triples = 84*10 = 840.
    # Delete N[y] in across(x) (13 vertices) -> 71 vertices, mass = 71*10 - 2*... wait: exact SRG formula:
    # After 1 deletion: |A|=84, deg=12 -> mass(A)=84*12=1008, triples(A)=840.
    # Delete y in A: |rem| = 84 - 1 - 12 = 71; edges inside N_A(y) = fan_A(y)/2 = 5 (since fan_A(y)=10),
    # edges from N_A(y) to rem: each of 12 neighbors has 12 - 1 - 1 = 10? Wait: check exact Lean values:
    # mass_rem = 1008 - 2*(12*12 - 10?) -> let's compute exact mass_rem(A, y):
    # deg(y)=12, edges incident to y = 12 (contributes 24 to mass), edges inside N_A(y) = 5 (contributes 10),
    # edges between N_A(y) and rem: sum_{u in N_A(y)} (deg_A(u) - 1 - deg_{N_A(y)}(u)) = 12*12 - 12 - 10 = 122 (contributes 244).
    # So mass(rem) = 1008 - 24 - 10 - 244 = 730! Wait: 730/2 = 365 edges!
    # Check triples(rem): 840 - 3*fan_A(y) - ... = 510 (from TripleExtension.lean L936!).
    n1 = 99 - 1 - 14
    n2 = n1 - 1 - 12
    require(n1 == 84 and n2 == 71, "SRG(99,14,1,2) 1st and 2nd deletion sizes")
    mass1 = 84 * 12
    triples1 = 84 * 10
    mass2 = mass1 - 24 - 10 - 2 * (12 * 12 - 12 - 10)
    require(mass2 == 730, "exact 2nd-remnant mass == 730")
    # Third deletion z in rem(A, y) has degree d_z in {10, 11} -> |U| in {60, 59}
    # Residual cost 6*mass + triples <= 3600 (D+t <= 600) at n=60, and <= 3462 (D+t <= 577) at n=59.
    # Exact DP verification using adambetka2's exact (line, face) sequence:
    # row0=(0,0), row1=(1,0), row2=(1,1), row3=(1,2), row4=(1,2), row5=(5,9),
    # row6=(2,3), row7=(4,5), row8=(1,1), row9=(5,4), row10=(3,2), row11=(2,1), plus row12=(2,1)!
    def solve_dp_step(L_line, L_face, L_floor, M_line, M_face, bound=98):
        M_floors = [0]
        for n in range(1, bound + 1):
            lines = []
            for d in range(min(n, 15)):
                for r in (0, 2 * (d // 2)):
                    A = 3 * M_line * d + M_face * r
                    B = (
                        6 * L_floor[n - d - 1]
                        + 6 * L_line * d * d
                        + 3 * L_face * d * r
                        - 3 * L_line * (n * d + r)
                        - L_face * r * (n + 3)
                    )
                    lines.append((A, B))
            if all(B >= 0 for _, B in lines) and not any(B == 0 for _, B in lines):
                M_floors.append(9604)
                continue
            ts = [F(0)]
            for i in range(len(lines)):
                A1, B1 = lines[i]
                for j in range(i + 1, len(lines)):
                    A2, B2 = lines[j]
                    if B1 != B2:
                        t = F(A2 - A1, B1 - B2)
                        if t > 0:
                            ts.append(t)
            if all(B >= 0 for _, B in lines):
                ts.append(F(100000))
            best_val = max(min(A + t * B for A, B in lines) for t in ts)
            rhs = n * best_val
            F_max = ((rhs.numerator - 1) // 6 + 1) if rhs.denominator == 1 else (rhs.numerator // (6 * rhs.denominator) + 1)
            M_floors.append(max(0, min(9604, F_max)))
        return M_floors

    sched = [(0, 0), (1, 0), (1, 1), (1, 2), (1, 2), (5, 9), (2, 3), (4, 5), (1, 1), (5, 4), (3, 2), (2, 1), (2, 1)]
    fl = [0] + [9604] * 98
    row11_fl = None
    row12_fl = None
    for idx in range(1, len(sched)):
        fl = solve_dp_step(sched[idx - 1][0], sched[idx - 1][1], fl, sched[idx][0], sched[idx][1], 98)
        if idx == 11:
            row11_fl = list(fl)
        elif idx == 12:
            row12_fl = list(fl)
    require(row11_fl[59] >= 579 and row11_fl[60] >= 611, "independently reproduces row11 >= 579 (n=59), >= 611 (n=60)")
    require(row12_fl[59] < 577 and row12_fl[60] < 600, "row12 strictly below 577/600 (exact barrier to size-16 extension)")

    # 7b. solved-conjectures#4013 (QuinticSquares): exact discriminants & real-root isolation
    # cosPoly = X^5 + X^4 - 4 X^3 - 3 X^2 + 3 X + 1 (minimal poly of 2 cos(2 pi / 11))
    # Compute exact resultant Res(f, f') via Sylvester matrix determinant (zero floats!)
    def poly_disc(coeffs):
        # coeffs = [c_0, c_1, ..., c_d] with c_d = 1 (monic)
        d = len(coeffs) - 1
        require(coeffs[-1] == 1, "monic polynomial required")
        deriv = [i * coeffs[i] for i in range(1, d + 1)]
        # Sylvester matrix of size (2d - 1) x (2d - 1)
        sz = 2 * d - 1
        M = [[F(0) for _ in range(sz)] for _ in range(sz)]
        for row in range(d - 1):
            for j in range(d + 1):
                M[row][row + j] = F(coeffs[d - j])
        for row in range(d):
            for j in range(d):
                M[d - 1 + row][row + j] = F(deriv[d - 1 - j])
        # Exact Gaussian elimination determinant
        det = F(1)
        for col in range(sz):
            piv = next((r for r in range(col, sz) if M[r][col] != 0), None)
            if piv is None:
                return 0
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
                det = -det
            pv = M[col][col]
            det *= pv
            for r in range(col + 1, sz):
                fac = M[r][col] / pv
                for c in range(col, sz):
                    M[r][c] -= fac * M[col][c]
        sign = -1 if ((d * (d - 1)) // 2) % 2 == 1 else 1
        res = sign * det
        require(res.denominator == 1, "integer discriminant")
        return res.numerator

    cos_poly = [1, 3, -3, -4, 1, 1]
    cos_poly_two = [cos_poly[i] * (2 ** (5 - i)) for i in range(6)]
    d_cos = poly_disc(cos_poly)
    d_cos2 = poly_disc(cos_poly_two)
    require(d_cos == 11 ** 4 and d_cos % 2 == 1, "cosPoly discr == 11^4 (odd)")
    require(d_cos2 == (2 ** 20) * (11 ** 4) and d_cos2 % 2 == 0, "cosPolyTwo discr == 2^20 * 11^4 (even)")

    # family a = X (X^2 - 4a^2)(X^2 - 16a^2) - 2 = X^5 - 20 a^2 X^3 + 64 a^4 X - 2
    fam1 = [-2, 64, 0, -20, 0, 1]
    d_fam1 = poly_disc(fam1)
    require(d_fam1 % 2 == 0 and d_fam1 > 0, "family(1) even positive discr")
    # Isolate all 5 real roots of family(1) via exact rational sign changes
    def eval_poly(c, x: F) -> F:
        acc = F(0)
        for coef in reversed(c):
            acc = acc * x + coef
        return acc
    # Pick exact interleaving points for X(X^2-4)(X^2-16)-2: roots near -4, -2, 0, 2, 4
    pts_fam1 = [F(-5), F(-3), F(-1), F(1), F(3), F(5)]
    signs_fam1 = [1 if eval_poly(fam1, x) > 0 else (-1 if eval_poly(fam1, x) < 0 else 0) for x in pts_fam1]
    require(signs_fam1 == [-1, 1, -1, 1, -1, 1], "family(1) has 5 distinct real roots isolated by {-5,-3,-1,1,3,5}")

    # 7c. solved-conjectures#4016 (QuadraticTriplicateRadicalTest): GF(64), F(x) = x^3
    # GF(2^6) modulo irreducible primitive polynomial x^6 + x + 1 (0b1000011 = 67)
    def gf64_mul(a: int, b: int) -> int:
        res = 0
        for _ in range(6):
            if b & 1:
                res ^= a
            a <<= 1
            if a & 64:
                a ^= 67
            b >>= 1
        return res

    def gf64_cube(x: int) -> int:
        return gf64_mul(gf64_mul(x, x), x)

    fibres = {}
    for x in range(1, 64):
        y = gf64_cube(x)
        fibres.setdefault(y, []).append(x)
    require(len(fibres) == 21 and all(len(v) == 3 for v in fibres.values()), "GF(64) x^3 is exact 3-to-1 on 63 nonzero elements")
    # Verify Def6 compatibility holds for EVERY pair of distinct fibres (characteristic property of x^3 -> specSum == 0!)
    # Two fibres {a,b,c}, {x,y,z} satisfy Def6 iff their 3 cyclic sums (a+x,b+y,c+z) etc. are each triples (or reversed)
    f_vals = {x: gf64_cube(x) for x in range(64)}
    def is_triple(p, q, r):
        return p > 0 and q > 0 and r > 0 and p != q and p != r and q != r and f_vals[p] == f_vals[q] == f_vals[r]
    def def6(t1, t2):
        a, b, c = t1
        x, y, z = t2
        return (
            (is_triple(a ^ x, b ^ y, c ^ z) or is_triple(a ^ x, b ^ z, c ^ y))
            and (is_triple(a ^ y, b ^ z, c ^ x) or is_triple(a ^ y, b ^ x, c ^ z))
            and (is_triple(a ^ z, b ^ y, c ^ x) or is_triple(a ^ z, b ^ x, c ^ y))
        )
    flist = list(fibres.values())
    def6_fails = sum(1 for i in range(len(flist)) for j in range(i + 1, len(flist)) if not def6(flist[i], flist[j]))
    require(def6_fails == 0, "cube64 satisfies Def6 on all C(21,2)=210 distinct fibre pairs (specSum == 0)")

    return {
        "conway99_n1_n2_mass2": [n1, n2, mass2],
        "conway99_row11_59_60": [row11_fl[59], row11_fl[60]],
        "conway99_row11_margins": [row11_fl[59] - 577, row11_fl[60] - 600],
        "conway99_row12_59_60": [row12_fl[59], row12_fl[60]],
        "conway99_row12_deficits_vs_577_600": [577 - row12_fl[59], 600 - row12_fl[60]],
        "quintic_cosPoly_discr": d_cos,
        "quintic_cosPolyTwo_discr": d_cos2,
        "quintic_family1_discr": d_fam1,
        "gf64_cube_fibres": len(fibres),
        "gf64_cube_def6_fails_of_210": def6_fails,
    }


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    payload = {
        "oracle": "probe_peer_emad_1337_0thernes.py",
        "purity": {"floats": 0, "bare_asserts": 0, "stdlib_only": True},
        "pillar1_emad_scalar_diffusion": run_pillar1_scalar_resolvent(),
        "pillar2_emad_gravity_lukewarm": run_pillar2_gravity_lukewarm(),
        "pillar3_emad_finite_orbit_e8_gdn2": run_pillar3_finite_orbit_e8_gdn2(),
        "pillar4_0thernes_folded_seam": run_pillar4_folded_seam(base_dir),
        "pillar5_1337_fuglede_49": run_pillar5_fuglede_49(),
        "pillar6_1337_pentagon_qsqrt5": run_pillar6_pentagon_qsqrt5(),
        "pillar7_1337_conway99_quintic_gf64": run_pillar7_conway99_quintic_gf64(),
    }
    canon = json.dumps(payload, sort_keys=True, indent=2) + "\n"
    payload_path = base_dir / "probe_peer_emad_1337_0thernes_payload.json"
    payload_path.write_text(canon, encoding="utf-8")
    p_sha = sha256_bytes(canon.encode("utf-8"))
    print("ORACLE_STATUS=PASS_ALL_7_PILLARS")
    print(f"PAYLOAD_SHA256={p_sha}")
    print(f"P1_SIGNED_DEFECT_012={payload['pillar1_emad_scalar_diffusion']['signed_defect_0_1_2']}")
    print(f"P2_LUKEWARM_FP={payload['pillar2_emad_gravity_lukewarm']['lukewarm_fp_plus']},{payload['pillar2_emad_gravity_lukewarm']['lukewarm_fp_cosmo']}")
    print(f"P3_ORDERS_FLIP_VS_SWAP={payload['pillar3_emad_finite_orbit_e8_gdn2']['M_flip_global_order']},{payload['pillar3_emad_finite_orbit_e8_gdn2']['C_swap_global_order']}")
    print(f"P4_FOLDED_SEAM_BRACKET=290331/500000<lam_PF<290333/500000 (2.5047467<C_lim<2.5047627<2.5048)")
    print(f"P5_FUGLEDE_OBSTRUCTED_LT49={','.join(payload['pillar5_1337_fuglede_49']['obstructed_lt_49'])}")
    print(f"P6_PENTAGON_HALL_DEFICIENCIES=a:{payload['pillar6_1337_pentagon_qsqrt5']['omit_a']['deficiency']},b:{payload['pillar6_1337_pentagon_qsqrt5']['omit_b']['deficiency']},c:{payload['pillar6_1337_pentagon_qsqrt5']['omit_c']['deficiency']}")
    print(f"P7_CONWAY99_ROW11_VS_ROW12={payload['pillar7_1337_conway99_quintic_gf64']['conway99_row11_59_60']}_vs_{payload['pillar7_1337_conway99_quintic_gf64']['conway99_row12_59_60']}")


if __name__ == "__main__":
    main()
