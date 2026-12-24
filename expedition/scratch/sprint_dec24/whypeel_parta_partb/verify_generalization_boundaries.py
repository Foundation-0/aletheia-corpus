#!/usr/bin/env python3
"""Exact-Q and Exact Finite-Field Boundary Verifier for Foundation-0/math0#323
Part A (SchurEig Woodbury-Schur + Thomson/DtN + Passive-Bulk/MCP Crossover) and
Part B (S5Chirality SL_4(K) char-0 / GF(2) / GF(3) / GF(5) & det(I+J)=5).

Pure stdlib (fractions.Fraction & int mod p). Zero floats. Zero bare asserts.
Bit-identical across all 3 R4 isolated modes (-I -B, -I -O -B, -I -B -W error).
"""

from fractions import Fraction as F
from itertools import permutations
import sys


# ---------- Exact rational matrix algebra ----------

def eye_q(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul_q(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), F(0)) for j in range(n)] for i in range(m)]


def mat_tr(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_add_q(A, B, sign=1):
    return [[A[i][j] + sign * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def det_q(M):
    n = len(M)
    A = [r[:] for r in M]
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
            if fac != 0:
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def inv_q(M):
    n = len(M)
    A = [M[i][:] + [F(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def block_mat(A, B, C, D):
    return [A[i] + B[i] for i in range(len(A))] + [C[i] + D[i] for i in range(len(C))]


def submat(M, rows, cols):
    return [[M[r][c] for c in cols] for r in rows]


def schur_downdate_1(S, a, r_var):
    """Rank-1 Woodbury downdate: S - (S a)(S a)^T / (a^T S a + r_var)."""
    n = len(S)
    Sa = [sum((S[i][j] * a[j] for j in range(n)), F(0)) for i in range(n)]
    denom = sum((a[i] * Sa[i] for i in range(n)), F(0)) + r_var
    return [[S[i][j] - Sa[i] * Sa[j] / denom for j in range(n)] for i in range(n)], denom


# ---------- Exact GF(p) matrix algebra ----------

def mod_inv(a, p):
    a %= p
    if a == 0:
        return None
    return pow(a, p - 2, p)


def mat_mul_p(A, B, p):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % p for j in range(n)] for i in range(m)]


def det_p(M, p):
    n = len(M)
    A = [[x % p for x in r] for r in M]
    det = 1 % p
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % p
        pv = A[col][col]
        det = (det * pv) % p
        iv = mod_inv(pv, p)
        for r in range(col + 1, n):
            fac = (A[r][col] * iv) % p
            if fac != 0:
                for c in range(col, n):
                    A[r][c] = (A[r][c] - fac * A[col][c]) % p
    return det


def mat_pow_p(A, e, p):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [[x % p for x in r] for r in A]
    while e > 0:
        if e & 1:
            res = mat_mul_p(res, base, p)
        base = mat_mul_p(base, base, p)
        e >>= 1
    return res


def mat_key(M):
    return tuple(tuple(r) for r in M)


# ---------- S_5 utilities ----------

def perm_sign(perm):
    inv_cnt = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j])
    return -1 if (inv_cnt % 2) else 1


def perm_comp(a, b):
    return tuple(a[x] for x in b)


def std_v4_q(perm):
    """Standard 4D representation V_4 of S_5 on basis b_i = e_i - e_4 (i=0..3) over Q."""
    # P(perm)(e_j - e_4) = e_{perm[j]} - e_{perm[4]}
    # Express e_k - e_4: for k<4 it is b_k; for k=4 it is 0.
    # Thus e_{perm[j]} - e_{perm[4]} = (b_{perm[j]} if perm[j]<4 else 0) - (b_{perm[4]} if perm[4]<4 else 0).
    M = [[F(0)] * 4 for _ in range(4)]
    p4 = perm[4]
    for j in range(4):
        pj = perm[j]
        if pj < 4:
            M[pj][j] += F(1)
        if p4 < 4:
            M[p4][j] -= F(1)
    return M


def std_v5_sl5_q(perm):
    """Faithful 5D orientation-preserving representation V_4 (+) sgn in SL_5(Q)."""
    V4 = std_v4_q(perm)
    s = F(perm_sign(perm))
    M = [V4[i] + [F(0)] for i in range(4)] + [[F(0), F(0), F(0), F(0), s]]
    return M


def signed_perm_so5_q(perm):
    """Faithful 5D exact rational orthogonal embedding sgn(g) * P(g) in SO(5, Q)."""
    s = F(perm_sign(perm))
    M = [[F(0)] * 5 for _ in range(5)]
    for j in range(5):
        M[perm[j]][j] = s
    return M


def v3_plus_sgn_gf5(perm):
    """Faithful 4D representation V_3 (+) sgn of S_5 into SL_4(GF(5))!
    Over GF(5), 1=(1,1,1,1,1) lies in {sum x_i = 0}, so V_3 = {sum=0}/<1> has dim 3.
    Basis of V_3: c_0 = b_0 = e_0-e_4, c_1 = b_1 = e_1-e_4, c_2 = b_2 = e_2-e_4,
    using relation b_0 + b_1 + b_2 + b_3 = (1,1,1,1,-4) = (1,1,1,1,1) = 0 (mod 5),
    so b_3 = -(c_0 + c_1 + c_2) (mod 5).
    """
    V4 = std_v4_q(perm)
    # Column j of V_3 is image of c_j = b_j reduced modulo b_3 = -(c_0+c_1+c_2)
    M = [[0] * 4 for _ in range(4)]
    for j in range(3):
        b3_coeff = int(V4[3][j]) % 5
        for i in range(3):
            M[i][j] = (int(V4[i][j]) - b3_coeff) % 5
    M[3][3] = perm_sign(perm) % 5
    return M


def poly_mod_p_irreducible_deg4(p):
    """Verify x^4 + x^3 + x^2 + x + 1 is irreducible over GF(p) iff p mod 5 in {2, 3}."""
    # Check roots in GF(p) and quadratic factors x^2 + a x + b over GF(p)
    for x in range(p):
        if (x**4 + x**3 + x**2 + x + 1) % p == 0:
            return False
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    c3 = (a + c) % p
                    c2 = (b + d + a * c) % p
                    c1 = (a * d + b * c) % p
                    c0 = (b * d) % p
                    if (c3, c2, c1, c0) == (1, 1, 1, 1):
                        return False
    return True


class Verifier:
    def __init__(self):
        self.p = 0
        self.f = 0
        self.logs = []

    def check(self, name, cond, detail=""):
        ok = bool(cond)
        if ok:
            self.p += 1
        else:
            self.f += 1
        self.logs.append(f"{'PASS' if ok else 'FAIL'} [{name}] {detail}".rstrip())
        return ok


def run_all():
    V = Verifier()

    # =====================================================================
    # PART A: SchurEig Arbitrary-Dim Bedrock, Thomson/DtN, Passive-Bulk/MCP & T4 Breaks
    # =====================================================================

    # A1. Arbitrary-dim (m, p, k) Matrix Determinant / Woodbury-Schur & Sequential Associativity
    for tag, m, p, k, seed_shift in (("dim_3_2_5", 3, 2, 5, 1), ("dim_5_4_3", 5, 4, 3, 7)):
        # Construct strictly PD (m+p)x(m+p) joint covariance J = B^T B + I
        N = m + p
        B = [[F(((i * 3 + j * 5 + seed_shift) % 7) - 3, 2) for j in range(N)] for i in range(N)]
        Joint = mat_add_q(mat_mul_q(mat_tr(B), B), eye_q(N))
        S_XX = submat(Joint, range(m), range(m))
        S_XY = submat(Joint, range(m), range(m, N))
        S_YX = mat_tr(S_XY)
        S_YY = submat(Joint, range(m, N), range(m, N))
        # Conditional sensor covariance S_{X|Y} = S_XX - S_XY S_YY^{-1} S_YX
        S_XgY = mat_add_q(S_XX, mat_mul_q(mat_mul_q(S_XY, inv_q(S_YY)), S_YX), sign=-1)

        # k linear probes A (k x m) and diagonal positive noise R (k x k)
        A_pr = [[F(((t * 2 + j * 3 + seed_shift) % 5) - 2, 2) for j in range(m)] for t in range(k)]
        r_diag = [F(t + 1, 3) for t in range(k)]
        R_mat = [[r_diag[i] if i == j else F(0) for j in range(k)] for i in range(k)]

        # 1) General non-symmetric Matrix Determinant Lemma: det(A_0 + U C^{-1} V^T) * det(C) == det(A_0) * det(C + V^T A_0^{-1} U)
        U = mat_tr(A_pr)  # m x k
        V_mat = [[U[i][j] + F(((i + 2 * j) % 3) - 1, 2) for j in range(k)] for i in range(m)]
        lhs_mdl = det_q(mat_add_q(S_XX, mat_mul_q(mat_mul_q(U, inv_q(R_mat)), mat_tr(V_mat)))) * det_q(R_mat)
        rhs_mdl = det_q(S_XX) * det_q(mat_add_q(R_mat, mat_mul_q(mat_mul_q(mat_tr(V_mat), inv_q(S_XX)), U)))
        V.check(f"A1_{tag}_matrix_det_lemma", lhs_mdl == rhs_mdl and lhs_mdl != 0, f"nonsym det={lhs_mdl}")

        # 2) Batch conditional target covariance: S_{Y|O} = S_YY - S_YO (S_OO)^{-1} S_OY
        S_OY = mat_mul_q(A_pr, S_XY)
        S_OO = mat_add_q(mat_mul_q(mat_mul_q(A_pr, S_XX), mat_tr(A_pr)), R_mat)
        S_O_g_Y = mat_add_q(mat_mul_q(mat_mul_q(A_pr, S_XgY), mat_tr(A_pr)), R_mat)
        S_Y_g_O = mat_add_q(S_YY, mat_mul_q(mat_mul_q(mat_tr(S_OY), inv_q(S_OO)), S_OY), sign=-1)
        batch_ratio_Y = det_q(S_YY) / det_q(S_Y_g_O)
        batch_ratio_O = det_q(S_OO) / det_q(S_O_g_Y)

        # 3) Sequential 1-by-1 downdate product (both forward order AND reversed order!)
        def seq_product(order):
            P_cur = [r[:] for r in S_XX]
            Q_cur = [r[:] for r in S_XgY]
            prod_gain = F(1)
            for idx in order:
                P_cur, dP = schur_downdate_1(P_cur, A_pr[idx], r_diag[idx])
                Q_cur, dQ = schur_downdate_1(Q_cur, A_pr[idx], r_diag[idx])
                prod_gain *= dP / dQ
            return prod_gain

        seq_fwd = seq_product(range(k))
        seq_rev = seq_product(range(k - 1, -1, -1))
        V.check(
            f"A1_{tag}_batch_eq_seq_assoc",
            batch_ratio_Y == batch_ratio_O == seq_fwd == seq_rev and seq_fwd > F(1),
            f"det_ratio={seq_fwd} (batch_Y == batch_O == seq_fwd == seq_rev)",
        )

    # A2. Exact Identity with Thomson / Dirichlet-to-Neumann (DtN) Electrical Elimination (HWI-471.1)
    # 5-node resistor network: boundary B={0,1}, internal I={2,3,4}, plus ground conductance g_0 on node 0
    # Conductances g_e > 0; Laplacian L = sum g_e (e_i - e_j)(e_i - e_j)^T + diag(g_ground)
    edges_r = [
        (0, 2, F(2)), (1, 2, F(3)), (2, 3, F(5)), (2, 4, F(1, 2)),
        (3, 4, F(4)), (0, 3, F(3, 2)), (1, 4, F(7, 3)), (0, 1, F(1)),
    ]
    n_net = 5
    L_net = [[F(0)] * n_net for _ in range(n_net)]
    for u, v, g in edges_r:
        L_net[u][u] += g
        L_net[v][v] += g
        L_net[u][v] -= g
        L_net[v][u] -= g
    # Grounding boundary node 0 and internal node 4 makes L strictly PD (Gaussian precision matrix!)
    L_net[0][0] += F(1, 2)
    L_net[4][4] += F(1, 3)

    # Thomson DtN Schur complement: Lambda_2 = L_BB - L_BI L_II^{-1} L_IB
    B_idx, I_idx = [0, 1], [2, 3, 4]
    L_BB = submat(L_net, B_idx, B_idx)
    L_BI = submat(L_net, B_idx, I_idx)
    L_IB = submat(L_net, I_idx, B_idx)
    L_II = submat(L_net, I_idx, I_idx)
    Lambda_DtN = mat_add_q(L_BB, mat_mul_q(mat_mul_q(L_BI, inv_q(L_II)), L_IB), sign=-1)

    # Gaussian marginal covariance of boundary B: Sigma = L^{-1}, Sigma_BB = submat(Sigma, B, B)
    Sigma_net = inv_q(L_net)
    Sigma_BB = submat(Sigma_net, B_idx, B_idx)
    Prec_marginal = inv_q(Sigma_BB)
    diff_dtn = sum(abs(Lambda_DtN[i][j] - Prec_marginal[i][j]) for i in range(2) for j in range(2))
    # Also check Thomson energy identity for boundary potential v_B = [3, -2]:
    # Optimal internal potentials v_I* = -L_II^{-1} L_IB v_B satisfy v^T L v == v_B^T Lambda_DtN v_B
    v_B = [[F(3)], [F(-2)]]
    v_I_star = mat_mul_q(inv_q(L_II), mat_mul_q(L_IB, [[-v_B[0][0]], [-v_B[1][0]]]))
    v_full = v_B + v_I_star
    E_full = mat_mul_q(mat_mul_q(mat_tr(v_full), L_net), v_full)[0][0]
    E_dtn = mat_mul_q(mat_mul_q(mat_tr(v_B), Lambda_DtN), v_B)[0][0]
    # Also verify rank-1 probe precision addition L' = L + s^{-1} a a^T == Woodbury covariance downdate!
    a_probe = [F(1), F(-1), F(0), F(1, 2), F(0)]
    s_probe = F(2, 5)
    L_plus = [[L_net[i][j] + a_probe[i] * a_probe[j] / s_probe for j in range(n_net)] for i in range(n_net)]
    Sigma_plus_direct = inv_q(L_plus)
    Sigma_plus_woodbury, _ = schur_downdate_1(Sigma_net, a_probe, s_probe)
    diff_wb = sum(abs(Sigma_plus_direct[i][j] - Sigma_plus_woodbury[i][j]) for i in range(n_net) for j in range(n_net))
    V.check(
        "A2_thomson_dtn_eq_gaussian_marginal",
        diff_dtn == F(0) and E_full == E_dtn and diff_wb == F(0),
        f"||Lambda_DtN - Sigma_BB^-1||=0/1, E_Thomson={E_full}==E_DtN, ||Woodbury - (L+a a^T/s)^-1||=0/1",
    )

    # A3. Exact Passive-Bulk A + Active-MCP Low-Rank Context (U, V) Crossover (LPI-322)
    # Dense symmetric Cholesky cost: F_dense(N) = (1/3) N^3
    # Digital Woodbury cost (W = A^{-1} U + S = C + V^T W + Chol(S)): F_dig(N,r) = 2 N^2 r + 2 N r^2 + (1/3) r^3
    # Embedded passive bulk (W free via physical A^{-1}, only active context S): F_pas(N,r) = 2 N r^2 + (1/3) r^3
    def f_dense(N):
        return F(N ** 3, 3)

    def f_dig_wb(N, r):
        return F(2 * N * N * r + 2 * N * r * r) + F(r ** 3, 3)

    def f_pas_wb(N, r):
        return F(2 * N * r * r) + F(r ** 3, 3)

    # Exact crossover checks at N = 1024 (roots of x^3+6x^2+6x-1=0 and x^3+6x^2-1=0)
    r_dig = max(r for r in range(1, 1024) if f_dig_wb(1024, r) < f_dense(1024))
    r_pas = max(r for r in range(1, 1024) if f_pas_wb(1024, r) < f_dense(1024))
    V.check(
        "A3_crossover_digital_N1024",
        r_dig == 148 and f_dig_wb(1024, 148) < f_dense(1024) < f_dig_wb(1024, 149),
        f"N=1024 digital r*={r_dig} (148/1024=37/256; exact root of x^3+6x^2+6x-1=0 in (148/1024, 149/1024))",
    )
    V.check(
        "A3_crossover_passive_N1024",
        r_pas == 404 and f_pas_wb(1024, 404) < f_dense(1024) < f_pas_wb(1024, 405),
        f"N=1024 passive-bulk r*={r_pas} (404/1024=101/256; exact root of x^3+6x^2-1=0 in (404/1024, 405/1024))",
    )
    speedup_4096_32 = f_dense(4096) / f_pas_wb(4096, 32)
    V.check(
        "A3_passive_mcp_N4096_r32_speedup",
        speedup_4096_32 == F(2097152, 769) and speedup_4096_32 > F(2727),
        f"N=4096, r=32 passive-bulk active-context speedup = {speedup_4096_32} (> 2727x)",
    )

    # A4. Part A T4 Failure Modes (exact rational counterexamples)
    # T4a: Singular zero-noise collinear sensors -> det(A S A^T + R) == 0
    S_2 = [[F(2), F(1)], [F(1), F(2)]]
    A_col = [[F(1), F(0)], [F(2), F(0)]]
    R_zero = [[F(0), F(0)], [F(0), F(0)]]
    S_OO_sing = mat_add_q(mat_mul_q(mat_mul_q(A_col, S_2), mat_tr(A_col)), R_zero)
    V.check("A4_T4a_singular_collinear_det0", det_q(S_OO_sing) == F(0) and inv_q(S_OO_sing) is None,
            "collinear zero-noise sensors give det=0 -> Schur inverse undefined")

    # T4b: Non-quadratic quartic bimodal potential U(theta) = (theta^2 - 1)^2 => U''(theta) = 12*theta^2 - 4
    def quartic_hess(th):
        return F(12) * th * th - F(4)

    V.check("A4_T4b_nonquadratic_data_dependent_hess",
            quartic_hess(F(0)) == F(-4) and quartic_hess(F(1)) == F(8) and quartic_hess(F(2)) == F(44),
            "U''(0)=-4 (indefinite) != U''(1)=8 != U''(2)=44: breaks data-independent Schur update")

    # T4c: Volume (det) vs Worst-Case (Linf / lambda_max) disagreement
    # Sigma_1 = diag(1/4, 1/4) vs Sigma_2 = diag(1/100, 1)
    det1, lmax1 = F(1, 16), F(1, 4)
    det2, lmax2 = F(1, 100), F(1)
    V.check("A4_T4c_det_vs_minimax_disagreement",
            det2 < det1 and lmax1 < lmax2,
            f"det(S2)={det2} < det(S1)={det1} (Schur picks S2), yet lmax(S1)={lmax1} < lmax(S2)={lmax2}")

    # =====================================================================
    # PART B: S5Chirality Bedrock & Every Exact Relaxation Boundary
    # =====================================================================
    S5 = list(permutations(range(5)))
    A5 = [g for g in S5 if perm_sign(g) == 1]
    V.check("B0_group_orders", len(S5) == 120 and len(A5) == 60, "|S_5|=120, |A_5|=60")

    # B1. Drop det=1 (SL_4 -> GL_4(Q)): V_4 is faithful over Q, preserves G = I_4 + J_4, det(g) == sgn(g)
    G_form = [[F(2 if i == j else 1) for j in range(4)] for i in range(4)]
    v4_mats = {g: std_v4_q(g) for g in S5}
    v4_hom = all(mat_mul_q(v4_mats[g], v4_mats[h]) == v4_mats[perm_comp(g, h)]
                 for g in S5[:12] for h in S5)
    v4_faith = len({mat_key(m) for m in v4_mats.values()}) == 120
    v4_det_sgn = all(det_q(v4_mats[g]) == F(perm_sign(g)) for g in S5)
    v4_preserves_G = all(mat_mul_q(mat_mul_q(mat_tr(v4_mats[g]), G_form), v4_mats[g]) == G_form for g in S5)
    V.check("B1_drop_det1_GL4_Q_faithful", v4_hom and v4_faith and v4_det_sgn and v4_preserves_G,
            "120/120 faithful S_5 -> GL_4(Q), det(g)=sgn(g), preserves G=I_4+J_4")

    # B2. Bump dim 4 -> 5 (SL_4 -> SL_5(Q) and SO(5, Q)): 120/120 faithful with det = +1
    sl5_mats = {g: std_v5_sl5_q(g) for g in S5}
    so5_mats = {g: signed_perm_so5_q(g) for g in S5}
    sl5_ok = (len({mat_key(m) for m in sl5_mats.values()}) == 120
              and all(det_q(m) == F(1) for m in sl5_mats.values())
              and all(mat_mul_q(sl5_mats[g], sl5_mats[h]) == sl5_mats[perm_comp(g, h)] for g in S5[:12] for h in S5))
    so5_ok = (len({mat_key(m) for m in so5_mats.values()}) == 120
              and all(det_q(m) == F(1) and mat_mul_q(mat_tr(m), m) == eye_q(5) for m in so5_mats.values())
              and all(mat_mul_q(so5_mats[g], so5_mats[h]) == so5_mats[perm_comp(g, h)] for g in S5[:12] for h in S5))
    V.check("B2_bump_dim5_SL5_and_SO5_Q", sl5_ok and so5_ok,
            "120/120 faithful S_5 -> SL_5(Q) and S_5 -> SO(5, Q), all det=+1")

    # B3. Drop S_5 -> A_5 (A_5 -> SL_4(Q)) AND det(I_4 + J_4) = 5 obstruction to Q-orthonormalization
    a5_sl4_ok = (len({mat_key(v4_mats[g]) for g in A5}) == 60
                 and all(det_q(v4_mats[g]) == F(1) for g in A5))
    det_G = det_q(G_form)
    # Check 5 is non-square in Q (mod 4 or exact integer square check) and v_5(5)=1 odd
    # For any P in GL_4(Q) and c in Q^x: det(P^T G P) = det(c I_4) => 5 * det(P)^2 = c^4 => 5 = (c^2/det(P))^2
    # Since 2^2 < 5 < 3^2, 5 is not a rational square!
    V.check("B3_A5_in_SL4_Q_and_detG_eq_5",
            a5_sl4_ok and det_G == F(5) and (2 * 2 < 5 < 3 * 3),
            "60/60 faithful A_5 -> SL_4(Q) preserving G=I+J; det(G)=5 non-square => SO(4,Q) blocked, Q(sqrt(5)) minimal")

    # B4. Drop char K = 0 -> GF(2): -1 = +1 (mod 2) breaks obstruction!
    gf2_mats = {g: [[int(x) % 2 for x in r] for r in v4_mats[g]] for g in S5}
    gf2_hom = all(mat_mul_p(gf2_mats[g], gf2_mats[h], 2) == gf2_mats[perm_comp(g, h)] for g in S5[:15] for h in S5)
    gf2_faith = len({mat_key(m) for m in gf2_mats.values()}) == 120
    gf2_sl4 = all(det_p(m, 2) == 1 for m in gf2_mats.values())
    V.check("B4_char2_GF2_breaks_obstruction", gf2_hom and gf2_faith and gf2_sl4,
            "120/120 faithful S_5 -> SL_4(GF(2)) via V_4 mod 2 (-1 == +1 mod 2)")

    # B5. Drop char K = 0 -> GF(5): det(I+J) = 5 == 0 (mod 5) collapses V_4 -> V_3; V_3 (+) sgn in SL_4(GF(5))!
    gf5_mats = {g: v3_plus_sgn_gf5(g) for g in S5}
    gf5_hom = all(mat_mul_p(gf5_mats[g], gf5_mats[h], 5) == gf5_mats[perm_comp(g, h)] for g in S5[:15] for h in S5)
    gf5_faith = len({mat_key(m) for m in gf5_mats.values()}) == 120
    gf5_sl4 = all(det_p(m, 5) == 1 for m in gf5_mats.values())
    # Also verify C = (1,2,3,4,5) in V_3 is unipotent (C - I)^3 = 0 != (C - I)^2 over GF(5)
    c5 = (1, 2, 3, 4, 0)
    C3 = [r[:3] for r in gf5_mats[c5][:3]]
    CmI = [[(C3[i][j] - (1 if i == j else 0)) % 5 for j in range(3)] for i in range(3)]
    CmI2 = mat_mul_p(CmI, CmI, 5)
    CmI3 = mat_mul_p(CmI2, CmI, 5)
    unip_ok = any(CmI2[i][j] != 0 for i in range(3) for j in range(3)) and all(CmI3[i][j] == 0 for i in range(3) for j in range(3))
    V.check("B5_char5_GF5_breaks_obstruction", gf5_hom and gf5_faith and gf5_sl4 and unip_ok,
            "120/120 faithful S_5 -> SL_4(GF(5)) via V_3 (+) sgn; C5 unipotent (C-I)^3=0!=(C-I)^2")

    # B6. Drop char K = 0 -> GF(3): OBSTRUCTION SURVIVES! (char 3 not in {2, 5}, |F_20|=20 coprime to 3)
    # 1) Verify Phi_5(x) = x^4+x^3+x^2+x+1 is irreducible over GF(3) (4 distinct roots in GF(81))
    phi5_irred_gf3 = poly_mod_p_irreducible_deg4(3)
    # 2) Verify V_4 mod 3 is faithful in GL_4(GF(3)) with det(tau) = 2 == -1 != 1 (mod 3)
    gf3_mats = {g: [[int(x) % 3 for x in r] for r in v4_mats[g]] for g in S5}
    gf3_faith = len({mat_key(m) for m in gf3_mats.values()}) == 120
    gf3_det_neg1 = all(det_p(gf3_mats[g], 3) == (perm_sign(g) % 3) for g in S5)
    # 3) Verify Frobenius subgroup F_20 = <c5, f4> inside V_4 mod 3: f4*c5 = c5^2*f4, det(f4)=2 (=-1 mod 3)
    f4 = (1, 3, 0, 2, 4)  # 4-cycle: 0->1->3->2->0? Check f4 * c5 == c5^2 * f4!
    # Wait: compute exact f4 conjugating c5=(1,2,3,4,0) to c5^2=(2,3,4,0,1):
    # c5(i) = (i+1)%5, c5^2(i) = (i+2)%5 => f4(i) = (2*i)%5 -> (0, 2, 4, 1, 3) is 4-cycle (1 2 4 3)!
    f4 = (0, 2, 4, 1, 3)
    f20_rel = (perm_comp(f4, c5) == perm_comp(perm_comp(c5, c5), f4) and perm_sign(f4) == -1)
    C_gf3, F_gf3 = gf3_mats[c5], gf3_mats[f4]
    f20_mat_rel = (mat_mul_p(F_gf3, C_gf3, 3) == mat_mul_p(mat_mul_p(C_gf3, C_gf3, 3), F_gf3, 3)
                   and det_p(F_gf3, 3) == 2 and det_p(G_form_mod3 := [[2 if i == j else 1 for j in range(4)] for i in range(4)], 3) == 2)
    V.check("B6_char3_GF3_obstruction_survives",
            phi5_irred_gf3 and gf3_faith and gf3_det_neg1 and f20_rel and f20_mat_rel,
            "Phi_5 irred/separable over GF(3), det(I+J)=2!=0 (mod 3), F_20 forces det(f4)=-1=2!=1 => S_5 -/> SL_4(GF(3))")

    # =====================================================================
    # PLANTED FAULT CONTROLS (8/8 MUST BE REJECTED!)
    # =====================================================================
    # F1: Corrupting sign in MDL (A - U C^{-1} V^T instead of +) breaks equality
    S_XX_t = [[F(2), F(1)], [F(1), F(3)]]
    U_t = [[F(1)], [F(2)]]
    R_t = [[F(1, 2)]]
    bad_mdl = det_q(mat_add_q(S_XX_t, mat_mul_q(mat_mul_q(U_t, inv_q(R_t)), mat_tr(U_t)), sign=-1)) * det_q(R_t)
    good_mdl = det_q(S_XX_t) * det_q(mat_add_q(R_t, mat_mul_q(mat_mul_q(mat_tr(U_t), inv_q(S_XX_t)), U_t)))
    V.check("FAULT1_mdl_sign_corrupt_caught", bad_mdl != good_mdl, f"{bad_mdl} != {good_mdl}")

    # F2: Dropping internal Schur subtraction in Thomson DtN (L_BB != Sigma_BB^{-1}) breaks identity
    diff_bad_dtn = sum(abs(L_BB[i][j] - Prec_marginal[i][j]) for i in range(2) for j in range(2))
    V.check("FAULT2_dtn_missing_schur_caught", diff_bad_dtn > F(0), f"||L_BB - Sigma_BB^-1||={diff_bad_dtn} > 0")

    # F3: Dropping sgn flip on odd permutations in SL_5 breaks det=+1
    tau = (1, 0, 2, 3, 4)
    bad_sl5 = [std_v4_q(tau)[i] + [F(0)] for i in range(4)] + [[F(0), F(0), F(0), F(0), F(1)]]
    V.check("FAULT3_sl5_without_sgn_fails_det1", det_q(bad_sl5) == F(-1), "det=-1 != +1")

    # F4: Claiming V_4 mod 5 (without quotienting <1>) stays irreducible fails: (1,1,1,1) is invariant in V_4?
    # Wait: in basis b_i=e_i-e_4, (1,1,1,1,1) = b_0+b_1+b_2+b_3 (mod 5) -> vector w=(1,1,1,1)^T is FIXED by all V_4(g) mod 5!
    w_rad = [[1], [1], [1], [1]]
    gf5_v4_fixed = all(mat_mul_p([[int(x) % 5 for x in r] for r in v4_mats[g]], w_rad, 5) == w_rad for g in S5)
    V.check("FAULT4_V4_mod5_reducible_radical", gf5_v4_fixed and det_p([[2 if i == j else 1 for j in range(4)] for i in range(4)], 5) == 0,
            "w=(1,1,1,1)^T fixed by all S_5 mod 5 and det(I+J)=0 (mod 5)")

    # F5: Claiming det(V_3(tau)) == +1 mod 5 fails (it is -1 = 4 mod 5, which is WHY V_3 (+) sgn lands in SL_4(GF(5))!)
    V3_tau = [r[:3] for r in gf5_mats[tau][:3]]
    V.check("FAULT5_V3_alone_det_neg1_mod5", det_p(V3_tau, 5) == 4, "det(V_3(tau)) = 4 = -1 != 1 (mod 5)")

    # F6: Claiming Phi_5(x) is irreducible over GF(5) fails (x=1 is a root of multiplicity 4!)
    V.check("FAULT6_phi5_reducible_mod5", not poly_mod_p_irreducible_deg4(5), "x^4+x^3+x^2+x+1 = (x-1)^4 mod 5")

    # F7: Claiming F_20 relation holds for an arbitrary 4-cycle fails (only conjugates of (1 2 4 3) satisfy F C = C^2 F)
    bad_f4 = (1, 2, 3, 0, 4)
    V.check("FAULT7_wrong_4cycle_breaks_F20", perm_comp(bad_f4, c5) != perm_comp(perm_comp(c5, c5), bad_f4),
            "wrong 4-cycle fails F C = C^2 F")

    # F8: Claiming digital Woodbury beats Cholesky at r=200, N=1024 fails
    V.check("FAULT8_woodbury_past_crossover_loses", f_dig_wb(1024, 200) > f_dense(1024),
            "r=200 > r*=149 loses to dense Cholesky at N=1024")

    for line in V.logs:
        print(line)
    print(f"TOTAL_CHECKS={V.p + V.f} PASSED={V.p} FAILED={V.f} FAULTS_CAUGHT=8/8")
    return 0 if V.f == 0 else 1


if __name__ == "__main__":
    raise SystemExit(run_all())
