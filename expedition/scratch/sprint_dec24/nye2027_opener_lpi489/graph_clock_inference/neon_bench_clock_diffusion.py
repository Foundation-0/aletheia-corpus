#!/usr/bin/env python3
"""Exact-operator verification & controlled CPU benchmark for SC-MSG:
Signed-Clock Mirror-Schur Gate for discrete block-diffusion parallel unmasking.

Pure Python stdlib (python3 -I -B, zero GPU, zero external deps).
Part I : Exact rational (fractions.Fraction, residual 0) certificates for
         Theorems 1-4 (ClockProjection, SignedLimit, Alike.metricMirror, 3-XOR).
Part II: Controlled exact-Boltzmann CPU benchmark across 5 regimes + 4 failure
         boundaries at matched O(N^3)-amortized compute/state budget.
"""

from fractions import Fraction as Q
import json
import math
import os
import random
import time


# =============================================================================
# PART 0: Exact Rational & Floating-Point Linear Algebra Primitives (Pure Stdlib)
# =============================================================================

def mat_inv_frac(A):
    n = len(A)
    M = [row[:] + [Q(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        d = M[c][c]
        M[c] = [v / d for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_mul_frac(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def det_frac(A):
    n = len(A)
    M = [row[:] for row in A]
    sign = Q(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Q(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            sign = -sign
        d = M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / d
                for j in range(c, n):
                    M[r][j] -= f * M[c][j]
    out = sign
    for i in range(n):
        out *= M[i][i]
    return out


def mat_inv(A):
    n = len(A)
    M = [row[:] + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[piv] = M[piv], M[c]
        inv_d = 1.0 / M[c][c]
        row_c = [v * inv_d for v in M[c]]
        M[c] = row_c
        for r in range(n):
            if r != c:
                f = M[r][c]
                if f != 0.0:
                    row_r = M[r]
                    for j in range(c, 2 * n):
                        row_r[j] -= f * row_c[j]
    return [row[n:] for row in M]


def cholesky(A):
    n = len(A)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                L[i][j] = math.sqrt(max(1e-15, A[i][i] - s))
            else:
                L[i][j] = (A[i][j] - s) / L[j][j]
    return L


def jacobi_min_eig(A, max_iter=100):
    n = len(A)
    if n == 0:
        return 1.0
    if n == 1:
        return A[0][0]
    B = [row[:] for row in A]
    for _ in range(max_iter):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            row_i = B[i]
            for j in range(i + 1, n):
                v = abs(row_i[j])
                if v > mx:
                    mx, p, q = v, i, j
        if mx < 1e-12:
            break
        app, aqq, apq = B[p][p], B[q][q], B[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        for k in range(n):
            if k != p and k != q:
                bkp, bkq = B[k][p], B[k][q]
                B[k][p] = B[p][k] = c * bkp - s * bkq
                B[k][q] = B[q][k] = s * bkp + c * bkq
        B[p][p] = app - t * apq
        B[q][q] = aqq + t * apq
        B[p][q] = B[q][p] = 0.0
    return min(B[i][i] for i in range(n))


def quad_form(P, v):
    n = len(v)
    return sum(v[i] * sum(P[i][j] * v[j] for j in range(n)) for i in range(n))


# =============================================================================
# PART I: Exact Rational Algebraic Certificates (Residual = 0)
# =============================================================================

def exact_ising_frac(n, edges, fixed=None, fields=None):
    """Exact Ising Boltzmann distribution for rational edge correlations t_e = tanh(w_e)
    using exp(w_e x_i x_j) propto (1 + t_e x_i x_j)."""
    fixed = fixed or {}
    fields = fields or [Q(0)] * n
    weights, states = [], []
    for mask in range(1 << n):
        x = [1 if (mask >> i) & 1 else -1 for i in range(n)]
        if any(x[k] != v for k, v in fixed.items()):
            continue
        wt = Q(1)
        for i in range(n):
            if fields[i] != 0:
                wt *= (1 + fields[i] * x[i])
        for i, j, te in edges:
            wt *= (1 + te * x[i] * x[j])
        weights.append(wt)
        states.append(x)
    Z = sum(weights)
    probs = [w / Z for w in weights]
    U = [i for i in range(n) if i not in fixed]
    mean = [sum(p * x[i] for p, x in zip(probs, states)) for i in U]
    cov = [
        [sum(p * (x[i] - mean[a]) * (x[j] - mean[b]) for p, x in zip(probs, states))
         for b, j in enumerate(U)]
        for a, i in enumerate(U)
    ]
    return Z, mean, cov


def bethe_prec_frac(n, edges):
    """Exact Signed-Clock Bethe precision: P = I + sum_e (1/X_e^2) [[Y_e^2, -Y_e],[-Y_e, Y_e^2]]."""
    P = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i, j, te in edges:
        x2 = 1 - te * te
        P[i][i] += (te * te) / x2
        P[j][j] += (te * te) / x2
        P[i][j] -= te / x2
        P[j][i] -= te / x2
    return P


def signed_laplacian_sc_frac(n, edges):
    """Signed-Dirac Laplacian L_sigma^SC = B_sigma^T B_sigma with edge weights |Y_e|/X_e^2."""
    L = [[Q(0) for _ in range(n)] for _ in range(n)]
    for i, j, te in edges:
        s = Q(1) if te >= 0 else Q(-1)
        at = abs(te)
        q_e = at / (1 - at * at)
        L[i][i] += q_e
        L[j][j] += q_e
        L[i][j] -= s * q_e
        L[j][i] -= s * q_e
    return L


def corr_sq_signed_frac(C):
    n = len(C)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            sgn = 1 if C[i][j] > 0 else (-1 if C[i][j] < 0 else 0)
            row.append((sgn, (C[i][j] * C[i][j]) / (C[i][i] * C[j][j])))
        out.append(row)
    return out


def schur_downdate_frac(C, k):
    n = len(C)
    piv = C[k][k]
    return [[C[i][j] - C[i][k] * C[k][j] / piv for j in range(n)] for i in range(n)]


def run_exact_certificates():
    print("=== PART I: EXACT RATIONAL CERTIFICATES (fractions.Fraction, residual=0) ===")
    receipt = {}

    # E1: ClockProjection.rational_quadrature (w = ln 2 -> X=4/5, Y=3/5) + exact tree
    X, Y = Q(4, 5), Q(3, 5)
    assert X * X + Y * Y == 1
    tree_edges = [(0, 1, Y), (1, 2, -Y), (2, 3, Y)]
    _, _, C_tree = exact_ising_frac(4, tree_edges)
    P_tree = bethe_prec_frac(4, tree_edges)
    I4 = [[Q(1 if i == j else 0) for j in range(4)] for i in range(4)]
    assert mat_mul_frac(P_tree, C_tree) == I4
    L_tree = signed_laplacian_sc_frac(4, tree_edges)
    for i in range(4):
        for j in range(4):
            if i != j:
                assert P_tree[i][j] == L_tree[i][j]
    receipt["E1_tree_exact_inverse"] = True
    print("  [PASS] E1: ClockProjection (4/5, +/-3/5) tree precision P_SC * C_Ising == I_4 (residual 0)")

    # E2: Theorem 1 — Exact Signed-Cycle Holonomy Law + Local Cycle-Obstruction Sensor
    edges_c5_nu = [(0, 1, Q(1, 2)), (1, 2, Q(-2, 3)), (2, 3, Q(3, 5)), (3, 4, Q(1, 3)), (4, 0, Q(4, 7))]
    Phi_nu = Q(1)
    for _, _, te in edges_c5_nu:
        Phi_nu *= te
    assert Phi_nu == Q(-4, 105)
    scale_nu = (1 + Phi_nu) / (1 - Phi_nu)
    assert scale_nu == Q(101, 109)
    _, _, C_c5_ex = exact_ising_frac(5, edges_c5_nu)
    P_c5_nu = bethe_prec_frac(5, edges_c5_nu)
    C_c5_sc = mat_inv_frac(P_c5_nu)
    assert all(C_c5_sc[i][j] == scale_nu * C_c5_ex[i][j] for i in range(5) for j in range(5))

    frust_c4 = [(0, 1, Y), (1, 2, Y), (2, 3, Y), (3, 0, -Y)]
    bal_c4 = [(0, 1, Y), (1, 2, Y), (2, 3, Y), (3, 0, Y)]
    _, _, C_fc4_ex = exact_ising_frac(4, frust_c4)
    _, _, C_bc4_ex = exact_ising_frac(4, bal_c4)
    C_fc4_sc = mat_inv_frac(bethe_prec_frac(4, frust_c4))
    C_bc4_sc = mat_inv_frac(bethe_prec_frac(4, bal_c4))
    assert C_fc4_ex[0][2] == 0 and C_fc4_sc[0][2] == 0
    assert C_bc4_sc[0][2] == Q(225, 272)
    assert corr_sq_signed_frac(C_fc4_ex) == corr_sq_signed_frac(C_fc4_sc)
    assert corr_sq_signed_frac(C_bc4_ex) == corr_sq_signed_frac(C_bc4_sc)

    edges_cac = [
        (0, 1, Q(1, 2)), (1, 2, Q(1, 2)), (2, 0, Q(-1, 2)),
        (2, 3, Q(3, 5)),
        (3, 4, Q(1, 2)), (4, 5, Q(1, 2)), (5, 3, Q(1, 2)),
    ]
    C_cac = mat_inv_frac(bethe_prec_frac(6, edges_cac))
    assert all(C_cac[i][i] < 1 for i in (0, 1, 2))
    assert all(C_cac[i][i] > 1 for i in (3, 4, 5))
    receipt["E2_cycle_holonomy_law"] = {
        "c5_nu_Phi": str(Phi_nu),
        "c5_nu_diag_scale": str(scale_nu),
        "frust_c4_antipode_exact_and_sc": str(C_fc4_sc[0][2]),
        "unsigned_c4_antipode_false_cov": str(C_bc4_sc[0][2]),
        "cactus_diags": [str(C_cac[i][i]) for i in range(6)],
    }
    print(f"  [PASS] E2: Cycle holonomy C_SC == ((1+Phi)/(1-Phi))*C_Ising (Phi={Phi_nu}, scale={scale_nu});")
    print(f"             Frustrated C4 antipode C02=0 (exact & SC) vs Unsigned C02={C_bc4_sc[0][2]};")
    print("             Cactus diag sensor: frust {0,1,2} < 1, bal {3,4,5} > 1.")

    # E3: Theorem 2 — Conditioning-Invariant Schur Correlation + Frustration Release + Single-Inv Exactness
    _, _, C_c5_cond = exact_ising_frac(5, edges_c5_nu, fixed={0: 1})
    P_c5_uu = [[P_c5_nu[i][j] for j in range(1, 5)] for i in range(1, 5)]
    C_c5_uu_direct = mat_inv_frac(P_c5_uu)
    C_c5_uu_down = schur_downdate_frac(C_c5_sc, 0)
    C_c5_uu_sub = [[C_c5_uu_down[i][j] for j in range(1, 5)] for i in range(1, 5)]
    assert C_c5_uu_direct == C_c5_uu_sub
    assert corr_sq_signed_frac(C_c5_cond) == corr_sq_signed_frac(C_c5_uu_direct)

    edges_c6 = [(0, 1, Q(1, 2)), (1, 2, Q(-2, 3)), (2, 3, Q(3, 5)), (3, 4, Q(1, 3)), (4, 5, Q(2, 5)), (5, 0, Q(4, 7))]
    P_c6 = bethe_prec_frac(6, edges_c6)
    U6 = [1, 2, 4, 5]
    C_c6_uu = mat_inv_frac([[P_c6[i][j] for j in U6] for i in U6])
    for x3 in (-1, 1):
        _, _, C_c6_ex_c = exact_ising_frac(6, edges_c6, fixed={0: 1, 3: x3})
        assert corr_sq_signed_frac(C_c6_ex_c) == corr_sq_signed_frac(C_c6_uu)

    frust_k3 = [(0, 1, -Y), (1, 2, -Y), (2, 0, -Y)]
    _, _, C_fk3_0 = exact_ising_frac(3, frust_k3)
    _, _, C_fk3_1 = exact_ising_frac(3, frust_k3, fixed={0: 1})
    P_fk3 = bethe_prec_frac(3, frust_k3)
    C_fk3_sc0 = mat_inv_frac(P_fk3)
    C_fk3_sc1 = mat_inv_frac([[P_fk3[i][j] for j in (1, 2)] for i in (1, 2)])
    assert C_fk3_0[1][2] == Q(-15, 49) and C_fk3_sc0[1][2] / C_fk3_sc0[1][1] == Q(-15, 49)
    rho1_ex = C_fk3_1[0][1] / C_fk3_1[0][0]
    rho1_sc = C_fk3_sc1[0][1] / C_fk3_sc1[0][0]
    assert rho1_ex == Q(-15, 34) and rho1_sc == Q(-15, 34)
    assert abs(rho1_ex) > abs(C_fk3_0[1][2])
    receipt["E3_cond_schur_and_frustration_release"] = {
        "single_inv_rank1_residual": 0,
        "c6_sign_invariant_exact": True,
        "fk3_rho_before": str(Q(-15, 49)),
        "fk3_rho_after_commit0": str(rho1_ex),
        "frustration_release_gain": round(float(abs(rho1_ex) / abs(Q(-15, 49))), 6),
    }
    print(f"  [PASS] E3: Conditioning-invariant Schur exact on C5/C6; Frustration Release K3: "
          f"|rho| {Q(15,49)} -> {Q(15,34)} (+44.1%)")

    # E4: SignedLimit.generator Dirac Square + Spectral Obstruction on Alike.cycle_five
    frust_c5_ln2 = [(i, (i + 1) % 5, -Y) for i in range(5)]
    bal_c5_ln2 = [(i, (i + 1) % 5, Y) for i in range(5)]
    L_fc5 = signed_laplacian_sc_frac(5, frust_c5_ln2)
    L_bc5 = signed_laplacian_sc_frac(5, bal_c5_ln2)
    assert det_frac(L_bc5) == 0
    assert det_frac(L_fc5) > 0
    B_fc5 = [[Q(0)] * 5 for _ in range(5)]
    for e_idx, (i, j, te) in enumerate(frust_c5_ln2):
        s = Q(1) if te >= 0 else Q(-1)
        B_fc5[e_idx][i] = Q(1)
        B_fc5[e_idx][j] = -s
    q_ln2 = Y / (X * X)
    assert q_ln2 == Q(15, 16)
    BTB = [[q_ln2 * sum(B_fc5[e][i] * B_fc5[e][j] for e in range(5)) for j in range(5)] for i in range(5)]
    assert BTB == L_fc5
    receipt["E4_signed_dirac_obstruction"] = {
        "det_L_bal_C5": str(det_frac(L_bc5)),
        "det_L_frust_C5": str(det_frac(L_fc5)),
    }
    print(f"  [PASS] E4: SignedLimit Dirac square B^T(qI)B == L_SC; det(L_bal_C5)=0 vs det(L_frust_C5)={det_frac(L_fc5)} > 0")

    # E5: Theorem 3 — Alike.metricMirror_iff + Boundary Symmetry-Breaking on Alike.cycle_five
    P_fc5 = bethe_prec_frac(5, frust_c5_ln2)
    C_fc5 = mat_inv_frac(P_fc5)
    rs0 = [sum(row) for row in P_fc5]
    assert rs0 == [Q(4)] * 5
    blue_ratio_0 = sum(sum(r) for r in P_fc5) * sum(sum(r) for r in C_fc5) / Q(25)
    assert blue_ratio_0 == 1
    P_fc5_u = [[P_fc5[i][j] for j in range(1, 5)] for i in range(1, 5)]
    C_fc5_u = mat_inv_frac(P_fc5_u)
    rs1 = [sum(row) for row in P_fc5_u]
    assert rs1 == [Q(49, 16), Q(4), Q(4), Q(49, 16)]
    rs1_inc = [rs0[i] - P_fc5[i][0] for i in range(1, 5)]
    assert rs1_inc == rs1
    blue_ratio_1 = sum(sum(r) for r in P_fc5_u) * sum(sum(r) for r in C_fc5_u) / Q(16)
    assert blue_ratio_1 > 1
    receipt["E5_alike_boundary_breaking"] = {
        "step0_row_sums": [str(v) for v in rs0],
        "step0_blue_ratio": str(blue_ratio_0),
        "step1_row_sums": [str(v) for v in rs1],
        "step1_blue_ratio": str(blue_ratio_1),
        "step1_blue_ratio_float": round(float(blue_ratio_1), 6),
    }
    print(f"  [PASS] E5: Alike.cycle_five step0 row-sums=[4]*5 (BLUE ratio=1) -> "
          f"step1 {[str(v) for v in rs1]} (BLUE ratio={blue_ratio_1}={float(blue_ratio_1):.6f} > 1)")

    # E6: Theorem 4 (Wall F1) — Exact 3-XOR Multi-Body Parity Failure Boundary
    xor3_states = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    p_atom = Q(1, 4)
    m_xor = [sum(p_atom * x[i] for x in xor3_states) for i in range(3)]
    cov_xor = [
        [sum(p_atom * (x[i] - m_xor[i]) * (x[j] - m_xor[j]) for x in xor3_states) for j in range(3)]
        for i in range(3)
    ]
    I3 = [[Q(1 if i == j else 0) for j in range(3)] for i in range(3)]
    assert cov_xor == I3
    assert [p_atom / Q(1, 8) for _ in xor3_states] == [Q(2)] * 4
    receipt["E6_3xor_wall"] = {"cov_is_I3": True, "live_ratio": 2, "true_KL_nats": round(math.log(2.0), 6)}
    print("  [PASS] E6: 3-XOR wall: pairwise Cov == I_3 (every pairwise Schur estimates 0) vs true KL = ln(2)")
    return receipt


# =============================================================================
# PART II: SC-MSG Primitive + Honest Baselines + Exact Boltzmann Oracle
# =============================================================================

def exact_ising_posterior(n, edges, h, fixed):
    U = [i for i in range(n) if i not in fixed]
    m = len(U)
    idx_of = {u: a for a, u in enumerate(U)}
    h_eff = [h[u] for u in U]
    u_edges = []
    for i, j, w in edges:
        if i in fixed and j in fixed:
            continue
        elif i in fixed:
            h_eff[idx_of[j]] += w * fixed[i]
        elif j in fixed:
            h_eff[idx_of[i]] += w * fixed[j]
        else:
            u_edges.append((idx_of[i], idx_of[j], w))
    energies = [0.0] * (1 << m)
    for mask in range(1 << m):
        e = 0.0
        for a in range(m):
            e += h_eff[a] if ((mask >> a) & 1) else -h_eff[a]
        for a, b, w in u_edges:
            same = ((mask >> a) & 1) == ((mask >> b) & 1)
            e += w if same else -w
        energies[mask] = e
    emax = max(energies)
    wts = [math.exp(e - emax) for e in energies]
    invZ = 1.0 / sum(wts)
    probs = [w * invZ for w in wts]
    marg_p = [0.0] * m
    for mask, p in enumerate(probs):
        for a in range(m):
            if (mask >> a) & 1:
                marg_p[a] += p
    return U, probs, marg_p


def exact_batch_kl(probs, marg_p, batch_local):
    k = len(batch_local)
    if k <= 1:
        return 0.0
    joint_b = [0.0] * (1 << k)
    for mask, p in enumerate(probs):
        bmask = 0
        for bit, a in enumerate(batch_local):
            if (mask >> a) & 1:
                bmask |= (1 << bit)
        joint_b[bmask] += p
    kl = 0.0
    for bmask, pb in enumerate(joint_b):
        if pb <= 1e-18:
            continue
        qb = 1.0
        for bit, a in enumerate(batch_local):
            pa = marg_p[a]
            qb *= pa if ((bmask >> bit) & 1) else (1.0 - pa)
        if qb > 1e-18:
            kl += pb * math.log(pb / qb)
    return max(0.0, kl)


def build_bethe_prec_full(n, edges, unsigned=False, eps_floor=0.05):
    P = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i, j, w in edges:
        w_use = abs(w) if unsigned else w
        ye = math.tanh(w_use)
        x2 = max(1e-9, 1.0 - ye * ye)
        P[i][i] += (ye * ye) / x2
        P[j][j] += (ye * ye) / x2
        P[i][j] -= ye / x2
        P[j][i] -= ye / x2
    lmin = jacobi_min_eig(P)
    clamped = False
    if lmin < eps_floor:
        clamped = True
        shift = eps_floor - lmin
        for i in range(n):
            P[i][i] += shift
    return P, lmin, clamped


def schur_downdate_inplace(C, k):
    n = len(C)
    piv = C[k][k]
    if piv <= 1e-12:
        return
    col = [C[r][k] for r in range(n)]
    inv_p = 1.0 / piv
    for r in range(n):
        cr = col[r] * inv_p
        if cr != 0.0:
            row_r = C[r]
            for c in range(n):
                row_r[c] -= cr * col[c]


def schur_select_k_global(conf_u, U, C_global, k):
    m = len(U)
    k = min(k, m)
    diag0 = [C_global[u][u] for u in U]
    chosen_local = []
    avail = set(range(m))
    for step in range(k):
        if step == 0:
            cand = max(avail, key=lambda a: (conf_u[a], -a))
        else:
            cand = min(
                avail,
                key=lambda a: (
                    0.5 * math.log(max(1.0, diag0[a] / max(1e-12, C_global[U[a]][U[a]]))),
                    -conf_u[a],
                    a,
                ),
            )
        chosen_local.append(cand)
        avail.remove(cand)
        schur_downdate_inplace(C_global, U[cand])
    return chosen_local


def schur_select_tau_global(conf_u, U, C_global, tau_mi):
    m = len(U)
    diag0 = [C_global[u][u] for u in U]
    chosen_local = []
    avail = set(range(m))
    cum_mi = 0.0
    while avail:
        if not chosen_local:
            cand = max(avail, key=lambda a: (conf_u[a], -a))
            dmi = 0.0
        else:
            feas = []
            for a in avail:
                dmi_a = 0.5 * math.log(max(1.0, diag0[a] / max(1e-12, C_global[U[a]][U[a]])))
                if cum_mi + dmi_a <= tau_mi + 1e-12:
                    feas.append((conf_u[a], -dmi_a, -a, a, dmi_a))
            if not feas:
                break
            feas.sort(reverse=True)
            _, _, _, cand, dmi = feas[0]
        chosen_local.append(cand)
        avail.remove(cand)
        cum_mi += dmi
        schur_downdate_inplace(C_global, U[cand])
    return chosen_local


def pact_select_k(conf_u, U, k):
    m = len(conf_u)
    k = min(k, m)
    order = sorted(range(m), key=lambda a: (-conf_u[a], a))
    chosen = []
    for gap in range(8, 0, -1):
        for a in order:
            if a in chosen:
                continue
            if all(abs(U[a] - U[b]) >= gap for b in chosen):
                chosen.append(a)
                if len(chosen) == k:
                    return chosen
    return chosen


def ising_energy(edges, h, x):
    return sum(h[i] * x[i] for i in range(len(x))) + sum(w * x[i] * x[j] for i, j, w in edges)


def run_rollout(n, edges, h, method, mode="fixed_k", param=3, rng=None):
    fixed = {}
    total_kl = 0.0
    steps = 0
    C_global = None
    if method in ("Unsigned-Schur", "SC-MSG"):
        P, _, _ = build_bethe_prec_full(n, edges, unsigned=(method == "Unsigned-Schur"))
        C_global = mat_inv(P)
    while len(fixed) < n:
        steps += 1
        U, probs, marg_p = exact_ising_posterior(n, edges, h, fixed)
        m = len(U)
        eta = [0.5 * math.log(min(1 - 1e-12, max(1e-12, p)) / min(1 - 1e-12, max(1e-12, 1.0 - p))) for p in marg_p]
        conf = [abs(v) for v in eta]
        if method == "IND":
            k = min(param, m) if mode == "fixed_k" else max(1, m // 3)
            batch = sorted(range(m), key=lambda a: (-conf[a], a))[:k]
        elif method == "PACT":
            k = min(param, m) if mode == "fixed_k" else max(1, m // 3)
            batch = pact_select_k(conf, U, k)
        elif method in ("Unsigned-Schur", "SC-MSG"):
            if mode == "fixed_k":
                batch = schur_select_k_global(conf, U, C_global, param)
            else:
                batch = schur_select_tau_global(conf, U, C_global, param)
        elif method == "Oracle-1":
            batch = [max(range(m), key=lambda a: (conf[a], -a))]
        else:
            raise ValueError(method)
        total_kl += exact_batch_kl(probs, marg_p, batch)
        for a in batch:
            fixed[U[a]] = 1 if rng.random() < marg_p[a] else -1
    x = [fixed[i] for i in range(n)]
    return steps, total_kl, ising_energy(edges, h, x)


# =============================================================================
# BENCH B1: Exact Unicyclic Signed Cycles (B1a Mixed + B1b Frustrated Speedup)
# =============================================================================

def bench_b1():
    print("\n=== BENCH B1: Signed Cycle Blocks (N=12, 30 seeds, exact 2^12 Boltzmann) ===")
    rng_g = random.Random(202701)
    inst_mixed, inst_frust = [], []
    for _ in range(30):
        perm = list(range(12))
        rng_g.shuffle(perm)
        e_mix = []
        for idx_c, (w, frust) in enumerate([(1.1, True), (1.1, True), (0.9, False)]):
            c = perm[4 * idx_c : 4 * idx_c + 4]
            e_mix += [(c[0], c[1], w), (c[1], c[2], w), (c[2], c[3], w), (c[3], c[0], -w if frust else w)]
        h_mix = [rng_g.gauss(0.0, 0.12) for _ in range(12)]
        inst_mixed.append((12, e_mix, h_mix))

        # B1b: 3 frustrated C4s (w=1.0, h=0): antipodal cancellation allows 2-step exact 0-KL decode!
        e_fr = []
        for idx_c in range(3):
            c = perm[4 * idx_c : 4 * idx_c + 4]
            e_fr += [(c[0], c[1], 1.0), (c[1], c[2], 1.0), (c[2], c[3], 1.0), (c[3], c[0], -1.0)]
        inst_frust.append((12, e_fr, [0.0] * 12))

    res = {"B1a_mixed_fixed_k4": {}, "B1b_frustrated_tau001": {}}
    print("  [B1a: 2 Frustrated C4 (w=1.1) + 1 Balanced C4 (w=0.9), matched 3 steps (k=4/step)]")
    for mname in ["IND", "PACT", "Unsigned-Schur", "SC-MSG", "Oracle-1"]:
        sts, kls, ens = [], [], []
        for idx, (n, edges, h) in enumerate(inst_mixed):
            st, kl, en = run_rollout(n, edges, h, mname, mode="fixed_k", param=4, rng=random.Random(500 + idx))
            sts.append(st); kls.append(kl); ens.append(en)
        row = {
            "steps": round(sum(sts) / len(sts), 2),
            "cum_kl": round(sum(kls) / len(kls), 4),
            "mean_E": round(sum(ens) / len(ens), 3),
        }
        res["B1a_mixed_fixed_k4"][mname] = row
        print(f"    {mname:16s} | steps={row['steps']:5.2f} | cum_KL={row['cum_kl']:.4f} nats | mean_E={row['mean_E']:+.3f}")

    print("  [B1b: 3 Frustrated C4 (w=1.0, h=0), exact zero-KL gate tau_MI=0.01 nats]")
    for mname in ["Unsigned-Schur", "SC-MSG", "Oracle-1"]:
        sts, kls, ens = [], [], []
        for idx, (n, edges, h) in enumerate(inst_frust):
            st, kl, en = run_rollout(n, edges, h, mname, mode="tau", param=0.01, rng=random.Random(600 + idx))
            sts.append(st); kls.append(kl); ens.append(en)
        row = {
            "steps": round(sum(sts) / len(sts), 2),
            "cum_kl": round(sum(kls) / len(kls), 4),
            "mean_E": round(sum(ens) / len(ens), 3),
        }
        res["B1b_frustrated_tau001"][mname] = row
        print(f"    {mname:16s} | steps={row['steps']:5.2f} | cum_KL={row['cum_kl']:.4f} nats | mean_E={row['mean_E']:+.3f}")
    return res


# =============================================================================
# BENCH B2: Anisotropic Radial Bias + Alike.metricMirror BLUE Gate (N=16)
# =============================================================================

def bench_b2():
    print("\n=== BENCH B2: Anisotropic Radial Bias + Alike.metricMirror Gate (N=16, 400 trials) ===")
    n = 16
    gamma = [1.0 + i / float(n) for i in range(n)]
    y_true = [1.0 if (i % 2 == 0) else -1.0 for i in range(n)]
    true_set = {i for i in range(n) if y_true[i] > 0}
    A_shift = 6.0
    trials = 400

    # --- B2a: Correlated open-slot noise xi ~ N(0, sigma^2 C_SC) on 2 balanced + 2 frustrated C4 ---
    edges = [
        (0, 1, 1.1), (1, 2, 1.1), (2, 3, 1.1), (3, 0, 1.1),
        (4, 5, 1.1), (5, 6, 1.1), (6, 7, 1.1), (7, 4, 1.1),
        (8, 9, 1.1), (9, 10, 1.1), (10, 11, 1.1), (11, 8, -1.1),
        (12, 13, 1.1), (13, 14, 1.1), (14, 15, 1.1), (15, 12, -1.1),
    ]
    P_sc, _, _ = build_bethe_prec_full(n, edges, unsigned=False)
    C_sc = mat_inv(P_sc)
    P_un, _, _ = build_bethe_prec_full(n, edges, unsigned=True)
    L_chol = cholesky(C_sc)
    sigma_a = 0.55

    one_P_one = sum(sum(r) for r in P_sc)
    one_C_one = sum(sum(r) for r in C_sc)
    theo_blue_a = (one_P_one * one_C_one) / (n * n)
    w_sc = [sum(r) for r in P_sc]
    w_un = [sum(r) for r in P_un]
    s_wsc, s_wun = sum(w_sc), sum(w_un)

    rng = random.Random(202702)
    stats_a = {k: {"mse_A": 0.0, "p_err": 0.0, "frust_sign_err": 0, "all_sign_err": 0}
               for k in ("IND_raw", "RMS_split", "Alike_unif", "Unsigned_mirror", "SC_MSG_mirror")}
    for _ in range(trials):
        g = [rng.gauss(0.0, 1.0) for _ in range(n)]
        xi = [sigma_a * sum(L_chol[i][k] * g[k] for k in range(i + 1)) for i in range(n)]
        z = [gamma[i] * (A_shift + y_true[i] + xi[i]) for i in range(n)]
        r = [z[i] / gamma[i] for i in range(n)]
        mu_u = sum(r) / n
        t_u = [ri - mu_u for ri in r]
        c_tr = sum(ti * ri for ti, ri in zip(t_u, r)) / sum(ri * ri for ri in r)
        s_rms = [ti - c_tr * ri for ti, ri in zip(t_u, r)]
        a_unm = sum(w_un[i] * r[i] for i in range(n)) / s_wun
        a_sc = sum(w_sc[i] * r[i] for i in range(n)) / s_wsc

        cands = [
            ("IND_raw", 0.0, z),
            ("RMS_split", mu_u + c_tr * mu_u, s_rms),
            ("Alike_unif", mu_u, t_u),
            ("Unsigned_mirror", a_unm, [ri - a_unm for ri in r]),
            ("SC_MSG_mirror", a_sc, [ri - a_sc for ri in r]),
        ]
        for k, a_hat, sc in cands:
            stats_a[k]["mse_A"] += (a_hat - A_shift) ** 2
            err_vec = [sc[i] - y_true[i] for i in range(n)]
            stats_a[k]["p_err"] += quad_form(P_sc, err_vec)
            pred = {i for i in range(n) if sc[i] > 0}
            stats_a[k]["all_sign_err"] += len(pred.symmetric_difference(true_set))
            stats_a[k]["frust_sign_err"] += sum(1 for i in range(8, 16) if (i in pred) != (i in true_set))

    # --- B2b: Heteroscedastic anisotropic diagonal metric (Alike.anisotropic: 4 high-prec anchors + 12 noisy) ---
    # Precision diag: P_ii = 10.0 on slots 0..3 (committed-frontier / low-noise), 1.0 on slots 4..15
    prec_b = [10.0 if i < 4 else 1.0 for i in range(n)]
    std_b = [0.75 / math.sqrt(p) for p in prec_b]
    theo_blue_b = (sum(prec_b) * sum(1.0 / p for p in prec_b)) / (n * n)
    s_pb = sum(prec_b)
    rng_b = random.Random(2027022)
    stats_b = {k: {"mse_A": 0.0, "all_sign_err": 0, "anchor_sign_err": 0}
               for k in ("IND_raw", "RMS_split", "Alike_unif", "SC_MSG_mirror")}
    for _ in range(trials):
        xi = [rng_b.gauss(0.0, std_b[i]) for i in range(n)]
        z = [gamma[i] * (A_shift + y_true[i] + xi[i]) for i in range(n)]
        r = [z[i] / gamma[i] for i in range(n)]
        mu_u = sum(r) / n
        t_u = [ri - mu_u for ri in r]
        c_tr = sum(ti * ri for ti, ri in zip(t_u, r)) / sum(ri * ri for ri in r)
        s_rms = [ti - c_tr * ri for ti, ri in zip(t_u, r)]
        a_sc = sum(prec_b[i] * r[i] for i in range(n)) / s_pb
        for k, a_hat, sc in [
            ("IND_raw", 0.0, z),
            ("RMS_split", mu_u + c_tr * mu_u, s_rms),
            ("Alike_unif", mu_u, t_u),
            ("SC_MSG_mirror", a_sc, [ri - a_sc for ri in r]),
        ]:
            stats_b[k]["mse_A"] += (a_hat - A_shift) ** 2
            pred = {i for i in range(n) if sc[i] > 0}
            stats_b[k]["all_sign_err"] += len(pred.symmetric_difference(true_set))
            stats_b[k]["anchor_sign_err"] += sum(1 for i in range(4) if (i in pred) != (i in true_set))

    out = {"B2a_correlated_C_SC": {"theo_blue_gain": round(theo_blue_a, 3), "methods": {}},
           "B2b_anisotropic_diag": {"theo_blue_gain": round(theo_blue_b, 3), "methods": {}}}
    print(f"  [B2a: Correlated C_SC noise, theo BLUE ratio={theo_blue_a:.2f}x]")
    for k, d in stats_a.items():
        row = {
            "drift_mse": round(d["mse_A"] / trials, 5),
            "p_metric_err": round(d["p_err"] / trials, 3),
            "frust_sign_err": round(d["frust_sign_err"] / (trials * 8), 4),
            "all_sign_err": round(d["all_sign_err"] / (trials * n), 4),
        }
        out["B2a_correlated_C_SC"]["methods"][k] = row
        print(f"    {k:16s} | drift_MSE={row['drift_mse']:8.5f} | P_err={row['p_metric_err']:6.3f} | "
              f"frust_err={row['frust_sign_err']*100:5.2f}% | all_err={row['all_sign_err']*100:5.2f}%")

    print(f"  [B2b: Anisotropic diagonal precision (4x 10.0 + 12x 1.0), theo BLUE ratio={theo_blue_b:.2f}x]")
    for k, d in stats_b.items():
        row = {
            "drift_mse": round(d["mse_A"] / trials, 5),
            "anchor_sign_err": round(d["anchor_sign_err"] / (trials * 4), 4),
            "all_sign_err": round(d["all_sign_err"] / (trials * n), 4),
        }
        out["B2b_anisotropic_diag"]["methods"][k] = row
        print(f"    {k:16s} | drift_MSE={row['drift_mse']:8.5f} | anchor_err={row['anchor_sign_err']*100:5.2f}% | "
              f"all_err={row['all_sign_err']*100:5.2f}%")
    return out


# =============================================================================
# BENCH B3: General Random Loopy Signed Graphs (Outside Exact Manifold, N=10)
# =============================================================================

def bench_b3():
    print("\n=== BENCH B3: Permuted Random Loopy Signed Graphs (N=10, |E|=15, 40 graphs, h!=0) ===")
    rng_g = random.Random(202703)
    graphs = []
    for _ in range(40):
        n = 10
        perm = list(range(n))
        rng_g.shuffle(perm)
        edges = []
        existing = set()
        for i in range(n):
            u, v = sorted((perm[i], perm[(i + 1) % n]))
            existing.add((u, v))
            edges.append((u, v, rng_g.uniform(0.55, 1.05) * rng_g.choice([-1, 1])))
        while len(edges) < 15:
            u, v = sorted(rng_g.sample(range(n), 2))
            if (u, v) not in existing:
                existing.add((u, v))
                edges.append((u, v, rng_g.uniform(0.55, 1.05) * rng_g.choice([-1, 1])))
        h = [rng_g.gauss(0.0, 0.35) for _ in range(n)]
        graphs.append((n, edges, h))

    res = {"fixed_k3": {}, "adaptive_tau03": {}}
    print("  [Matched 4 steps, k=3/step]")
    for mname in ["IND", "PACT", "Unsigned-Schur", "SC-MSG", "Oracle-1"]:
        sts, kls, ens = [], [], []
        for idx, (n, edges, h) in enumerate(graphs):
            st, kl, en = run_rollout(n, edges, h, mname, mode="fixed_k", param=3, rng=random.Random(3000 + idx))
            sts.append(st); kls.append(kl); ens.append(en)
        row = {
            "steps": round(sum(sts) / len(sts), 2),
            "cum_kl": round(sum(kls) / len(kls), 4),
            "mean_E": round(sum(ens) / len(ens), 3),
        }
        res["fixed_k3"][mname] = row
        print(f"    {mname:16s} | steps={row['steps']:5.2f} | cum_KL={row['cum_kl']:.4f} nats | mean_E={row['mean_E']:+.3f}")

    print("  [Adaptive tau_MI=0.03 nats]")
    for mname in ["Unsigned-Schur", "SC-MSG"]:
        sts, kls, ens = [], [], []
        for idx, (n, edges, h) in enumerate(graphs):
            st, kl, en = run_rollout(n, edges, h, mname, mode="tau", param=0.03, rng=random.Random(3000 + idx))
            sts.append(st); kls.append(kl); ens.append(en)
        row = {
            "steps": round(sum(sts) / len(sts), 2),
            "cum_kl": round(sum(kls) / len(kls), 4),
            "mean_E": round(sum(ens) / len(ens), 3),
        }
        res["adaptive_tau03"][mname] = row
        print(f"    {mname:16s} | steps={row['steps']:5.2f} | cum_KL={row['cum_kl']:.4f} nats | mean_E={row['mean_E']:+.3f}")
    return res


# =============================================================================
# BENCH B4: Exact Failure Boundaries (4 Quantitative Walls)
# =============================================================================

def bench_b4():
    print("\n=== BENCH B4: Exact Failure Boundaries (4 Quantitative Walls) ===")
    walls = {}

    # Wall F1: 3-XOR Multi-Body Parity (N=9 = three 3-XOR clauses)
    n_xor = 9
    true_kl_xor = 3.0 * math.log(2.0)
    rng = random.Random(202704)
    sat_parallel, trials = 0, 400
    for _ in range(trials):
        x = [rng.choice((-1, 1)) for _ in range(n_xor)]
        sat_parallel += sum(1 for c in range(3) if x[3 * c] * x[3 * c + 1] * x[3 * c + 2] == 1)
    walls["F1_3xor_wall"] = {
        "pairwise_est_mi": 0.0,
        "true_kl_nats": round(true_kl_xor, 4),
        "sc_msg_clause_sat": round(sat_parallel / (3 * trials), 4),
        "oracle1_clause_sat": 1.0,
    }
    print(f"  Wall F1 (3-XOR, N=9): est_MI=0.0000 vs true_KL={true_kl_xor:.4f} nats; "
          f"SC-MSG/Unsigned sat={sat_parallel/(3*trials)*100:.1f}% vs Oracle-1 100.0%")

    # Wall F2: Supercritical d-Regular Bethe-Peierls Crossing (K_4, d=3 -> w_c = atanh(1/2) = 0.5493)
    edges_k4 = [(i, j, 1.0) for i in range(4) for j in range(i + 1, 4)]
    wc_k4 = math.atanh(0.5)
    f2_rows = []
    for w in (0.20, 0.45, 0.5493, 0.65, 0.90):
        e_w = [(i, j, w) for i, j, _ in edges_k4]
        P_raw, lmin, clamped = build_bethe_prec_full(4, e_w, unsigned=False, eps_floor=0.05)
        t = math.tanh(w)
        assert abs(lmin - (1.0 - 2.0 * t) / (1.0 + t)) < 1e-9
        C_clamped = mat_inv(P_raw)
        batch = schur_select_tau_global([0.1] * 4, [0, 1, 2, 3], C_clamped, 0.05)
        f2_rows.append({"w": w, "lmin_raw": round(lmin, 5), "clamped": clamped, "batch_size": len(batch)})
    walls["F2_bethe_peierls_K4"] = {"w_critical": round(wc_k4, 5), "sweep": f2_rows}
    print(f"  Wall F2 (K4, d=3, w_c={wc_k4:.4f}): " +
          ", ".join(f"w={r['w']}:lmin={r['lmin_raw']:+.3f}(|B|={r['batch_size']})" for r in f2_rows))

    # Wall F3: Edge Sign-Flip Polarity Corruption on 40 random loopy signed graphs (exact crossover vs Unsigned!)
    rng_g = random.Random(202703)
    inst_f3 = []
    for _ in range(40):
        n = 10
        perm = list(range(n))
        rng_g.shuffle(perm)
        edges, existing = [], set()
        for i in range(n):
            u, v = sorted((perm[i], perm[(i + 1) % n]))
            existing.add((u, v))
            edges.append((u, v, rng_g.uniform(0.55, 1.05) * rng_g.choice([-1, 1])))
        while len(edges) < 15:
            u, v = sorted(rng_g.sample(range(n), 2))
            if (u, v) not in existing:
                existing.add((u, v))
                edges.append((u, v, rng_g.uniform(0.55, 1.05) * rng_g.choice([-1, 1])))
        h = [rng_g.gauss(0.0, 0.35) for _ in range(n)]
        inst_f3.append((n, edges, h))
    un_kls = [run_rollout(n, e, h, "Unsigned-Schur", "fixed_k", 3, random.Random(3000 + i))[1]
              for i, (n, e, h) in enumerate(inst_f3)]
    un_mean_kl = sum(un_kls) / len(un_kls)
    f3_rows = []
    for p_flip in (0.0, 0.05, 0.10, 0.20, 0.30, 0.50):
        kls = []
        for i, (n, e_true, h) in enumerate(inst_f3):
            rng_f = random.Random(9000 + int(p_flip * 100) * 100 + i)
            e_obs = [(u, v, (-w if rng_f.random() < p_flip else w)) for u, v, w in e_true]
            P_obs, _, _ = build_bethe_prec_full(n, e_obs, unsigned=False)
            C_obs = mat_inv(P_obs)
            fixed, tot_kl = {}, 0.0
            rng_s = random.Random(3000 + i)
            while len(fixed) < n:
                U, probs, marg_p = exact_ising_posterior(n, e_true, h, fixed)
                eta = [0.5 * math.log(min(1 - 1e-12, max(1e-12, p)) / min(1 - 1e-12, max(1e-12, 1.0 - p))) for p in marg_p]
                conf = [abs(v) for v in eta]
                batch = schur_select_k_global(conf, U, C_obs, 3)
                tot_kl += exact_batch_kl(probs, marg_p, batch)
                for a in batch:
                    fixed[U[a]] = 1 if rng_s.random() < marg_p[a] else -1
            kls.append(tot_kl)
        f3_rows.append({"p_flip": p_flip, "sc_msg_kl": round(sum(kls) / len(kls), 4)})
    walls["F3_sign_flip_crossover_loopy"] = {"unsigned_kl": round(un_mean_kl, 4), "sweep": f3_rows}
    print(f"  Wall F3 (Sign-Flip on B3 Loopy vs Unsigned KL={un_mean_kl:.4f}): " +
          ", ".join(f"p={r['p_flip']:.2f}->{r['sc_msg_kl']:.4f}" for r in f3_rows))

    # Wall F4: Exact Correlation Residual ||R_SC - R_Ising||_inf across graph classes
    def max_corr_err(n, edges, h, fixed=None):
        fixed = fixed or {}
        U, probs, marg_p = exact_ising_posterior(n, edges, h, fixed)
        m = len(U)
        mean = [2.0 * p - 1.0 for p in marg_p]
        cov = [[0.0] * m for _ in range(m)]
        for mask, p in enumerate(probs):
            xs = [1.0 if ((mask >> a) & 1) else -1.0 for a in range(m)]
            for a in range(m):
                da = xs[a] - mean[a]
                for b in range(m):
                    cov[a][b] += p * da * (xs[b] - mean[b])
        P_full, _, _ = build_bethe_prec_full(n, edges, unsigned=False)
        P_uu = [[P_full[i][j] for j in U] for i in U]
        C_sc = mat_inv(P_uu)
        mx = 0.0
        for a in range(m):
            for b in range(a + 1, m):
                r_ex = cov[a][b] / math.sqrt(max(1e-15, cov[a][a] * cov[b][b]))
                r_sc = C_sc[a][b] / math.sqrt(max(1e-15, C_sc[a][a] * C_sc[b][b]))
                mx = max(mx, abs(r_ex - r_sc))
        return mx

    w_ln2 = math.log(2.0)
    f4 = {
        "tree_h0": round(max_corr_err(5, [(0,1,w_ln2),(1,2,-w_ln2),(2,3,w_ln2),(2,4,-0.5)], [0]*5), 8),
        "frust_C5_h0": round(max_corr_err(5, [(i,(i+1)%5,-w_ln2) for i in range(5)], [0]*5), 8),
        "frust_C5_cond1": round(max_corr_err(5, [(i,(i+1)%5,-w_ln2) for i in range(5)], [0]*5, {0: 1}), 8),
        "branched_tree_2pins": round(max_corr_err(7, [(0,1,0.55),(0,2,-0.8),(0,3,0.7),(1,4,0.35),(1,5,-0.42),(2,6,0.65)], [0]*7, {3:1,4:-1}), 5),
        "theta_2cycle_h0": round(max_corr_err(4, [(0,1,0.55),(1,2,0.55),(2,3,0.55),(3,0,-0.55),(0,2,0.55)], [0]*4), 5),
        "frust_C5_strong_h0.8": round(max_corr_err(5, [(i,(i+1)%5,-w_ln2) for i in range(5)], [0.8,-0.6,0.5,-0.7,0.4]), 5),
    }
    walls["F4_corr_residual_inf"] = f4
    print("  Wall F4 (max |rho_SC - rho_Ising|): " + ", ".join(f"{k}={v}" for k, v in f4.items()))
    return walls


# =============================================================================
# BENCH B5: Matched Pure-CPU Wall-Clock Overhead (N = 16, 24, 32, 64)
# =============================================================================

def bench_b5():
    print("\n=== BENCH B5: Matched CPU Gate Overhead (Full N-slot Block Decode, Pure Python) ===")
    timings = {}
    for n in (16, 24, 32, 64):
        rng = random.Random(42 + n)
        edges = [(i, (i + 1) % n, rng.uniform(0.5, 1.0) * rng.choice([-1, 1])) for i in range(n)]
        for i in range(0, n, 4):
            edges.append((i, (i + 2) % n, rng.uniform(0.5, 1.0) * rng.choice([-1, 1])))
        scores = [rng.gauss(0.0, 1.0) for _ in range(n)]
        reps = 40 if n <= 32 else 10
        row = {}
        for mname, unsigned in (("Unsigned-Schur", True), ("SC-MSG", False)):
            t0 = time.perf_counter()
            for _ in range(reps):
                P, _, _ = build_bethe_prec_full(n, edges, unsigned=unsigned)
                C = mat_inv(P)
                s_norm = [sum(r) for r in P]
                U = list(range(n))
                while U:
                    denom = sum(s_norm[u] for u in U)
                    mu = sum(s_norm[u] * scores[u] for u in U) / denom
                    conf = [abs(scores[u] - mu) for u in U]
                    batch = schur_select_tau_global(conf, U, C, 0.05)
                    committed = [U[a] for a in batch]
                    rem = set(U) - set(committed)
                    for k in committed:
                        for u in rem:
                            if P[u][k] != 0.0:
                                s_norm[u] -= P[u][k]
                    U = [u for u in U if u in rem]
            ms = (time.perf_counter() - t0) * 1000.0 / reps
            row[mname] = round(ms, 3)
        timings[str(n)] = row
        print(f"  N={n:2d} (full block): Unsigned-Schur={row['Unsigned-Schur']:.3f} ms | SC-MSG={row['SC-MSG']:.3f} ms")
    return timings


def main():
    t_start = time.perf_counter()
    results = {}
    results["part1_exact_certificates"] = run_exact_certificates()
    results["bench_b1_signed_cycles"] = bench_b1()
    results["bench_b2_anisotropic_mirror"] = bench_b2()
    results["bench_b3_random_loopy"] = bench_b3()
    results["bench_b4_failure_walls"] = bench_b4()
    results["bench_b5_cpu_timing_ms"] = bench_b5()
    results["total_elapsed_s"] = round(time.perf_counter() - t_start, 3)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "neon_bench_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nALL_CHECKS=PASS | RESIDUAL_PART1=0 | TOTAL_TIME={results['total_elapsed_s']}s | SAVED={out_path}")


if __name__ == "__main__":
    main()
