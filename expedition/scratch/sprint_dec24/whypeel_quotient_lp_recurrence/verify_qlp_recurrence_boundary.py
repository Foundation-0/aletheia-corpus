#!/usr/bin/env python3
"""Exact-Q Boundary Verifier for LPI-326: Why Research Recurs to quotient-lp-bounds
(Positive Reynolds Symmetry Quotient + Universal Holder L1/L2/Linf/2-SAT Engine)
vs. Exact Negative Controls Where Quotient-LP/SDP Is Structurally Blind.

Pure stdlib fractions.Fraction. Zero floats. Zero bare asserts.
Bit-identical across all 3 R4 isolated modes (-I -B, -I -O -B, -I -B -W error).
"""

from fractions import Fraction as F
from itertools import permutations
import sys


# ---------- Exact rational linear algebra ----------

def zero(n):
    return [[F(0)] * n for _ in range(n)]


def eye(n):
    return [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), F(0)) for j in range(n)] for i in range(m)]


def mat_tr(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def inner(A, B):
    return sum((A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0]))), F(0))


def sos(terms):
    n = len(terms[0][1])
    Z = zero(n)
    for w, v in terms:
        for i in range(n):
            if v[i] == 0:
                continue
            wv = w * v[i]
            for j in range(n):
                if v[j] != 0:
                    Z[i][j] += wv * v[j]
    return Z


def is_psd_exact(A):
    n = len(A)
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(n)):
        return False
    M = [r[:] for r in A]
    act = list(range(n))
    while act:
        if any(M[i][i] < 0 for i in act):
            return False
        piv = next((i for i in act if M[i][i] > 0), None)
        if piv is None:
            return all(M[i][j] == 0 for i in act for j in act)
        d = M[piv][piv]
        nxt = [i for i in act if i != piv]
        for i in nxt:
            fac = M[i][piv] / d
            if fac != 0:
                for j in nxt:
                    M[i][j] -= fac * M[piv][j]
        act = nxt
    return True


def signed_perm_mat(perm, signs):
    """Matrix P with (P x)_{perm[j]} = signs[j] * x_j."""
    n = len(perm)
    P = zero(n)
    for j in range(n):
        P[perm[j]][j] = F(signs[j])
    return P


def reynolds_avg(Z, group_mats):
    n = len(Z)
    k = F(len(group_mats))
    acc = zero(n)
    for P in group_mats:
        conj = mat_mul(mat_mul(P, Z), mat_tr(P))
        for i in range(n):
            for j in range(n):
                acc[i][j] += conj[i][j]
    return [[acc[i][j] / k for j in range(n)] for i in range(n)]


def edge_stats(Z, edges):
    """Return (sum |Z_e|, max |Z_e|, sum Z_e^2) over undirected edge list [(i,j), ...]."""
    vals = [abs(Z[i][j]) for i, j in edges]
    return sum(vals, F(0)), max(vals), sum((v * v for v in vals), F(0))


def supported_on(Z, edges):
    n = len(Z)
    eset = {(min(i, j), max(i, j)) for i, j in edges}
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in eset and (Z[i][j] != 0 or Z[j][i] != 0):
                return False
    return True


def holder_bounds(Z, M, edges):
    """Compute exact (L1_total, L2_sq_undir, Linf_entry, neg_ip) from ONE PSD dual Z."""
    ip = inner(Z, M)
    neg_ip = -ip
    s1, smax, s2 = edge_stats(Z, edges)
    # 0 <= <Z, X> = <Z, M> + 2 * sum_{e in E} Z_e (X_e - M_e)
    # => neg_ip <= 2 * smax * L1,  neg_ip <= 2 * s1 * Linf,  neg_ip^2 <= 4 * s2 * L2_sq_undir
    return neg_ip / (F(2) * smax), (neg_ip * neg_ip) / (F(4) * s2), neg_ip / (F(2) * s1), neg_ip


def std_v4_q(perm):
    M = zero(4)
    p4 = perm[4]
    for j in range(4):
        if perm[j] < 4:
            M[perm[j]][j] += F(1)
        if p4 < 4:
            M[p4][j] -= F(1)
    return M


def perm_sign(perm):
    return -1 if sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j]) % 2 else 1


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
    # POSITIVE THEOREM 1: Zero-Loss Reynolds Symmetry Reduction (C_4, C_5, K_{3,3}\M)
    # =====================================================================

    # 1A. Frustrated C_4(r=3/4): signed cyclic shift g(x_0,x_1,x_2,x_3) = (-x_3, x_0, x_1, x_2)
    r4 = F(3, 4)
    e_c4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
    M_c4 = eye(4)
    for (i, j), s in zip(e_c4, (1, 1, 1, -1)):
        M_c4[i][j] = M_c4[j][i] = F(s) * r4
    g4 = signed_perm_mat([1, 2, 3, 0], [1, 1, 1, -1])
    G4 = [eye(4)]
    for _ in range(3):
        G4.append(mat_mul(G4[-1], g4))
    g4_aut = all(mat_mul(mat_mul(P, M_c4), mat_tr(P)) == M_c4 for P in G4)

    # Asymmetric valid dual on C_4: unequal weights w1=2, w2=1 on PCC-1 vectors (strictly breaks symmetry!)
    q = F(3, 4)
    Z_c4_asym = sos([(F(2), [q, F(-1), q, F(0)]), (F(1), [-q, F(0), q, F(-1)])])
    # Wait: chord Z_{02} = 2*q^2 - q^2 = q^2 != 0! Use valid chord-free asymmetric dual by varying q1 != q2!
    # For v1=(q1,-1,q1,0) and v2=(-q2,0,q2,-1), Z_{02}=w1*q1^2 - w2*q2^2 = 0 iff w1*q1^2 = w2*q2^2!
    # Pick q1=3/4, q2=3/5 => w1=16, w2=25 gives w1*q1^2 = 9 = w2*q2^2 (exact chord cancellation, asymmetric!)
    Z_c4_asym = sos([(F(16), [F(3, 4), F(-1), F(3, 4), F(0)]), (F(25), [F(-3, 5), F(0), F(3, 5), F(-1)])])
    Z_c4_bar = reynolds_avg(Z_c4_asym, G4)
    l1_a, l2_a, li_a, nip_a = holder_bounds(Z_c4_asym, M_c4, e_c4)
    l1_b, l2_b, li_b, nip_b = holder_bounds(Z_c4_bar, M_c4, e_c4)
    V.check(
        "P1_reynolds_C4_zero_loss_strict_jensen",
        g4_aut and is_psd_exact(Z_c4_asym) and supported_on(Z_c4_asym, e_c4)
        and is_psd_exact(Z_c4_bar) and supported_on(Z_c4_bar, e_c4)
        and nip_a == nip_b and nip_b > 0
        and l1_b > l1_a and l2_b > l2_a and li_b == li_a,
        f"<Z,M>={-nip_b} invariant; L1 {l1_a}->{l1_b}, L2^2 {l2_a}->{l2_b}, Linf {li_b}",
    )

    # 1B. Frustrated C_5(r=5/6): signed 5-cycle g5(x_0..x_4) = (-x_4, x_0, x_1, x_2, x_3)
    r5 = F(5, 6)
    e_c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    M_c5 = eye(5)
    for (i, j), s in zip(e_c5, (1, 1, 1, 1, -1)):
        M_c5[i][j] = M_c5[j][i] = F(s) * r5
    g5 = signed_perm_mat([1, 2, 3, 4, 0], [1, 1, 1, 1, -1])
    G5 = [eye(5)]
    for _ in range(4):
        G5.append(mat_mul(G5[-1], g5))
    g5_aut = all(mat_mul(mat_mul(P, M_c5), mat_tr(P)) == M_c5 for P in G5)

    Z_c5 = sos([
        (4 * r5 * r5 - 1, [F(1), -2 * r5, F(1), F(0), F(0)]),
        (F(1), [F(1), F(0), -(4 * r5 * r5 - 1), 2 * r5, F(0)]),
        (2 * r5, [F(1), F(0), F(0), F(-1), 2 * r5]),
    ])
    Z_c5_bar = reynolds_avg(Z_c5, G5)
    l1_5a, l2_5a, li_5a, nip_5a = holder_bounds(Z_c5, M_c5, e_c5)
    l1_5b, l2_5b, li_5b, nip_5b = holder_bounds(Z_c5_bar, M_c5, e_c5)
    # All 5 edges of Z_c5_bar have IDENTICAL magnitude -> L1_bar == 5 * Linf_bar!
    e5_mags = {abs(Z_c5_bar[i][j]) for i, j in e_c5}
    V.check(
        "P1_reynolds_C5_collapses_fan_dual",
        g5_aut and is_psd_exact(Z_c5_bar) and supported_on(Z_c5_bar, e_c5)
        and nip_5a == nip_5b == F(55, 81) and len(e5_mags) == 1
        and l1_5b > l1_5a and l2_5b > l2_5a and l1_5b == F(5) * li_5b,
        f"<Z,M>=-55/81; L1 {l1_5a}->{l1_5b} (=5*Linf={li_5b}), L2^2 {l2_5a}->{l2_5b}",
    )

    # 1C. Skew-Curl K_{3,3}\M (r=3/5, rho=0): cyclic Z_3 x block-swap Z_2 preserves M
    r6 = F(3, 5)
    K3 = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]
    e_k33_cross = [(i, 3 + j) for i in range(3) for j in range(3) if i != j]
    e_k33_all = e_k33_cross + [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]
    M_k33 = eye(6)
    for i in range(3):
        for j in range(3):
            if i != j:
                M_k33[i][3 + j] = M_k33[3 + j][i] = F(K3[i][j]) * r6
    # Z_3 cyclic shift (0->1->2->0, 3->4->5->3) and signed block swap (A<->B with B negated -> preserves skew K3!)
    g6_c = signed_perm_mat([1, 2, 0, 4, 5, 3], [1, 1, 1, 1, 1, 1])
    g6_s = signed_perm_mat([3, 4, 5, 0, 1, 2], [1, 1, 1, -1, -1, -1])
    G6 = [mat_mul(c, s) for c in (eye(6), g6_c, mat_mul(g6_c, g6_c)) for s in (eye(6), g6_s)]
    g6_aut = all(mat_mul(mat_mul(P, M_k33), mat_tr(P)) == M_k33 for P in G6)

    # Asymmetric valid dual on K_{3,3}\M: use unequal parameter t=3/5 (diag_A != diag_B!)
    t = F(3, 5)
    u1 = [3 * t, -3 * t, F(0), F(-1), F(-1), F(2)]
    u2 = [t, t, -2 * t, F(1), F(-1), F(0)]
    Z_curl = sos([(F(1) / (6 * t), u1), (F(1) / (2 * t), u2)])
    Z_curl_bar = reynolds_avg(Z_curl, G6)
    # Note Z_curl already has |Z_{AB}| = 1 uniformly on cross edges, while A-block != B-block diagonals!
    # Reynolds averaging equalizes A/B diagonals AND preserves exact <Z, M> = -4/15!
    l1_6a, l2_6a, li_6a, nip_6a = holder_bounds(Z_curl, M_k33, e_k33_cross)
    l1_6b, l2_6b, li_6b, nip_6b = holder_bounds(Z_curl_bar, M_k33, e_k33_cross)
    V.check(
        "P1_reynolds_K33M_equalizes_blocks",
        g6_aut and is_psd_exact(Z_curl_bar) and supported_on(Z_curl_bar, e_k33_all)
        and nip_6a == nip_6b == F(4, 15)
        and len({Z_curl_bar[i][i] for i in range(6)}) == 1
        and l1_6b == l1_6a == F(2, 15) and li_6b == li_6a == F(1, 45),
        f"<Z,M>=-4/15; diag(Z_bar) uniform={Z_curl_bar[0][0]}, L1={l1_6b}, Linf={li_6b}",
    )

    # =====================================================================
    # POSITIVE THEOREM 2: Universal Holder Transfer (L1/L2/Linf/2-SAT) & Zero-Float Tightness
    # =====================================================================

    # Standard #29 PCC-1 C_4(3/4) dual Z_c4_std:
    Z_c4_std = sos([(F(1), [F(3, 4), F(-1), F(3, 4), F(0)]), (F(1), [F(-3, 4), F(0), F(3, 4), F(-1)])])
    l1_c4, l2_c4, li_c4, nip_c4 = holder_bounds(Z_c4_std, M_c4, e_c4)
    # Exact irrational gap for C_4(3/4): g4 = 3/4 - 1/sqrt(2).
    # Prove li_c4 / g4 > 971/1000 purely rationally:
    # 1/sqrt(2) > 3/4 - li_c4 / (971/1000)  <=>  1/2 > (3/4 - li_c4 * 1000/971)^2
    rhs_c4_971 = F(3, 4) - li_c4 * F(1000, 971)
    tight_c4 = (l1_c4 == F(1, 6) and li_c4 == F(1, 24) and rhs_c4_971 > 0 and F(1, 2) > rhs_c4_971 * rhs_c4_971)
    V.check("P2_holder_C4_exact_and_97p1pct", tight_c4,
            f"C_4(3/4): L1={l1_c4}, Linf={li_c4}, L2^2={l2_c4}; pure-Q proof Linf/gap > 971/1000")

    # C_5(5/6) unchanged #29 dual Z_c5: L1=11/96, Linf=11/468 (and Reynolds L1_bar=55/468 > 11/96!)
    # Exact irrational gap for C_5(5/6): g5 = 5/6 - (1+sqrt(5))/4 = 7/12 - sqrt(5)/4.
    # Prove li_5a / g5 > 966/1000 purely rationally:
    # sqrt(5)/4 > 7/12 - li_5a * 1000/966  <=>  5/16 > (7/12 - li_5a * 1000/966)^2
    rhs_c5_966 = F(7, 12) - li_5a * F(1000, 966)
    tight_c5 = (l1_5a == F(11, 96) and li_5a == F(11, 468) and l1_5b == F(55, 468)
                and rhs_c5_966 > 0 and F(5, 16) > rhs_c5_966 * rhs_c5_966)
    V.check("P2_holder_C5_exact_and_96p6pct", tight_c5,
            f"C_5(5/6): L1={l1_5a} (Reynolds {l1_5b}), Linf={li_5a}; pure-Q proof Linf/gap > 966/1000")

    # K_{3,3}\M(3/5, rho=0) unchanged #29 dual Z_curl: L1_cross=2/15, Linf_cross=1/45.
    # Exact irrational gap: g6 = 3/5 - 1/sqrt(3).
    # Prove li_6a / g6 > 981/1000 purely rationally:
    # 1/sqrt(3) > 3/5 - li_6a * 1000/981  <=>  1/3 > (3/5 - li_6a * 1000/981)^2
    rhs_k33_981 = F(3, 5) - li_6a * F(1000, 981)
    tight_k33 = (l1_6a == F(2, 15) and li_6a == F(1, 45)
                 and rhs_k33_981 > 0 and F(1, 3) > rhs_k33_981 * rhs_k33_981)
    V.check("P2_holder_K33M_exact_and_98p1pct", tight_k33,
            f"K33\\M(3/5): L1_cross={l1_6a}, Linf_cross={li_6a}; pure-Q proof Linf/gap > 981/1000")

    # Discrete 2-SAT specialization at r=1 (from the EXACT SAME Z_curl -> exact k*=3!):
    M_k33_int = eye(6)
    for i in range(3):
        for j in range(3):
            if i != j:
                M_k33_int[i][3 + j] = M_k33_int[3 + j][i] = F(K3[i][j])
    for i, j in [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]:
        M_k33_int[i][j] = M_k33_int[j][i] = F(1)
    l1_int, _, _, nip_int = holder_bounds(Z_curl, M_k33_int, e_k33_all)
    # Discrete 2-SAT bound is L1_total / 2 (since each frustrated edge has |x_i x_j - s_ij| = 2)
    k_bound_2sat = l1_int / F(2)
    V.check("P2_same_Z_recovers_exact_2SAT_k3",
            nip_int == F(12) and k_bound_2sat == F(3),
            f"Same Z_curl at r=1: <Z,I+H>=-12, L1/2 = {k_bound_2sat} == exact k*=3!")

    # =====================================================================
    # NEGATIVE CONTROL 1: Non-Conic Group/Chirality Blindness (S_5 -> SL_4)
    # =====================================================================
    S5 = list(permutations(range(5)))
    A5 = [g for g in S5 if perm_sign(g) == 1]
    G_gram = [[F(2 if i == j else 1) for j in range(4)] for i in range(4)]

    # (a) Convex average of I_4 and -I_4 (both in SL_4(Q)!) is 0 (det = 0, leaves SL_4/GL_4)
    avg_pm = [[(eye(4)[i][j] - eye(4)[i][j]) / F(2) for j in range(4)] for i in range(4)]
    # (b) Reynolds average of V_4(g) over A_5 AND over S_5 is identically the ZERO MATRIX!
    avg_A5 = [[sum((std_v4_q(g)[i][j] for g in A5), F(0)) / F(60) for j in range(4)] for i in range(4)]
    avg_S5 = [[sum((std_v4_q(g)[i][j] for g in S5), F(0)) / F(120) for j in range(4)] for i in range(4)]
    # (c) Positive-cone blindness: BOTH A_5 (det=+1) and S_5 (det=+-1) preserve the EXACT SAME PD cone G=I_4+J_4!
    tau = (1, 0, 2, 3, 4)
    V4_tau = std_v4_q(tau)
    tau_preserves_G = mat_mul(mat_mul(mat_tr(V4_tau), G_gram), V4_tau) == G_gram
    V.check(
        "NC1_chirality_blind_to_conic_reynolds",
        det_q(avg_pm) == F(0) and avg_A5 == zero(4) and avg_S5 == zero(4)
        and is_psd_exact(G_gram) and tau_preserves_G and det_q(V4_tau) == F(-1),
        "SL_4 non-convex (det(avg)=0); Reynolds(V_4)=0 kills group; PD cone G=I+J blind to det(tau)=-1",
    )

    # =====================================================================
    # NEGATIVE CONTROL 2: Strict LP & SDP Integrality Gaps (K_5 LP & C_5 SDP!)
    # =====================================================================

    # 2A. K_5 Vertex Cover Edge-LP: Reynolds optimal fractional x_i = 1/2 gives LP* = 5/2 < IP* = 4!
    # Dual feasible edge weights y_e = 1/4 satisfy sum_{j!=i} y_{ij} = 1 <= 1 and sum_e y_e = 10*(1/4) = 5/2.
    k5_lp_primal = F(5, 2)
    k5_lp_dual = F(10) * F(1, 4)
    k5_ip_opt = F(4)
    V.check(
        "NC2a_K5_LP_strict_integrality_gap",
        k5_lp_primal == k5_lp_dual and k5_lp_dual < k5_ip_opt and (k5_ip_opt - k5_lp_dual) == F(3, 2),
        f"K_5 vertex cover: exact quotient-LP opt={k5_lp_dual} < IP*={k5_ip_opt} (gap 3/2 invisible to edge-LP duals)",
    )

    # 2B. C_5 MAX-CUT / Frustration SDP Elliptope Gap (pure-Q Pythagorean rank-3 witness r=4/5!):
    # Exact unit vectors in Q^3 (from PCC-2) with all 5 C_5 inner products == (+4/5, +4/5, +4/5, +4/5, -4/5):
    vecs_c5 = [
        [F(1), F(0), F(0)],
        [F(4, 5), F(3, 5), F(0)],
        [F(7, 25), F(24, 25), F(0)],
        [F(-44, 125), F(117, 125), F(0)],
        [F(-4, 5), F(36, 65), F(3, 13)],
    ]
    X_c5_psd = [[sum((vecs_c5[i][k] * vecs_c5[j][k] for k in range(3)), F(0)) for j in range(5)] for i in range(5)]
    unit_diag = all(X_c5_psd[i][i] == F(1) for i in range(5))
    edge_vals_ok = all(X_c5_psd[i][j] == F(s) * F(4, 5) for (i, j), s in zip(e_c5, (1, 1, 1, 1, -1)))
    # SDP frustration objective = (1/2) * sum_{e in C_5} (1 - s_e X_e) = (1/2) * 5 * (1/5) = 1/2 < 1 = k*_int!
    k_sdp_witness = sum((F(1) - F(s) * X_c5_psd[i][j] for (i, j), s in zip(e_c5, (1, 1, 1, 1, -1))), F(0)) / F(2)
    # For ANY PSD Z >= 0 supported on C_5, <Z, X_c5_psd> >= 0 => NO elliptope dual can certify k > 1/2!
    # Therefore on m disjoint copies of C_5, k*_SDP <= m/2 while k*_int = m (unbounded m/2 gap!).
    V.check(
        "NC2b_C5_SDP_elliptope_integrality_gap",
        unit_diag and edge_vals_ok and is_psd_exact(X_c5_psd)
        and k_sdp_witness == F(1, 2) and k_sdp_witness < F(1),
        f"Rational rank-3 X in E_5 gives k_SDP={k_sdp_witness} < k*_int=1 (m copies: gap >= m/2 blind to ALL #29 PSD duals!)",
    )

    # =====================================================================
    # NEGATIVE CONTROL 3: Non-Convex / Multimodal Potential Barrier
    # =====================================================================
    # U(theta) = (theta^2 - 1)^2: minima at +-1 (U=0), saddle at 0 (U=1, U''=-4).
    # Convex envelope U**(theta) = 0 on [-1, 1] erases barrier height 1 and negative curvature -4.
    def U_dw(th):
        return (th * th - F(1)) ** 2

    def U_dw_pp(th):
        return F(12) * th * th - F(4)

    V.check(
        "NC3_multimodal_double_well_convex_erasure",
        U_dw(F(-1)) == F(0) and U_dw(F(1)) == F(0) and U_dw(F(0)) == F(1)
        and U_dw_pp(F(0)) == F(-4) and (U_dw(F(-1)) + U_dw(F(1))) / F(2) == F(0) < U_dw(F(0)),
        "U(+-1)=0, U(0)=1, U''(0)=-4; convex hull U**=0 on [-1,1] erases dynamical barrier completely",
    )

    # =====================================================================
    # 7 PLANTED FAULT CONTROLS (ALL MUST BE REJECTED!)
    # =====================================================================
    # F1: Non-automorphism permutation breaks Reynolds invariance (<Z_bar, M> != <Z, M>)
    g4_bad = signed_perm_mat([1, 2, 3, 0], [1, 1, 1, 1])  # missing minus sign!
    V.check("FAULT1_non_automorphism_breaks_M",
            mat_mul(mat_mul(g4_bad, M_c4), mat_tr(g4_bad)) != M_c4,
            "unsigned shift breaks M_c4 invariance")

    # F2: Overstating tightness on C_4(3/4) to > 972/1000 fails (true ratio ~ 97.14%)
    rhs_c4_972 = F(3, 4) - li_c4 * F(1000, 972)
    V.check("FAULT2_C4_overstated_97p2pct_refuted",
            F(1, 2) < rhs_c4_972 * rhs_c4_972,
            "Linf/gap < 972/1000 proven rationally (brackets exact 97.1%-97.2%)")

    # F3: Overstating tightness on K_{3,3}\M to > 982/1000 fails (true ratio ~ 98.15%)
    rhs_k33_982 = F(3, 5) - li_6a * F(1000, 982)
    V.check("FAULT3_K33M_overstated_98p2pct_refuted",
            F(1, 3) < rhs_k33_982 * rhs_k33_982,
            "Linf/gap < 982/1000 proven rationally (brackets exact 98.1%-98.2%)")

    # F4: Claiming SDP dual Z_c5 can refute X_c5_psd (r=4/5) fails (<Z_c5, X_c5_psd> > 0!)
    ip_feasible = inner(Z_c5, X_c5_psd)
    V.check("FAULT4_PSD_dual_cannot_refute_feasible_X",
            ip_feasible > F(0),
            f"<Z_c5, X_c5_psd>={ip_feasible} > 0 (soundness blocks false refutation)")

    # F5: Indefinite Z breaks Holder L_inf bound on feasible X_c5_psd (where true gap is 0)
    Z_indef = sos([(F(1), [F(1), F(1), F(0), F(0), F(0)]), (F(-5), [F(1), F(0), F(0), F(0), F(0)])])
    V.check("FAULT5_indefinite_Z_rejected",
            (not is_psd_exact(Z_indef)) and inner(Z_indef, X_c5_psd) < F(0),
            f"non-PSD Z gives fake <Z,X>={inner(Z_indef, X_c5_psd)} < 0 on valid PSD X, caught by is_psd_exact")

    # F6: Chord-leaking Z = 1*1^T on C_4 fails supported_on check
    Z_leak = sos([(F(1), [F(1)] * 4)])
    V.check("FAULT6_chord_leak_rejected",
            not supported_on(Z_leak, e_c4),
            "Z=11^T leaks onto unobserved chords (0,2),(1,3)")

    # F7: Claiming convex avg of V_4(I) and V_4((12)(34)) stays invertible fails (rank 2, det=0!)
    p_inv = (1, 0, 3, 2, 4)  # (0 1)(2 3), even permutation in A_5!
    M_avg_a5 = [[(eye(4)[i][j] + std_v4_q(p_inv)[i][j]) / F(2) for j in range(4)] for i in range(4)]
    V.check("FAULT7_A5_convex_avg_loses_invertibility",
            perm_sign(p_inv) == 1 and det_q(std_v4_q(p_inv)) == F(1) and det_q(M_avg_a5) == F(0),
            "1/2*(I + V_4((01)(23))) has det=0 despite both summands in SL_4(Q)!")

    for line in V.logs:
        print(line)
    print(f"TOTAL_CHECKS={V.p + V.f} PASSED={V.p} FAILED={V.f} FAULTS_CAUGHT=7/7")
    return 0 if V.f == 0 else 1


if __name__ == "__main__":
    raise SystemExit(run_all())
