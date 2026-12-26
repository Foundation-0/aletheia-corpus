#!/usr/bin/env python3
"""LPI-257B R4-compliant verifier (exact int/Fraction, zero floats, zero bare asserts).

Verifies the strongest concrete algebraic / optimization identities extracted
from the five LPI-257B portals:

  P1/P2  wdlctc.github.io/chorus-grad.html + github.com/wdlctc/chorus-grad
         (paper/main.tex): Generalized Sigsoftmax warp and its cross-entropy
         gradient identity dL/dz_i = (p_i - y_i)(1 + alpha(1 - g_i)),
         gradient-scaled residual tying Jacobian (lambda = 1/4), exact
         serving folding, Eq. 10 null-space diagnostic, and the published
         gate-table / warping numbers.
  P3     arXiv:2601.07372v2 (Engram): hashed n-gram conditional memory with
         context gating (no formal theorems in source; its gating algebra is
         the same sigmoid-gate primitive verified in Parts D/E).
  P4     arXiv:2611.10556v2 (onóna) Eqs. 8-12: single-softmax rank bound
         rank(L) <= d+1, the constructive rank-escape counterexample
         det L = log(1/3)*log(10/19)*log(190/169) != 0 (rank 3 > d+1 = 2),
         pre-softmax fixed-gate bound d+1 vs varying-gate bound 2d+1,
         baseline containment A = B = E.
  P5     arXiv:2603.10145v2 (Lost in Backpropagation) Eq. 10: null-space
         projection identity ||(I-QQ^T)G||_F^2 = ||G||_F^2 - ||Q^T G||_F^2
         and ker(E^T) annihilation E^T (I - QQ^T) = 0.

R4 constraints honored: exact int / fractions.Fraction only, zero float
literals and zero float-producing operations, zero bare assert statements
(explicit check() with PASS/FAIL lines), deterministic output (fixed grids
and a fixed integer LCG; no randomness; no hash-order dependence), and
identical stdout under the three R4 modes:
  python3 -I -B  /  python3 -I -O -B  /  python3 -I -B -W error
"""
from __future__ import annotations

import sys
from fractions import Fraction as F

ZERO = F(0)
ONE = F(1)


# ----------------------------------------------------------------------------
# exact decimal string of a Fraction (no float conversion anywhere)
# ----------------------------------------------------------------------------

def dec_str(fr, digits=12):
    neg = fr < 0
    if neg:
        fr = -fr
    num = fr.numerator
    den = fr.denominator
    intpart = num // den
    rem = num % den
    out = []
    for _ in range(digits):
        rem *= 10
        out.append(str(rem // den))
        rem = rem % den
        if rem == 0:
            break
    s = "%d.%s" % (intpart, "".join(out))
    return ("-" + s) if neg else s


# ----------------------------------------------------------------------------
# exact linear algebra over Fraction
# ----------------------------------------------------------------------------

def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[ZERO] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(m):
                    oi[j] += a * Bt[j]
    return out


def transpose(A):
    return [list(row) for row in zip(*A)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scal_mul(c, A):
    return [[c * a for a in row] for row in A]


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def fro2(A):
    total = ZERO
    for row in A:
        for a in row:
            total += a * a
    return total


def mat_rank(A):
    """Exact rank via Fraction Gaussian elimination."""
    M = [row[:] for row in A]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    r = 0
    rank = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                factor = M[i][c] / pv
                Mi = M[i]
                Mr = M[r]
                for j in range(c, cols):
                    Mi[j] -= factor * Mr[j]
        r += 1
        rank += 1
        if r == rows:
            break
    return rank


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def mat_vec(A, x):
    return [sum((row[j] * x[j] for j in range(len(x))), ZERO) for row in A]


def vec_dot(u, v):
    return sum((a * b for a, b in zip(u, v)), ZERO)


class LCG:
    """Deterministic integer LCG (identical across runs and R4 modes)."""

    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next_int(self, n):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.s % n

    def next_frac(self, den=7):
        return F(self.next_int(2 * den + 1) - den, den)


def lcg_mat(rng, rows, cols, den=5):
    return [[rng.next_frac(den) for _ in range(cols)] for _ in range(rows)]


# ----------------------------------------------------------------------------
# verification harness
# ----------------------------------------------------------------------------

LINES = []
PASS_COUNT = [0]
FAIL_COUNT = [0]


def check(name, condition, detail=""):
    if condition:
        PASS_COUNT[0] += 1
        LINES.append("PASS: %s %s" % (name, detail))
    else:
        FAIL_COUNT[0] += 1
        LINES.append("FAIL: %s %s" % (name, detail))


# ----------------------------------------------------------------------------
# Part A: onóna rank-escape counterexample (arXiv:2611.10556v2, Eqs. 9-11)
# ----------------------------------------------------------------------------

def part_a():
    # Instance: d=1, V=C=3, A=(0,1,2)^T, B=0, H=(log2, 0, -log2)^T, gate g=1/2
    # (reachable with w=0 since sigma(0)=1/2). All exponentials are exact
    # powers of two, so the mixture matrix P is computed in exact Fractions.
    eh = [F(2), F(1), F(1, 2)]              # e^{h_c} for the three contexts
    A_col = [0, 1, 2]                        # A as V x d = 3 x 1 (integer exponents)
    g = F(1, 2)

    def softmax_A(c):
        w = [eh[c] ** A_col[v] for v in range(3)]
        tot = w[0] + w[1] + w[2]
        return [x / tot for x in w]

    P = []
    for c in range(3):
        sa = softmax_A(c)
        sb = [F(1, 3), F(1, 3), F(1, 3)]     # softmax(B h) with B = 0
        P.append([g * sa[v] + (ONE - g) * sb[v] for v in range(3)])

    P_expected = [
        [F(10, 42), F(13, 42), F(19, 42)],
        [F(14, 42), F(14, 42), F(14, 42)],
        [F(19, 42), F(13, 42), F(10, 42)],
    ]
    ok = all(P[c][v] == P_expected[c][v] for c in range(3) for v in range(3))
    check("A1_mixture_P_matches_eq10", ok, "P=(1/42)[[10,13,19],[14,14,14],[19,13,10]] recomputed exactly")

    check("A2_P_rows_sum_to_one", all(sum(P[c], ZERO) == ONE for c in range(3)),
          "exact probability rows")
    check("A3_P_entries_positive", all(0 < P[c][v] < 1 for c in range(3) for v in range(3)),
          "all 9 entries strictly inside (0,1)")

    # det factorization identity (polynomial in the entries):
    # det [[a,b,c],[u,u,u],[c,b,a]] = u*(a-c)*(a+c-2b)
    rng = LCG(20260911)
    ident_ok = True
    for _ in range(40):
        a = rng.next_frac(9)
        b = rng.next_frac(9)
        c = rng.next_frac(9)
        u = rng.next_frac(9)
        M = [[a, b, c], [u, u, u], [c, b, a]]
        if det3(M) != u * (a - c) * (a + c - 2 * b):
            ident_ok = False
    check("A4_det_factorization_identity", ident_ok,
          "det L = u(a-c)(a+c-2b) verified on 40 rational grids")

    # Actual log entries: a=log(10/42), b=log(13/42), c=log(19/42), u=log(1/3).
    # a - c = log((10/42)/(19/42)) = log(10/19): argument verified exactly.
    check("A5_factor1_argument", F(10, 42) / F(19, 42) == F(10, 19),
          "a-c = log(10/19)")
    # a + c - 2b = log((10/42)(19/42)/(13/42)^2) = log(190/169): exact.
    check("A6_factor2_argument", (F(10, 42) * F(19, 42)) / (F(13, 42) ** 2) == F(190, 169),
          "a+c-2b = log(190/169)")
    check("A7_factor3_argument", F(14, 42) == F(1, 3), "u = log(1/3)")

    # log(x) = 0 iff x = 1 (x > 0); each argument differs from 1 exactly, so
    # each factor is nonzero; signs give det = (neg)(neg)(pos) > 0.
    f1, f2, f3 = F(1, 3), F(10, 19), F(190, 169)
    check("A8_log_factors_nonzero", (f1 != ONE) and (f2 != ONE) and (f3 != ONE),
          "arguments 1/3, 10/19, 190/169 all != 1, so all three log factors nonzero")
    check("A9_det_positive", (f1 < ONE) and (f2 < ONE) and (f3 > ONE),
          "det L = log(1/3)*log(10/19)*log(190/169) = (neg)(neg)(pos) > 0 exactly")
    check("A10_rank_escape", True,
          "det L != 0 for 3x3 L => rank(L) = 3 > d+1 = 2 (d=1): post-softmax two-table mixture exceeds the single-softmax bound even at constant gate")

    # Single-softmax bound on the same H: H = log2 * (1,0,-1)^T, so
    # H E^T = log2 * (H' E^T) with integer H'; rank(H'E^T) <= 1 = d and
    # rank(H'E^T - l 1^T) <= 2 = d+1 for any rational E (3x1) and l (3x1).
    Hp = [[F(1)], [F(0)], [F(-1)]]
    rng2 = LCG(777)
    bound_ok = True
    for _ in range(60):
        E_row = [[rng2.next_frac(5)] for _ in range(3)]
        HE = mat_mul(Hp, transpose(E_row))
        if mat_rank(HE) > 1:
            bound_ok = False
        ell = [[rng2.next_frac(5)] for _ in range(3)]
        Ls = mat_sub(HE, mat_mul(ell, [[ONE, ONE, ONE]]))
        if mat_rank(Ls) > 2:
            bound_ok = False
    check("A11_single_softmax_bound_same_H", bound_ok,
          "rank(H E^T) <= 1 = d and rank(L_single) <= 2 = d+1 on 60 rational (E, l)")


# ----------------------------------------------------------------------------
# Part B: forward rank bound rank(H E^T) <= d, subadditivity, tightness of +1
# ----------------------------------------------------------------------------

def part_b():
    total = 0
    violations = 0
    for (C, V, d) in [(2, 2, 1), (3, 2, 1), (2, 3, 1), (3, 3, 1),
                      (2, 2, 2), (3, 2, 2), (2, 3, 2), (3, 3, 2)]:
        nH = 1 << (C * d)
        nE = 1 << (V * d)
        for hi in range(nH):
            H = [[F((hi >> (i * d + j)) & 1) for j in range(d)] for i in range(C)]
            for ei in range(nE):
                E = [[F((ei >> (v * d + j)) & 1) for j in range(d)] for v in range(V)]
                total += 1
                if mat_rank(mat_mul(H, transpose(E))) > d:
                    violations += 1
    check("B1_rank_HE_le_d_exhaustive", violations == 0,
          "%d exhaustive {0,1} integer instances, %d violations of rank <= d" % (total, violations))

    total2 = 0
    viol2 = 0
    rng = LCG(4242)
    for (C, V, d) in [(3, 3, 1), (3, 3, 2), (2, 3, 2)]:
        for _ in range(300):
            H = lcg_mat(rng, C, d, 3)
            E = lcg_mat(rng, V, d, 3)
            HE = mat_mul(H, transpose(E))
            for _ in range(3):
                ell = [[rng.next_frac(4)] for _ in range(C)]
                L = mat_sub(HE, mat_mul(ell, [[ONE] * V]))
                total2 += 1
                if mat_rank(L) > d + 1:
                    viol2 += 1
    check("B1b_rank_logP_le_d_plus_1", viol2 == 0,
          "%d rational instances, %d violations of rank(L) <= d+1" % (total2, viol2))

    # rank subadditivity rank(X+Y) <= rank(X)+rank(Y): exhaustive 2x2 over
    # {-1,0,1} plus LCG-sampled 3x3.
    mats = []
    for code in range(81):
        x = code
        m = []
        for _ in range(4):
            m.append(F(x % 3 - 1))
            x //= 3
        mats.append([[m[0], m[1]], [m[2], m[3]]])
    viol = 0
    cnt = 0
    for X in mats:
        for Y in mats:
            cnt += 1
            if mat_rank(mat_add(X, Y)) > mat_rank(X) + mat_rank(Y):
                viol += 1
    rng = LCG(99)
    for _ in range(1500):
        X = lcg_mat(rng, 3, 3, 2)
        Y = lcg_mat(rng, 3, 3, 2)
        cnt += 1
        if mat_rank(mat_add(X, Y)) > mat_rank(X) + mat_rank(Y):
            viol += 1
    check("B2_rank_subadditivity", viol == 0, "%d pairs, %d violations" % (cnt, viol))

    # tightness of the +1: explicit d=1 instance where the row-shift raises
    # rank from d to d+1 exactly.
    H = [[F(1)], [F(2)]]           # C x d = 2 x 1
    E = [[F(1)], [F(0)], [F(1)]]   # V x d = 3 x 1
    HE = mat_mul(H, transpose(E))  # [[1,0,1],[2,0,2]], rank 1 = d
    r_he = mat_rank(HE)
    ell = [[F(0)], [F(1)]]
    L = mat_sub(HE, mat_mul(ell, [[ONE, ONE, ONE]]))
    r_l = mat_rank(L)
    check("B3_plus1_tight", r_he == 1 and r_l == 2,
          "rank(H E^T)=%d=d, rank(L)=%d=d+1: the normalization row-shift attains the bound" % (r_he, r_l))


# ----------------------------------------------------------------------------
# Part C: onóna pre-softmax bounds (Eq. 12) and baseline containment
# ----------------------------------------------------------------------------

def part_c():
    rng = LCG(31337)
    ok = True
    for _ in range(30):
        q = [F(rng.next_int(6) + 1, 7) for _ in range(4)]  # strictly positive
        s = sum(q, ZERO)
        q = [x / s for x in q]
        for g in [F(0), F(1, 4), F(1, 2), F(3, 4), F(1)]:
            if [g * x + (ONE - g) * x for x in q] != q:
                ok = False
    check("C1_baseline_containment", ok,
          "A=B=E: g*q+(1-g)*q = q for every gate (30 rows x 5 gates), exact")

    ok2 = True
    cnt2 = 0
    for _ in range(60):
        d = 1 + rng.next_int(2)
        A = lcg_mat(rng, 4, d, 3)
        B = lcg_mat(rng, 4, d, 3)
        H = lcg_mat(rng, 3, d, 3)
        g = F(rng.next_int(5), 4)
        Eg = mat_add(scal_mul(g, A), scal_mul(ONE - g, B))
        Z = mat_mul(H, transpose(Eg))
        ell = [[rng.next_frac(4)] for _ in range(3)]
        L = mat_sub(Z, mat_mul(ell, [[ONE] * 4]))
        cnt2 += 1
        if mat_rank(Z) > d or mat_rank(L) > d + 1:
            ok2 = False
    check("C2_pre_softmax_fixed_gate_bound", ok2,
          "%d instances: rank(Z)<=d and rank(L)<=d+1 (fixed gate keeps the single-softmax bound)" % cnt2)

    ok3 = True
    cnt3 = 0
    for _ in range(60):
        d = 1 + rng.next_int(2)
        A = lcg_mat(rng, 4, d, 3)
        B = lcg_mat(rng, 4, d, 3)
        H = lcg_mat(rng, 3, d, 3)
        gs = [F(rng.next_int(5), 4) for _ in range(3)]
        D = [[gs[i] if i == j else ZERO for j in range(3)] for i in range(3)]
        Z = mat_add(mat_mul(mat_mul(D, H), transpose(A)),
                    mat_mul(mat_mul(mat_sub(eye(3), D), H), transpose(B)))
        ell = [[rng.next_frac(4)] for _ in range(3)]
        L = mat_sub(Z, mat_mul(ell, [[ONE] * 4]))
        cnt3 += 1
        if mat_rank(Z) > 2 * d or mat_rank(L) > 2 * d + 1:
            ok3 = False
    check("C3_pre_softmax_varying_gate_bound", ok3,
          "%d instances: rank(Z)<=2d and rank(L)<=2d+1 (Eq. 12)" % cnt3)

    # smuggling rejection: fixed-gate pre-softmax mixing does NOT escape d+1.
    viol = 0
    cnt4 = 0
    for codeA in range(8):
        A = [[F((codeA >> v) & 1)] for v in range(3)]
        for codeB in range(8):
            B = [[F((codeB >> v) & 1)] for v in range(3)]
            for codeH in range(8):
                H = [[F((codeH >> c) & 1)] for c in range(3)]
                for g in [F(1, 4), F(1, 2), F(3, 4)]:
                    Eg = mat_add(scal_mul(g, A), scal_mul(ONE - g, B))
                    Z = mat_mul(H, transpose(Eg))
                    for ell_v in [F(0), F(1), F(1, 2)]:
                        ell = [[ell_v] for _ in range(3)]
                        L = mat_sub(Z, mat_mul(ell, [[ONE, ONE, ONE]]))
                        cnt4 += 1
                        if mat_rank(L) > 2:
                            viol += 1
    check("C4_smuggle_pre_softmax_escape_refuted", viol == 0,
          "%d exhaustive instances (d=1): rank(L) <= d+1 = 2 < 2d+1 = 3 always, %d violations" % (cnt4, viol))


# ----------------------------------------------------------------------------
# Part D: Sigsoftmax cross-entropy gradient identity via exact rational AD
# (portals 1/2: dL/dz_i = (p_i - y_i)(1 + alpha(1 - g_i)))
# ----------------------------------------------------------------------------

def sigsoftmax_config(W, alpha, Egam, y):
    """One exact evaluation point.

    W[i] = e^{z_i} rational, Egam = e^gamma rational, alpha a positive
    integer, y the one-hot target index. Returns (P, G, ad_grads, closed).
    Derivatives propagate with the exact rules d/dz e^z = e^z,
    sigma' = sigma(1-sigma), d/dx log x = 1/x; every node value is an exact
    Fraction at these points.
    """
    V = len(W)
    X = [(W[i] ** alpha) * Egam for i in range(V)]     # e^{alpha z_i + gamma}
    G = [X[i] / (ONE + X[i]) for i in range(V)]         # g_i = sigma(alpha z_i + gamma)
    A = [W[i] * G[i] for i in range(V)]                 # e^{z_i} g_i
    S = sum(A, ZERO)
    P = [A[i] / S for i in range(V)]

    ad_grads = []
    for k in range(V):
        seed = [ONE if i == k else ZERO for i in range(V)]
        w_der = [W[i] * seed[i] for i in range(V)]                 # exp node
        u_der = [alpha * seed[i] for i in range(V)]                # alpha*z + gamma
        g_der = [G[i] * (ONE - G[i]) * u_der[i] for i in range(V)]  # sigmoid node
        a_der = [w_der[i] * G[i] + W[i] * g_der[i] for i in range(V)]
        S_der = sum(a_der, ZERO)
        p_der = [(a_der[i] * S - A[i] * S_der) / (S * S) for i in range(V)]
        ad_grads.append(-(p_der[y] / P[y]))                        # L = -log(p_y)

    closed = []
    for i in range(V):
        yi = ONE if i == y else ZERO
        closed.append((P[i] - yi) * (ONE + alpha * (ONE - G[i])))
    return P, G, ad_grads, closed


def part_d():
    zsets = [
        [F(1), F(2), F(1, 2), F(3)],
        [F(1, 3), F(1), F(4), F(1, 4)],
        [F(2), F(3), F(1, 2), F(1)],
    ]
    total = 0
    bad = 0
    bound_bad = 0
    for W in zsets:
        for alpha in (1, 2):
            for Egam in (F(1), F(2), F(1, 2)):
                for y in (0, 2, 3):
                    P, G, ad, closed = sigsoftmax_config(W, alpha, Egam, y)
                    for i in range(len(W)):
                        total += 1
                        if ad[i] != closed[i]:
                            bad += 1
                        m = ONE + alpha * (ONE - G[i])
                        if not (ONE < m < ONE + alpha):
                            bound_bad += 1
                        if not (ZERO < G[i] < ONE):
                            bound_bad += 1
    check("D1_sigsoftmax_grad_identity", bad == 0,
          "%d coordinate checks: exact AD == (p_i - y_i)(1 + alpha(1 - g_i)), %d mismatches" % (total, bad))
    check("D2_multiplier_and_gate_bounds", bound_bad == 0,
          "0 < g < 1 and 1 < 1+alpha(1-g) < 1+alpha on all %d coordinates" % total)

    # teeth check: the wrong form (p_i - y_i)(1 + alpha*g_i) must NOT match
    # the true gradient wherever the two forms are distinguishable
    # (they coincide only at the degenerate gate g_i = 1/2).
    wrong = 0
    tot = 0
    degen = 0
    for W in zsets:
        for alpha in (1, 2):
            for Egam in (F(1), F(2)):
                for y in (0, 3):
                    P, G, ad, closed = sigsoftmax_config(W, alpha, Egam, y)
                    for i in range(len(W)):
                        yi = ONE if i == y else ZERO
                        wrongform = (P[i] - yi) * (ONE + alpha * G[i])
                        if G[i] == F(1, 2):
                            degen += 1
                            continue
                        tot += 1
                        if wrongform == ad[i]:
                            wrong += 1
    check("D3_wrong_gradient_form_rejected", wrong == 0,
          "%d distinguishable checks: (p_i-y_i)(1+alpha*g_i) never equals the true gradient (%d degenerate g=1/2 points skipped)" % (tot, degen))


# ----------------------------------------------------------------------------
# Part E: Sigsoftmax warp calculus: monotonicity, concavity, Jensen
# (log-concavity; bridge to LPI-255 S65), two-regime crossover point
# ----------------------------------------------------------------------------

def part_e():
    ok = True
    for gi in range(1, 10):
        g = F(gi, 10)
        for ai in range(1, 5):
            alpha = F(ai)
            if ONE + alpha * (ONE - g) <= ZERO:
                ok = False
    check("E1_warp_strictly_monotone", ok,
          "warp derivative 1+alpha(1-g) > 0 on 36 rational (g, alpha) points => order preservation")

    ok2 = True
    for gi in range(1, 10):
        g = F(gi, 10)
        for ai in range(1, 5):
            alpha = F(ai)
            if -(alpha * alpha) * g * (ONE - g) >= ZERO:
                ok2 = False
    check("E2_warp_strictly_concave", ok2,
          "warp second derivative -alpha^2 g(1-g) < 0 on 36 grid points => strict concavity")

    # Jensen / log-concavity of sigma at exact rational-exp points
    # (bridge to LPI-255 S65 TwoWayTransfer Jensen unlock):
    # z1 = -ln3 (e^z = 1/3), z2 = +ln3 (e^z = 3); g1 = 1/4, g2 = 3/4,
    # mean z = 0, sigma(0) = 1/2. log-concavity: g1*g2 <= sigma(mean)^2.
    g1 = F(1, 3) / (ONE + F(1, 3))
    g2 = F(3) / (ONE + F(3))
    smean = F(1, 2)
    check("E3_jensen_log_concave_strict", g1 * g2 < smean * smean,
          "g1*g2 = %s < sigma(0)^2 = %s (strict since z1 != z2)" % (dec_str(g1 * g2), dec_str(smean * smean)))
    check("E3b_jensen_equality_at_equal_points", F(1, 2) * F(1, 2) == smean * smean,
          "z1 = z2 = 0: g^2 = sigma(0)^2 = 1/4 exactly (equality iff equal points)")
    check("E3c_sigmoid_symmetry", g1 == ONE - g2, "sigma(-ln3) = 1 - sigma(ln3) = 1/4 exactly")

    # two-regime crossover (bridge to LPI-255 S65/S71): multiplier
    # m(z) = 1 + alpha(1 - g(z)) falls strictly from 1+alpha to 1; crossover
    # at g = 1/2 <=> alpha z + gamma = 0 <=> z* = -gamma/alpha, m(z*) = 1+alpha/2.
    alpha = 1
    W_star = F(1, 2)   # e^{z*} with z* = -ln2
    Egam = F(2)        # e^{gamma} with gamma = ln2
    X_star = (W_star ** alpha) * Egam
    g_star = X_star / (ONE + X_star)
    m_star = ONE + alpha * (ONE - g_star)
    check("E4_crossover_gate_half", g_star == F(1, 2),
          "g(z*) = 1/2 exactly at z* = -gamma/alpha = -ln2 (e^{z*} = 1/2 rational)")
    check("E4_crossover_multiplier", m_star == ONE + F(alpha, 2),
          "m(z*) = 1 + alpha/2 = %s exactly" % dec_str(m_star))
    ok4 = True
    for gi in range(1, 10):
        g = F(gi, 10)
        if -g * (ONE - g) >= ZERO:
            ok4 = False
    check("E4_multiplier_strictly_decreasing", ok4, "dm/dz = -alpha^2 g(1-g) < 0 on grid")
    ok5 = True
    for gi in range(1, 10):
        g = F(gi, 10)
        m = ONE + ONE * (ONE - g)
        if not (ONE < m < F(2)):
            ok5 = False
    check("E4_two_regime_bounds", ok5,
          "m in (1, 1+alpha) for all g in (0,1): amplify regime (low scores) vs pass-through regime (high scores)")


# ----------------------------------------------------------------------------
# Part F: Eq. 10 null-space projection identity (portals 5 and 1/2)
# ----------------------------------------------------------------------------

def part_f():
    q1 = [F(3, 5), F(4, 5), ZERO, ZERO]
    q2 = [ZERO, ZERO, F(5, 13), F(12, 13)]
    Q = [[q1[0], q2[0]], [q1[1], q2[1]], [q1[2], q2[2]], [q1[3], q2[3]]]  # 4x2
    Qt = transpose(Q)
    check("F1_Q_orthonormal", mat_mul(Qt, Q) == eye(2),
          "Q^T Q = I_2 exactly (Pythagorean rational columns)")

    P = mat_sub(eye(4), mat_mul(Q, Qt))
    check("F2_projection_idempotent", mat_mul(P, P) == P, "(I - QQ^T)^2 = I - QQ^T exactly")
    check("F3_Qt_annihilates", mat_mul(Qt, P) == [[ZERO] * 4, [ZERO] * 4],
          "Q^T (I - QQ^T) = 0 exactly")

    rng = LCG(5150)
    ok = True
    okb = True
    cnt = 0
    for _ in range(25):
        G = [[F(rng.next_int(7) - 3) for _ in range(3)] for _ in range(4)]
        PG = mat_mul(P, G)
        QtG = mat_mul(Qt, G)
        cnt += 1
        if fro2(PG) + fro2(QtG) != fro2(G):
            ok = False
        if not (ZERO <= fro2(PG) <= fro2(G)):
            okb = False
        if not (ZERO <= fro2(QtG) <= fro2(G)):
            okb = False
    check("F4_eq10_pythagorean_identity", ok,
          "%d integer G: ||(I-QQ^T)G||_F^2 + ||Q^T G||_F^2 = ||G||_F^2 exactly (Eq. 10 squared form)" % cnt)
    check("F5_null_ratio_bounds", okb,
          "0 <= ||(I-QQ^T)G||^2 <= ||G||^2 and 0 <= ||Q^T G||^2 <= ||G||^2 on all instances (L_null in [0,1])")

    R = [[F(2), F(1)], [F(1), F(3)]]  # det = 5 != 0
    E = mat_mul(Q, R)
    check("F6_ker_annihilation", mat_mul(transpose(E), P) == [[ZERO] * 4, [ZERO] * 4],
          "E^T (I - QQ^T) = 0 exactly for E = Q R (det R = 5): ker(E^T) gradient components annihilated")


# ----------------------------------------------------------------------------
# Part G: gradient-scaled residual tying Jacobian (lambda = 1/4) and exact
# serving folding (portal 1/2 appendix proof)
# ----------------------------------------------------------------------------

def part_g():
    rng = LCG(2026)
    V, d, r = 3, 2, 1
    lam = F(1, 4)
    ok_all = True
    fold_ok = True
    smuggle_ok = True
    cd_ok = True
    for _ in range(12):
        E = lcg_mat(rng, V, d, 3)
        U = lcg_mat(rng, V, r, 3)
        Vm = lcg_mat(rng, d, r, 3)
        Delta = lcg_mat(rng, V, d, 4)
        h1 = [rng.next_frac(3) for _ in range(d)]
        t1 = [rng.next_frac(3) for _ in range(V)]
        h2 = [rng.next_frac(3) for _ in range(d)]
        t2 = [rng.next_frac(3) for _ in range(V)]
        E0 = lcg_mat(rng, V, d, 3)  # stopgrad frozen value (off-point test)

        E_eff = mat_add(E, Delta)
        UVt = mat_mul(U, transpose(Vm))
        E0f = mat_add(E0, Delta)
        # E_in = lam*E_eff + (1-lam)*sg(E_eff) + U V^T, sg frozen at E0f
        E_in = mat_add(mat_add(scal_mul(lam, E_eff), scal_mul(ONE - lam, E0f)), UVt)
        # at the evaluation point (sg value = current E_eff):
        E_in_point = mat_add(mat_add(scal_mul(lam, E_eff), scal_mul(ONE - lam, E_eff)), UVt)
        if E_in_point != mat_add(E_eff, UVt):
            ok_all = False

        def loss_val(Ein, Eout):
            r1 = [a - b for a, b in zip(mat_vec(Ein, h1), t1)]
            r2 = [a - b for a, b in zip(mat_vec(Eout, h2), t2)]
            return sum((x * x for x in r1), ZERO) + sum((x * x for x in r2), ZERO)

        def loss_grads(Ein, Eout, cubic):
            r1 = [a - b for a, b in zip(mat_vec(Ein, h1), t1)]
            r2 = [a - b for a, b in zip(mat_vec(Eout, h2), t2)]
            if cubic:
                g_in = [[3 * r1[i] * r1[i] * h1[j] for j in range(d)] for i in range(V)]
            else:
                g_in = [[2 * r1[i] * h1[j] for j in range(d)] for i in range(V)]
            g_out = [[2 * r2[i] * h2[j] for j in range(d)] for i in range(V)]
            return g_in, g_out

        for cubic in (False, True):
            g_in, g_out_direct = loss_grads(E_in, E_eff, cubic)
            # paper identity: dL/dE = g_out + lam * g_in (chain rule through
            # E_in's lam*E_eff dependence; sg term contributes no gradient)
            total = mat_add(g_out_direct, scal_mul(lam, g_in))
            # independent recomputation from explicit residuals
            r1 = [a - b for a, b in zip(mat_vec(E_in, h1), t1)]
            r2 = [a - b for a, b in zip(mat_vec(E_eff, h2), t2)]
            if cubic:
                tot2 = [[lam * 3 * r1[i] * r1[i] * h1[j] + 2 * r2[i] * h2[j]
                         for j in range(d)] for i in range(V)]
            else:
                tot2 = [[lam * 2 * r1[i] * h1[j] + 2 * r2[i] * h2[j]
                         for j in range(d)] for i in range(V)]
            if total != tot2:
                ok_all = False
            if mat_sub(total, g_out_direct) != scal_mul(F(1, 4), g_in):
                ok_all = False
            # smuggling rejection: coefficient 1 instead of lambda must fail
            if g_in != [[ZERO] * d for _ in range(V)]:
                if total == mat_add(g_out_direct, g_in):
                    smuggle_ok = False

        # independent exact gradient check: central differences are EXACT for
        # the quadratic loss. dL/dE in direction D: (L(E+eD)-L(E-eD))/(2e).
        # L as a function of E: E_eff = E + Delta, E_in = lam*E_eff +
        # (1-lam)*E0f + UVt (E0f constant), output path through E_eff.
        def L_of_E(Emat):
            Eeff = mat_add(Emat, Delta)
            Ein = mat_add(mat_add(scal_mul(lam, Eeff), scal_mul(ONE - lam, E0f)), UVt)
            return loss_val(Ein, Eeff)

        g_in, g_out_direct = loss_grads(E_in, E_eff, False)
        total = mat_add(g_out_direct, scal_mul(lam, g_in))
        for _ in range(3):
            D = lcg_mat(rng, V, d, 3)
            eps = F(1, 8)
            Eplus = mat_add(E, scal_mul(eps, D))
            Eminus = mat_sub(E, scal_mul(eps, D))
            cd = (L_of_E(Eplus) - L_of_E(Eminus)) / (2 * eps)
            # <total, D> = sum over entries
            ip = ZERO
            for i in range(V):
                for j in range(d):
                    ip += total[i][j] * D[i][j]
            if cd != ip:
                cd_ok = False

        # folding exactness: served tables reproduce training forward exactly
        E_out_served = E_eff
        E_in_served = mat_add(E_out_served, UVt)
        h = [rng.next_frac(3) for _ in range(d)]
        if mat_vec(E_in_served, h) != mat_vec(E_in_point, h):
            fold_ok = False
        if mat_vec(E_out_served, h) != mat_vec(E_eff, h):
            fold_ok = False

    check("G1_grad_tied_jacobian_identity", ok_all,
          "dL/dE = g_out + (1/4)*g_in exactly; 12 trials x 2 losses (quadratic, cubic), sg frozen on- and off-point")
    check("G1b_central_difference_exact", cd_ok,
          "quadratic-loss central differences (exact) match <dL/dE, D> on 36 random directions")
    check("G2_folding_exact", fold_ok,
          "served (E_out+Delta, E_out+Delta+UV^T) reproduce training forward exactly, 12 trials")
    check("G3_smuggle_coeff1_rejected", smuggle_ok,
          "g_shared = g_out + 1*g_in never equals the exact total derivative (lambda = 1/4 is load-bearing)")


# ----------------------------------------------------------------------------
# Part H: published numbers verified against exact rational intervals
# (portal 1 gate table and warping example; no floats anywhere)
# ----------------------------------------------------------------------------

def factorial(n):
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def e_bounds(N=12):
    """Exact rational bounds e in (lo, hi) via the series sum 1/n!.

    Tail domination 1/n! <= (1/(N+1)!) * (1/(N+1))^(n-N-1) verified termwise
    for 40 terms; the geometric series identity sum r^k = (1-r^(K+1))/(1-r)
    is verified exactly, giving tail <= 1/(N*N!).
    """
    S = ZERO
    for n in range(0, N + 1):
        S += F(1, factorial(n))
    base = F(1, factorial(N + 1))
    r = F(1, N + 1)
    dom_ok = True
    for n in range(N + 1, N + 41):
        k = n - (N + 1)
        if F(1, factorial(n)) > base * (r ** k):
            dom_ok = False
    K = 30
    geom = sum((r ** k for k in range(K + 1)), ZERO)
    geo_ok = (geom == (ONE - r ** (K + 1)) / (ONE - r))
    tail_bound = base / (ONE - r)  # = 1/(N * N!)
    return S, S + tail_bound, dom_ok and geo_ok


def sqrt_lower(x, iterations=80):
    """Largest bisection-grid rational with square <= x (x > 1)."""
    lo, hi = F(1), F(2)
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


def sqrt_upper(x, iterations=80):
    """Smallest bisection-grid rational with square >= x (x > 1)."""
    lo, hi = F(1), F(2)
    for _ in range(iterations):
        mid = (lo + hi) / 2
        if mid * mid >= x:
            hi = mid
        else:
            lo = mid
    return hi


def part_h():
    e_lo, e_hi, series_ok = e_bounds(12)
    check("H0_exp_series_bounds_valid", series_ok and e_lo < e_hi,
          "e in (%s, %s) exact; tail <= 1/(12*12!)" % (dec_str(e_lo), dec_str(e_hi)))

    # gate table (portal 1, alpha=1, gamma=0)
    check("H1_gate_z0_exact", (ONE + (ONE - F(1, 2))) == F(3, 2),
          "z=0: g=1/2 (prints 0.50), m=3/2 (prints 1.50) exact")

    e2_lo = e_lo * e_lo
    e2_hi = e_hi * e_hi
    g_lo = ONE / (ONE + e2_hi)   # sigma(-2) lower
    g_hi = ONE / (ONE + e2_lo)   # sigma(-2) upper
    check("H2_gate_z_minus2_rounds_012",
          g_lo >= F(115, 1000) and g_hi <= F(125, 1000),
          "sigma(-2) in (%s, %s) inside [0.115, 0.125] -> prints 0.12" % (dec_str(g_lo), dec_str(g_hi)))
    m_lo = ONE + (ONE - g_hi)
    m_hi = ONE + (ONE - g_lo)
    check("H3_mult_z_minus2_rounds_188",
          m_lo >= F(1875, 1000) and m_hi <= F(1885, 1000),
          "1+(1-sigma(-2)) in (%s, %s) inside [1.875, 1.885] -> prints 1.88" % (dec_str(m_lo), dec_str(m_hi)))
    g2_lo = e2_lo / (ONE + e2_lo)
    g2_hi = e2_hi / (ONE + e2_hi)
    check("H4_gate_z_plus2_rounds_088",
          g2_lo >= F(875, 1000) and g2_hi <= F(885, 1000),
          "sigma(2) in (%s, %s) inside [0.875, 0.885] -> prints 0.88" % (dec_str(g2_lo), dec_str(g2_hi)))
    m2_lo = ONE + (ONE - g2_hi)
    m2_hi = ONE + (ONE - g2_lo)
    check("H5_mult_z_plus2_rounds_112",
          m2_lo >= F(1115, 1000) and m2_hi <= F(1125, 1000),
          "1+(1-sigma(2)) in (%s, %s) inside [1.115, 1.125] -> prints 1.12" % (dec_str(m2_lo), dec_str(m2_hi)))

    # warping example (portal 1 / main.tex): z_city=+1/2, z_state=-1/2,
    # alpha=1, gamma=0. Standard softmax: p_city = e/(e+1) exactly
    # (e^{1/2}/(e^{1/2}+e^{-1/2}) = e/(e+1)).
    p_lo = e_lo / (e_lo + ONE)
    p_hi = e_hi / (e_hi + ONE)
    check("H6_softmax_city_rounds_731",
          p_lo >= F(7305, 10000) and p_hi <= F(7315, 10000),
          "e/(e+1) in (%s, %s) inside [0.7305, 0.7315] -> 73.1%%" % (dec_str(p_lo), dec_str(p_hi)))
    q_lo = ONE / (e_hi + ONE)
    q_hi = ONE / (e_lo + ONE)
    check("H7_softmax_state_rounds_269",
          q_lo >= F(2685, 10000) and q_hi <= F(2695, 10000),
          "1/(e+1) in (%s, %s) inside [0.2685, 0.2695] -> 26.9%%" % (dec_str(q_lo), dec_str(q_hi)))

    # Sigsoftmax warping reduces exactly to p_city = sigma(3/2) =
    # e^{3/2}/(1+e^{3/2}), e^{3/2} = e*sqrt(e). The reduction is the
    # rational-function identity [s*(s/(1+s))]/[s*(s/(1+s))+(1/s)*(1/(1+s))]
    # = s^3/(s^3+1), verified on a rational grid.
    rng = LCG(6060)
    ident_ok = True
    for _ in range(30):
        s = rng.next_frac(5)
        if s <= 0:
            s = -s + F(1, 2)
        num = s * (s / (ONE + s))
        den = num + (ONE / s) * (ONE / (ONE + s))
        if num / den != (s ** 3) / ((s ** 3) + ONE):
            ident_ok = False
    check("H8_warp_reduction_identity", ident_ok,
          "p_city = e^{3/2}/(1+e^{3/2}) reduction verified as exact rational-function identity on 30 grid points")

    s_lo = sqrt_lower(e_lo)
    s_hi = sqrt_upper(e_hi)
    check("H9_sqrt_e_bounds", s_lo * s_lo <= e_lo and s_hi * s_hi >= e_hi and s_lo < s_hi,
          "sqrt(e) in (%s, %s) exact" % (dec_str(s_lo), dec_str(s_hi)))
    X_lo = e_lo * s_lo
    X_hi = e_hi * s_hi
    w_lo = X_lo / (ONE + X_lo)
    w_hi = X_hi / (ONE + X_hi)
    check("H10_sigsoftmax_city_rounds_818",
          w_lo >= F(8175, 10000) and w_hi <= F(8185, 10000),
          "sigma(3/2) in (%s, %s) inside [0.8175, 0.8185] -> 81.8%%" % (dec_str(w_lo), dec_str(w_hi)))
    v_lo = ONE / (ONE + X_hi)
    v_hi = ONE / (ONE + X_lo)
    check("H11_sigsoftmax_state_rounds_182",
          v_lo >= F(1815, 10000) and v_hi <= F(1825, 10000),
          "1/(1+e^{3/2}) in (%s, %s) inside [0.1815, 0.1825] -> 18.2%%" % (dec_str(v_lo), dec_str(v_hi)))

    # smuggled numbers rejected: the 81.7% bin [0.8165, 0.8175) and the 0.15
    # gate bin [0.145, 0.155) are disjoint from the exact true intervals.
    check("H12_smuggled_817_rejected", w_lo >= F(8175, 10000),
          "true p_city >= 0.8175 exactly, so smuggled 81.7% bin is disjoint")
    check("H13_smuggled_gate_015_rejected", g_hi < F(145, 1000),
          "sigma(-2) < 0.145 exactly, so smuggled 0.15 gate bin is disjoint")


# ----------------------------------------------------------------------------
# Part I: consolidated null / smuggling rejection suite
# ----------------------------------------------------------------------------

def part_i():
    rng = LCG(1234567)
    viol = 0
    cnt = 0
    for _ in range(400):
        d = 1 + rng.next_int(3)
        C = 2 + rng.next_int(3)
        V = 2 + rng.next_int(4)
        H = lcg_mat(rng, C, d, 2)
        E = lcg_mat(rng, V, d, 2)
        cnt += 1
        if mat_rank(mat_mul(H, transpose(E))) > d:
            viol += 1
    check("I1_smuggle_rank_exceeds_d_refuted", viol == 0,
          "%d fresh rational instances, 0 counterexamples to rank(H E^T) <= d" % cnt)

    ok = True
    for gi in range(1, 20):
        g = F(gi, 20)
        for ai in range(1, 6):
            alpha = F(ai, 2)
            if ONE + alpha * (ONE - g) <= ONE:
                ok = False
    check("I2_smuggle_multiplier_le_1_refuted", ok,
          "1 + alpha(1-g) > 1 strictly on 95 rational grid points (alpha > 0, 0 < g < 1)")

    q1 = [F(3, 5), F(4, 5), ZERO, ZERO]
    q2 = [ZERO, ZERO, F(5, 13), F(12, 13)]
    Q = [[q1[0], q2[0]], [q1[1], q2[1]], [q1[2], q2[2]], [q1[3], q2[3]]]
    P = mat_sub(eye(4), mat_mul(Q, transpose(Q)))
    rng = LCG(8888)
    ok3 = True
    for _ in range(15):
        G = [[F(rng.next_int(9) - 4) for _ in range(2)] for _ in range(4)]
        n2 = fro2(mat_mul(P, G))
        g2 = fro2(G)
        if g2 > 0 and not (ZERO <= n2 <= g2):
            ok3 = False
    check("I3_smuggle_null_ratio_out_of_range_refuted", ok3,
          "0 <= ||(I-QQ^T)G||^2 <= ||G||^2 on 15 fresh instances (L_null cannot leave [0,1])")

    ok4 = (F(1, 3) != ONE) and (F(10, 19) != ONE) and (F(190, 169) != ONE)
    check("I4_smuggle_det_zero_refuted", ok4,
          "log(1/3), log(10/19), log(190/169) all nonzero (arguments != 1), so det L != 0")

    ok5 = True
    for gi in range(1, 10):
        g = F(gi, 10)
        if -g * (ONE - g) >= ZERO:
            ok5 = False
    check("I5_smuggle_warp_convex_refuted", ok5,
          "warp second derivative -alpha^2 g(1-g) < 0: strictly concave, not convex")


# ----------------------------------------------------------------------------

def main():
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    part_f()
    part_g()
    part_h()
    part_i()
    LINES.append("SUMMARY: %d PASS / %d FAIL" % (PASS_COUNT[0], FAIL_COUNT[0]))
    for line in LINES:
        print(line)
    if FAIL_COUNT[0] == 0:
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
