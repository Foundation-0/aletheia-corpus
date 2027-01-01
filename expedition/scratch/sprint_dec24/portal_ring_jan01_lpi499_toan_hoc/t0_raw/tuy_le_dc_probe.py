#!/usr/bin/env python3
"""Layer-2 probes: Hoang Tuy DC / reverse-convex form of GtzWeighted 6 3,
and Le Dung Trang cycles on non-isolated strata.

Pure Python (math + fractions). No numpy. Exact where the ring allows it.
"""
from __future__ import annotations

import math
import random
from fractions import Fraction
from itertools import combinations, permutations, product

# ---------------------------------------------------------------------------
# Rings and tiny linear algebra
# ---------------------------------------------------------------------------

def herm_eigs(M):
    """Eigenvalues of a 3x3 Hermitian matrix, ascending. Entries are complex."""
    tr = (M[0][0] + M[1][1] + M[2][2]).real
    e2 = (
        (M[0][0] * M[1][1] - M[0][1] * M[1][0])
        + (M[0][0] * M[2][2] - M[0][2] * M[2][0])
        + (M[1][1] * M[2][2] - M[1][2] * M[2][1])
    ).real
    det = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    ).real
    p = tr / 3.0
    q = (tr * tr - 3.0 * e2) / 9.0
    r = (2 * tr ** 3 - 9 * tr * e2 + 27 * det) / 54.0
    sq = math.sqrt(max(0.0, q))
    if sq <= 1e-15:
        cv = 0.0
    else:
        cv = max(-1.0, min(1.0, r / (sq ** 3)))
    th = math.acos(cv) / 3.0
    return sorted(p + 2 * sq * math.cos(th + 2 * math.pi * k / 3.0) for k in range(3))


def sym_eigs(A):
    """Eigenvalues of a real symmetric 3x3, via the Hermitian routine."""
    M = [[complex(A[i][j], 0.0) for j in range(3)] for i in range(3)]
    return herm_eigs(M)


class Q3:
    """Element p + q*sqrt(3) of Q(sqrt(3)), p,q rational."""

    __slots__ = ("p", "q")

    def __init__(self, p=0, q=0):
        self.p = Fraction(p)
        self.q = Fraction(q)

    def __add__(self, o):
        return Q3(self.p + o.p, self.q + o.q)

    def __sub__(self, o):
        return Q3(self.p - o.p, self.q - o.q)

    def __neg__(self):
        return Q3(-self.p, -self.q)

    def __mul__(self, o):
        # (p + q s)(r + t s) = pr + 3 qt + (pt + qr) s
        return Q3(self.p * o.p + 3 * self.q * o.q, self.p * o.q + self.q * o.p)

    def __truediv__(self, o):
        # multiply by conjugate / norm
        n = o.p * o.p - 3 * o.q * o.q
        if n == 0:
            raise ZeroDivisionError("Q(sqrt(3)) division by zero")
        c = Q3(o.p / n, -o.q / n)
        return self * c

    def is_zero(self):
        return self.p == 0 and self.q == 0

    def sign(self):
        """Sign of p + q*sqrt(3): -1, 0, +1. Exact."""
        if self.p == 0 and self.q == 0:
            return 0
        # p + q*sqrt(3) > 0
        if self.q == 0:
            return 1 if self.p > 0 else -1
        if self.p == 0:
            return 1 if self.q > 0 else -1
        # both nonzero: compare p^2 ? 3 q^2, with care for signs
        if self.p > 0 and self.q > 0:
            return 1
        if self.p < 0 and self.q < 0:
            return -1
        # opposite signs: |p| ? |q|*sqrt(3)
        lhs = self.p * self.p
        rhs = 3 * self.q * self.q
        if lhs == rhs:
            return 0
        bigger_p = lhs > rhs
        if self.p > 0:
            return 1 if bigger_p else -1
        return -1 if bigger_p else 1

    def __repr__(self):
        return f"({self.p}+{self.q}*sqrt(3))"


def det_q3(rows):
    """Exact determinant over Q(sqrt(3)) by Gaussian elimination."""
    n = len(rows)
    A = [list(row) for row in rows]
    det = Q3(1, 0)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if not A[r][i].is_zero():
                piv = r
                break
        if piv is None:
            return Q3(0, 0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det = det * A[i][i]
        inv = Q3(1, 0) / A[i][i]
        for r in range(i + 1, n):
            if A[r][i].is_zero():
                continue
            f = A[r][i] * inv
            for c in range(i, n):
                A[r][c] = A[r][c] - f * A[i][c]
    return det


def det_frac(rows):
    n = len(rows)
    A = [[Fraction(x) for x in row] for row in rows]
    det = Fraction(1)
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        if A[piv][i] == 0:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        inv = 1 / A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] * inv
            if f == 0:
                continue
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return det


def mat_rank_real(rows, tol=1e-9):
    A = [list(map(float, row)) for row in rows]
    if not A:
        return 0
    n, m = len(A), len(A[0])
    rank = 0
    col = 0
    while rank < n and col < m:
        piv = max(range(rank, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < tol:
            col += 1
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = A[rank][col]
        for r in range(n):
            if r == rank:
                continue
            f = A[r][col] / inv
            for c in range(col, m):
                A[r][c] -= f * A[rank][c]
        rank += 1
        col += 1
    return rank


# ---------------------------------------------------------------------------
# Sparse polynomials Z[a,b,c] and Z[u,v]
# ---------------------------------------------------------------------------

def poly_add(f, g):
    out = dict(f)
    for k, v in g.items():
        out[k] = out.get(k, 0) + v
        if out[k] == 0:
            del out[k]
    return out


def poly_scale(f, s):
    if s == 0:
        return {}
    return {k: v * s for k, v in f.items()}


def poly_mul(f, g):
    out = {}
    for (ka, va) in f.items():
        for (kb, vb) in g.items():
            key = tuple(ka[i] + kb[i] for i in range(len(ka)))
            out[key] = out.get(key, 0) + va * vb
            if out[key] == 0:
                del out[key]
    return out


def det_poly(matrix):
    """Leibniz determinant. matrix is a list of lists of sparse polys (same arity)."""
    n = len(matrix)
    acc = {}
    for perm in permutations(range(n)):
        sign = 1
        # inversion count
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    sign = -sign
        term = {tuple(0 for _ in matrix[0][0]): 1} if False else None
        # start from 1
        term = {}
        # arity from first nonzero or default 3
        arity = 3
        for row in matrix:
            for ent in row:
                if ent:
                    arity = len(next(iter(ent)))
                    break
        term = {tuple(0 for _ in range(arity)): 1}
        for i in range(n):
            term = poly_mul(term, matrix[i][perm[i]])
            if not term:
                break
        if sign == -1:
            term = poly_scale(term, -1)
        acc = poly_add(acc, term)
    return acc


def monom(exps, coeff=1):
    return {tuple(exps): coeff}


def cmon(coeff=1, arity=3):
    return {tuple(0 for _ in range(arity)): coeff}


# ---------------------------------------------------------------------------
# Trine design (SharpConstantLedger.trineAtom)
# ---------------------------------------------------------------------------

def trine_atoms():
    w = complex(-0.5, math.sqrt(3) / 2.0)  # exp(2 pi i / 3)
    s2 = math.sqrt(2.0)
    return [
        (s2, 0.0, 1.0 + 0.0j),
        (s2, 0.0, w),
        (s2, 0.0, w * w),
        (0.0, s2, 1.0 + 0.0j),
        (0.0, s2, w),
        (0.0, s2, w * w),
    ]


def outer(g):
    return [[g[i] * g[j].conjugate() for j in range(3)] for i in range(3)]


def add_mat(A, B, scale=1.0):
    return [[A[i][j] + scale * B[i][j] for j in range(3)] for i in range(3)]


def trine_report():
    atoms = trine_atoms()
    Gs = [outer(g) for g in atoms]
    iso = [[sum(Gs[c][i][j] for c in range(6)) / 6.0 for j in range(3)] for i in range(3)]
    iso_err = max(abs(iso[i][j] - (1.0 if i == j else 0.0)) for i in range(3) for j in range(3))
    lmins = []
    for C in combinations(range(6), 3):
        S = [[sum(Gs[c][i][j] for c in C) for j in range(3)] for i in range(3)]
        lmins.append((herm_eigs(S)[0], C))
    max_lmin = max(x[0] for x in lmins)
    min_lmin = min(x[0] for x in lmins)
    target = 3.0 - math.sqrt(5.0)
    chart = (max_lmin - 1.0) / 6.0
    chart_exact = (2.0 - math.sqrt(5.0)) / 6.0
    # tie census
    n_top = sum(1 for v, _ in lmins if abs(v - target) < 1e-8)
    n_zero = sum(1 for v, _ in lmins if abs(v) < 1e-8)
    n_mid = 20 - n_top - n_zero
    # direct chart from P - diag(t), uniform t=1/6
    # P_cd = (1/6) <g_c, g_d>
    def ip(g, h):
        return sum(g[a].conjugate() * h[a] for a in range(3))

    chart_vals = []
    for C in combinations(range(6), 3):
        idx = list(C)
        block = [[0j] * 3 for _ in range(3)]
        for a in range(3):
            for b in range(3):
                block[a][b] = ip(atoms[idx[a]], atoms[idx[b]]) / 6.0
                if a == b:
                    block[a][b] -= 1.0 / 6.0
        chart_vals.append(herm_eigs(block)[0])
    chart_direct = max(chart_vals)
    return {
        "iso_err": iso_err,
        "max_lmin": max_lmin,
        "min_lmin": min_lmin,
        "target": target,
        "chart_from_S": chart,
        "chart_direct": chart_direct,
        "chart_exact": chart_exact,
        "readme_claimed": -0.0137,
        "n_top": n_top,
        "n_zero": n_zero,
        "n_mid": n_mid,
        "gap_to_window_floor": chart_exact - (-4.0 / 27.0),
    }


def bargmann_exact_description():
    """Exact triple product on the left trine.
    <L0,L1> = 2+ω, and (2+ω)^3 = 3*sqrt(3)*i.
    Realizable real triple product would be ±3*sqrt(3).
    """
    # algebraic check of (2+ω)^3 using ω^2+ω+1=0, ω^3=1
    # 2+ω = 3/2 + i sqrt(3)/2
    # square: (3/2)^2 + 2*(3/2)*(i sqrt3/2) + (i sqrt3/2)^2
    # = 9/4 + (3 i sqrt3)/2 - 3/4 = 6/4 + (3 i sqrt3)/2 = 3/2 + (3 i sqrt3)/2
    # times (3/2 + i sqrt3/2) =
    # (3/2)*(3/2) + (3/2)*(i sqrt3/2) + (3 i sqrt3)/2 * 3/2 + (3 i sqrt3)/2 * (i sqrt3/2)
    # = 9/4 + (3 i sqrt3)/4 + (9 i sqrt3)/4 + (3 i^2 * 3)/4
    # = 9/4 + (12 i sqrt3)/4 - 9/4
    # = 0 + 3 i sqrt(3)
    return {
        "product": "3*sqrt(3)*i",
        "real_part": 0,
        "modulus": 3 * math.sqrt(3),
        "real_required_abs": 3 * math.sqrt(3),
        "re_gap": 3 * math.sqrt(3),  # |Re_real| - |Re_complex| = 3√3 - 0
    }


# ---------------------------------------------------------------------------
# Exhaustive real sign lifts of the trine moduli
# ---------------------------------------------------------------------------

def sign_lift_census():
    """Vector-Gram diagonal 3, within-block |off| = sqrt(3), cross |off| = 1.
    Gauge: signs of edges (0,j) fixed +, free signs are the C(5,2)=10 edges
    among {1,2,3,4,5}. Realizable in R^3 iff PSD and rank <= 3.
    For a PSD Gram, rank = size of the largest nonzero principal minor.
    """
    # blocks: {0,1,2} and {3,4,5}
    def block_of(i):
        return 0 if i < 3 else 1

    free_edges = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
    assert len(free_edges) == 10
    principals = []
    for k in range(1, 7):
        principals.extend(combinations(range(6), k))

    psd = 0
    rk3 = 0
    best = None  # smallest max |4x4 principal| among PSD, as float
    examples = []
    for bits in product((-1, 1), repeat=10):
        # build G over Q(sqrt(3))
        G = [[Q3(0, 0) for _ in range(6)] for _ in range(6)]
        for i in range(6):
            G[i][i] = Q3(3, 0)
        for j in range(1, 6):
            # edge (0,j) fixed positive
            if block_of(0) == block_of(j):
                G[0][j] = G[j][0] = Q3(0, 1)  # +sqrt(3)
            else:
                G[0][j] = G[j][0] = Q3(1, 0)  # +1
        for (i, j), s in zip(free_edges, bits):
            if block_of(i) == block_of(j):
                G[i][j] = G[j][i] = Q3(0, s)
            else:
                G[i][j] = G[j][i] = Q3(s, 0)
        # principal minors
        signs_ok = True
        rk = 0
        max_abs_d4 = 0.0
        any_d4 = False
        for idx in principals:
            sub = [[G[r][c] for c in idx] for r in idx]
            d = det_q3(sub)
            sg = d.sign()
            if sg < 0:
                signs_ok = False
                break
            if sg > 0 and len(idx) > rk:
                rk = len(idx)
            if len(idx) == 4 and not d.is_zero():
                any_d4 = True
                val = float(d.p) + float(d.q) * math.sqrt(3.0)
                max_abs_d4 = max(max_abs_d4, abs(val))
        if not signs_ok:
            continue
        psd += 1
        if rk <= 3 and not any_d4:
            rk3 += 1
        if best is None or max_abs_d4 < best:
            best = max_abs_d4
        if len(examples) < 3:
            examples.append((bits, rk, max_abs_d4))
    return {
        "psd": psd,
        "rank_le_3": rk3,
        "min_max_abs_d4_among_psd": best,
        "examples": examples,
    }


# ---------------------------------------------------------------------------
# Real-Veronese 7x7 Frobenius-Gram determinant
# ---------------------------------------------------------------------------

def veronese_gram_det():
    """Normalized M_i = g_i g_i* / 3. Then <M_i, M_j>_F = |<g_i,g_j>|^2 / 9.
    K = |<g_i,g_j>|^2 equals diag 9, within-block 3, cross-block 1.
    So <M_i,M_j> is diag 1, within 1/3, cross 1/9.
    v = (1,1,0)/sqrt(2) gives <M_i, v v*> = |<g_i, v>|^2 / 3 = 1/3
    for every trine atom (phase sits in coordinate 2, which v kills).
    """
    G = [[Fraction(0) for _ in range(7)] for _ in range(7)]
    for i in range(6):
        for j in range(6):
            if i == j:
                G[i][j] = Fraction(1)
            elif (i < 3) == (j < 3):
                G[i][j] = Fraction(1, 3)
            else:
                G[i][j] = Fraction(1, 9)
        G[i][6] = G[6][i] = Fraction(1, 3)
    G[6][6] = Fraction(1)
    d = det_frac(G)
    # rank of the 6 Hermitian atoms inside R^9, numerical but the zeros are structural
    w = complex(-0.5, math.sqrt(3) / 2)
    s2 = math.sqrt(2.0)
    rows = []
    for j, phase in enumerate((1 + 0j, w * w, w)):  # ω^{2j} for j=0,1,2 is 1, ω^2, ω
        re = phase.real
        im = phase.imag
        # L_j coords: H00,H11,H22, Re01,Im01, Re02,Im02, Re12,Im12
        rows.append([2.0, 0.0, 1.0, 0.0, 0.0, s2 * re, s2 * im, 0.0, 0.0])
    for phase in (1 + 0j, w * w, w):
        re = phase.real
        im = phase.imag
        rows.append([0.0, 2.0, 1.0, 0.0, 0.0, 0.0, 0.0, s2 * re, s2 * im])
    # pure real direction S = E01+E10, Frobenius-orthogonal to every atom (H01=0)
    return {
        "det_G7": d,
        "det_G7_float": float(d),
        "span_rank_in_Herm9": mat_rank_real(rows),
        "structural_zero_coords": "Re01 and Im01 are identically 0 on all 6 atoms",
    }


def icosa_report():
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    raw = [
        (0.0, 1.0, phi),
        (0.0, 1.0, -phi),
        (1.0, phi, 0.0),
        (1.0, -phi, 0.0),
        (phi, 0.0, 1.0),
        (phi, 0.0, -1.0),
    ]
    norms = [math.sqrt(sum(x * x for x in v)) for v in raw]
    U = [tuple(x / n for x in v) for v, n in zip(raw, norms)]
    # sum u u^T should be 2 I for the 6-axis tight frame
    acc = [[0.0] * 3 for _ in range(3)]
    for u in U:
        for i in range(3):
            for j in range(3):
                acc[i][j] += u[i] * u[j]
    tight_err = max(abs(acc[i][j] - (2.0 if i == j else 0.0)) for i in range(3) for j in range(3))
    # design: l=3, t=1/6, M = 3 u u^T, S_C = 3 sum_{i in C} u u^T
    lmins = []
    for C in combinations(range(6), 3):
        S = [[0.0] * 3 for _ in range(3)]
        for c in C:
            for i in range(3):
                for j in range(3):
                    S[i][j] += 3.0 * U[c][i] * U[c][j]
        lmins.append(sym_eigs(S)[0])
    # also a random whitened real frame sample, recorded by caller
    return {
        "tight_err": tight_err,
        "max_lmin": max(lmins),
        "min_lmin": min(lmins),
        "n_near_1": sum(1 for v in lmins if abs(v - 1.0) < 1e-7),
        "chart": (max(lmins) - 1.0) / 6.0,
    }


def real_part_shadow():
    """Project each trine atom gg* onto real-symmetric matrices.
    sum Re(G_c)/6 = I exactly (imaginary Parseval cancels).
    These M_c are PSD of rank <= 2, a point of the convex relaxation,
    not of the rank-1 variety (phases j=1,2 share a real part of rank 2).
    """
    s2 = math.sqrt(2.0)
    half = -0.5  # Re(ω) = Re(ω^2)
    mats = []
    # L0 real
    mats.append([[2.0, 0.0, s2], [0.0, 0.0, 0.0], [s2, 0.0, 1.0]])
    # L1 and L2, Re(ω^{2j}) = -1/2
    for _ in range(2):
        r = s2 * half
        mats.append([[2.0, 0.0, r], [0.0, 0.0, 0.0], [r, 0.0, 1.0]])
    # R0
    mats.append([[0.0, 0.0, 0.0], [0.0, 2.0, s2], [0.0, s2, 1.0]])
    for _ in range(2):
        r = s2 * half
        mats.append([[0.0, 0.0, 0.0], [0.0, 2.0, r], [0.0, r, 1.0]])
    iso = [[sum(mats[c][i][j] for c in range(6)) / 6.0 for j in range(3)] for i in range(3)]
    iso_err = max(abs(iso[i][j] - (1.0 if i == j else 0.0)) for i in range(3) for j in range(3))
    ranks = []
    for M in mats:
        ev = sym_eigs(M)
        ranks.append(sum(1 for e in ev if e > 1e-8))
    lmins = []
    for C in combinations(range(6), 3):
        S = [[sum(mats[c][i][j] for c in C) for j in range(3)] for i in range(3)]
        lmins.append(sym_eigs(S)[0])
    return {
        "iso_err": iso_err,
        "ranks": ranks,
        "max_lmin": max(lmins),
        "min_lmin": min(lmins),
        "below_one": max(lmins) < 1.0 - 1e-9,
    }


def random_real_designs(n_trials, seed=1):
    """Whitened random real 6-frames in R^3, uniform weights.
    Returns the smallest max_C λ_min(S_C) seen, and how many fell below 1.
    """
    rng = random.Random(seed)
    best = 1e9
    n_below = 0
    n_ok = 0
    for _ in range(n_trials):
        vecs = [[rng.gauss(0, 1) for _ in range(3)] for _ in range(6)]
        # frame operator S = sum t g g^T with t=1/6, then whiten g <- S^{-1/2} g
        # so sum (1/6) g_new g_new^T = I, leverages change.
        S = [[0.0] * 3 for _ in range(3)]
        for g in vecs:
            for i in range(3):
                for j in range(3):
                    S[i][j] += g[i] * g[j] / 6.0
        ev = sym_eigs(S)
        if ev[0] < 1e-8:
            continue
        # inverse square root via the closed-form eigenpairs of a 3x3 is annoying;
        # use Jacobi.
        V, lam = jacobi_sym(S)
        if lam[0] < 1e-8:
            continue
        # S^{-1/2} = V diag(lam^{-1/2}) V^T
        inv_sqrt = [[0.0] * 3 for _ in range(3)]
        for a in range(3):
            s = 1.0 / math.sqrt(lam[a])
            for i in range(3):
                for j in range(3):
                    inv_sqrt[i][j] += V[i][a] * s * V[j][a]
        new = []
        for g in vecs:
            h = [sum(inv_sqrt[i][k] * g[k] for k in range(3)) for i in range(3)]
            new.append(h)
        lmins = []
        for C in combinations(range(6), 3):
            Acc = [[0.0] * 3 for _ in range(3)]
            for c in C:
                for i in range(3):
                    for j in range(3):
                        Acc[i][j] += new[c][i] * new[c][j]
            lmins.append(sym_eigs(Acc)[0])
        phi = max(lmins)
        n_ok += 1
        if phi < best:
            best = phi
        if phi < 1.0 - 1e-7:
            n_below += 1
    return {"trials_used": n_ok, "best_phi": best, "n_below_one": n_below}


def jacobi_sym(A, sweeps=12):
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
    for _ in range(sweeps):
        for p, q in ((0, 1), (0, 2), (1, 2)):
            if abs(M[p][q]) < 1e-15:
                continue
            tau = (M[q][q] - M[p][p]) / (2.0 * M[p][q])
            t = math.copysign(1.0, tau) / (abs(tau) + math.sqrt(1.0 + tau * tau))
            c = 1.0 / math.sqrt(1.0 + t * t)
            s = t * c
            # rotate
            for i in range(3):
                mip, miq = M[i][p], M[i][q]
                M[i][p] = c * mip - s * miq
                M[i][q] = s * mip + c * miq
            for j in range(3):
                mpj, mqj = M[p][j], M[q][j]
                M[p][j] = c * mpj - s * mqj
                M[q][j] = s * mpj + c * mqj
            for i in range(3):
                vip, viq = V[i][p], V[i][q]
                V[i][p] = c * vip - s * viq
                V[i][q] = s * vip + c * viq
    lam = [M[i][i] for i in range(3)]
    return V, lam


def relaxation_samples(n_trials, seed=2):
    """Random trace-1 PSD 6-tuples. Solve sum s_i P_i = I in Sym_3.
    If s>0, optimize nothing further: set t_i proportional to s_i (so l_i constant
    on the support) AND also the uniform-t slice l_i = s_i / t_i with t=1/6,
    and record the smaller φ. This is a lower-bound hunt, not a certificate.
    """
    rng = random.Random(seed)
    best = 1e9
    n_feas = 0
    n_below = 0
    witness = None
    for _ in range(n_trials):
        Ps = []
        for _k in range(6):
            # random rank-1 or rank-2 or rank-3 mixture
            kind = rng.randrange(3)
            vecs = [[rng.gauss(0, 1) for _ in range(3)] for _ in range(kind + 1)]
            M = [[0.0] * 3 for _ in range(3)]
            for g in vecs:
                for i in range(3):
                    for j in range(3):
                        M[i][j] += g[i] * g[j]
            tr = M[0][0] + M[1][1] + M[2][2]
            if tr < 1e-12:
                continue
            P = [[M[i][j] / tr for j in range(3)] for i in range(3)]
            Ps.append(P)
        if len(Ps) < 6:
            continue
        # linear system sum s_i P_i = I, 6 eqs
        # basis of Sym_3: (00,11,22,01,02,12)
        A = []
        b = [1.0, 1.0, 1.0, 0.0, 0.0, 0.0]
        for coord in ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)):
            A.append([P[coord[0]][coord[1]] for P in Ps])
        s = solve6(A, b)
        if s is None or any(v <= 1e-8 for v in s):
            continue
        n_feas += 1
        # two leverage slices
        phis = []
        for mode in ("prop", "uniform"):
            if mode == "prop":
                # t_i ∝ s_i, sum t=1, l_i = s_i/t_i = sum(s)
                L = sum(s)
                ls = [L] * 6
            else:
                ls = [s[i] * 6.0 for i in range(6)]  # t=1/6
            lmins = []
            for C in combinations(range(6), 3):
                Acc = [[0.0] * 3 for _ in range(3)]
                for c in C:
                    for i in range(3):
                        for j in range(3):
                            Acc[i][j] += ls[c] * Ps[c][i][j]
                lmins.append(sym_eigs(Acc)[0])
            phis.append(max(lmins))
        phi = min(phis)
        if phi < best:
            best = phi
            witness = (phi, s)
        if phi < 1.0 - 1e-6:
            n_below += 1
    return {"feasible": n_feas, "best_phi": best, "n_below_one": n_below, "witness_s": None if witness is None else witness[1]}


def solve6(A, b):
    M = [A[i][:] + [b[i]] for i in range(6)]
    for i in range(6):
        piv = max(range(i, 6), key=lambda r: abs(M[r][i]))
        if abs(M[piv][i]) < 1e-12:
            return None
        M[i], M[piv] = M[piv], M[i]
        inv = M[i][i]
        for c in range(i, 7):
            M[i][c] /= inv
        for r in range(6):
            if r == i:
                continue
            f = M[r][i]
            for c in range(i, 7):
                M[r][c] -= f * M[i][c]
    return [M[i][6] for i in range(6)]


# ---------------------------------------------------------------------------
# Lê cycles
# ---------------------------------------------------------------------------

def quartic_discriminant():
    """disc(t^4 + a t^2 + b t + c) = Res(p, p') since n(n-1)/2 is even and p is monic.
    Sylvester 7x7, Leibniz, exact.
    """
    # entries are polys in (a,b,c)
    z = {}
    one = cmon(1)
    a = monom((1, 0, 0))
    b = monom((0, 1, 0))
    c = monom((0, 0, 1))
    two_a = monom((1, 0, 0), 2)
    four = cmon(4)
    zero = {}
    # rows of p (3 shifts) then p' (4 shifts)
    # p coeffs degree desc: 1, 0, a, b, c
    p_coeffs = [one, zero, a, b, c]
    pp_coeffs = [four, zero, two_a, b]
    rows = []
    for shift in range(3):
        row = [zero] * 7
        for k, coeff in enumerate(p_coeffs):
            row[shift + k] = coeff
        rows.append(row)
    for shift in range(4):
        row = [zero] * 7
        for k, coeff in enumerate(pp_coeffs):
            row[shift + k] = coeff
        rows.append(row)
    disc = det_poly(rows)
    return disc


def eval_poly_abc(f, a, b, c):
    acc = 0
    for (i, j, k), v in f.items():
        acc += v * (a ** i) * (b ** j) * (c ** k)
    return acc


def substitute_curve(f):
    """Plug a=-6 r^2, b=8 r^3, c=-3 r^4. Return dict power->coeff of r."""
    out = {}
    for (i, j, k), v in f.items():
        # (-6)^{i} * 8^{j} * (-3)^{k} * r^{2i+3j+4k}
        coeff = v * ((-6) ** i) * (8 ** j) * ((-3) ** k)
        power = 2 * i + 3 * j + 4 * k
        out[power] = out.get(power, 0) + coeff
    return {p: c for p, c in out.items() if c != 0}


def partial(f, idx):
    out = {}
    for exps, v in f.items():
        e = exps[idx]
        if e == 0:
            continue
        new = list(exps)
        new[idx] = e - 1
        out[tuple(new)] = out.get(tuple(new), 0) + v * e
    return out


def leeyang_cubic_disc():
    """Path of 2 edges, 3 spins. P(z) = z^3 + s z^2 + s z + 1, s=x+y+xy.
    Cubic discriminant 18ABC - 4A^3 C + A^2 B^2 - 4 B^3 - 27 C^2
    with A=B=s, C=1.
    """
    # computed symbolically below by expanding the formula as a univariate in s
    # and cross-checked by the Sylvester resultant at several integer s.
    # Formula gives s^4 - 8 s^3 + 18 s^2 - 27 = (s-3)^3 (s+1).
    def formula(s):
        return s ** 4 - 8 * s ** 3 + 18 * s ** 2 - 27

    def resultant_cubic(s):
        # p = z^3 + s z^2 + s z + 1, p' = 3z^2 + 2s z + s
        # Sylvester 5x5
        # p shifts (deg p'=2): 2 rows; p' shifts (deg p=3): 3 rows
        rows = [
            [1, s, s, 1, 0],
            [0, 1, s, s, 1],
            [3, 2 * s, s, 0, 0],
            [0, 3, 2 * s, s, 0],
            [0, 0, 3, 2 * s, s],
        ]
        return det_frac([[Fraction(x) for x in row] for row in rows])

    mismatches = []
    for s in range(-2, 6):
        got = resultant_cubic(s)
        # disc = (-1)^{n(n-1)/2} / leading(p')? Standard:
        # disc(p) = (-1)^{n(n-1)/2} / a_n * Res(p, p').
        # n=3, n(n-1)/2=3, odd, a_n=1, so disc = -Res(p, p').
        expect = -got
        if expect != formula(s):
            mismatches.append((s, expect, formula(s)))
    return {"mismatches": mismatches, "factored": "(s-3)^3 (s+1)"}


def cert8_mu():
    """Odd quintic with coefficient tuple (15/8, -10/8, 3/8) on (x, x^3, x^5):
    f(x) = (15/8) x - (10/8) x^3 + (3/8) x^5.
    The A2 germ is ψ = f - f(1), not the fixed-point defect f - id.
    ψ(1)=ψ'(1)=ψ''(1)=0 and ψ'''(1)=15, so ord(ψ')=2 and μ(ψ)=2.
    The fixed-point defect g=f-id has g'(1)=-1, a simple root. Univariate,
    isolated. Higher Lê numbers are vacuous.
    """
    c5, c3, c1 = Fraction(3, 8), Fraction(-10, 8), Fraction(15, 8)
    f1 = c5 + c3 + c1
    fp1 = 5 * c5 + 3 * c3 + c1
    fpp1 = 20 * c5 + 6 * c3
    fppp1 = 60 * c5 + 6 * c3
    return {
        "f(1)": f1,
        "f'(1)": fp1,
        "f''(1)": fpp1,
        "f'''(1)": fppp1,
        "psi_mult": 3 if f1 == 1 and fp1 == 0 and fpp1 == 0 and fppp1 != 0 else None,
        "mu_of_f_minus_f1": 2 if f1 == 1 and fp1 == 0 and fpp1 == 0 and fppp1 != 0 else None,
        "fixed_point_derivative_g'": fp1 - 1,
    }


def whitney_ideals():
    """Exact colengths, monomial.
    f = x^2 - y^2 z
    Σ = (x, y), multiplicity 1 along a generic plane (λ^1 = 1)
    Γ^1 = (x, z)
    V(df/dz) = (y^2)
    i_0(Γ^1, V(y^2)) = dim C[[x,y,z]]/(x, z, y^2) = 2 = λ^0
    """
    # basis of C[[ ]] / (x, z, y^2) is {1, y}
    return {"lambda1": 1, "lambda0": 2, "chi": 1 + 2 - 1, "basis_lambda0": ["1", "y"]}


def a2_isolated():
    # f=x^2+y^3, Jacobian (x, y^2), basis {1, y}, μ=2
    return {"mu": 2, "lambda0": 2, "higher": 0}


def main():
    print("=" * 72)
    print("A. TRINE DESIGN vs README -0.0137")
    tr = trine_report()
    for k, v in tr.items():
        print(f"  {k}: {v}")
    print("  bargmann:", bargmann_exact_description())

    print("=" * 72)
    print("B. SIGN LIFTS (exact Q(sqrt(3)))")
    sl = sign_lift_census()
    print(f"  PSD: {sl['psd']} / 1024")
    print(f"  rank<=3: {sl['rank_le_3']} / 1024")
    print(f"  min over PSD of max |principal 4x4|: {sl['min_max_abs_d4_among_psd']}")

    print("=" * 72)
    print("C. VERONESE 7x7")
    vg = veronese_gram_det()
    for k, v in vg.items():
        print(f"  {k}: {v}")

    print("=" * 72)
    print("D. ICOSAHEDRON (real tie candidate)")
    ic = icosa_report()
    for k, v in ic.items():
        print(f"  {k}: {v}")

    print("=" * 72)
    print("E. REAL-PART SHADOW OF TRINE (PSD relaxation point)")
    sh = real_part_shadow()
    for k, v in sh.items():
        print(f"  {k}: {v}")

    print("=" * 72)
    print("F. RANDOM REAL RANK-1 (whitened)")
    rr = random_real_designs(800, seed=1)
    for k, v in rr.items():
        print(f"  {k}: {v}")

    print("=" * 72)
    print("G. PSD RELAXATION SAMPLES")
    rx = relaxation_samples(600, seed=2)
    for k, v in rx.items():
        print(f"  {k}: {v}")

    print("=" * 72)
    print("H. QUARTIC DISCRIMINANT / SWALLOWTAIL CUSP EDGE")
    disc = quartic_discriminant()
    print(f"  n_monomials: {len(disc)}")
    # sanity: (t^2+1)^2 = t^4 + 2 t^2 + 1 => a=2,b=0,c=1, disc 0
    # t^4 + 1 => a=0,b=0,c=1, disc nonzero
    # t^4 + a t^2 with c=b=0 => multiple root at 0, disc 0
    checks = {
        "(t^2+1)^2": eval_poly_abc(disc, 2, 0, 1),
        "(t^2-1)^2": eval_poly_abc(disc, -2, 0, 1),
        "t^4": eval_poly_abc(disc, 0, 0, 0),
        "t^4+1": eval_poly_abc(disc, 0, 0, 1),
        "t^4+t+1": eval_poly_abc(disc, 0, 1, 1),
    }
    for k, v in checks.items():
        print(f"  disc {k}: {v}")
    da, db, dc = partial(disc, 0), partial(disc, 1), partial(disc, 2)
    ca = substitute_curve(disc)
    cda = substitute_curve(da)
    cdb = substitute_curve(db)
    cdc = substitute_curve(dc)
    print(f"  disc along triple-root curve: {ca}")
    print(f"  d/da along curve: {cda}")
    print(f"  d/db along curve: {cdb}")
    print(f"  d/dc along curve: {cdc}")

    print("=" * 72)
    print("I. LEE-YANG 2-COUPLING DISCRIMINANT")
    ly = leeyang_cubic_disc()
    print(f"  {ly}")

    print("=" * 72)
    print("J. CERT8 QUINTIC A2")
    print(f"  {cert8_mu()}")
    print("  whitney", whitney_ideals())
    print("  A2 isolated", a2_isolated())


if __name__ == "__main__":
    main()
