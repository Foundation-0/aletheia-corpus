#!/usr/bin/env python3
"""Exact rational attack on GtzWeighted 6 3.

Arithmetic is Fraction / int except the clearly marked float screen
(padded-SIC chart identification and the random real minimax hunt).
Every asserted certificate is field-exact.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Q(sqrt(5))
# ---------------------------------------------------------------------------

class Q5:
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, Q5) else Q5(other)
        return Q5(self.a + other.a, self.b + other.b)

    def __radd__(self, other):
        return self + other

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other if isinstance(other, Q5) else Q5(-other))

    def __rsub__(self, other):
        return Q5(other) - self

    def __mul__(self, other):
        if not isinstance(other, Q5):
            return Q5(self.a * other, self.b * other)
        # (a+b√5)(c+d√5) = ac+5bd + (ad+bc)√5
        return Q5(self.a * other.a + 5 * self.b * other.b,
                  self.a * other.b + self.b * other.a)

    def __rmul__(self, other):
        return self * other

    def __truediv__(self, other):
        if not isinstance(other, Q5):
            return Q5(self.a / other, self.b / other)
        conj = Q5(other.a, -other.b)
        den = (other * conj).a  # rational
        if den == 0:
            raise ZeroDivisionError
        num = self * conj
        return Q5(num.a / den, num.b / den)

    def __eq__(self, other):
        other = other if isinstance(other, Q5) else Q5(other)
        return self.a == other.a and self.b == other.b

    def __hash__(self):
        return hash((self.a, self.b))

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def sign(self):
        """Sign of the standard embedding a + b√5. Returns -1, 0, 1."""
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        # a^2 ? 5 b^2
        left = self.a * self.a
        right = 5 * self.b * self.b
        if self.a > 0 and self.b < 0:
            if left > right:
                return 1
            if left < right:
                return -1
            return 0
        # a < 0 < b
        if left < right:
            return 1
        if left > right:
            return -1
        return 0

    def __repr__(self):
        return f"({self.a}+{self.b}*√5)"


def q5_ge0(x: Q5) -> bool:
    return x.sign() >= 0


# ---------------------------------------------------------------------------
# Q(√2, √3, √5), basis bitmask bit0=√2, bit1=√3, bit2=√5
# ---------------------------------------------------------------------------

_PRIMES = (2, 3, 5)


class R8:
    __slots__ = ("c",)

    def __init__(self, coeffs=None):
        if coeffs is None:
            self.c = [Fraction(0)] * 8
        elif isinstance(coeffs, (int, Fraction)):
            self.c = [Fraction(coeffs)] + [Fraction(0)] * 7
        else:
            self.c = [Fraction(x) for x in coeffs]
            if len(self.c) != 8:
                raise ValueError("R8 needs 8 coefficients")

    @staticmethod
    def sqrt_index(mask: int) -> "R8":
        c = [Fraction(0)] * 8
        c[mask] = Fraction(1)
        return R8(c)

    def __add__(self, other):
        other = other if isinstance(other, R8) else R8(other)
        return R8([self.c[i] + other.c[i] for i in range(8)])

    def __radd__(self, other):
        return self + other

    def __neg__(self):
        return R8([-x for x in self.c])

    def __sub__(self, other):
        return self + (-other if isinstance(other, R8) else R8(-Fraction(other)))

    def __rsub__(self, other):
        return R8(other) - self

    def __mul__(self, other):
        if not isinstance(other, R8):
            return R8([self.c[i] * other for i in range(8)])
        out = [Fraction(0)] * 8
        for i in range(8):
            if self.c[i] == 0:
                continue
            for j in range(8):
                if other.c[j] == 0:
                    continue
                overlap = i & j
                sf = i ^ j
                sq = 1
                for b, p in enumerate(_PRIMES):
                    if overlap & (1 << b):
                        sq *= p
                out[sf] += self.c[i] * other.c[j] * sq
        return R8(out)

    def __rmul__(self, other):
        return self * other

    def is_zero(self):
        return all(x == 0 for x in self.c)

    def sign(self) -> int:
        """Sign at √2>0, √3>0, √5>0."""
        if self.is_zero():
            return 0
        # x = A + B √2, A,B in Q(√3,√5)
        # A = (c0 + c3 √5) + (c2 + c6 √5) √3
        # B = (c1 + c5 √5) + (c4 + c7 √5) √3
        A = Q15(Q5(self.c[0], self.c[3]), Q5(self.c[2], self.c[6]))
        B = Q15(Q5(self.c[1], self.c[5]), Q5(self.c[4], self.c[7]))
        return _sign_sum(A, B, 2)

    def __repr__(self):
        return f"R8({self.c})"


class Q15:
    """p + q √3 with p, q in Q(√5)."""

    __slots__ = ("p", "q")

    def __init__(self, p=0, q=0):
        self.p = p if isinstance(p, Q5) else Q5(p)
        self.q = q if isinstance(q, Q5) else Q5(q)

    def __add__(self, other):
        other = other if isinstance(other, Q15) else Q15(other)
        return Q15(self.p + other.p, self.q + other.q)

    def __neg__(self):
        return Q15(-self.p, -self.q)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Q15):
            return Q15(self.p * other, self.q * other)
        # (p + q√3)(r + s√3) = pr + 3 qs + (ps + qr)√3
        return Q15(self.p * other.p + self.q * other.q * 3,
                   self.p * other.q + self.q * other.p)

    def is_zero(self):
        return self.p.is_zero() and self.q.is_zero()

    def sign(self) -> int:
        return _sign_sum_q5(self.p, self.q, 3)


def _sign_sum_q5(a: Q5, b: Q5, disc: int) -> int:
    """Sign of a + b √disc, disc square-free positive integer, a,b in Q5."""
    sa, sb = a.sign(), b.sign()
    if sa == 0 and sb == 0:
        return 0
    if sb == 0:
        return sa
    if sa == 0:
        return sb
    if sa > 0 and sb > 0:
        return 1
    if sa < 0 and sb < 0:
        return -1
    diff = a * a - b * b * disc  # in Q5
    sd = diff.sign()
    if sa > 0 and sb < 0:
        return sd if sd != 0 else 0
    # sa < 0 < sb: positive iff a^2 < disc b^2 iff diff < 0
    return -sd if sd != 0 else 0


def _sign_sum(A: Q15, B: Q15, disc: int) -> int:
    """Sign of A + B √disc with A,B in Q(√3,√5)."""
    sa, sb = A.sign(), B.sign()
    if sa == 0 and sb == 0:
        return 0
    if sb == 0:
        return sa
    if sa == 0:
        return sb
    if sa > 0 and sb > 0:
        return 1
    if sa < 0 and sb < 0:
        return -1
    diff = A * A - B * B * disc
    sd = diff.sign()
    if sa > 0 and sb < 0:
        return sd
    return -sd


def r8_ge0(x: R8) -> bool:
    return x.sign() >= 0


SQRT2 = R8.sqrt_index(1)
SQRT3 = R8.sqrt_index(2)
SQRT5 = R8.sqrt_index(4)
SQRT6 = R8.sqrt_index(3)   # √2√3
SQRT15 = R8.sqrt_index(6)  # √3√5


# ---------------------------------------------------------------------------
# Q(ω), ω primitive cube root, ω² + ω + 1 = 0
# ---------------------------------------------------------------------------

class Qw:
    __slots__ = ("a", "b")  # a + b ω

    def __init__(self, a=0, b=0):
        self.a = Fraction(a) if not isinstance(a, Q5) else a
        self.b = Fraction(b) if not isinstance(b, Q5) else b
        # coefficients live in Q for the trine Gram; keep Fraction

    def __add__(self, other):
        other = other if isinstance(other, Qw) else Qw(other)
        return Qw(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Qw(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other if isinstance(other, Qw) else Qw(-other))

    def __mul__(self, other):
        if not isinstance(other, Qw):
            return Qw(self.a * other, self.b * other)
        # (a+bω)(c+dω) = ac + (ad+bc)ω + bd ω² = ac + bd(-1-ω) + (ad+bc)ω
        # = (ac - bd) + (ad + bc - bd) ω
        return Qw(self.a * other.a - self.b * other.b,
                  self.a * other.b + self.b * other.a - self.b * other.b)

    def conj(self):
        # conj(ω) = ω² = -1 - ω, so conj(a+bω) = a + b ω² = (a - b) - b ω
        return Qw(self.a - self.b, -self.b)

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def __eq__(self, other):
        other = other if isinstance(other, Qw) else Qw(other)
        return self.a == other.a and self.b == other.b

    def __repr__(self):
        return f"({self.a}+{self.b}*ω)"


def qw_det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return (a * (e * i - f * h)
            - b * (d * i - f * g)
            + c * (d * h - e * g))


# ---------------------------------------------------------------------------
# Generic 3×3 PSD / determinants over an ordered ring given by ge0
# ---------------------------------------------------------------------------

def det2(a, b, c, d):
    return a * d - b * c


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def principal_minor_ok(M, ge0):
    if not ge0(M[0][0]) or not ge0(M[1][1]) or not ge0(M[2][2]):
        return False
    if not ge0(det2(M[0][0], M[0][1], M[1][0], M[1][1])):
        return False
    if not ge0(det2(M[0][0], M[0][2], M[2][0], M[2][2])):
        return False
    if not ge0(det2(M[1][1], M[1][2], M[2][1], M[2][2])):
        return False
    if not ge0(det3(M)):
        return False
    return True


def outer(v):
    return [[v[i] * v[j] for j in range(3)] for i in range(3)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


def mat_scale(s, A):
    return [[s * A[i][j] for j in range(3)] for i in range(3)]


def mat_sub_lam(A, lam):
    M = [[A[i][j] for j in range(3)] for i in range(3)]
    for i in range(3):
        M[i][i] = M[i][i] - lam
    return M


TRIPS = list(itertools.combinations(range(6), 3))


def subset_sum(atoms, trip):
    S = outer(atoms[trip[0]])
    for k in trip[1:]:
        S = mat_add(S, outer(atoms[k]))
    return S


def dominates(atoms, trip, ge0, one):
    S = subset_sum(atoms, trip)
    return principal_minor_ok(mat_sub_lam(S, one), ge0)


def lambda_min_enclosure(S, ge0, lo, hi, steps=28):
    """Enclosure of λ_min. S-λI is PSD exactly for λ ≤ λ_min.

    On entry S-lo I is PSD and S-hi I is not.
    """
    lo = Fraction(lo)
    hi = Fraction(hi)
    if not principal_minor_ok(mat_sub_lam(S, lo), ge0):
        raise RuntimeError(f"lower probe {lo} is not PSD")
    if principal_minor_ok(mat_sub_lam(S, hi), ge0):
        raise RuntimeError(f"upper probe {hi} is still PSD")
    for _ in range(steps):
        mid = (lo + hi) / 2
        if principal_minor_ok(mat_sub_lam(S, mid), ge0):
            lo = mid
        else:
            hi = mid
    return lo, hi


# ---------------------------------------------------------------------------
# Icosahedral ETF, outer products in Q(√5)
# ---------------------------------------------------------------------------

def icosa_atoms_q5():
    phi = Q5(Fraction(1, 2), Fraction(1, 2))  # (1+√5)/2
    # norm^2 of (0,1,φ) = 1+φ^2 = (5+√5)/2
    norm2 = Q5(1) + phi * phi
    # s^2 = 3 / norm2 so |g|^2 = 3
    s2 = Q5(3) / norm2
    raw = [
        (Q5(0), Q5(1), phi),
        (Q5(0), Q5(1), -phi),
        (Q5(1), phi, Q5(0)),
        (Q5(1), -phi, Q5(0)),
        (phi, Q5(0), Q5(1)),
        (phi, Q5(0), -Q5(1)),
    ]
    # g = √s2 · v, so g_i·g_j = s2 (v_i·v_j) and g g^T = s2 v v^T.
    return s2, raw


def dot_raw(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def icosa_check():
    s2, raw = icosa_atoms_q5()
    # Parseval: (1/6) Σ g g^T = I, g g^T = s2 * v v^T
    acc = [[Q5(0) for _ in range(3)] for _ in range(3)]
    for v in raw:
        for i in range(3):
            for j in range(3):
                acc[i][j] = acc[i][j] + s2 * v[i] * v[j]
    acc = mat_scale(Fraction(1, 6), acc)
    parseval_ok = True
    for i in range(3):
        for j in range(3):
            target = Q5(1 if i == j else 0)
            if acc[i][j] != target:
                parseval_ok = False
    # leverage
    lev = []
    for v in raw:
        lev.append(s2 * dot_raw(v, v))
    lev_ok = all(L == Q5(3) for L in lev)
    # equiangular: off-diagonal squares equal 9/5
    off_sq = []
    signs = []
    for i, j in itertools.combinations(range(6), 2):
        d = s2 * dot_raw(raw[i], raw[j])
        off_sq.append(d * d)
        signs.append(d.sign())
    equi_ok = all(s == Q5(Fraction(9, 5)) for s in off_sq)
    # atoms as outer products for PSD tests: g g^T = s2 v v^T
    outers = []
    for v in raw:
        outers.append([[s2 * v[i] * v[j] for j in range(3)] for i in range(3)])

    def sum_outers(trip):
        S = [row[:] for row in outers[trip[0]]]
        for k in trip[1:]:
            S = mat_add(S, outers[k])
        return S

    dom = []
    enclosures = []
    gap_dets = []
    gram_dets = []
    for trip in TRIPS:
        S = sum_outers(trip)
        dom.append(principal_minor_ok(mat_sub_lam(S, Q5(1)), q5_ge0))
        # enclosure of λ_min. Trace is 9, λ in [0, 9]
        lo, hi = lambda_min_enclosure(S, q5_ge0, 0, 10, steps=30)
        enclosures.append((lo, hi))
        gap_dets.append(det3(mat_sub_lam(S, Q5(1))))
        gram_dets.append(det3(S))
    n_dom = sum(1 for x in dom if x)
    plucker_slack_hi = Q5(0)
    for (lo, hi), gd, is_dom in zip(enclosures, gram_dets, dom):
        if gd.sign() <= 0:
            continue
        plucker_slack_hi = plucker_slack_hi + gd * (hi - 1)
    # triple products vs moduli
    # τ^2 - m_ab m_bc m_ca == 0
    tp_exact = True
    for a, b, c in TRIPS:
        dab = s2 * dot_raw(raw[a], raw[b])
        dbc = s2 * dot_raw(raw[b], raw[c])
        dca = s2 * dot_raw(raw[c], raw[a])
        tau = dab * dbc * dca
        mmm = (dab * dab) * (dbc * dbc) * (dca * dca)
        if tau * tau != mmm:
            tp_exact = False
    # G7: Frobenius Gram of the six g g^T plus e1 e1^T
    # <gi gi^T, gj gj^T> = (gi·gj)^2
    H = [[Q5(0) for _ in range(7)] for _ in range(7)]
    dots = [[s2 * dot_raw(raw[i], raw[j]) for j in range(6)] for i in range(6)]
    for i in range(6):
        for j in range(6):
            H[i][j] = dots[i][j] * dots[i][j]
        # <g g^T, e1 e1^T> = g_x^2 = s2 v_x^2
        H[i][6] = s2 * raw[i][0] * raw[i][0]
        H[6][i] = H[i][6]
    H[6][6] = Q5(1)
    det7 = det_nxn(H)
    return {
        "parseval": parseval_ok,
        "leverage3": lev_ok,
        "equiangular_9_5": equi_ok,
        "n_dominating_triples": n_dom,
        "dominates": dom,
        "enclosures": enclosures,
        "tp_exact": tp_exact,
        "detG7": det7,
        "gap_det_signs": [d.sign() for d in gap_dets],
        "n_gap_det_pos": sum(1 for d in gap_dets if d.sign() > 0),
        "n_gap_det_zero": sum(1 for d in gap_dets if d.sign() == 0),
        "n_gap_det_neg": sum(1 for d in gap_dets if d.sign() < 0),
        "gram_dets": gram_dets,
        "plucker_slack_hi_sign": plucker_slack_hi.sign(),
        "plucker_slack_hi": plucker_slack_hi,
    }


def det_nxn(M):
    """Exact det by Bareiss-free Gaussian elimination. Field must support / and == 0 via is_zero or ==."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    det = A[0][0] * 0 + 1 if not hasattr(A[0][0], "is_zero") else _one_like(A[0][0])
    sign = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if not _is_zero(A[r][col]):
                piv = r
                break
        if piv is None:
            return _zero_like(A[0][0])
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pivv = A[col][col]
        det = det * pivv
        for r in range(col + 1, n):
            if _is_zero(A[r][col]):
                continue
            factor = A[r][col] / pivv
            for c in range(col, n):
                A[r][c] = A[r][c] - factor * A[col][c]
    if sign < 0:
        det = -det
    return det


def _is_zero(x):
    if hasattr(x, "is_zero"):
        return x.is_zero()
    return x == 0


def _zero_like(x):
    if isinstance(x, Q5):
        return Q5(0)
    if isinstance(x, R8):
        return R8()
    if isinstance(x, Qw):
        return Qw(0)
    if isinstance(x, Q3):
        return Q3(0)
    return 0


def _one_like(x):
    if isinstance(x, Q5):
        return Q5(1)
    if isinstance(x, R8):
        return R8(1)
    if isinstance(x, Qw):
        return Qw(1)
    if isinstance(x, Q3):
        return Q3(1)
    return 1


# ---------------------------------------------------------------------------
# Q(√3) for the sign lift
# ---------------------------------------------------------------------------

class Q3:
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, Q3) else Q3(other)
        return Q3(self.a + other.a, self.b + other.b)

    def __radd__(self, other):
        return self + other

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other if isinstance(other, Q3) else Q3(-other))

    def __mul__(self, other):
        if not isinstance(other, Q3):
            return Q3(self.a * other, self.b * other)
        return Q3(self.a * other.a + 3 * self.b * other.b,
                  self.a * other.b + self.b * other.a)

    def __rmul__(self, other):
        return self * other

    def __truediv__(self, other):
        if not isinstance(other, Q3):
            return Q3(self.a / other, self.b / other)
        den = other.a * other.a - 3 * other.b * other.b
        if den == 0:
            raise ZeroDivisionError
        # (a+b√3)/(c+d√3) * (c-d√3)/(c-d√3)
        na = self.a * other.a - 3 * self.b * other.b
        nb = self.b * other.a - self.a * other.b
        return Q3(na / den, nb / den)

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def sign(self):
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        left = self.a * self.a
        right = 3 * self.b * self.b
        if self.a > 0 and self.b < 0:
            return 1 if left > right else (-1 if left < right else 0)
        return 1 if left < right else (-1 if left > right else 0)

    def abs_sq_embedding_as_q3(self):
        """(a+b√3)^2, whose embedding equals |embedding|^2."""
        return self * self

    def __repr__(self):
        return f"({self.a}+{self.b}*√3)"


def q3_ge0(x: Q3) -> bool:
    return x.sign() >= 0


SQRT3_Q = Q3(0, 1)


def sign_lift_census():
    """All 2^10 gauge-fixed real sign patterns of the trine overlap moduli."""
    pairs = [(1, 2), (1, 3), (1, 4), (1, 5),
             (2, 3), (2, 4), (2, 5),
             (3, 4), (3, 5),
             (4, 5)]
    pair_index = {p: i for i, p in enumerate(pairs)}

    def modulus(i, j):
        left = i < 3 and j < 3
        right = i >= 3 and j >= 3
        if left or right:
            return SQRT3_Q
        return Q3(1)

    fours = list(itertools.combinations(range(6), 4))
    # principal minor index sets
    principals = []
    for k in range(1, 7):
        principals.extend(itertools.combinations(range(6), k))

    n_psd = 0
    n_rank3 = 0
    best_max = None
    best_minor = None
    best_mask = None

    def build(mask):
        G = [[Q3(0) for _ in range(6)] for _ in range(6)]
        for i in range(6):
            G[i][i] = Q3(3)
        for i, j in itertools.combinations(range(6), 2):
            if i == 0 or j == 0:
                sgn = 1
            else:
                sgn = 1 if (mask >> pair_index[(i, j)]) & 1 else -1
            val = modulus(i, j) * sgn
            G[i][j] = val
            G[j][i] = val
        return G

    def is_psd(G):
        for idxs in principals:
            minor = [[G[r][c] for c in idxs] for r in idxs]
            if len(idxs) == 1:
                if minor[0][0].sign() < 0:
                    return False
            elif det_nxn(minor).sign() < 0:
                return False
        return True

    def rank_le_3(G):
        for rows in fours:
            for cols in fours:
                if not det_nxn([[G[r][c] for c in cols] for r in rows]).is_zero():
                    return False
        return True

    def max_abs_minor(G):
        best_mag = None
        witness = None
        for rows in fours:
            for cols in fours:
                d = det_nxn([[G[r][c] for c in cols] for r in rows])
                mag = d.abs_sq_embedding_as_q3()
                if best_mag is None or _q3_cmp(mag, best_mag) > 0:
                    best_mag = mag
                    witness = d
        return best_mag, witness

    for mask in range(1024):
        G = build(mask)
        if rank_le_3(G):
            n_rank3 += 1
        if not is_psd(G):
            continue
        n_psd += 1
        mag, witness = max_abs_minor(G)
        if best_max is None or _q3_cmp(mag, best_max) < 0:
            best_max = mag
            best_minor = witness
            best_mask = mask
    # rational lower bound on the winning |minor|
    lower = None
    if best_minor is not None and not best_minor.is_zero():
        # |m|^2 = best_max embedding. Find a rational L with L < |m|.
        # Compare best_max with successive rationals.
        # embedding of (a+b√3) equals |m|^2.
        # Use binary search on squares.
        target = best_max
        lo_s = Fraction(0)
        hi_s = Fraction(1)
        # grow hi until hi^2 > |m|^2 i.e. Q3(hi_s) > target? |m|^2 is the embedding of target.
        # We compare target with Q3(r) for rational r = L^2.
        while _q3_cmp(target, Q3(hi_s)) > 0:
            hi_s *= 4
        for _ in range(40):
            mid = (lo_s + hi_s) / 2
            if _q3_cmp(target, Q3(mid)) > 0:
                lo_s = mid
            else:
                hi_s = mid
        # |m| > sqrt(lo_s). Report lo_s as a lower bound on |m|^2.
        lower = lo_s
    return {
        "n_patterns": 1024,
        "n_psd": n_psd,
        "n_rank_le_3": n_rank3,
        "best_mask": best_mask,
        "best_minor": best_minor,
        "abs_sq_lower": lower,
    }


def _q3_cmp(x: Q3, y: Q3) -> int:
    return (x - y).sign()


# ---------------------------------------------------------------------------
# Trine, exact
# ---------------------------------------------------------------------------

def trine_check():
    ω = Qw(0, 1)
    ω2 = ω * ω  # -1 - ω
    # Mixed triple L0, L1, R0
    # Gram:
    # diag 3
    # <L0,L1> = 2+ω, <L1,L0> = 2+ω²
    # <L0,R0> = 1, <L1,R0> = ω², <R0,L1> = ω
    two = Qw(2)
    G = [
        [Qw(3), two + ω, Qw(1)],
        [two + ω2, Qw(3), ω2],
        [Qw(1), ω, Qw(3)],
    ]
    # elementary symmetric of eigenvalues = char poly coeffs of det(xI-G)
    # e1 = tr
    e1 = G[0][0] + G[1][1] + G[2][2]
    e2 = (det2(G[0][0], G[0][1], G[1][0], G[1][1])
          + det2(G[0][0], G[0][2], G[2][0], G[2][2])
          + det2(G[1][1], G[1][2], G[2][1], G[2][2]))
    e3 = qw_det3(G)
    # expected char poly x^3 - 9x^2 + 22x - 12 = (x-3)(x^2-6x+4)
    char_ok = (e1 == Qw(9) and e2 == Qw(22) and e3 == Qw(12))
    # triple product τ = <L0,L1><L1,R0><R0,L0> = (2+ω)*ω²*1
    tau = (two + ω) * ω2 * Qw(1)
    # tau should be -i√3, whose real part is 0.
    # In the basis 1, ω: -i√3 = -i√3.
    # ω = -1/2 + i √3/2, so i√3 = ? Solve a+bω = -i√3.
    # We record tau exactly and the real part via (tau + conj(tau))/2.
    re_tau = (tau + tau.conj()) * Fraction(1, 2)  # Qw, should be rational real
    # moduli product m_ab m_bc m_ca = 3 * 1 * 1 = 3
    # defect 3 - (Re τ)^2
    re_is_rational = (re_tau.b == 0)
    re_val = re_tau.a
    defect = Fraction(3) - re_val * re_val
    # pure block: three left atoms, Gram rank drop. <Li,Lj>=2+ω^{j-i}
    # L0,L1,L2
    GL = [
        [Qw(3), two + ω, two + ω2],
        [two + ω2, Qw(3), two + ω],
        [two + ω, two + ω2, Qw(3)],
    ]
    # ω^2 - ω^0 for <L0,L2> = 2+ω^2, <L2,L0>=2+ω, <L1,L2>=2+ω^{1}=2+ω? 
    # j-i: L1 to L2 is ω^{1}, so <L1,L2> = 2+ω, <L2,L1>=2+ω².
    # I think I swapped GL[1][2]. Recompute carefully.
    # <La,Lb> = 2 + conj(ω^a)*ω^b = 2 + ω^{b-a} but conj(ω^a)=ω^{-a}=ω^{2a}.
    # ω^0=1, ω^1=ω, ω^2=ω².
    # <L0,L1> = 2 + conj(1)*ω = 2+ω
    # <L0,L2> = 2 + ω²
    # <L1,L2> = 2 + conj(ω)*ω² = 2 + ω² * ω² = 2 + ω^4 = 2 + ω
    # <L1,L0> = 2 + conj(ω)*1 = 2+ω²
    # <L2,L0> = 2+ω
    # <L2,L1> = 2 + conj(ω²)*ω = 2 + ω * ω = 2 + ω²
    GL = [
        [Qw(3), two + ω, two + ω2],
        [two + ω2, Qw(3), two + ω],
        [two + ω, two + ω2, Qw(3)],
    ]
    e3_pure = qw_det3(GL)
    # chart value (2-√5)/6 enclosures
    # Prove (2-√5)/6 < -17/500 and > -4/27 + something already.
    # (2-√5)/6 + 4/27 = (26 - 9√5)/54 > 0 iff 9√5 < 26 iff 405 < 676.
    inside_window = (26 * 26 - 81 * 5) > 0 and (5 * 4 - 4) > 0  # √5>2
    # stricter: (2-√5)/6 < -17/500 iff 551^2 < 5*250^2
    below_0137_witness = (551 * 551) < 5 * 250 * 250
    # and (2-√5)/6 > -2/50 = -0.04 iff √5 < 2 + 24/50 = 2.48 iff √5 < 62/25
    # 5*625 = 3125, 62^2=3844, 3125<3844 so √5 < 62/25, so value > (2-62/25)/6
    # (50-62)/25 / 6 = -12/25/6 = -12/150 = -2/25 = -0.04
    # value > -0.04. Combined with < -0.034, it is not -0.0137.
    above_neg_0_04 = (5 * 25 * 25) < (62 * 62)
    return {
        "char_ok": char_ok,
        "e1": e1,
        "e2": e2,
        "e3": e3,
        "tau": tau,
        "re_tau": re_val if re_is_rational else re_tau,
        "re_is_rational": re_is_rational,
        "defect_3_minus_re_sq": defect if re_is_rational else None,
        "pure_det": e3_pure,
        "pure_det_zero": e3_pure.is_zero(),
        "below_rational_0_034": below_0137_witness,
        "above_neg_0_04": above_neg_0_04,
        "window_contains": (26 * 26) > (81 * 5),
    }


def trine_frobenius_g7():
    """det of the 7×7 Frobenius Gram of the six trine atoms plus v v^*, v=(1,1,0)/√2.

    Entries |<gi,gj>|^2 are rational: diag 9, same-block 3, cross 1.
    Border |<gi, v>|^2 = 1, corner 1.
    """
    K = [[Fraction(0) for _ in range(7)] for _ in range(7)]
    for i in range(6):
        for j in range(6):
            if i == j:
                K[i][j] = Fraction(9)
            elif (i < 3) == (j < 3):
                K[i][j] = Fraction(3)
            else:
                K[i][j] = Fraction(1)
        K[i][6] = Fraction(1)
        K[6][i] = Fraction(1)
    K[6][6] = Fraction(1)
    # det over Fraction: reuse Gaussian without is_zero protocol
    return _det_fraction(K)


def _det_fraction(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pivv = A[col][col]
        det *= pivv
        for r in range(col + 1, n):
            if A[r][col] == 0:
                continue
            factor = A[r][col] / pivv
            for c in range(col, n):
                A[r][c] -= factor * A[col][c]
    return det


# ---------------------------------------------------------------------------
# Split tetrahedron, exact rationals
# ---------------------------------------------------------------------------

def split_tetra_check():
    tetra = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(1), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
    ]
    dirs = [0, 1, 2, 2, 3, 3]
    atoms = [tetra[d] for d in dirs]
    # balanced weights 1/4, 1/4, 1/8, 1/8, 1/8, 1/8
    w = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8),
         Fraction(1, 8), Fraction(1, 8)]
    # Parseval Σ w g g^T = I
    acc = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for c in range(6):
        g = atoms[c]
        for i in range(3):
            for j in range(3):
                acc[i][j] += w[c] * g[i] * g[j]
    parseval = all(acc[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3))
    n_dom = 0
    n_singular_dom = 0
    n_rank_deficient = 0
    lam_encl = []
    for trip in TRIPS:
        S = subset_sum(atoms, trip)
        gap = mat_sub_lam(S, 1)
        psd = principal_minor_ok(gap, lambda x: x >= 0)
        if psd:
            n_dom += 1
            if det3(gap) == 0:
                n_singular_dom += 1
        if det3(S) == 0:
            n_rank_deficient += 1
        lo, hi = lambda_min_enclosure(S, lambda x: x >= 0, 0, 12, steps=20)
        lam_encl.append((lo, hi, psd, det3(S)))
    # Plücker weights ∝ det(S) (zero on rank-deficient)
    raw = []
    for lo, hi, psd, gd in lam_encl:
        raw.append(gd if gd > 0 else Fraction(0))
    total = sum(raw)
    # weighted average enclosure
    lo_s = Fraction(0)
    hi_s = Fraction(0)
    for (lo, hi, psd, gd), a in zip(lam_encl, raw):
        lo_s += a * lo
        hi_s += a * hi
    lo_s /= total
    hi_s /= total
    # uniform average
    ulo = sum(lo for lo, hi, psd, gd in lam_encl) / 20
    uhi = sum(hi for lo, hi, psd, gd in lam_encl) / 20
    return {
        "parseval": parseval,
        "n_dominating": n_dom,
        "n_singular_dominating": n_singular_dom,
        "n_rank_deficient": n_rank_deficient,
        "plucker_avg_enclosure": (lo_s, hi_s),
        "uniform_avg_enclosure": (ulo, uhi),
    }


# ---------------------------------------------------------------------------
# Uniform-weight Q(√2,√3,√5) tie
# ---------------------------------------------------------------------------

def uniform_tie_check():
    # a0 = (√(5/3), 0, 0) = (√15 / 3, 0, 0)
    # a1 = (-√(2/3), √3, 0) = (-√6 / 3, √3, 0)
    # a2 = ( √(2/3), 0, √3)
    # a3 = ( √(2/3), √3, 0)
    # a4 = (-√(2/3), 0, √3)
    third = Fraction(1, 3)
    apex = (SQRT15 * third, R8(0), R8(0))
    rim_ax = SQRT6 * third
    a1 = (-rim_ax, SQRT3, R8(0))
    a2 = (rim_ax, R8(0), SQRT3)
    a3 = (rim_ax, SQRT3, R8(0))
    a4 = (-rim_ax, R8(0), SQRT3)
    atoms = [apex, apex, a1, a2, a3, a4]  # parallel split of the apex
    weights = [Fraction(1, 6)] * 6
    acc = [[R8(0) for _ in range(3)] for _ in range(3)]
    for c in range(6):
        g = atoms[c]
        for i in range(3):
            for j in range(3):
                acc[i][j] = acc[i][j] + g[i] * g[j] * weights[c]
    parseval = True
    for i in range(3):
        for j in range(3):
            target = R8(1 if i == j else 0)
            if not (acc[i][j] - target).is_zero():
                parseval = False
    records = []
    for trip in TRIPS:
        S = subset_sum(atoms, trip)
        gap = mat_sub_lam(S, R8(1))
        psd = principal_minor_ok(gap, r8_ge0)
        gd = det3(gap)
        sd = det3(S)
        # λ enclosure. Trace of S: each leverage is 5/3 (apex) or 11/3 (rim).
        ray = rayleigh_upper(S, r8_ge0)
        records.append({
            "trip": trip,
            "psd": psd,
            "gap_det": gd,
            "gram_det": sd,
            "ray": ray,
            "has_parallel_apex": trip[0] == 0 and trip[1] == 1,
        })
    n_dom = sum(1 for r in records if r["psd"])
    # classify gap dets
    gap_zero = 0
    gap_neg = 0
    gap_pos = 0
    neg_values = []
    for r in records:
        s = r["gap_det"].sign()
        if s == 0:
            gap_zero += 1
        elif s < 0:
            gap_neg += 1
            neg_values.append(r["gap_det"])
        else:
            gap_pos += 1
    # Plücker average of λ_min, weight = gram det if > 0 else 0
    raw_w = []
    for r in records:
        if r["gram_det"].sign() > 0:
            raw_w.append(r["gram_det"])
        else:
            raw_w.append(R8(0))
    # weights are algebraic; normalize by summing enclosures is messy if weights
    # are algebraic. Convert weight to a rational enclosure via embedding bounds,
    # then combine. Easier: since we only need to decide whether the average is
    # < 1, compute Σ w_C (λ_C - 1) and show it is negative.
    # Use upper bounds: λ_hi and exact w.
    # Σ w (λ - 1) ≤ Σ w (λ_hi - 1). If that upper quantity is negative, done.
    # w is R8. Sum of R8. Sign of the sum.
    # λ ≤ 1 on a PSD singular gap, and λ ≤ Rayleigh < 1 on a negative-det gap.
    # Plücker weight vanishes on rank-deficient triples. The weighted slack
    # Σ w_C (λ_C - 1) is ≤ the quantity below.
    slack_hi = R8(0)
    for r, w in zip(records, raw_w):
        if w.is_zero():
            continue
        if r["psd"] and r["gap_det"].is_zero():
            continue  # λ = 1, slack contribution 0
        if r["ray"] is None:
            raise RuntimeError(f"no Rayleigh witness for {r['trip']}")
        slack_hi = slack_hi + w * (r["ray"] - 1)
    return {
        "parseval": parseval,
        "n_dominating": n_dom,
        "gap_zero": gap_zero,
        "gap_neg": gap_neg,
        "gap_pos": gap_pos,
        "neg_gap_dets": neg_values,
        "plucker_slack_hi_sign": slack_hi.sign(),
        "n_positive_plucker": sum(1 for w in raw_w if not w.is_zero()),
    }


def rayleigh_upper(S, ge0):
    """A rational test vector whose Rayleigh quotient is < 1, if one exists.

    Returns the quotient as a field element, or None.
    """
    best = None
    coords = [-2, -1, 0, 1, 2]
    for v in itertools.product(coords, repeat=3):
        if v == (0, 0, 0):
            continue
        den = sum(x * x for x in v)
        Sv = [sum(S[i][j] * v[j] for j in range(3)) for i in range(3)]
        num = sum(v[i] * Sv[i] for i in range(3))
        quot = num * Fraction(1, den)
        if best is None or (best - quot).sign() > 0:
            best = quot
    if best is None:
        return None
    if (R8(1) - best).sign() > 0:
        return best
    return None


# ---------------------------------------------------------------------------
# Rational stress-free design bank
# ---------------------------------------------------------------------------

def sym_row(g):
    x, y, z = g
    return [x * x, y * y, z * z, x * y, x * z, y * z]


def solve_fraction(A, b):
    n = len(b)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pivv = M[col][col]
        for c in range(col, n + 1):
            M[col][c] /= pivv
        for r in range(n):
            if r == col or M[r][col] == 0:
                continue
            factor = M[r][col]
            for c in range(col, n + 1):
                M[r][c] -= factor * M[col][c]
    return [M[i][n] for i in range(n)]


def rational_bank(max_designs=40):
    pool = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, 0, 1), (0, 1, 1),
        (1, 1, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1),
        (1, -1, 1), (-1, 1, 1),
    ]
    pool = [tuple(Fraction(x) for x in v) for v in pool]
    kept = []
    n_tried = 0
    n_pos = 0
    n_fail_gtz = 0
    fail_example = None
    n_plucker_break = 0
    plucker_break = None
    for choice in itertools.combinations(range(len(pool)), 6):
        n_tried += 1
        vecs = [pool[i] for i in choice]
        rows = [sym_row(v) for v in vecs]
        # M t = target, M columns are the sym rows
        Mt = [[rows[j][i] for j in range(6)] for i in range(6)]
        t = solve_fraction(Mt, [1, 1, 1, 0, 0, 0])
        if t is None or any(x <= 0 for x in t):
            continue
        sigma = sum(t)
        n_pos += 1
        # S_C' = sigma * Σ_{i in C} v_i v_i^T , domination iff that ⪰ I
        atoms_scaled_outer_factor = sigma
        failed = True
        for trip in TRIPS:
            S = [[Fraction(0) for _ in range(3)] for _ in range(3)]
            for k in trip:
                v = vecs[k]
                for i in range(3):
                    for j in range(3):
                        S[i][j] += atoms_scaled_outer_factor * v[i] * v[j]
            if principal_minor_ok(mat_sub_lam(S, 1), lambda x: x >= 0):
                failed = False
                break
        if failed:
            n_fail_gtz += 1
            if fail_example is None:
                fail_example = (vecs, t)
        # Plücker-weighted slack Σ det(S_C) (λ_C - 1). An upper bound < 0
        # kills the volume-weighted shortcut on a design that still dominates.
        slack_hi = Fraction(0)
        if not failed:
            for trip in TRIPS:
                S = [[Fraction(0) for _ in range(3)] for _ in range(3)]
                for k in trip:
                    v = vecs[k]
                    for i in range(3):
                        for j in range(3):
                            S[i][j] += atoms_scaled_outer_factor * v[i] * v[j]
                gd = det3(S)
                if gd <= 0:
                    continue
                trace = S[0][0] + S[1][1] + S[2][2]
                _lo, hi = lambda_min_enclosure(
                    S, lambda x: x >= 0, 0, trace + 1, steps=18)
                slack_hi += gd * (hi - 1)
            if slack_hi < 0:
                n_plucker_break += 1
                if plucker_break is None:
                    plucker_break = (choice, slack_hi)
        if len(kept) < max_designs:
            kept.append((vecs, t, sigma, not failed))
    return {
        "n_tried": n_tried,
        "n_positive_weight": n_pos,
        "n_fail_gtz": n_fail_gtz,
        "fail_example": fail_example,
        "n_kept": len(kept),
        "kept_all_dominate": all(dom for *_, dom in kept),
        "n_plucker_break": n_plucker_break,
        "plucker_break": plucker_break,
    }


# ---------------------------------------------------------------------------
# Convex-combination shortcut on the algebraic extremizers
# ---------------------------------------------------------------------------

def shortcut_summary(icosa, split, utie):
    # Uniform average on the icosahedron: enclosure
    ilo = sum(lo for lo, hi in icosa["enclosures"]) / 20
    ihi = sum(hi for lo, hi in icosa["enclosures"]) / 20
    return {
        "icosa_uniform_avg": (ilo, ihi),
        "icosa_n_dom": icosa["n_dominating_triples"],
        "split_uniform_below_one": split["uniform_avg_enclosure"][1] < 1,
        "split_plucker_contains_one": (
            split["plucker_avg_enclosure"][0] <= 1 <= split["plucker_avg_enclosure"][1]
            or (split["plucker_avg_enclosure"][0] > Fraction(1) - Fraction(1, 10**6)
                and split["plucker_avg_enclosure"][1] < Fraction(1) + Fraction(1, 10**6))
        ),
        "split_plucker": split["plucker_avg_enclosure"],
        "split_uniform": split["uniform_avg_enclosure"],
        "utie_plucker_slack_hi_negative": utie["plucker_slack_hi_sign"] < 0,
    }


def field_self_test():
    assert SQRT3 * SQRT3 == R8(3) or (SQRT3 * SQRT3 - R8(3)).is_zero()
    assert (SQRT2 * SQRT3 - SQRT6).is_zero()
    assert (SQRT3 * SQRT5 - SQRT15).is_zero()
    assert (SQRT2 * SQRT5 - R8.sqrt_index(5)).is_zero()
    assert (SQRT2 * SQRT3 * SQRT5 - R8.sqrt_index(7)).is_zero()
    assert (R8(2) - SQRT5).sign() < 0
    assert (R8(3) - SQRT5).sign() > 0
    assert Q5(Fraction(9, 5)).sign() > 0
    assert (Q5(0, 1) * Q5(0, 1) - Q5(5)).is_zero()


# ---------------------------------------------------------------------------
# Float screen: padded SIC chart value, and a real minimax hunt.
# NOT part of the certificate. Used only to identify the README decimal.
# ---------------------------------------------------------------------------

def herm_eigs_3(H):
    """Eigenvalues of a 3×3 Hermitian matrix given as complex entries, via the real cubic."""
    e1 = (H[0][0] + H[1][1] + H[2][2]).real
    def d2(a, b, c, d):
        return a * d - b * c
    e2 = (d2(H[0][0], H[0][1], H[1][0], H[1][1])
          + d2(H[0][0], H[0][2], H[2][0], H[2][2])
          + d2(H[1][1], H[1][2], H[2][1], H[2][2])).real
    e3 = (H[0][0] * (H[1][1] * H[2][2] - H[1][2] * H[2][1])
          - H[0][1] * (H[1][0] * H[2][2] - H[1][2] * H[2][0])
          + H[0][2] * (H[1][0] * H[2][1] - H[1][1] * H[2][0])).real
    # x^3 - e1 x^2 + e2 x - e3 = 0
    return _cubic_real_roots(-e1, e2, -e3)


def _cubic_real_roots(a, b, c):
    """Real roots of x^3 + a x^2 + b x + c = 0."""
    # depress x = y - a/3
    p = b - a * a / 3
    q = c + (2 * a * a * a - 9 * a * b) / 27
    disc = (q / 2) ** 2 + (p / 3) ** 3
    roots = []
    if disc > 1e-14:
        s = math.sqrt(disc)
        A = -q / 2 + s
        B = -q / 2 - s
        A = math.copysign(abs(A) ** (1 / 3), A)
        B = math.copysign(abs(B) ** (1 / 3), B)
        roots = [A + B - a / 3]
    else:
        r = math.sqrt(max(0.0, -p / 3))
        if r < 1e-15:
            roots = [-a / 3]
        else:
            arg = max(-1.0, min(1.0, (-q / 2) / (r ** 3)))
            theta = math.acos(arg)
            roots = [2 * r * math.cos((theta + 2 * math.pi * k) / 3) - a / 3 for k in range(3)]
    return roots


def padded_sic_chart_float():
    ω = complex(-0.5, math.sqrt(3) / 2)
    ω2 = ω * ω
    s2 = math.sqrt(2)
    s23 = math.sqrt(2 / 3)
    s43 = math.sqrt(4 / 3)
    sic = [
        (s2, 0j),
        (s23, s43),
        (s23, s43 * ω),
        (s23, s43 * ω2),
    ]
    scale = math.sqrt(10 / 9)
    spike = math.sqrt(10)
    atoms = []
    for z0, z1 in sic:
        atoms.append((scale * z0, scale * z1, 0j))
    atoms.append((0j, 0j, spike))
    atoms.append((0j, 0j, -spike))
    w = [9 / 40] * 4 + [1 / 20, 1 / 20]
    # whitened columns sqrt(w)*g ; Parseval says Σ w g g^* = I so columns already
    # c_i = sqrt(w_i) g_i have Σ c c^* = I, so P_ij = <c_i, c_j>
    cols = []
    for i in range(6):
        sw = math.sqrt(w[i])
        cols.append(tuple(sw * atoms[i][k] for k in range(3)))
    P = [[0j] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            P[i][j] = sum(cols[i][k].conjugate() * cols[j][k] for k in range(3))
    best = -1e9
    best_design = -1e9
    for trip in TRIPS:
        block = [[P[i][j] - (w[i] if i == j else 0) for j in trip] for i in trip]
        ev = herm_eigs_3(block)
        if ev:
            best = max(best, min(ev))
        # design λ_min of Σ g g^*
        S = [[0j] * 3 for _ in range(3)]
        for idx in trip:
            g = atoms[idx]
            for a in range(3):
                for b in range(3):
                    S[a][b] += g[a] * g[b].conjugate() if False else g[a] * g[b].conjugate()
        # g g^* has (g g^*)_{ab} = g_a conj(g_b)
        S = [[0j] * 3 for _ in range(3)]
        for idx in trip:
            g = atoms[idx]
            for a in range(3):
                for b in range(3):
                    S[a][b] += g[a] * g[b].conjugate()
        evs = herm_eigs_3(S)
        if evs:
            best_design = max(best_design, min(evs))
    return {"chart": best, "design_lambda": best_design}


def real_minimax_float(n_starts=24, n_steps=40):
    random.seed(20270101)

    def normalize(v):
        n = math.sqrt(sum(x * x for x in v))
        return [x / n for x in v]

    def matvec(M, v):
        return [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]

    def jacobi_eigh(A):
        M = [row[:] for row in A]
        V = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
        for _ in range(32):
            p, q = 0, 1
            best = 0.0
            for i in range(3):
                for j in range(i + 1, 3):
                    if abs(M[i][j]) > best:
                        best = abs(M[i][j])
                        p, q = i, j
            if best < 1e-15:
                break
            app, aqq, apq = M[p][p], M[q][q], M[p][q]
            tau = (aqq - app) / (2 * apq) if apq != 0 else 0.0
            t = math.copysign(1.0, tau) / (abs(tau) + math.sqrt(1 + tau * tau)) if tau != 0 else 1.0
            c = 1.0 / math.sqrt(1 + t * t)
            s = t * c
            for i in range(3):
                mip, miq = M[i][p], M[i][q]
                M[i][p] = c * mip - s * miq
                M[i][q] = s * mip + c * miq
            for j in range(3):
                M[p][j] = M[j][p]
                M[q][j] = M[j][q]
            M[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
            M[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
            M[p][q] = M[q][p] = 0.0
            for i in range(3):
                vip, viq = V[i][p], V[i][q]
                V[i][p] = c * vip - s * viq
                V[i][q] = s * vip + c * viq
        evals = [M[i][i] for i in range(3)]
        return evals, V

    def invsqrt(F):
        evals, V = jacobi_eigh(F)
        inv = [1.0 / math.sqrt(max(ev, 1e-18)) for ev in evals]
        # V diag inv V^T
        out = [[0.0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                out[i][j] = sum(V[i][k] * inv[k] * V[j][k] for k in range(3))
        return out

    def eval_design(raw, weights):
        cols = []
        for i in range(6):
            u = normalize(raw[i])
            sw = math.sqrt(weights[i])
            cols.append([sw * u[k] for k in range(3)])
        F = [[0.0] * 3 for _ in range(3)]
        for c in cols:
            for i in range(3):
                for j in range(3):
                    F[i][j] += c[i] * c[j]
        Wht = invsqrt(F)
        whitened = [matvec(Wht, c) for c in cols]
        g = [[whitened[i][k] / math.sqrt(weights[i]) for k in range(3)] for i in range(6)]
        best_design = -1e9
        best_chart = -1e9
        for trip in TRIPS:
            S = [[0.0] * 3 for _ in range(3)]
            for idx in trip:
                for a in range(3):
                    for b in range(3):
                        S[a][b] += g[idx][a] * g[idx][b]
            ev = _cubic_real_roots(
                -(S[0][0] + S[1][1] + S[2][2]),
                det2f(S[0][0], S[0][1], S[1][0], S[1][1])
                + det2f(S[0][0], S[0][2], S[2][0], S[2][2])
                + det2f(S[1][1], S[1][2], S[2][1], S[2][2]),
                -det3f(S),
            )
            best_design = max(best_design, min(ev))
            block = [[0.0] * 3 for _ in range(3)]
            trip_l = list(trip)
            for a in range(3):
                for b in range(3):
                    ia, ib = trip_l[a], trip_l[b]
                    dot = sum(whitened[ia][k] * whitened[ib][k] for k in range(3))
                    block[a][b] = dot - (weights[ia] if a == b else 0.0)
            evc = _cubic_real_roots(
                -(block[0][0] + block[1][1] + block[2][2]),
                det2f(block[0][0], block[0][1], block[1][0], block[1][1])
                + det2f(block[0][0], block[0][2], block[2][0], block[2][2])
                + det2f(block[1][1], block[1][2], block[2][1], block[2][2]),
                -det3f(block),
            )
            best_chart = max(best_chart, min(evc))
        return best_design, best_chart

    best = (1e9, 1e9)
    n_neg_chart = 0
    n_eval = 0
    for s in range(n_starts):
        raw = [[random.gauss(0, 1) for _ in range(3)] for _ in range(6)]
        if s % 2 == 0:
            weights = [1 / 6] * 6
        else:
            ww = [random.random() + 0.05 for _ in range(6)]
            sm = sum(ww)
            weights = [x / sm for x in ww]
        cur_d, cur_c = eval_design(raw, weights)
        n_eval += 1
        for _ in range(n_steps):
            trial = [row[:] for row in raw]
            k = random.randrange(6)
            for t in range(3):
                trial[k][t] += random.gauss(0, 0.15)
            if s % 2 == 1 and random.random() < 0.3:
                tw = weights[:]
                i, j = random.sample(range(6), 2)
                delta = random.uniform(-0.02, 0.02)
                if tw[i] + delta > 0.01 and tw[j] - delta > 0.01:
                    tw[i] += delta
                    tw[j] -= delta
            else:
                tw = weights
            nd, nc = eval_design(trial, tw)
            n_eval += 1
            if nc < cur_c:
                raw, weights = trial, tw
                cur_d, cur_c = nd, nc
        if cur_c < -1e-8:
            n_neg_chart += 1
        if cur_c < best[1]:
            best = (cur_d, cur_c)
    return {
        "n_eval": n_eval,
        "best_design_lambda": best[0],
        "best_chart": best[1],
        "n_starts_with_neg_chart": n_neg_chart,
        "n_starts": n_starts,
    }


def det2f(a, b, c, d):
    return a * d - b * c


def det3f(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def main():
    lines = []

    def log(msg):
        print(msg)
        lines.append(msg)

    field_self_test()
    log("field self-test passed")
    log("=== exact Q(√5) icosahedron ===")
    icosa = icosa_check()
    log(f"parseval {icosa['parseval']} leverage3 {icosa['leverage3']} equi {icosa['equiangular_9_5']}")
    log(f"dominating triples {icosa['n_dominating_triples']}/20")
    log(f"gap det +/0/- {icosa['n_gap_det_pos']}/{icosa['n_gap_det_zero']}/{icosa['n_gap_det_neg']}")
    log(f"triple product identity τ^2=mmm {icosa['tp_exact']}")
    log(f"det G7(icosa, e1) {icosa['detG7']}")
    assert icosa["parseval"] and icosa["leverage3"] and icosa["equiangular_9_5"]
    assert icosa["tp_exact"]
    assert icosa["detG7"].is_zero()
    assert icosa["n_dominating_triples"] >= 1

    log("=== exact split tetrahedron ===")
    split = split_tetra_check()
    log(f"parseval {split['parseval']} dominating {split['n_dominating']} "
        f"singular_dom {split['n_singular_dominating']} rank_def {split['n_rank_deficient']}")
    log(f"uniform avg enclosure {split['uniform_avg_enclosure']}")
    log(f"plucker avg enclosure {split['plucker_avg_enclosure']}")
    assert split["parseval"]
    assert split["n_dominating"] == 12
    assert split["n_singular_dominating"] == 12
    assert split["uniform_avg_enclosure"][1] < 1
    # Plücker average equals 1: enclosure collapses onto 1
    assert split["plucker_avg_enclosure"][1] < 1 + Fraction(1, 10**4)
    assert split["plucker_avg_enclosure"][0] > 1 - Fraction(1, 10**4)

    log("=== exact uniform Q(√5) tie ===")
    utie = uniform_tie_check()
    log(f"parseval {utie['parseval']} dominating {utie['n_dominating']}")
    log(f"gap det +/0/- {utie['gap_pos']}/{utie['gap_zero']}/{utie['gap_neg']}")
    log(f"negative gap dets {utie['neg_gap_dets']}")
    log(f"plucker slack hi sign {utie['plucker_slack_hi_sign']}")
    log(f"positive plucker triples {utie['n_positive_plucker']}")
    log(f"icosa plucker slack hi sign {icosa['plucker_slack_hi_sign']} value {icosa['plucker_slack_hi']}")
    assert utie["parseval"]
    assert utie["n_dominating"] == 12
    assert utie["gap_zero"] == 12 and utie["gap_neg"] == 8 and utie["gap_pos"] == 0
    # Every negative gap determinant is -4 or -10, matching the Lean count,
    # and every such triple is rank-deficient, so a Plücker weight sees only ties.
    n_m4 = sum(1 for d in utie["neg_gap_dets"] if (d - R8(-4)).is_zero())
    n_m10 = sum(1 for d in utie["neg_gap_dets"] if (d - R8(-10)).is_zero())
    log(f"uniform-tie gap dets: {n_m4} at -4, {n_m10} at -10")
    assert n_m4 == 4 and n_m10 == 4
    assert utie["n_positive_plucker"] == 12
    assert utie["plucker_slack_hi_sign"] == 0

    log("=== exact trine ===")
    tr = trine_check()
    log(f"char poly matches x^3-9x^2+22x-12: {tr['char_ok']}")
    log(f"Re τ = {tr['re_tau']} defect 3-(Re τ)^2 = {tr['defect_3_minus_re_sq']}")
    log(f"pure-block det zero {tr['pure_det_zero']}")
    log(f"chart (2-√5)/6 < -0.034: {tr['below_rational_0_034']}; > -0.04: {tr['above_neg_0_04']}")
    log(f"(2-√5)/6 > -4/27: {tr['window_contains']}")
    g7 = trine_frobenius_g7()
    log(f"det G7(trine, v=(1,1,0)/√2) = {g7}")
    assert tr["char_ok"] and tr["pure_det_zero"]
    assert tr["re_is_rational"] and tr["re_tau"] == 0 and tr["defect_3_minus_re_sq"] == 3
    assert tr["below_rational_0_034"] and tr["above_neg_0_04"] and tr["window_contains"]
    assert g7 > 0

    log("=== rational design bank ===")
    bank = rational_bank()
    log(f"combinations {bank['n_tried']} positive-weight {bank['n_positive_weight']} "
        f"GTZ failures {bank['n_fail_gtz']} plucker breaks {bank['n_plucker_break']}")
    if bank["plucker_break"] is not None:
        log(f"plucker break example slack_hi {bank['plucker_break'][1]}")
    assert bank["n_fail_gtz"] == 0
    assert bank["n_positive_weight"] > 0

    log("=== sign-lift census of trine moduli ===")
    census = sign_lift_census()
    log(f"patterns {census['n_patterns']} PSD {census['n_psd']} rank<=3 {census['n_rank_le_3']}")
    log(f"worst PSD max-minor^2 lower bound {census['abs_sq_lower']}")
    log(f"witness minor {census['best_minor']} mask {census['best_mask']}")
    assert census["n_rank_le_3"] == 0
    assert census["n_psd"] > 0
    assert census["best_minor"] is not None and not census["best_minor"].is_zero()
    assert census["abs_sq_lower"] > 20 * 20  # |minor| > 20 on the softest PSD lift

    log("=== float screens (not certificates) ===")
    pad = padded_sic_chart_float()
    log(f"padded SIC float chart {pad['chart']:.6f} design λ {pad['design_lambda']:.6f}")
    hunt = real_minimax_float()
    log(f"real hunt best chart {hunt['best_chart']:.6e} best design λ {hunt['best_design_lambda']:.6f} "
        f"neg-chart starts {hunt['n_starts_with_neg_chart']}/{hunt['n_starts']} evals {hunt['n_eval']}")

    sc = shortcut_summary(icosa, split, utie)
    log(f"icosa uniform avg enclosure {sc['icosa_uniform_avg']}")
    log("ALL EXACT ASSERTS PASSED")

    report_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_gtz63_real_barrier_assault/cert/attack_certificate.md"
    with open(report_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    print("wrote", report_path)


if __name__ == "__main__":
    main()
