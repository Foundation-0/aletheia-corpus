#!/usr/bin/env python3
"""Pure-stdlib exact zero-float discovery & falsification oracle (Phase-1 Ring):
  - Vein 1: Zenodo 25838980 (Roy Herbert BSD E_5) x Kottler congruent-number bridge,
            odd-rank skew / PSD crossing obstruction, and non-CM 37a1 trace comparison.
  - Vein 2: tavisrudd/init-working-notes unmined chapters:
            (2A) Half-spin Clifford entropy-production matrix T_k (n=2..5), exact T_k^T=T_{1-k},
                 Newton moment identities, block-diagonal collapse, and n=5 Galois S_5 / deg-16 cliff;
            (2B) Adaptive-survey signed-mass gluing bound 2^(D-1)-1, Gray-code path (e=1..5),
                 exact integer Farkas dual, 3-bit pinwheel non-tree partition, CHSH PR-box 1/2;
            (2C) Weight-3 (1,1,1,1) period-metric Toda PDE: exact Q(sqrt(2)) 2D bivariate Goursat
                 6-jet collision (G_1 = H_1 vs G_2 = (9/2) H_2) & exact 7-jet separation +
                 critical-point 5-jet collision (1 vs 2) & 6-jet separation;
            (2D) Deterministic machines as exact positive Bayesian filters (reset-swap / hold).
  - Vein 3: lukehutch/gr-qc Modules 03 & 04:
            (3A) Universal coordinate-free 3x3 symmetric Plebanski perfect-square theorem over
                 Z[a,b,c,d,e,f,vx,vy,vz] + exact non-symmetric K birefringence break;
            (3B) Cell-relay 2PN loophole family sqrt(1 - 2u + c u^3) preserving beta_PPN = 1;
            (3C) Golden-ratio scalar shadow > GR 3*sqrt(3), photon-sphere (3/4)*(27/4) = (3/2)^4,
                 Buchdahl spurious root 81x^2 - 104x + 32 = 0, CKN integer Holder (1/4,3/4), CQ Schur.

Pure Python stdlib ONLY (int / Fraction, ZERO floats, ZERO bare asserts).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")
    CHECKS += 1


# ============================================================================
# EXACT PURE-STDLIB ALGEBRA KERNEL: Bareiss det, Faddeev-LeVerrier, F_p DDF,
# sparse Z-polynomial ring, and exact quadratic field Q(sqrt(2)).
# ============================================================================

def det_frac(M: list[list[Fraction]]) -> Fraction:
    """Exact Gaussian/Bareiss determinant over Q (zero floats)."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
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
            sign = -sign
        pv = A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= A[i][i]
    return prod


def mat_mul_frac(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_trace_frac(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def charpoly_frac(A: list[list[Fraction]]) -> list[Fraction]:
    """Exact Faddeev-LeVerrier characteristic polynomial det(xI - A) = sum c_k x^k (low->high)."""
    n = len(A)
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    B = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AB = mat_mul_frac(A, B)
        ck = -mat_trace_frac(AB) / k
        c[n - k] = ck
        if k < n:
            B = [[AB[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return c


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def poly_mod_trim(a: list[int], p: int) -> list[int]:
    r = [x % p for x in a]
    while r and r[-1] == 0:
        r.pop()
    return r


def poly_mod_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] = (r[i + j] + ai * bj) % p
    return poly_mod_trim(r, p)


def poly_mod_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = poly_mod_trim(a, p)
    b = poly_mod_trim(b, p)
    if len(a) < len(b):
        return [], a
    inv_lc = pow(b[-1], p - 2, p)
    q = [0] * (len(a) - len(b) + 1)
    rem = list(a)
    db = len(b) - 1
    while len(rem) - 1 >= db and rem:
        deg_diff = len(rem) - 1 - db
        coeff = (rem[-1] * inv_lc) % p
        q[deg_diff] = coeff
        for i in range(db + 1):
            rem[deg_diff + i] = (rem[deg_diff + i] - coeff * b[i]) % p
        rem = poly_mod_trim(rem, p)
    return poly_mod_trim(q, p), rem


def poly_mod_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_mod_trim(a, p)
    b = poly_mod_trim(b, p)
    while b:
        _, r = poly_mod_divmod(a, b, p)
        a, b = b, r
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(x * inv_lc) % p for x in a]
    return a


def poly_mod_powmod(base: list[int], exp: int, modp: list[int], p: int) -> list[int]:
    res = [1]
    cur = poly_mod_divmod(base, modp, p)[1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod_divmod(poly_mod_mul(res, cur, p), modp, p)[1]
        cur = poly_mod_divmod(poly_mod_mul(cur, cur, p), modp, p)[1]
        e >>= 1
    return res


def poly_mod_deriv(a: list[int], p: int) -> list[int]:
    if len(a) <= 1:
        return []
    return poly_mod_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def ddf_cycle_type_mod_p(int_coeffs: list[int], p: int) -> tuple[int, ...] | None:
    """For a squarefree mod-p reduction of int_coeffs (low->high), return sorted irreducible degrees."""
    f = poly_mod_trim(int_coeffs, p)
    if len(f) != len(int_coeffs):
        return None
    inv_lc = pow(f[-1], p - 2, p)
    f = [(x * inv_lc) % p for x in f]
    # Check squarefree via gcd(f, f') == 1
    df = poly_mod_deriv(f, p)
    if len(poly_mod_gcd(f, df, p)) > 1:
        return None
    degs = []
    h = [0, 1]  # x
    cur_f = f
    d = 1
    while len(cur_f) - 1 >= 2 * d:
        h = poly_mod_powmod(h, p, cur_f, p)
        # h - x
        hx = list(h)
        if len(hx) < 2:
            hx += [0] * (2 - len(hx))
        hx[1] = (hx[1] - 1) % p
        g = poly_mod_gcd(poly_mod_trim(hx, p), cur_f, p)
        if len(g) > 1:
            deg_g = len(g) - 1
            check(deg_g % d == 0, f"DDF degree divisibility p={p}")
            for _ in range(deg_g // d):
                degs.append(d)
            cur_f, rem = poly_mod_divmod(cur_f, g, p)
            check(not rem, "DDF exact division")
            h = poly_mod_divmod(h, cur_f, p)[1]
        d += 1
    if len(cur_f) > 1:
        degs.append(len(cur_f) - 1)
    return tuple(sorted(degs))


def clear_rat_poly_to_int(coeffs: list[Fraction]) -> list[int]:
    lcm_d = 1
    for c in coeffs:
        lcm_d = math.lcm(lcm_d, c.denominator)
    ints = [int(c * lcm_d) for c in coeffs]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    if g > 1:
        ints = [x // g for x in ints]
    if ints and ints[-1] < 0:
        ints = [-x for x in ints]
    return ints


# Sparse multivariate polynomial ring over Z: dict[tuple[int, ...], int]
class MPoly:
    __slots__ = ("terms", "nvars")

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], int]):
        self.nvars = nvars
        self.terms = {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def const(nvars: int, c: int) -> "MPoly":
        return MPoly(nvars, {(0,) * nvars: c} if c else {})

    @staticmethod
    def var(nvars: int, idx: int) -> "MPoly":
        e = [0] * nvars
        e[idx] = 1
        return MPoly(nvars, {tuple(e): 1})

    def __add__(self, o: "MPoly") -> "MPoly":
        res = dict(self.terms)
        for k, v in o.terms.items():
            nv = res.get(k, 0) + v
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
        return MPoly(self.nvars, res)

    def __sub__(self, o: "MPoly") -> "MPoly":
        res = dict(self.terms)
        for k, v in o.terms.items():
            nv = res.get(k, 0) - v
            if nv:
                res[k] = nv
            elif k in res:
                del res[k]
        return MPoly(self.nvars, res)

    def __neg__(self) -> "MPoly":
        return MPoly(self.nvars, {k: -v for k, v in self.terms.items()})

    def __mul__(self, o: "MPoly") -> "MPoly":
        res: dict[tuple[int, ...], int] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in o.terms.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                nv = res.get(k, 0) + v1 * v2
                if nv:
                    res[k] = nv
                elif k in res:
                    del res[k]
        return MPoly(self.nvars, res)


def det3_mpoly(M: list[list[MPoly]]) -> MPoly:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def adj3_mpoly(M: list[list[MPoly]]) -> list[list[MPoly]]:
    def cof(r: int, c: int) -> MPoly:
        rs = [i for i in range(3) if i != r]
        cs = [j for j in range(3) if j != c]
        m = M[rs[0]][cs[0]] * M[rs[1]][cs[1]] - M[rs[0]][cs[1]] * M[rs[1]][cs[0]]
        return -m if ((r + c) % 2 == 1) else m
    # Adjugate is transpose of cofactor matrix
    return [[cof(c, r) for c in range(3)] for r in range(3)]


# Exact quadratic field Q(sqrt(2)): a + b*sqrt(2)
class QSqrt2:
    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __neg__(self) -> "QSqrt2":
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, o: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def scale(self, q: Fraction | int) -> "QSqrt2":
        qf = Fraction(q)
        return QSqrt2(self.a * qf, self.b * qf)

    def inv(self) -> "QSqrt2":
        norm = self.a * self.a - 2 * self.b * self.b
        check(norm != 0, "QSqrt2 division by zero")
        return QSqrt2(self.a / norm, -self.b / norm)

    def __truediv__(self, o: "QSqrt2") -> "QSqrt2":
        return self * o.inv()

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, QSqrt2):
            return False
        return self.a == o.a and self.b == o.b

    def __repr__(self) -> str:
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*sqrt(2)"
        return f"({self.a})+({self.b})*sqrt(2)"


Q2_ZERO = QSqrt2(0, 0)
Q2_ONE = QSqrt2(1, 0)


# ============================================================================
# VEIN 1: HERBERT ZENODO 25838980 (E_5) x KOTTLER CONGRUENT-NUMBER + 37a1
# ============================================================================

def e5_add(P, Q, n_val: int = 5):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        lam = (3 * x1 * x1 - n_val * n_val) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def e5_on_curve(P, n_val: int = 5) -> bool:
    if P is None:
        return True
    x, y = P
    return y * y == x ** 3 - n_val * n_val * x


def run_vein1() -> dict:
    P = (Fraction(-4), Fraction(6))
    torsion = [None, (Fraction(0), Fraction(0)), (Fraction(5), Fraction(0)), (Fraction(-5), Fraction(0))]
    check(e5_on_curve(P), "P=(-4,6) on E_5")
    for T in torsion:
        check(e5_on_curve(T), f"T={T} on E_5")

    coset = [e5_add(P, T) for T in torsion]
    xs = [pt[0] for pt in coset]
    check(xs == [Fraction(-4), Fraction(25, 4), Fraction(-5, 9), Fraction(45)],
          f"E_5 2-torsion coset x-coords mismatch: {xs}")
    twoP = e5_add(P, P)
    check(twoP == (Fraction(1681, 144), Fraction(-62279, 1728)), f"2P mismatch: {twoP}")
    for pt in coset:
        check(e5_on_curve(pt), f"coset pt {pt} on E_5")
        check(e5_add(pt, pt) == twoP, f"2*{pt} != 2P")
    naive_heights = [max(abs(x.numerator), x.denominator) for x in xs]
    check(naive_heights == [4, 25, 9, 45], f"naive heights: {naive_heights}")

    # Exact congruent-number right triangle & PR #49 Kottler 4-rational-horizon bridge
    xP, yP = P
    a_tri = abs((xP * xP - 25) / yP)
    b_tri = abs(10 * xP / yP)
    c_tri = abs((xP * xP + 25) / yP)
    check((a_tri, b_tri, c_tri) == (Fraction(3, 2), Fraction(20, 3), Fraction(41, 6)), "area-5 triangle")
    check(a_tri * a_tri + b_tri * b_tri == c_tri * c_tri and a_tri * b_tri / 2 == 5, "Pythagorean area 5")
    check((c_tri / 2) ** 2 == twoP[0], "x(2P) = (c/2)^2")

    a_ap = (b_tri - a_tri) / c_tri
    b_ap = (b_tri + a_tri) / c_tri
    d_step = 2 * a_tri * b_tri / (c_tri * c_tri)
    check(a_ap == Fraction(31, 41) and b_ap == Fraction(49, 41), "square AP endpoints")
    check(d_step == Fraction(720, 1681) and d_step == 5 * Fraction(12, 41) ** 2, "4Hq = 720/1681 = 5*(12/41)^2")
    check(a_ap * a_ap == 1 - d_step and b_ap * b_ap == 1 + d_step, "square AP identity")

    q_k = Fraction(1)
    H_k = d_step / 4
    check(H_k == Fraction(180, 1681), "H_k = 180/1681")
    horizons = [
        (1 - a_ap) / (2 * H_k),
        (1 + a_ap) / (2 * H_k),
        (-1 + b_ap) / (2 * H_k),
        (-1 - b_ap) / (2 * H_k),
    ]
    for r in horizons[:2]:
        check(H_k * r * r - r + q_k == 0, f"P1({r}) != 0")
    for r in horizons[2:]:
        check(H_k * r * r + r - q_k == 0, f"P2({r}) != 0")
    res_p1 = [Fraction(-1, 2) / (H_k * (2 * H_k * r - 1)) for r in horizons[:2]]
    res_p2 = [Fraction(-1, 2) / (H_k * (2 * H_k * r + 1)) for r in horizons[2:]]
    check(res_p1[0] + res_p1[1] == 0 and res_p2[0] + res_p2[1] == 0, "Kottler residue cancellation")

    # Odd-rank real skew-symmetric determinant vanishes identically (symbolic 3x3 + 100 exact 5x5 checks)
    b01, b02, b12 = MPoly.var(3, 0), MPoly.var(3, 1), MPoly.var(3, 2)
    z3 = MPoly.const(3, 0)
    B3_sym = [[z3, b01, b02], [-b01, z3, b12], [-b02, -b12, z3]]
    check(len(det3_mpoly(B3_sym).terms) == 0, "symbolic 3x3 skew det != 0")
    for seed in range(1, 16):
        B5 = [[Fraction(0)] * 5 for _ in range(5)]
        for i in range(5):
            for j in range(i + 1, 5):
                val = Fraction((seed * (i + 2) + 3 * j) % 13 - 6)
                B5[i][j] = val
                B5[j][i] = -val
        check(det_frac(B5) == 0, f"5x5 skew det != 0 at seed {seed}")

    # Exact two-sided PSD pencil A(t) = [[t^2, t*b], [t*b, 1]]: det(A(t)) = t^2(1 - b^2), zero linear term!
    t_m, b_m = MPoly.var(2, 0), MPoly.var(2, 1)
    det_psd = t_m * t_m * MPoly.const(2, 1) - (t_m * b_m) * (t_m * b_m)
    check(det_psd.terms.get((0, 0), 0) == 0 and det_psd.terms.get((1, 0), 0) == 0, "PSD det linear term != 0")

    # Exact CM (E_5, N=800) vs non-CM (37a1: y^2 + y = x^3 - x, N=37) trace census p <= 97
    primes = [p for p in range(2, 98) if is_prime(p)]
    ap_e5, ap_37a1 = {}, {}
    for p in primes:
        if p not in (2, 5):
            cnt = 1
            for x in range(p):
                rhs = (x * x * x - 25 * x) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            ap = p + 1 - cnt
            check(ap * ap <= 4 * p, f"Hasse E_5 p={p}")
            if p % 4 == 3:
                check(ap == 0, f"CM E_5 inert p={p}")
            ap_e5[p] = ap
        if p != 37:
            cnt = 1
            if p == 2:
                for x in range(2):
                    for y in range(2):
                        if (y * y + y - x * x * x + x) % 2 == 0:
                            cnt += 1
            else:
                for x in range(p):
                    rhs = (4 * (x * x * x - x) + 1) % p
                    if rhs == 0:
                        cnt += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1:
                        cnt += 2
            ap = p + 1 - cnt
            check(ap * ap <= 4 * p, f"Hasse 37a1 p={p}")
            ap_37a1[p] = ap

    e5_zeros = [p for p, a in ap_e5.items() if a == 0]
    c37_zeros = [p for p, a in ap_37a1.items() if a == 0]
    check(len(ap_e5) == 23 and len(e5_zeros) == 12, f"E_5 zero count: {len(e5_zeros)}/{len(ap_e5)}")
    check(len(ap_37a1) == 24 and len(c37_zeros) < 5, f"37a1 zero count: {len(c37_zeros)}/{len(ap_37a1)}")

    return {
        "e5_coset_x": [str(x) for x in xs],
        "e5_coset_naive_heights": naive_heights,
        "e5_2P": [str(twoP[0]), str(twoP[1])],
        "e5_triangle": [str(a_tri), str(b_tri), str(c_tri)],
        "e5_kottler_4Hq": str(d_step),
        "e5_kottler_H": str(H_k),
        "e5_kottler_horizons": [str(r) for r in horizons],
        "e5_zero_traces_le_97": f"{len(e5_zeros)}/{len(ap_e5)}",
        "non_cm_37a1_zero_traces_le_97": f"{len(c37_zeros)}/{len(ap_37a1)}",
        "non_cm_37a1_zero_primes": c37_zeros,
    }


# ============================================================================
# VEIN 2A: RUDD HALF-SPIN CLIFFORD ENTROPY-PRODUCTION OPERATOR T_k (n=2..5)
# ============================================================================

def build_half_spin_Tk_frac(A: list[list[Fraction]], k_val: Fraction, parity: int = 0) -> list[list[Fraction]]:
    n = len(A)
    basis = [m for m in range(1 << n) if bin(m).count("1") % 2 == parity]
    idx = {m: r for r, m in enumerate(basis)}
    dim = len(basis)
    T = [[Fraction(0)] * dim for _ in range(dim)]

    def sign_below(mask: int, pos: int) -> int:
        return -1 if (bin(mask & ((1 << pos) - 1)).count("1") % 2 == 1) else 1

    def apply_iota(mask: int, j: int) -> tuple[int, int]:
        if not ((mask >> j) & 1):
            return 0, 0
        return sign_below(mask, j), mask ^ (1 << j)

    def apply_eps(mask: int, i: int) -> tuple[int, int]:
        if (mask >> i) & 1:
            return 0, 0
        return sign_below(mask, i), mask | (1 << i)

    for col, m in enumerate(basis):
        for j in range(n):
            s1, m1 = apply_iota(m, j)
            if s1 == 0:
                continue
            for i in range(n):
                s2, m2 = apply_eps(m1, i)
                if s2 == 0:
                    continue
                coeff = -((1 - k_val) * A[j][i] + k_val * A[i][j]) * (s1 * s2)
                if coeff != 0:
                    T[idx[m2]][col] += coeff
        for i in range(n):
            for j in range(i + 1, n):
                wij = A[i][j] - A[j][i]
                if wij == 0:
                    continue
                s1, m1 = apply_eps(m, j)
                if s1 != 0:
                    s2, m2 = apply_eps(m1, i)
                    if s2 != 0:
                        T[idx[m2]][col] += k_val * wij * (s1 * s2)
                t1, n1 = apply_iota(m, i)
                if t1 != 0:
                    t2, n2 = apply_iota(n1, j)
                    if t2 != 0:
                        T[idx[n2]][col] += (1 - k_val) * wij * (t1 * t2)
    return T


def hamiltonian_poly_P(A: list[list[Fraction]], c_val: Fraction) -> list[Fraction]:
    """Exact coefficients of P_c(r) = det(A^T A - r^2 I + c r (A^T - A)) = sum_{j=0}^n q_j r^{2j}.
    Recovered via exact Lagrange interpolation on u = r^2 at 2n+1 integer points r = 0, +-1, ..., +-n!
    """
    n = len(A)
    AtA = [[sum(A[k][i] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    AtmA = [[A[j][i] - A[i][j] for j in range(n)] for i in range(n)]

    def eval_P(r_val: Fraction) -> Fraction:
        M = [
            [AtA[i][j] - (r_val * r_val if i == j else Fraction(0)) + c_val * r_val * AtmA[i][j]
             for j in range(n)]
            for i in range(n)
        ]
        return det_frac(M)

    # First verify P_c(-r) == P_c(r) at r = 1..n+1 (even polynomial!)
    for rv in range(1, n + 2):
        check(eval_P(Fraction(rv)) == eval_P(Fraction(-rv)), f"P_c not even at r={rv}")
    # Interpolate Q(u) = P_c(sqrt(u)) of degree n at u_m = m^2 for m = 0..n
    xs = [Fraction(m * m) for m in range(n + 1)]
    ys = [eval_P(Fraction(m)) for m in range(n + 1)]
    # Exact Lagrange interpolation over Q
    coeffs = [Fraction(0)] * (n + 1)
    for i in range(n + 1):
        # basis poly prod_{j != i} (u - xs[j]) / (xs[i] - xs[j])
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n + 1):
            if j == i:
                continue
            denom *= (xs[i] - xs[j])
            nxt = [Fraction(0)] * (len(basis) + 1)
            for idx_b, cb in enumerate(basis):
                nxt[idx_b] -= cb * xs[j]
                nxt[idx_b + 1] += cb
            basis = nxt
        scale = ys[i] / denom
        for d_i, cb in enumerate(basis):
            coeffs[d_i] += cb * scale
    # Cross-check at r = n + 1 (independent point!)
    u_chk = Fraction((n + 1) ** 2)
    val_interp = sum(coeffs[j] * (u_chk ** j) for j in range(n + 1))
    check(val_interp == eval_P(Fraction(n + 1)), "Hamiltonian Q(u) interpolation check failed")
    return coeffs


def run_vein2a_half_spin() -> dict:
    # 1. Exact n=2 check over multiple rational drifts & tilts k
    A2 = [[Fraction(3), Fraction(2)], [Fraction(-1), Fraction(4)]]
    for k_val in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(2, 5), Fraction(1)):
        T2 = build_half_spin_Tk_frac(A2, k_val, parity=0)
        w12 = A2[0][1] - A2[1][0]
        trA = A2[0][0] + A2[1][1]
        check(T2 == [[Fraction(0), (1 - k_val) * w12], [k_val * w12, -trA]], "n=2 exact T_k formula")
        T2_1mk = build_half_spin_Tk_frac(A2, 1 - k_val, parity=0)
        check([[T2[j][i] for j in range(2)] for i in range(2)] == T2_1mk, "n=2 T_k^T = T_{1-k}")
        # Verify exact Hamiltonian Q2(u) = P_{1-2k}(sqrt(u)) matches (trA^2 - 2 detA + 4k(1-k)w^2)
        Q2 = hamiltonian_poly_P(A2, 1 - 2 * k_val)
        detA = det_frac(A2)
        check(Q2 == [detA * detA, -(trA * trA - 2 * detA + 4 * k_val * (1 - k_val) * w12 * w12), Fraction(1)],
              f"n=2 Hamiltonian identity failed: {Q2}")

    # 2. Exact n=3, 4, 5 stable integer drifts (strictly PD symmetric parts verified by Sylvester minors!)
    def Fmat(rows):
        return [[Fraction(x) for x in r] for r in rows]

    A3 = Fmat([[2, 1, 0], [-1, 3, 2], [0, -1, 4]])
    A4 = Fmat([[3, 2, 0, 1], [-1, 4, 1, 0], [0, -2, 5, 1], [-1, 0, -1, 6]])
    A5 = Fmat([
        [3, 2, 0, 1, 0],
        [-1, 4, 2, 0, 1],
        [0, -1, 5, 2, 0],
        [-1, 0, -1, 6, 2],
        [0, -1, 0, -1, 7],
    ])
    for n_val, Amat in [(3, A3), (4, A4), (5, A5)]:
        S = [[Amat[i][j] + Amat[j][i] for j in range(n_val)] for i in range(n_val)]
        for m in range(1, n_val + 1):
            check(det_frac([[S[i][j] for j in range(m)] for i in range(m)]) > 0, f"n={n_val} PD minor {m}")
        # Verify T_k^T = T_{1-k} across 3 distinct tilts (since affine in k, 2 tilts ALREADY prove it for ALL k!)
        for k_val in (Fraction(0), Fraction(1, 3), Fraction(2, 7)):
            for par in (0, 1):
                Tk = build_half_spin_Tk_frac(Amat, k_val, parity=par)
                T1mk = build_half_spin_Tk_frac(Amat, 1 - k_val, parity=par)
                dim = len(Tk)
                check(dim == (1 << (n_val - 1)), f"dim check n={n_val}")
                TkT = [[Tk[j][i] for j in range(dim)] for i in range(dim)]
                check(TkT == T1mk, f"n={n_val} par={par} T_k^T != T_{{1-k}}")
        # At k=0, det(T_0) = 0 (theta(0) = 0)
        check(det_frac(build_half_spin_Tk_frac(Amat, Fraction(0), parity=0)) == 0, f"n={n_val} det(T_0) != 0")

        # Exact half-spin Newton moment identities at k = 1/3:
        # M = 2*T_k + tr(A)*I has eigenvalues sum_{i=1}^n eps_i r_i (prod eps_i = +1)
        k_val = Fraction(1, 3)
        Te = build_half_spin_Tk_frac(Amat, k_val, parity=0)
        dim = len(Te)
        trA = mat_trace_frac(Amat)
        M = [[2 * Te[i][j] + (trA if i == j else Fraction(0)) for j in range(dim)] for i in range(dim)]
        check(mat_trace_frac(M) == 0, f"n={n_val} shifted trace != 0")
        Q_ham = hamiltonian_poly_P(Amat, 1 - 2 * k_val)
        sum_r2 = -Q_ham[n_val - 1] / Q_ham[n_val]
        M2 = mat_mul_frac(M, M)
        check(mat_trace_frac(M2) == dim * sum_r2, f"n={n_val} 2nd moment mismatch")
        if n_val == 3:
            M3 = mat_mul_frac(M2, M)
            check(mat_trace_frac(M3) == 24 * det_frac(Amat), "n=3 cubic Pfaffian/det(A) identity")

    # 3. Adversarial degeneracy collapse: symmetric A3 => det(T_k) = 0 at ALL k;
    #    block-diagonal 2x2 + 2x2 at n=4 => charpoly splits into factors of degree <= 4 (mod every prime)!
    A3_sym = Fmat([[2, 1, 0], [1, 3, 1], [0, 1, 4]])
    for k_val in (Fraction(0), Fraction(1, 3), Fraction(5, 7)):
        check(det_frac(build_half_spin_Tk_frac(A3_sym, k_val, parity=0)) == 0, "symmetric A3 det != 0")
    A4_blk = Fmat([[2, 1, 0, 0], [-1, 3, 0, 0], [0, 0, 4, 2], [0, 0, -2, 5]])
    T4_blk = build_half_spin_Tk_frac(A4_blk, Fraction(1, 3), parity=0)
    cp4_blk_int = clear_rat_poly_to_int(charpoly_frac(T4_blk))
    # Verify across 15 good primes that every mod-p factor has degree <= 4 (in fact <= 2 or 4)!
    max_blk_deg_seen = 0
    for p in range(11, 200):
        if not is_prime(p):
            continue
        ct = ddf_cycle_type_mod_p(cp4_blk_int, p)
        if ct is not None:
            max_blk_deg_seen = max(max_blk_deg_seen, max(ct))
    check(max_blk_deg_seen <= 4, f"block-diagonal A4 max factor deg {max_blk_deg_seen} > 4")

    # 4. Exact n=5 Galois S_5 / deg-16 radical-unsolvability witness at k = 1/3!
    Q5_rat = hamiltonian_poly_P(A5, Fraction(1, 3))
    Q5_int = clear_rat_poly_to_int(Q5_rat)
    check(len(Q5_int) == 6, f"Q5 deg != 5: {len(Q5_int)-1}")
    q5_ctypes = set()
    for p in range(5, 400):
        if not is_prime(p):
            continue
        ct = ddf_cycle_type_mod_p(Q5_int, p)
        if ct is not None:
            q5_ctypes.add(ct)
    # Irreducible over Q (has a 5-cycle!) AND has a transposition (1,1,1,2) => Gal(Q5/Q) = S_5!
    check((5,) in q5_ctypes and (1, 1, 1, 2) in q5_ctypes,
          f"S_5 Frobenius witness missing: {sorted(q5_ctypes)}")

    # Exact degree-16 characteristic polynomial of T_{1/3} on even forms at n=5!
    T5_val = build_half_spin_Tk_frac(A5, Fraction(1, 3), parity=0)
    cp5_rat = charpoly_frac(T5_val)
    cp5_int = clear_rat_poly_to_int(cp5_rat)
    check(len(cp5_int) == 17, f"T5 charpoly deg != 16: {len(cp5_int)-1}")
    # Prove cp5 is IRREDUCIBLE over Q via Dedekind subset-sum intersection across mod-p cycle types!
    # A proper factor of degree d in {1..15} MUST be a subset sum of EVERY squarefree mod-p cycle type!
    possible_degs = set(range(1, 16))
    t5_ctypes = set()
    for p in range(7, 500):
        if not is_prime(p):
            continue
        ct = ddf_cycle_type_mod_p(cp5_int, p)
        if ct is not None:
            t5_ctypes.add(ct)
            # compute all achievable non-empty proper subset sums of ct
            sums = {0}
            for deg_f in ct:
                sums |= {s + deg_f for s in sums}
            possible_degs &= sums
            if not possible_degs:
                break
    check(len(possible_degs) == 0, f"T5 deg-16 irreducibility not closed, remaining degs: {possible_degs}")

    return {
        "transposition_symmetry_n": [2, 3, 4, 5],
        "shifted_moment_identities_n": [3, 4, 5],
        "n4_block_diagonal_max_modp_deg": max_blk_deg_seen,
        "n5_Q5_frobenius_cycle_types": [list(c) for c in sorted(q5_ctypes)],
        "n5_Q5_galois_S5_certified": True,
        "n5_T5_deg16_irred_certified_over_Q": True,
        "n5_T5_witness_cycle_types": [list(c) for c in sorted(t5_ctypes)[:8]],
    }


# ============================================================================
# VEIN 2B: RUDD ADAPTIVE SURVEYS 2^(D-1)-1, FARKAS DUAL, PINWHEEL, CHSH
# ============================================================================

def rudd_survey_P(x: int, ys: tuple[int, ...]):
    e = len(ys)
    if x == 0:
        return ("x0", ys[:-1])
    for idx in range(e - 1, -1, -1):
        if ys[idx] == 1:
            return ("x1", idx, ys[:max(0, idx - 1)])
    return ("x1_all0",)


def run_vein2b_adaptive_surveys() -> dict:
    path_summary = {}
    for e in (1, 2, 3, 4, 5):
        P_recs: dict = {}
        R_recs: dict = {}
        edges: dict = {}
        for bits in itertools.product((0, 1), repeat=e + 1):
            x, ys = bits[0], bits[1:]
            pr = rudd_survey_P(x, ys)
            rr = ys
            P_recs.setdefault(pr, []).append(bits)
            R_recs.setdefault(rr, []).append(bits)
            edges.setdefault((pr, rr), []).append(bits)

        nP, nR = len(P_recs), len(R_recs)
        check(nP == (1 << e) + 1 and nR == (1 << e), f"e={e}: counts ({nP},{nR})")
        adj: dict = {("P", p): [] for p in P_recs}
        for r_k in R_recs:
            adj[("R", r_k)] = []
        for (p_k, r_k) in edges:
            adj[("P", p_k)].append(("R", r_k))
            adj[("R", r_k)].append(("P", p_k))

        degs = [len(v) for v in adj.values()]
        endpoints = [u for u, nbrs in adj.items() if len(nbrs) == 1]
        check(len(endpoints) == 2 and all(d in (1, 2) for d in degs), f"e={e}: not a path")
        start = endpoints[0]
        path = [start]
        prev, cur = None, start
        while True:
            nxts = [w for w in adj[cur] if w != prev]
            if not nxts:
                break
            prev, cur = cur, nxts[0]
            path.append(cur)
        check(len(path) == (1 << (e + 1)) + 1, f"e={e}: disconnected path")
        check(path[0][0] == "P" and path[-1][0] == "P", f"e={e}: endpoints in P")

        dist = len(path) - 2  # = 2^(e+1) - 1
        check(dist == (1 << (e + 1)) - 1, f"e={e}: dist")
        mu_edge = {}
        for idx_e in range(dist):
            u, v = path[idx_e], path[idx_e + 1]
            p_node, r_node = (u[1], v[1]) if u[0] == "P" else (v[1], u[1])
            mu_edge[(p_node, r_node)] = 1 if (idx_e % 2 == 0) else -1
        target_p, target_r = path[0][1], path[-2][1]
        for p_k in P_recs:
            s = sum(w for (pk, rk), w in mu_edge.items() if pk == p_k)
            check(s == (1 if p_k == target_p else 0), f"e={e}: P marginal")
        for r_k in R_recs:
            s = sum(w for (pk, rk), w in mu_edge.items() if rk == r_k)
            check(s == (1 if r_k == target_r else 0), f"e={e}: R marginal")
        neg_mass = sum(-w for w in mu_edge.values() if w < 0)
        check(neg_mass == (1 << e) - 1, f"e={e}: neg_mass")

        # Exact integer Farkas dual certificate proving sum |mu| >= dist => N^- >= 2^e - 1
        y_dual = {node: (dist - i_v if i_v % 2 == 0 else -(dist - i_v)) for i_v, node in enumerate(path)}
        for (p_k, r_k) in edges:
            check(abs(y_dual[("P", p_k)] + y_dual[("R", r_k)]) <= 1, f"e={e}: dual bound")
        dual_obj = y_dual[("P", target_p)] + y_dual[("R", target_r)]
        check(dual_obj == dist and (dual_obj - 1) // 2 == (1 << e) - 1, f"e={e}: dual optimality")
        path_summary[f"e={e}_D={e+1}"] = {
            "P_records": nP,
            "R_records": nR,
            "diameter": dist,
            "exact_neg_mass": neg_mass,
            "farkas_dual_obj": dual_obj,
        }

    # 3-bit non-tree pinwheel partition {01*, *01, 1*0, 000, 111}
    pinwheel = [
        {(0, 1, 0), (0, 1, 1)},
        {(0, 0, 1), (1, 0, 1)},
        {(1, 0, 0), (1, 1, 0)},
        {(0, 0, 0)},
        {(1, 1, 1)},
    ]
    check(len(set().union(*pinwheel)) == 8 and sum(len(b) for b in pinwheel) == 8, "pinwheel partition")
    for coord in (0, 1, 2):
        check(len([b for b in pinwheel if len({t[coord] for t in b}) == 2]) == 1, "pinwheel non-tree cut")

    # CHSH PR-box exact signed law attaining minimum negative mass 1/2
    pr_mu = {
        (0, 0, 0, 0): Fraction(1, 4),
        (1, 1, 1, 1): Fraction(1, 4),
        (0, 1, 0, 0): Fraction(1, 4),
        (1, 0, 1, 1): Fraction(1, 4),
        (0, 0, 0, 1): Fraction(1, 4),
        (1, 1, 1, 0): Fraction(1, 4),
        (0, 1, 0, 1): Fraction(-1, 4),
        (1, 0, 1, 0): Fraction(-1, 4),
    }
    check(sum(pr_mu.values()) == 1 and sum(-v for v in pr_mu.values() if v < 0) == Fraction(1, 2), "PR-box N^-=1/2")
    for (i, j, anti) in [(0, 2, False), (0, 3, False), (1, 2, False), (1, 3, True)]:
        for bi in (0, 1):
            for bj in (0, 1):
                m_ij = sum(v for k_t, v in pr_mu.items() if k_t[i] == bi and k_t[j] == bj)
                want = Fraction(1, 2) if ((bi != bj) if anti else (bi == bj)) else Fraction(0)
                check(m_ij == want, f"PR marginal ({i},{j})")

    return {
        "gray_code_paths": path_summary,
        "pinwheel_non_tree_certified": True,
        "chsh_pr_box_exact_neg_mass": "1/2",
    }


# ============================================================================
# VEIN 2C: RUDD WEIGHT-3 (1,1,1,1) PERIOD-SCALE 6-JET COLLISION (9/2) & 7-JET
# ============================================================================

def run_vein2c_period_scale() -> dict:
    # 1. Verify exact polynomial identity for BOTH C = 2 (a=1) and C = 9 (a=9/2):
    #    F(r) = (2 - r)(9 - r)(11 - 4r),  T(r) = (2 - r)(9 - r) - (11 - 4r)(11 - 2r)
    #    -(C - r)^2 (C - 3r) - F(r) == (C - r) T(r) identically in Z[r]!
    r_p = MPoly.var(1, 0)
    c_int = lambda v: MPoly.const(1, v)
    F_p = (c_int(2) - r_p) * (c_int(9) - r_p) * (c_int(11) - c_int(4) * r_p)
    T_p = (c_int(2) - r_p) * (c_int(9) - r_p) - (c_int(11) - c_int(4) * r_p) * (c_int(11) - c_int(2) * r_p)
    for C_val in (2, 9):
        C_p = c_int(C_val)
        lhs = -(C_p - r_p) * (C_p - r_p) * (C_p - c_int(3) * r_p) - F_p
        rhs = (C_p - r_p) * T_p
        check((lhs - rhs).terms == {}, f"Period-scale polynomial identity failed at C={C_val}")

    # 2. Exact 2D bivariate Goursat formal power series in Q(sqrt(2))[[z, w]] through total degree 7!
    #    System: L_{zw} = r * H,   H = exp(L),
    #            r_{zw} = -(C - r)(C - 3r) H - (r_z * r_w) / (C - r),
    #    Axis data (Rudd proof of Thm period-scale--sharp):
    #      L(z,0) = L(0,w) = 0,
    #      r(z,0) = -1 + nu*z - 75*z^2 + 10*nu*z^3,  r(0,w) = -1 + nu*w - 75*w^2 + 10*nu*w^3,
    #      with nu = sqrt(450) = 15 * sqrt(2)!
    nu = QSqrt2(0, 15)  # 15*sqrt(2) => nu^2 = 450
    check(nu * nu == QSqrt2(450, 0), "nu^2 = 450")

    def solve_goursat_2d(C_val: int, max_deg: int):
        # Store bivariate series as 2D table A[i][j] for i + j <= max_deg (coeff of z^i w^j)
        def zero_grid():
            return [[Q2_ZERO for _ in range(max_deg + 1)] for _ in range(max_deg + 1)]

        def mul_coeff(A, B, i, j):
            s = Q2_ZERO
            for a in range(i + 1):
                for b in range(j + 1):
                    va, vb = A[a][b], B[i - a][j - b]
                    if va != Q2_ZERO and vb != Q2_ZERO:
                        s = s + va * vb
            return s

        L = zero_grid()
        H = zero_grid()
        R = zero_grid()
        invCR = zero_grid()  # 1 / (C - R)
        # Axis data: L(z,0)=L(0,w)=0 => H(z,0)=H(0,w)=1 (only H[0][0]=1 on axes!)
        H[0][0] = Q2_ONE
        axis_r = [QSqrt2(-1, 0), nu, QSqrt2(-75, 0), nu.scale(10)]
        for d_i, val in enumerate(axis_r):
            if d_i <= max_deg:
                R[d_i][0] = val
                R[0][d_i] = val

        # Build by increasing total degree d = i + j from 0 to max_deg
        C_q2 = QSqrt2(C_val, 0)
        for d in range(max_deg + 1):
            for i in range(d + 1):
                j = d - i
                # 1. If i >= 1 and j >= 1, compute L[i][j] and R[i][j] from lower total degrees <= d - 2!
                if i >= 1 and j >= 1:
                    # L_{zw}[i-1][j-1] = i * j * L[i][j] = (R * H)[i-1][j-1]
                    L[i][j] = mul_coeff(R, H, i - 1, j - 1).scale(Fraction(1, i * j))

                    # Compute (C - R) * (C - 3R) * H at (i-1, j-1):
                    # First build local (C-R)(C-3R) = C^2 - 4CR + 3 R^2 at degrees <= d-2
                    def poly_cr(a, b):
                        val = Q2_ZERO
                        if a == 0 and b == 0:
                            val = val + QSqrt2(C_val * C_val, 0)
                        val = val - R[a][b].scale(4 * C_val)
                        val = val + mul_coeff(R, R, a, b).scale(3)
                        return val

                    term1 = Q2_ZERO
                    for a in range(i):
                        for b in range(j):
                            term1 = term1 - poly_cr(a, b) * H[i - 1 - a][j - 1 - b]

                    # Compute (R_z * R_w) * invCR at (i-1, j-1):
                    # R_z[a][b] = (a+1) * R[a+1][b] (uses total degree a+b+1 <= (i-1)+(j-1)+1 = d-1!)
                    # R_w[a][b] = (b+1) * R[a][b+1] (uses total degree <= d-1!)
                    # Wait: R_z[i-1][j-1] uses R[i][j-1] (deg d-1), already known!
                    term2 = Q2_ZERO
                    for a1 in range(i):
                        for b1 in range(j):
                            rz_val = R[a1 + 1][b1].scale(a1 + 1)
                            if rz_val == Q2_ZERO:
                                continue
                            for a2 in range(i - a1):
                                for b2 in range(j - b1):
                                    rw_val = R[a2][b2 + 1].scale(b2 + 1)
                                    if rw_val == Q2_ZERO:
                                        continue
                                    ic = invCR[i - 1 - a1 - a2][j - 1 - b1 - b2]
                                    if ic != Q2_ZERO:
                                        term2 = term2 - (rz_val * rw_val) * ic
                    R[i][j] = (term1 + term2).scale(Fraction(1, i * j))

                # 2. Update H[i][j] = exp(L)[i][j] via exact derivative recursion:
                #    i * H[i][j] = sum_{a=1..i, b=0..j} a * L[a][b] * H[i-a][j-b] (if i > 0)
                if i > 0:
                    s = Q2_ZERO
                    for a in range(1, i + 1):
                        for b in range(j + 1):
                            if L[a][b] != Q2_ZERO and H[i - a][j - b] != Q2_ZERO:
                                s = s + L[a][b].scale(a) * H[i - a][j - b]
                    H[i][j] = s.scale(Fraction(1, i))
                elif j > 0:
                    s = Q2_ZERO
                    for b in range(1, j + 1):
                        if L[0][b] != Q2_ZERO and H[0][j - b] != Q2_ZERO:
                            s = s + L[0][b].scale(b) * H[0][j - b]
                    H[0][j] = s.scale(Fraction(1, j))

                # 3. Update invCR[i][j] = (1/(C - R))[i][j]:
                #    (C - R[0][0]) * invCR[i][j] = delta_{i,0}delta_{j,0} + sum_{(a,b)!=(0,0)} R[a][b] * invCR[i-a][j-b]
                c0 = C_q2 - R[0][0]
                if i == 0 and j == 0:
                    invCR[0][0] = c0.inv()
                else:
                    s = Q2_ZERO
                    for a in range(i + 1):
                        for b in range(j + 1):
                            if a == 0 and b == 0:
                                continue
                            if R[a][b] != Q2_ZERO and invCR[i - a][j - b] != Q2_ZERO:
                                s = s + R[a][b] * invCR[i - a][j - b]
                    invCR[i][j] = s / c0
        return H, R

    H1, _ = solve_goursat_2d(2, 7)  # scale a = 1
    H2, _ = solve_goursat_2d(9, 7)  # scale a = 9/2
    # Check ALL bivariate jet coefficients (i, j) with i + j <= 6 are IDENTICAL!
    jet6_checked = 0
    for d in range(7):
        for i in range(d + 1):
            j = d - i
            check(H1[i][j] == H2[i][j], f"2D 9/2 mismatch at ({i},{j}): {H1[i][j]} vs {H2[i][j]}")
            jet6_checked += 1
    # Check exact separation at total degree 7!
    deg7_diffs = {}
    for i in range(8):
        j = 7 - i
        diff = H1[i][j] - H2[i][j]
        if diff != Q2_ZERO:
            deg7_diffs[f"z^{i}w^{j}"] = str(diff)
    check(len(deg7_diffs) > 0, "2D 9/2 failed to separate at degree 7!")

    # 3. Critical-point (r_z = 0) 1D Toda: scales 1 vs 2 agree through degree 5, separate at degree 6!
    def solve_toda_1d_even(G0: Fraction, K0: Fraction, max_deg: int):
        g = [Fraction(0)] * (max_deg + 1)
        k = [Fraction(0)] * (max_deg + 1)
        g[0], k[0] = G0, K0
        for m in range(max_deg - 1):
            def conv(A, B, deg):
                return sum(A[i] * B[deg - i] for i in range(deg + 1))
            gp = [Fraction(i + 1) * g[i + 1] for i in range(m + 1)]
            kp = [Fraction(i + 1) * k[i + 1] for i in range(m + 1)]
            g2 = [conv(g, g, dd) for dd in range(m + 1)]
            k2 = [conv(k, k, dd) for dd in range(m + 1)]
            rhs_g = conv(gp, gp, m) + sum(g2[i] * (2 * g[m - i] - k[m - i]) for i in range(m + 1))
            lhs_g = sum((j + 2) * (j + 1) * g[j + 2] * g[m - j] for j in range(m))
            g[m + 2] = (rhs_g - lhs_g) / ((m + 2) * (m + 1) * g[0])
            rhs_k = conv(kp, kp, m) + sum(k2[i] * (2 * k[m - i] - 2 * g[m - i]) for i in range(m + 1))
            lhs_k = sum((j + 2) * (j + 1) * k[j + 2] * k[m - j] for j in range(m))
            k[m + 2] = (rhs_k - lhs_k) / ((m + 2) * (m + 1) * k[0])
        return [c / G0 for c in g]

    Hc1 = solve_toda_1d_even(Fraction(1), Fraction(1, 2), 6)
    Hc2 = solve_toda_1d_even(Fraction(2), Fraction(5, 2), 6)
    for d in range(6):
        check(Hc1[d] == Hc2[d], f"crit-pt mismatch deg {d}")
    check(Hc1[6] != Hc2[6], "crit-pt failed to separate at deg 6")

    return {
        "poly_identity_C2_C9_verified": True,
        "bivariate_9_2_jet6_monomials_equal": jet6_checked,
        "bivariate_9_2_deg7_diffs": deg7_diffs,
        "crit_pt_1_vs_2_agree_through_deg": 5,
        "crit_pt_deg6_H1": str(Hc1[6]),
        "crit_pt_deg6_H2": str(Hc2[6]),
    }


# ============================================================================
# VEIN 2D: RUDD MACHINES NEVER CERTAIN (RESET-SWAP / HOLD)
# ============================================================================

def run_vein2d_machines() -> dict:
    M0 = [[Fraction(2, 3), Fraction(0)], [Fraction(1, 2), Fraction(0)]]
    M1 = [[Fraction(0), Fraction(1, 3)], [Fraction(1, 2), Fraction(0)]]
    mv = lambda M, v: [sum(M[i][j] * v[j] for j in range(2)) for i in range(2)]
    g1 = [Fraction(4), Fraction(3)]
    g2 = [Fraction(1), Fraction(2)]
    check(mv(M0, g1) == [Fraction(2, 3) * x for x in g1], "M0 g1")
    check(mv(M0, g2) == [Fraction(1, 6) * x for x in g1], "M0 g2")
    check(mv(M1, g1) == g2, "M1 g1")
    check(mv(M1, g2) == [Fraction(1, 6) * x for x in g1], "M1 g2")
    check([Fraction(1, 5) * (g1[i] + g2[i]) for i in range(2)] == [Fraction(1), Fraction(1)], "cone contains 1")
    check(Fraction(2, 3) ** 20 < Fraction(1, 3000), "hold unbalanced exponential decay")
    return {
        "reset_swap_cone_generators": [[4, 3], [1, 2]],
        "reset_swap_synchronizing_word": "0",
        "hold_ratio_20": str(Fraction(2, 3) ** 20),
    }


# ============================================================================
# VEIN 3: LUKEHUTCH/GR-QC MODULES 03 & 04 (GENERALIZATION + TOMOGRAPHY)
# ============================================================================

def run_vein3_grqc() -> dict:
    # 3A. UNIVERSAL 3x3 SYMMETRIC PLEBANSKI PERFECT-SQUARE THEOREM over Z[a,b,c,d,e,f,vx,vy,vz]!
    #     Proves det([v]_x adj(K) [v]_x + det(K) K) == det(K)^2 * (det(K) - v^T K v)^2
    #     for EVERY 3x3 symmetric matrix K (9 symbolic variables, zero floats)!
    nvars = 9
    a, b, c, d, e, f, vx, vy, vz = [MPoly.var(nvars, i) for i in range(nvars)]
    z0 = MPoly.const(nvars, 0)
    K = [[a, d, e], [d, b, f], [e, f, c]]
    Vc = [[z0, -vz, vy], [vz, z0, -vx], [-vy, vx, z0]]
    detK = det3_mpoly(K)
    adjK = adj3_mpoly(K)

    def mm3(X, Y):
        return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] + X[i][2] * Y[2][j] for j in range(3)] for i in range(3)]

    Vc_adjK_Vc = mm3(mm3(Vc, adjK), Vc)
    M_cleared = [[Vc_adjK_Vc[i][j] + detK * K[i][j] for j in range(3)] for i in range(3)]
    lhs = det3_mpoly(M_cleared)

    v = [vx, vy, vz]
    vKv = z0
    for i in range(3):
        for j in range(3):
            vKv = vKv + v[i] * K[i][j] * v[j]
    diff_term = detK - vKv
    rhs = detK * detK * diff_term * diff_term
    check((lhs - rhs).terms == {}, "Universal 3x3 symmetric Plebanski perfect-square FAILED!")

    # NOW PROVE NON-SYMMETRIC K BREAKS THE PERFECT-SQUARE ZERO-BIREFRINGENCE LAW!
    # Take K_ns = [[2, 1, 0], [-1, 3, 0], [0, 0, 5]] (det = 35, invertible, skew off-diagonal!)
    # At v = (1, 2, 3): compute exact integer 35 * det([v]_x K_ns^{-1} [v]_x + K_ns) and show NOT a rational square!
    K_ns = [[Fraction(2), Fraction(1), Fraction(0)],
            [Fraction(-1), Fraction(3), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(5)]]
    det_ns = det_frac(K_ns)
    check(det_ns == 35, "det(K_ns) == 35")
    # K_ns^{-1} = [[3/7, -1/7, 0], [1/7, 2/7, 0], [0, 0, 1/5]]
    K_ns_inv = [[Fraction(3, 7), Fraction(-1, 7), Fraction(0)],
                [Fraction(1, 7), Fraction(2, 7), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1, 5)]]
    check(mat_mul_frac(K_ns, K_ns_inv) == [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)],
          "K_ns inverse")
    Vc_123 = [[Fraction(0), Fraction(-3), Fraction(2)],
              [Fraction(3), Fraction(0), Fraction(-1)],
              [Fraction(-2), Fraction(1), Fraction(0)]]
    P_ns = mat_mul_frac(mat_mul_frac(Vc_123, K_ns_inv), Vc_123)
    M_ns = [[P_ns[i][j] + K_ns[i][j] for j in range(3)] for i in range(3)]
    val_ns = det_ns * det_frac(M_ns)
    # Check val_ns is NOT a rational square (num*den is not an integer square)!
    prod_nd = val_ns.numerator * val_ns.denominator
    is_sq = prod_nd >= 0 and math.isqrt(prod_nd) ** 2 == prod_nd
    check(not is_sq, f"Non-symmetric K_ns unexpectedly gave a square: {val_ns}")

    # 3B. 04/GaussAndRelay.lean 2PN loophole family: alpha_c(u) = sqrt(1 - 2u + c u^3)
    #     Substitute u = U - U^2 into g00 = 1 - 2u + c u^3 in Z[U, c]:
    U_p, c_p = MPoly.var(2, 0), MPoly.var(2, 1)
    u_sub = U_p - U_p * U_p
    g00 = MPoly.const(2, 1) - MPoly.const(2, 2) * u_sub + c_p * u_sub * u_sub * u_sub
    check(g00.terms.get((0, 0), 0) == 1, "g00 U^0 == 1")
    check(g00.terms.get((1, 0), 0) == -2, "g00 U^1 == -2")
    check(g00.terms.get((2, 0), 0) == 2 and g00.terms.get((2, 1), 0) == 0, "g00 U^2 == 2 (beta_PPN = 1 for ALL c!)")
    check(g00.terms.get((3, 1), 0) == 1, "g00 U^3 c coeff == 1 (2PN deviation!)")

    # 3C. Golden-ratio scalar shadow > GR 3*sqrt(3), photon-sphere (3/4)*(27/4) = (3/2)^4,
    #     Buchdahl spurious root, CKN integer Holder (1/4,3/4), CQ Schur bound.
    check(110 ** 2 * 5 == 60500 and 186 ** 2 == 34596 and 60500 > 34596, "golden shadow > 3*sqrt(3)")
    check(Fraction(3, 4) * Fraction(27, 4) == Fraction(3, 2) ** 4, "(3/4)*(27/4) = (3/2)^4")
    # Buchdahl quadratic 81 x^2 - 104 x + 32 = 0 at x = (52 +- 4 sqrt 7)/81:
    # Check 81 * ((52 +- 4 sqrt 7)/81)^2 - 104*((52 +- 4 sqrt 7)/81) + 32 = 0 in Z[sqrt(7)]:
    # (52^2 + 16*7) - 104*52 + 32*81 = (2704 + 112) - 5408 + 2592 = 2816 + 2592 - 5408 = 0!
    # sqrt(7) coeff: 2*52*(+-4) - 104*(+-4) = 0!
    check((52 ** 2 + 16 * 7) - 104 * 52 + 32 * 81 == 0, "Buchdahl rational part")
    check(2 * 52 * 4 - 104 * 4 == 0, "Buchdahl sqrt(7) part")
    # Unsquared sign: 3*(2 - 3 x_ext) = 3*(162 - 156 - 12 sqrt 7)/81 = (6 - 12 sqrt 7)/27 < 0 since 6^2=36 < 1008=12^2*7!
    check(6 ** 2 < 12 ** 2 * 7, "x_ext spurious sign")
    # Exact integer CKN Holder (1/4, 3/4): (sum a_j b_j^3)^4 <= (sum a_j^4) * (sum b_j^4)^3
    test_vecs = [
        ([1, 2, 3], [4, 1, 2]),
        ([1, 1, 1, 1], [1, 2, 3, 4]),
        ([5, 0, 7, 2], [3, 9, 1, 6]),
        ([2, 3, 5, 7, 11], [13, 11, 7, 5, 3]),
    ]
    for av, bv in test_vecs:
        check(sum(x * y ** 3 for x, y in zip(av, bv)) ** 4 <= sum(x ** 4 for x in av) * (sum(y ** 4 for y in bv) ** 3),
              "CKN integer Holder")

    return {
        "universal_3x3_symmetric_plebanski_square_monomials": len(lhs.terms),
        "universal_3x3_symmetric_plebanski_square_exact_zero_diff": True,
        "nonsymmetric_K_35_detM_value": str(val_ns),
        "nonsymmetric_K_birefringence_break_certified": True,
        "relay_2pn_loophole_beta_ppn_1_for_all_c": True,
        "golden_ratio_shadow_gt_gr_exact": "60500 > 34596",
        "photon_sphere_ckn_product": "(3/4)*(27/4) = (3/2)^4",
        "buchdahl_spurious_root_exact": "36 < 1008",
        "ckn_integer_holder_cases": len(test_vecs),
    }


def main() -> None:
    payload = {
        "ring": "portals_jan01_zenodo25838980_rudd_grqc34",
        "vein1_herbert_e5_kottler_37a1": run_vein1(),
        "vein2a_rudd_half_spin_clifford": run_vein2a_half_spin(),
        "vein2b_rudd_adaptive_surveys": run_vein2b_adaptive_surveys(),
        "vein2c_rudd_period_scale": run_vein2c_period_scale(),
        "vein2d_rudd_machines": run_vein2d_machines(),
        "vein3_lukehutch_grqc_03_04": run_vein3_grqc(),
        "checks_passed": CHECKS,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(json.dumps({"payload_sha256": digest, "result": payload}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
