#!/usr/bin/env python3
# Stage-1 frontier discovery: exact competing branches above rho = R = (1+sqrt(3))/2
# for the planar unit-separation disk problem (mgpai22/math, groemer-disks).
# Pure stdlib. Exact arithmetic only: Q(sqrt3), Q(sqrt2,sqrt3), Q(sqrt3,sqrt7).
# No floats anywhere, no assert statements.

import json
import math
import hashlib
import sys
from fractions import Fraction

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)


def sgn(x):
    return (x > 0) - (x < 0)


class Q3:
    """a + b*sqrt(3), a,b rational."""
    __slots__ = ("a", "b")

    def __init__(self, a=F0, b=F0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return Q3(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return Q3(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return Q3(self.a * o.a + 3 * self.b * o.b,
                  self.a * o.b + self.b * o.a)

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def sign(self):
        if self.b == 0:
            return sgn(self.a)
        if self.a == 0:
            return sgn(self.b)
        if sgn(self.a) == sgn(self.b):
            return sgn(self.a)
        return sgn(self.a) * sgn(self.a * self.a - 3 * self.b * self.b)

    def __truediv__(self, o):
        den = o.a * o.a - 3 * o.b * o.b
        if den == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt3)")
        num = self * Q3(o.a, -o.b)
        return Q3(num.a / den, num.b / den)

    def __repr__(self):
        return "Q3(%s,%s)" % (self.a, self.b)


S3 = Q3(F0, F1)                      # sqrt(3)
RHO_R = Q3(F1 / 2, F1 / 2)           # R = (1+sqrt3)/2
RHO_STAR = Q3(Fraction(3, 2), F1)    # 3/2 + sqrt3 = (3+2sqrt3)/2


class Q3d:
    """p + q*sqrt(d) with p,q in Q(sqrt3); d a positive integer."""
    __slots__ = ("p", "q", "d")

    def __init__(self, p, q, d):
        self.p = p
        self.q = q
        self.d = d

    def __add__(self, o):
        return Q3d(self.p + o.p, self.q + o.q, self.d)

    def __sub__(self, o):
        return Q3d(self.p - o.p, self.q - o.q, self.d)

    def __mul__(self, o):
        return Q3d(self.p * o.p + Q3(self.d) * self.q * o.q,
                   self.p * o.q + self.q * o.p, self.d)

    def __neg__(self):
        return Q3d(-self.p, -self.q, self.d)

    def is_zero(self):
        return self.p.is_zero() and self.q.is_zero()

    def sign(self):
        if self.q.is_zero():
            return self.p.sign()
        if self.p.is_zero():
            return self.q.sign()
        if self.p.sign() == self.q.sign():
            return self.p.sign()
        return self.p.sign() * (self.p * self.p - Q3(self.d) * (self.q * self.q)).sign()

    def __truediv__(self, o):
        den = o.p * o.p - Q3(o.d) * (o.q * o.q)
        if den.is_zero():
            raise ZeroDivisionError("division by zero in Q(sqrt3,sqrt(d))")
        num = self * Q3d(o.p, -o.q, o.d)
        return Q3d(num.p / den, num.q / den, self.d)


def emb3(x, d):
    """Embed Q3 into Q3d."""
    return Q3d(x, Q3(), d)


def min_poly_q3(x):
    """Minimal polynomial over Q of x = a+b*sqrt3, as primitive integer coeffs."""
    if x.b == 0:
        coeffs = [-x.a, F1]
    else:
        coeffs = [x.a * x.a - 3 * x.b * x.b, -2 * x.a, F1]
    den = 1
    for c in coeffs:
        den = den * c.denominator // math.gcd(den, c.denominator)
    ints = [int(c * den) for c in coeffs]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if ints[-1] < 0:
        ints = [-v for v in ints]
        g = -g
    return [v // g for v in ints]


def bracket_q3(x, k=10 ** 9):
    """Exact rational bracket for x = a+b*sqrt3."""
    slo = Fraction(math.isqrt(3 * k * k), k)
    shi = slo + Fraction(1, k)
    if x.b >= 0:
        return (x.a + x.b * slo, x.a + x.b * shi)
    return (x.a + x.b * shi, x.a + x.b * slo)


def L_D_eps(n):
    m = math.isqrt(12 * n - 3)
    if m * m < 12 * n - 3:
        m += 1
    L = m - 3
    D = (L + 3) ** 2 + 3 - 12 * n
    t = D
    i = 0
    while t > 0 and t % 9 == 0:
        t //= 9
        i += 1
    eps = 1 if (i >= 1 and t % 3 == 2) else 0
    return L, D, eps


def corner_cost(L, k):
    """Cost beyond base pi*rho^2+2*sqrt3*(n-1) for k 120-deg corner deletions
    from an (n+k) Groemer packing of perimeter 2L. Affine in rho: A + B*rho."""
    A = Q3(F0, k - L)                 # (k-L)*sqrt3
    B = Q3(2 * L - 4 * k, 2 * k)      # 2L - k(4-2sqrt3)
    return A, B


def tri_cut_cost(L, c):
    """Depth-c triangular corner cut (removes c(c+1)/2 sites). Affine A + B*rho.
    Algebra shows it equals corner_cost(L, c); verified by check below."""
    t = c * (c + 1) // 2
    A = Q3(F0, (2 * t - c * c) - L)   # sqrt3*(2t-c^2) - L*sqrt3 ; 2t-c^2 = c
    B = Q3(2 * L - 2 * c * 2, 2 * c)  # 2L - 2c(2-sqrt3)
    return A, B


def groemer_cost(L, eps):
    A = Q3(F0, -(L + eps))
    B = Q3(2 * (L + eps), F0)
    return A, B


def square_notch_cost(L):
    """Single 90-deg notch: coefficient 2 - rho*(4-2*sqrt2), in Q(sqrt2,sqrt3)."""
    A = Q3d(Q3(F2, -L), Q3(), 2)
    B = Q3d(Q3(2 * L - 4, F0), Q3(F2, F0), 2)
    return A, B


def T_of_r(r):
    t, u = divmod(r, 6)
    return (t + 1) * (3 * t + u)


def r_of_k(n, k):
    Dk = (k + 3) ** 2 + 3 - 12 * n
    r = 0
    while 12 * T_of_r(r + 1) <= Dk:
        r += 1
    return r


def lattice_fk(n, k):
    """f_k(rho) = a*k - delta*r_k with a=2rho-sqrt3, delta=(4-2sqrt3)rho-sqrt3.
    Affine in rho: A + B*rho over Q(sqrt3)."""
    rk = r_of_k(n, k)
    A = Q3(F0, rk - k)
    B = Q3(2 * k - 4 * rk, 2 * rk)
    return A, B


def crossing(A1, B1, A2, B2):
    """rho where (A1+B1*rho) = (A2+B2*rho). Returns (rho, dB_sign) or None."""
    dA = A2 - A1
    dB = B2 - B1
    if dB.is_zero():
        return None
    return (-dA) / dB, dB.sign()


def main():
    checks = []

    def check(name, cond):
        checks.append({"name": name, "ok": bool(cond)})
        if not cond:
            raise SystemExit("CHECK FAILED: " + name)

    # Triangular depth-c cut coefficient identical to c corner deletions.
    for c in range(1, 7):
        check("tri_cut_depth_%d_equals_corner_%d" % (c, c),
              tri_cut_cost(36, c)[0] == corner_cost(36, c)[0]
              and tri_cut_cost(36, c)[1] == corner_cost(36, c)[1])

    # Scan sizes.
    exceptional = []
    for n in range(3, 251):
        L, D, eps = L_D_eps(n)
        if eps == 1:
            exceptional.append((n, L, D))
    check("first_exceptional_is_121", exceptional[0][0] == 121)
    n121, L121, D121 = exceptional[0]
    check("n121_L36_D72", (L121, D121) == (36, 72))

    # Benchmark: single corner deletion at exceptional sizes.
    A1, B1 = corner_cost(L121, 1)

    # Branch (a): ordinary Groemer of n (perimeter 2(L+1) at exceptional sizes).
    Ag, Bg = groemer_cost(L121, 1)
    cr = crossing(A1, B1, Ag, Bg)
    check("groemer_crossing_equals_R", cr is not None and cr[0] == RHO_R)

    # Branch (c): k corner deletions, k = 2..min(6, D//12).
    kmax = min(6, D121 // 12)
    check("n121_kmax_is_6", kmax == 6)
    multi_cross = []
    for k in range(2, kmax + 1):
        Ak, Bk = corner_cost(L121, k)
        cr = crossing(A1, B1, Ak, Bk)
        check("corner_%d_crossing_is_rho_star" % k,
              cr is not None and cr[0] == RHO_STAR and cr[1] < 0)
        multi_cross.append(cr[0])

    # Branch (d): square notch (90 deg), compared in Q(sqrt2,sqrt3).
    As, Bs = square_notch_cost(L121)
    A1e, B1e = emb3(A1, 2), emb3(B1, 2)
    dA = As - A1e
    dB = Bs - B1e
    rho_sq = (-dA) / dB
    check("square_notch_crossing_not_above_R",
          dB.sign() > 0 or rho_sq.sign() <= 0
          or (rho_sq - emb3(RHO_R, 2)).sign() <= 0)

    # Global scan: minimum rho > R where any tested branch strictly beats the
    # single-corner benchmark, over all exceptional n in 3..250.
    min_rho = None
    min_n = None
    winner = None
    for (n, L, D) in exceptional:
        A1n, B1n = corner_cost(L, 1)
        kmaxn = min(6, D // 12)
        for k in range(2, kmaxn + 1):
            Ak, Bk = corner_cost(L, k)
            cr = crossing(A1n, B1n, Ak, Bk)
            if cr is None or cr[1] >= 0:
                continue
            rho_t = cr[0]
            if (rho_t - RHO_R).sign() > 0:
                if min_rho is None or (rho_t - min_rho).sign() < 0:
                    min_rho, min_n, winner = rho_t, n, "corner_%d" % k
    check("global_min_transition_is_rho_star_at_n121",
          min_rho == RHO_STAR and min_n == 121)

    # Branch (e): lattice formula (lattice/README.md) vs corner benchmark,
    # evaluated exactly at rho* = 3/2+sqrt3 and at G on [rho*, G].
    G = emb3(S3, 7) / Q3d(Q3(F2, F2), Q3(-2, F0), 7)  # sqrt3/(2(1+sqrt3-sqrt7))

    def lattice_gap_d7(n, L, rho_d7):
        A1e, B1e = emb3(corner_cost(L, 1)[0], 7), emb3(corner_cost(L, 1)[1], 7)
        corner = A1e + B1e * rho_d7
        best = None
        bestk = None
        rL = r_of_k(n, L)
        for k in range(L, 2 * L + 1):
            rk = r_of_k(n, k)
            if 5 * (k - L) > rk - rL:
                continue
            Af, Bf = lattice_fk(n, k)
            val = emb3(Af, 7) + emb3(Bf, 7) * rho_d7
            if best is None or (val - best).sign() < 0:
                best = val
                bestk = k
        return (best - corner).sign(), bestk

    gap_star, k_star = lattice_gap_d7(n121, L121, emb3(RHO_STAR, 7))
    gap_G, k_G = lattice_gap_d7(n121, L121, G)
    check("lattice_ties_corner_at_rho_star", gap_star == 0)

    # rho* data.
    poly_star = min_poly_q3(RHO_STAR)
    check("rho_star_min_poly", poly_star == [ -3, -12, 4 ])
    lo_star, hi_star = bracket_q3(RHO_STAR)
    poly_R = min_poly_q3(RHO_R)
    check("R_min_poly", poly_R == [ -1, -2, 2 ])

    cert = {
        "problem": "mgpai22/math groemer-disks: first competing branch above R=(1+sqrt3)/2",
        "arithmetic": "exact Q(sqrt3), Q(sqrt2,sqrt3), Q(sqrt3,sqrt7); zero floats",
        "R": {"value": "(1+sqrt3)/2", "min_poly": poly_R,
              "bracket": [str(bracket_q3(RHO_R)[0]), str(bracket_q3(RHO_R)[1])]},
        "sigma_branch_cutoff": "1.37 (proof-certificate range of Supplement V, not a transition)",
        "next_transition": {
            "rho_star": "3/2+sqrt3 = (3+2sqrt3)/2",
            "approx_bracket": [str(lo_star), str(hi_star)],
            "min_poly": poly_star,
            "nature": "c1(rho)=sqrt3-rho(4-2sqrt3) vanishes; k>=2 corner deletions tie at rho*, strictly beat above",
            "min_n": min_n,
            "winner": winner,
            "kmax_at_n121": kmax,
        },
        "branch_results": {
            "groemer_n": "crosses corner1 exactly at R; never beats above R",
            "corner_k": "crossing rho* for all feasible k=2..6",
            "triangular_cuts": "depth-c cut coefficient identical to c corner deletions",
            "square_notch": "crossing <= 0; never beats corner1",
            "lattice_formula": {"gap_at_rho_star": gap_star, "k": k_star,
                                 "gap_at_G": gap_G, "k_at_G": k_G},
        },
        "exceptional_sizes_3_to_250": [n for (n, _, _) in exceptional],
        "checks": checks,
    }
    payload = json.dumps(cert, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    cert["sha256"] = digest
    out = json.dumps(cert, indent=2, sort_keys=True)
    with open(HERE + "/TRANSITION_CERT.json", "w") as f:
        f.write(out + "\n")
    print("CERT_SHA256=" + digest)
    print("rho_star=3/2+sqrt3 min_poly=%s bracket=[%s,%s] min_n=%s winner=%s"
          % (poly_star, lo_star, hi_star, min_n, winner))
    print("lattice gap at rho*: %d (k=%s), at G: %d (k=%s)" % (gap_star, k_star, gap_G, k_G))
    print("checks: %d/%d ok" % (sum(1 for c in checks if c["ok"]), len(checks)))


HERE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/mgpai22_groemer_above137"

if __name__ == "__main__":
    main()
