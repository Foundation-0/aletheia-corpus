#!/usr/bin/env python3
"""DAZE portal (LPI-130) independent exact-Q oracle.

Zero floats, zero bare asserts, stdlib only. Deterministic output (R4 3-mode parity).
Checks:
  J1  Julia cell J(r) symmetric, J^2 = I, J^T J = I on Pythagorean r (sqrt(1-r^2) in Q).
  J2  Norm-defect identity |1-rz|^2 - |z-r|^2 = (1-r^2)(1-|z|^2) on a Q x Q[i] grid.
  J3  P538 passive Cayley match: Y = k(1-z)/(1+z), k=(1+r)/(1-r) gives S=(1-Y)/(1+Y)
      and 1-|S|^2 = 4 Re(Y)/|1+Y|^2 (scalar case of I - S^+S = 2(I+Y^+)^-1(Y+Y^+)(I+Y)^-1).
  J4  Prime-cell sign gap exactly in Q(sqrt p)[i]: r = p^{-1/2}, z = p^{1/2-sigma} u with
      2 sigma in Z and u a rational unit-circle point; sgn(1-|S|^2) = sgn(sigma - 1/2).
  T1  Totient seam n <= 2000: phi(n)/n = prod(1-1/p) = sum_{d|n} mu(d)/d (phi by gcd count).
  F1  Finite-prime counter-check: zeros of b_N(s)=prod_{p<=P}(1-p^{-s-1})/(1-p^{-s})
      need |p^{-s-1}| = 1, i.e. Re s = -1 exactly; none on Re s = 1/2; numerator and
      denominator singular lines (Re s = -1 vs Re s = 0) never coincide.
"""
from fractions import Fraction as Q
from math import gcd
import sys

FAILS = []
COUNTS = {}


def check(tag, cond, detail=""):
    COUNTS[tag] = COUNTS.get(tag, 0) + 1
    if not cond:
        FAILS.append(f"{tag}: {detail}")


# ---------- Gaussian rationals ----------
def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
def csub(a, b): return (a[0] - b[0], a[1] - b[1])
def cmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def cn2(a): return a[0] * a[0] + a[1] * a[1]
def cconj(a): return (a[0], -a[1])
def cdiv(a, b):
    n = cn2(b)
    num = cmul(a, cconj(b))
    return (num[0] / n, num[1] / n)


# ---------- J1 ----------
def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(2)), Q(0)) for j in range(2)] for i in range(2)]

I2 = [[Q(1), Q(0)], [Q(0), Q(1)]]
for (a, b, c) in [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (4, 3, 5), (0, 1, 1)]:
    r, s = Q(a, c), Q(b, c)
    check("J1", s * s == 1 - r * r, "pythagorean")
    J = [[-r, s], [s, r]]
    JT = [[J[0][0], J[1][0]], [J[0][1], J[1][1]]]
    check("J1", JT == J, f"sym r={r}")
    check("J1", matmul(J, J) == I2, f"J^2 r={r}")
    check("J1", matmul(JT, J) == I2, f"J^TJ r={r}")

# ---------- J2 / J3 ----------
rs = [Q(k, 7) for k in range(-6, 7)] + [Q(1, 2), Q(1, 3), Q(2, 3)]
zs = [(Q(x, 3), Q(y, 4)) for x in range(-4, 5) for y in range(-4, 5)]
for r in rs:
    for z in zs:
        one_rz = csub((Q(1), Q(0)), cmul((r, Q(0)), z))
        if cn2(one_rz) == 0:
            continue
        S = cdiv(csub(z, (r, Q(0))), one_rz)
        lhs = 1 - cn2(S)
        rhs = (1 - r * r) * (1 - cn2(z)) / cn2(one_rz)
        check("J2", lhs == rhs, f"r={r} z={z}")
        if r != 1 and r != -1 and cn2(cadd((Q(1), Q(0)), z)) != 0:
            k = (1 + r) / (1 - r)
            Y = cmul((k, Q(0)), cdiv(csub((Q(1), Q(0)), z), cadd((Q(1), Q(0)), z)))
            onepY = cadd((Q(1), Q(0)), Y)
            if cn2(onepY) == 0:
                continue
            S2 = cdiv(csub((Q(1), Q(0)), Y), onepY)
            check("J3", S2 == S, f"cayley r={r} z={z}")
            check("J3", 1 - cn2(S2) == 4 * Y[0] / cn2(onepY), f"passive r={r} z={z}")


# ---------- J4: exact arithmetic in Q(sqrt p) ----------
class Qp:
    """a + b*sqrt(p), a,b in Q."""
    __slots__ = ("a", "b", "p")

    def __init__(self, a, b, p):
        self.a, self.b, self.p = Q(a), Q(b), p

    def __add__(self, o): return Qp(self.a + o.a, self.b + o.b, self.p)
    def __sub__(self, o): return Qp(self.a - o.a, self.b - o.b, self.p)
    def __mul__(self, o):
        return Qp(self.a * o.a + self.b * o.b * self.p, self.a * o.b + self.b * o.a, self.p)
    def conjq(self): return Qp(self.a, -self.b, self.p)
    def inv(self):
        n = self.a * self.a - self.b * self.b * self.p  # nonzero since sqrt p irrational
        return Qp(self.a / n, -self.b / n, self.p)
    def is_zero(self): return self.a == 0 and self.b == 0

    def sign(self):
        a, b, p = self.a, self.b, self.p
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        # opposite signs: compare a^2 vs b^2 p
        d = a * a - b * b * p
        s_a = 1 if a > 0 else -1
        return s_a if d > 0 else (-s_a if d < 0 else 0)


def zc(x, p): return (Qp(x, 0, p), Qp(0, 0, p))
def qadd(x, y): return (x[0] + y[0], x[1] + y[1])
def qsub(x, y): return (x[0] - y[0], x[1] - y[1])
def qmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def qn2(x): return x[0] * x[0] + x[1] * x[1]


def ppow_half(p, k2):
    """p^(k2/2) in Q(sqrt p), k2 integer."""
    e, odd = divmod(k2, 2)
    base = Q(p) ** e
    return Qp(0, base, p) if odd else Qp(base, 0, p)


PRIMES = [2, 3, 5, 7, 11, 13]
units = [(Q(1 - m * m, 1 + m * m), Q(2 * m, 1 + m * m)) for m in range(-3, 4)] + [(Q(-1), Q(0))]
for p in PRIMES:
    r = ppow_half(p, -1)                       # p^{-1/2}
    for twosigma in range(-5, 8):             # sigma in {-5/2,...,7/2}
        mod = ppow_half(p, 1 - twosigma)      # |z| = p^{1/2 - sigma}
        for u in units:
            z = (mod * Qp(u[0], 0, p), mod * Qp(u[1], 0, p))
            rz = (r * z[0], r * z[1])
            one_rz = qsub(zc(1, p), rz)
            n2 = qn2(one_rz)
            if n2.is_zero():                  # Euler pivot 1 - p^{-s} = 0
                continue
            num = qsub(z, zc(0, p))
            num = (num[0] - r, num[1])
            defect_times_den = n2 - qn2(num)  # (1-|S|^2)|1-rz|^2, |1-rz|^2 > 0
            sg = defect_times_den.sign()
            want = (twosigma > 1) - (twosigma < 1)
            check("J4", sg == want, f"p={p} 2sigma={twosigma} u={u}")
            # rz = p^{-s} exactly: |rz|^2 = p^{-2 sigma}
            check("J4", qn2(rz).a == Q(p) ** (-twosigma) and qn2(rz).b == 0, "pivot modulus")


# ---------- T1 ----------
def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mu(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


for n in range(1, 2001):
    phi = sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
    prod = Q(1)
    for p in factor(n):
        prod *= 1 - Q(1, p)
    mob = sum((Q(mu(d), d) for d in range(1, n + 1) if n % d == 0), Q(0))
    check("T1", Q(phi, n) == prod, f"prod n={n}")
    check("T1", Q(phi, n) == mob, f"mobius n={n}")


# ---------- F1 ----------
# |p^{-(s+1)}| = p^{-(sigma+1)}. For rational sigma = a/b (b>0): p^{-(a/b+1)} = 1
# <=> p^{-(a+b)} = 1 (b-th power of a positive real) <=> a + b = 0, checked by exact integers.
FIN_PRIMES = [p for p in range(2, 200) if factor(p) == {p: 1}]
sigmas = sorted({Q(a, b) for b in range(1, 13) for a in range(-3 * b, 3 * b + 1)})
for p in FIN_PRIMES:
    for sg in sigmas:
        a, b = sg.numerator, sg.denominator
        unit_num = (Q(p) ** (-(a + b)) == 1)   # numerator factor can vanish on this line
        unit_den = (Q(p) ** (-a) == 1)         # denominator (pole) line
        check("F1", unit_num == (sg == -1), f"num p={p} sigma={sg}")
        check("F1", unit_den == (sg == 0), f"den p={p} sigma={sg}")
        check("F1", not (unit_num and unit_den), "zero/pole lines coincide")
    # on Re s = 1/2: |1 - p^{-s-1}| >= 1 - p^{-3/2} > 0 ; certify p^{-3} < 1 exactly
    check("F1", Q(1, p ** 3) < 1, f"crit p={p}")
    # on Re s = 1/2 the numerator modulus is bounded below: (1 - p^{-3/2})^2 = 1 - 2p^{-3/2} + p^{-3}
    lb = Qp(1, 0, p) - Qp(0, Q(2, p * p), p) + Qp(Q(1, p ** 3), 0, p)  # p^{-3/2} = sqrt(p)/p^2
    check("F1", lb.sign() == 1, f"lb p={p}")

total = sum(COUNTS.values())
for tag in sorted(COUNTS):
    sys.stdout.write(f"{tag} checks={COUNTS[tag]}\n")
sys.stdout.write(f"TOTAL checks={total} fails={len(FAILS)}\n")
for f in FAILS[:20]:
    sys.stdout.write(f"FAIL {f}\n")
sys.stdout.write("EXACT_Q_ORACLE=" + ("PASS" if not FAILS else "FAIL") + "\n")
sys.exit(0 if not FAILS else 1)
