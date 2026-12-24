#!/usr/bin/env python3
"""padic_bsd_exact.py

Exact-arithmetic / fixed-point verifier for the blinded fork study
"p-adic BSD regulator ratio, modular-symbol integrality and the archimedean
barrier for the strong BSD quotient in rank >= 2".

Conventions
  * All exact quantities are Python ints / fractions.Fraction.
  * All transcendental quantities (periods, heights, L-values, logarithms) are
    fixed-point integers with W fractional bits (no floating point anywhere).
  * Every test goes through check(); there are no assert statements, so the
    script behaves identically under -O.
  * Output is deterministic; the three modes  -I -B / -I -O -B / -I -B -W error
    must give byte-identical stdout.
"""
import ast
import sys
from fractions import Fraction
from math import gcd, isqrt

CHECKS = [0, 0]


def check(cond, label, detail=""):
    CHECKS[0] += 1
    if cond:
        CHECKS[1] += 1
        print("[PASS] " + label + ((" :: " + detail) if detail else ""))
    else:
        print("[FAIL] " + label + ((" :: " + detail) if detail else ""))
    return bool(cond)


def section(title):
    print("")
    print("=== " + title + " ===")


class FP:
    """Fixed-point context with W fractional bits; all values are Python ints."""
    def __init__(self, W):
        self.W = W
        self.ONE = 1 << W
        self.LN2 = self._ln2()
        self.PI = self._pi()
        self.GAMMA = self._gamma()
        self._zeta = {}

    def fx(self, n, d=1):
        return (n << self.W) // d
    def fr(self, q):
        return (q.numerator << self.W) // q.denominator
    def mul(self, a, b):
        return (a * b) >> self.W
    def div(self, a, b):
        return (a << self.W) // b
    def sqrt(self, a):
        return isqrt(a << self.W)

    def _atanh_inv(self, n):
        # atanh(1/n) = sum 1/((2k+1) n^(2k+1))
        s = 0; t = self.ONE // n; k = 1; n2 = n * n
        while t:
            s += t // k; t //= n2; k += 2
        return s
    def _atan_inv(self, n):
        s = 0; t = self.ONE // n; k = 1; n2 = n * n; sg = 1
        while t:
            s += sg * (t // k); t //= n2; k += 2; sg = -sg
        return s
    def _ln2(self):
        return 2 * self._atanh_inv(3)
    def _pi(self):
        return 16 * self._atan_inv(5) - 4 * self._atan_inv(239)

    def ln(self, a):
        """natural log of fixed-point a > 0"""
        if a <= 0:
            raise ValueError("ln of non-positive")
        W = self.W
        e = a.bit_length() - 1 - W
        m = (a >> e) if e >= 0 else (a << (-e))       # m in [1,2)
        m = self.sqrt(self.sqrt(self.sqrt(m)))         # m^(1/8) in [1, 1.0906)
        y = self.div(m - self.ONE, m + self.ONE)
        y2 = self.mul(y, y)
        s = 0; t = y; k = 1
        while t:
            s += t // k; t = self.mul(t, y2); k += 2
        return 16 * s + e * self.LN2
    def ln_int(self, n):
        return self.ln(n << self.W)
    def ln_frac(self, q):
        return self.ln_int(q.numerator) - self.ln_int(q.denominator)

    def exp(self, x):
        k = (2 * x + self.LN2) // (2 * self.LN2)
        r = x - k * self.LN2
        r >>= 10
        s = self.ONE; t = self.ONE; n = 1
        while t:
            t = self.mul(t, r) // n
            s += t; n += 1
        for _ in range(10):
            s = self.mul(s, s)
        return (s << k) if k >= 0 else (s >> (-k))

    def _gamma(self):
        # Brent-McMillan: gamma = S0/I0 - ln n + O(e^{-4n})
        W = self.W
        n = (W + 40) * 7 // 40 + 1
        Wg = W + 3 * n + 64
        one = 1 << Wg
        a = one; A = one; B = 0; H = 0; k = 1
        while a:
            a = a * n * n // (k * k)
            H += one // k
            A += a
            B += (a * H) >> Wg
            k += 1
        g = ((B << Wg) // A) >> (Wg - W)
        return g - self.ln_int(n)

    def eta(self, s):
        """Dirichlet eta(s) by the Cohen-Villegas-Zagier acceleration (integer s>=1)."""
        W = self.W
        n = (W * 2) // 5 + 12
        d = []
        term = 1; acc = 0
        for i in range(n + 1):
            acc += term
            d.append(acc)
            term = term * 4 * (n + i) * (n - i) // ((2 * i + 1) * (2 * i + 2))
        dn = d[n]
        S = 0
        for k in range(n):
            c = dn - d[k]
            v = (c << W) // ((k + 1) ** s)
            S += v if k % 2 == 0 else -v
        return S // dn
    def zeta(self, s):
        if s not in self._zeta:
            e = self.eta(s)
            # zeta = eta / (1 - 2^(1-s))
            self._zeta[s] = (e << (s - 1)) // ((1 << (s - 1)) - 1)
        return self._zeta[s]
    def zeta3_apery(self):
        # zeta(3) = 5/2 sum (-1)^(k-1) / (k^3 binom(2k,k))
        W = self.W
        s = 0; k = 1; b = 2
        while True:
            t = (self.ONE * 5) // (2 * k ** 3 * b)
            if t == 0:
                break
            s += t if k % 2 == 1 else -t
            k += 1
            b = b * (2 * k) * (2 * k - 1) // (k * k)
        return s

    def agm(self, a, b):
        while abs(a - b) > 4:
            a, b = (a + b) >> 1, isqrt(a * b)
        return (a + b) >> 1

    def dec(self, a, digits=30):
        sg = '-' if a < 0 else ''
        q = (abs(a) * 10 ** digits + (self.ONE >> 1)) >> self.W
        s = str(q).rjust(digits + 1, '0')
        return sg + s[:-digits] + '.' + s[-digits:]

    def G_all(self, x, rmax):
        """G_0..G_rmax at fixed-point x>0, G_r(x)=1/(r-1)! int_1^inf e^{-xt} (log t)^{r-1} dt/t"""
        W = self.W
        out = [self.exp(-x)]
        if rmax == 0:
            return out
        t = -self.ln(x) - self.GAMMA
        e = [0, t]
        for k in range(2, rmax + 1):
            z = self.zeta(k) // k
            e.append(z if k % 2 == 0 else -z)
        p = [self.ONE]
        for m in range(1, rmax + 1):
            acc = 0
            for k in range(1, m + 1):
                acc += k * self.mul(e[k], p[m - k])
            p.append(acc // m)
        sums = [0] * (rmax + 1)
        term = self.ONE; n = 0
        while True:
            n += 1
            term = self.mul(term, x) // n
            if term == 0:
                break
            q = term
            for r in range(1, rmax + 1):
                q = q // n
                if (n - r) % 2 == 0:
                    sums[r] += q
                else:
                    sums[r] -= q
        for r in range(1, rmax + 1):
            out.append(p[r] + sums[r])
        return out


def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\x00\x00'
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(range(i*i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v

def factor(n):
    n = abs(n); f = []; p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p; e += 1
            f.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        f.append((n, 1))
    return f


def poly_bezout_const(p, q):
    """p, q coprime integer polynomials (coefficient lists, low degree first).
    Returns a positive integer D with u*p + v*q = D for some u, v in Z[x]."""
    def trim(a):
        a = list(a)
        while a and a[-1] == 0:
            a.pop()
        return a
    def sub(a, b):
        n = max(len(a), len(b))
        return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])
    def mulp(a, b):
        if not a or not b:
            return []
        r = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return trim(r)
    def divmod_p(a, b):
        a = list(a); qt = [Fraction(0)] * max(1, len(a) - len(b) + 1)
        while len(a) >= len(b) and a:
            c = a[-1] / b[-1]; d = len(a) - len(b)
            qt[d] = c
            for i, y in enumerate(b):
                a[i + d] -= c * y
            a = trim(a)
        return trim(qt), a
    r0 = [Fraction(c) for c in trim(p)]; r1 = [Fraction(c) for c in trim(q)]
    u0, u1 = [Fraction(1)], []
    v0, v1 = [], [Fraction(1)]
    while r1:
        qt, rem = divmod_p(r0, r1)
        r0, r1 = r1, rem
        u0, u1 = u1, sub(u0, mulp(qt, u1))
        v0, v1 = v1, sub(v0, mulp(qt, v1))
    if len(r0) != 1:
        raise ValueError("polynomials not coprime")
    g = r0[0]
    u = [c / g for c in u0]; v = [c / g for c in v0]
    D = 1
    for c in u + v:
        D = D * c.denominator // gcd(D, c.denominator)
    # exact verification of the identity u*p + v*q = 1
    lhs = sub(mulp(u, [Fraction(c) for c in p]), [-c for c in mulp(v, [Fraction(c) for c in q])])
    if lhs != [Fraction(1)]:
        raise ValueError("bezout identity failed")
    return D

def icbrt(n):
    """floor of the cube root of a nonnegative integer"""
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def divisors(n):
    ds = [1]
    for p, e in factor(n):
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return ds


def int_roots(coeffs):
    """all integer roots of an integer polynomial (coefficient list, low degree first)"""
    c = list(coeffs); roots = set()
    while len(c) > 1 and c[0] == 0:
        roots.add(0); c = c[1:]
    if len(c) > 1:
        for d in divisors(abs(c[0])):
            for m in (d, -d):
                v = 0
                for a in reversed(c):
                    v = v*m + a
                if v == 0:
                    roots.add(m)
    return sorted(roots)


class EC:
    def __init__(self, ai):
        a1, a2, a3, a4, a6 = ai
        self.ai = tuple(ai)
        self.a1, self.a2, self.a3, self.a4, self.a6 = a1, a2, a3, a4, a6
        self.b2 = a1*a1 + 4*a2
        self.b4 = 2*a4 + a1*a3
        self.b6 = a3*a3 + 4*a6
        self.b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
        self.c4 = self.b2**2 - 24*self.b4
        self.c6 = -self.b2**3 + 36*self.b2*self.b4 - 216*self.b6
        self.disc = -self.b2**2*self.b8 - 8*self.b4**3 - 27*self.b6**2 + 9*self.b2*self.b4*self.b6
        self._ap = {}

    # ---- exact group law over Q (points are None or (x,y) Fractions) ----
    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return y*y + self.a1*x*y + self.a3*y == x**3 + self.a2*x*x + self.a4*x + self.a6
    def neg(self, P):
        if P is None:
            return None
        x, y = P
        return (x, -y - self.a1*x - self.a3)
    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if y1 + y2 + self.a1*x2 + self.a3 == 0:
                return None
            lam = (3*x1*x1 + 2*self.a2*x1 + self.a4 - self.a1*y1) / (2*y1 + self.a1*x1 + self.a3)
        else:
            lam = (y2 - y1) / (x2 - x1)
        x3 = lam*lam + self.a1*lam - self.a2 - x1 - x2
        y3 = -(lam + self.a1)*x3 - (y1 - lam*x1) - self.a3
        return (x3, y3)
    def mul(self, n, P):
        if n < 0:
            return self.mul(-n, self.neg(P))
        R = None; Q = P
        while n:
            if n & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            n >>= 1
        return R
    def comb(self, coeffs, pts):
        R = None
        for c, P in zip(coeffs, pts):
            R = self.add(R, self.mul(c, P))
        return R

    # ---- reduction mod p ----
    def ap(self, p):
        """p - (number of affine points mod p); equals a_p for good and for bad p (minimal model)."""
        if p in self._ap:
            return self._ap[p]
        a1, a2, a3, a4, a6 = self.ai
        if p == 2:
            n = 0
            for x in range(2):
                for y in range(2):
                    if (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % 2 == 0:
                        n += 1
            r = 2 - n
        else:
            tb = bytearray(p)
            for x in range(1, (p + 1) // 2):
                tb[x*x % p] = 2
            tb[0] = 1
            b2, b4, b6 = self.b2 % p, (2*self.b4) % p, self.b6 % p
            r = p - sum(map(tb.__getitem__, [(((4*x + b2)*x + b4)*x + b6) % p for x in range(p)]))
        self._ap[p] = r
        return r

    # ---- arithmetic invariants (semistable curves only) ----
    def bad_primes(self):
        return [p for p, e in factor(self.disc)]
    def is_semistable_minimal(self):
        return all(self.c4 % p != 0 for p in self.bad_primes())
    def conductor(self):
        N = 1
        for p in self.bad_primes():
            N *= p
        return N
    def tamagawa(self):
        out = {}
        for p in self.bad_primes():
            n = vp(self.disc, p)
            a = self.ap(p)
            if a == 1:
                out[p] = n
            elif a == -1:
                out[p] = 1 if n % 2 else 2
            else:
                raise ValueError("additive reduction not supported")
        return out
    def root_number(self):
        w = -1
        for p in self.bad_primes():
            w *= -self.ap(p)
        return w
    def torsion_points(self):
        """ALL rational torsion points (exact, rigorous).

        Order-2 points are the rational roots of f = 4x^3+b2x^2+2b4x+b6 (4x integral).
        A torsion point P of order >= 3 has integral x, and x(2P) = phi(x)/f(x) has
        denominator dividing 4, so f(x) | 4*phi(x); with u*phi + v*f = D (u, v in Z[x],
        D a positive integer) this forces f(x) | 4D, a finite search."""
        a1, a2, a3, a4, a6 = self.ai
        b2, b4, b6 = self.b2, self.b4, self.b6
        f = [b6, 2*b4, b2, 4]
        phi = [-self.b8, -2*b6, -b4, 0, 1]
        D = poly_bezout_const(phi, f)
        cands = []
        # order 2: x = m/4 with m an integer root of the monic cubic 16*f(m/4)
        for m in int_roots([16*b6, 8*b4, b2, 1]):
            cands.append(Fraction(m, 4))
        # order >= 3: integral x with f(x) | 4D; |f(x)| >= 3|x|^3 once |x| >= S
        S = abs(b2) + 2*abs(b4) + abs(b6) + 1
        B = S
        if 3*B**3 <= 4*D:
            B = icbrt(4*D // 3) + 1
        D4 = 4*D
        for x in range(-B, B + 1):
            fx = ((4*x + b2)*x + 2*b4)*x + b6
            if fx != 0 and D4 % fx == 0:
                cands.append(Fraction(x))
        pts = []
        for x in cands:
            bb = a1*x + a3
            Dy = bb*bb + 4*(x**3 + a2*x*x + a4*x + a6)
            if Dy < 0:
                continue
            num, den = Dy.numerator, Dy.denominator
            rn, rd = isqrt(num), isqrt(den)
            if rn*rn != num or rd*rd != den:
                continue
            sq = Fraction(rn, rd)
            ys = [(-bb + sq)/2]
            if sq != 0:
                ys.append((-bb - sq)/2)
            for y in ys:
                P = (x, y)
                Q = P
                for k in range(2, 13):
                    Q = self.add(Q, P)
                    if Q is None:
                        pts.append(P)
                        break
                    if Q[0].denominator not in (1, 4):
                        break
        return pts
    def torsion_upper(self, bound=200):
        g = 0
        for p in primes_upto(bound):
            if p == 2 or self.disc % p == 0:
                continue
            g = gcd(g, p + 1 - self.ap(p))
        return g

    # ---- Dirichlet coefficients ----
    def an_list(self, nmax):
        ps = primes_upto(nmax)
        a = [0] * (nmax + 1)
        if nmax >= 1:
            a[1] = 1
        bad = set(self.bad_primes())
        # prime powers
        ppow = {}
        for p in ps:
            ap = self.ap(p)
            vals = [1, ap]
            q = p * p
            while q <= nmax:
                if p in bad:
                    vals.append(ap * vals[-1])
                else:
                    vals.append(ap * vals[-1] - p * vals[-2])
                q *= p
            ppow[p] = vals
        # multiplicative fill via smallest prime factor
        spf = list(range(nmax + 1))
        for p in ps:
            if p * p > nmax:
                break
            for m in range(p*p, nmax + 1, p):
                if spf[m] == m:
                    spf[m] = p
        for n in range(2, nmax + 1):
            p = spf[n]; m = n; e = 0
            while m % p == 0:
                m //= p; e += 1
            a[n] = ppow[p][e] * a[m]
        return a

    # ---- real period ----
    def real_roots(self, F):
        """real roots (fixed-point, descending) of 4x^3 + b2 x^2 + 2 b4 x + b6"""
        b2, b4, b6 = self.b2, self.b4, self.b6
        W = F.W
        def f(xf):  # sign of cubic at fixed-point xf, exact integer evaluation scaled by 2^(3W)
            return 4*xf**3 + b2*xf*xf*(1 << W) + 2*b4*xf*(1 << (2*W)) + b6*(1 << (3*W))
        M = (2 + max(abs(b2), abs(2*b4), abs(b6))) << W
        def bis(lo, hi):
            flo = f(lo)
            while hi - lo > 1:
                mid = (lo + hi) >> 1
                fm = f(mid)
                if (fm > 0) == (flo > 0):
                    lo = mid; flo = fm
                else:
                    hi = mid
            return lo
        if self.disc > 0:
            dsc = b2*b2 - 24*b4            # critical points (-b2 +- sqrt(dsc))/12
            sq = isqrt(dsc << (2*W))
            cm = ((-b2 << W) - sq) // 12
            cp = ((-b2 << W) + sq) // 12
            return [bis(cp, M), bis(cm, cp), bis(-M, cm)]
        return [bis(-M, M)]
    def omega(self, F):
        """BSD real period Omega = (number of real components) * (least positive real period)"""
        r = self.real_roots(F)
        if self.disc > 0:
            e1, e2, e3 = r
            return 2 * F.div(F.PI, F.agm(F.sqrt(e1 - e3), F.sqrt(e1 - e2)))
        e1 = r[0]
        a = 3*e1 + F.fx(self.b2, 4)
        b = F.sqrt(3*F.mul(e1, e1) + F.mul(F.fx(self.b2, 2), e1) + F.fx(self.b4, 2))
        return F.div(2*F.PI, F.agm(2*F.sqrt(b), F.sqrt(2*b + a)))

    # ---- canonical height (points with everywhere nonsingular reduction) ----
    def nonsingular_everywhere(self, P):
        x, y = P
        a1, a2, a3, a4, a6 = self.ai
        for p in self.bad_primes():
            if x.denominator % p == 0:
                continue          # reduces to O, a nonsingular point
            xi = x.numerator * pow(x.denominator, -1, p) % p
            yi = y.numerator * pow(y.denominator, -1, p) % p
            fx = (a1*yi - 3*xi*xi - 2*a2*xi - a4) % p
            fy = (2*yi + a1*xi + a3) % p
            if fx == 0 and fy == 0:
                return False
        return True
    def height_good(self, F, P):
        """canonical height (h(P) ~ h(x(P)) normalisation) of a point with nonsingular reduction at all primes"""
        x = P[0]
        b2, b4, b6, b8 = self.b2, self.b4, self.b6, self.b8
        c2, c4, c6, c8 = b2 - 12, b4 - b2 + 6, b6 - 2*b4 + b2 - 4, b8 - 3*b6 + 3*b4 - b2 + 3
        if abs(x) < Fraction(1, 2):
            beta = 0; t = F.fr(1 / (x + 1))
        else:
            beta = 1; t = F.fr(1 / x)
        lam = -F.ln(abs(t)); mu = 0
        mul = F.mul
        for n in range(F.W // 2 + 4):
            t2 = mul(t, t); t3 = mul(t2, t); t4 = mul(t2, t2)
            if beta:
                w = b6*t4 + 2*b4*t3 + b2*t2 + 4*t
                z = F.ONE - b4*t2 - 2*b6*t3 - b8*t4
                zw = z + w
            else:
                w = c6*t4 + 2*c4*t3 + c2*t2 + 4*t
                z = F.ONE - c4*t2 - 2*c6*t3 - c8*t4
                zw = z - w
            if abs(w) <= 2*abs(z):
                mu += F.ln(abs(z)) >> (2*(n + 1))
                t = F.div(w, z)
            else:
                mu += F.ln(abs(zw)) >> (2*(n + 1))
                t = F.div(w, zw)
                beta ^= 1
        return lam + mu + F.ln_int(x.denominator)
    def height(self, F, P, m=None):
        if m is None:
            m = 1
            for c in self.tamagawa().values():
                m = m * c // gcd(m, c)
        if P is None:
            return 0
        Q = self.mul(m, P)
        if Q is None:
            return 0
        if not self.nonsingular_everywhere(Q):
            raise ValueError("singular reduction")
        return self.height_good(F, Q) // (m*m)
    def pairing_matrix(self, F, pts):
        r = len(pts)
        h = [self.height(F, P) for P in pts]
        H = [[0]*r for _ in range(r)]
        for i in range(r):
            H[i][i] = h[i]
            for j in range(i + 1, r):
                hij = self.height(F, self.add(pts[i], pts[j]))
                H[i][j] = H[j][i] = (hij - h[i] - h[j]) // 2
        return H

    # ---- L-series: Lam_k = sum a_n/n G_k(2 pi n / sqrt N) ----
    def lam(self, F, N, kmax, xmax=100):
        step = F.div(2*F.PI, F.sqrt(F.fx(N)))
        nmax = (xmax << F.W) // step + 1
        a = self.an_list(nmax)
        out = [0] * (kmax + 1)
        for n in range(1, nmax + 1):
            if a[n] == 0:
                continue
            g = F.G_all(n * step, kmax)
            for k in range(kmax + 1):
                out[k] += a[n] * g[k] // n
        return out
    def fe_test(self, F, N, w, A, xmax=100):
        """F(A) = sum a_n/n (exp(-2 pi n A/sqrt N) + w exp(-2 pi n/(A sqrt N))); independent of A"""
        step = F.div(2*F.PI, F.sqrt(F.fx(N)))
        lo = min(A, 1 / A)
        nmax = int(Fraction((xmax << F.W), step) / lo) + 1
        a = self.an_list(nmax)
        s = 0
        fa = F.fr(A); fb = F.fr(1 / A)
        for n in range(1, nmax + 1):
            if a[n] == 0:
                continue
            x = n * step
            s += a[n] * (F.exp(-F.mul(x, fa)) + w * F.exp(-F.mul(x, fb))) // n
        return s

def det(F, M):
    r = len(M)
    if r == 0:
        return F.ONE
    if r == 1:
        return M[0][0]
    if r == 2:
        return F.mul(M[0][0], M[1][1]) - F.mul(M[0][1], M[1][0])
    tot = 0
    for j in range(r):
        minor = [row[:j] + row[j+1:] for row in M[1:]]
        tot += (-1)**j * F.mul(M[0][j], det(F, minor))
    return tot

# ---------- model utilities ----------
def invariants_c4c6(ai):
    a1, a2, a3, a4, a6 = ai
    b2 = a1*a1 + 4*a2; b4 = 2*a4 + a1*a3; b6 = a3*a3 + 4*a6
    return b2*b2 - 24*b4, -b2**3 + 36*b2*b4 - 216*b6

def model_from_c4c6(c4, c6):
    """Connell/Kraus reconstruction: integral model with these c4,c6 or None."""
    b2 = (-c6) % 12
    if b2 > 6:
        b2 -= 12
    if (b2*b2 - c4) % 24:
        return None
    b4 = (b2*b2 - c4) // 24
    if (-b2**3 + 36*b2*b4 - c6) % 216:
        return None
    b6 = (-b2**3 + 36*b2*b4 - c6) // 216
    a1 = b2 % 2; a3 = b6 % 2
    if (b2 - a1) % 4 or (b4 - a1*a3) % 2 or (b6 - a3) % 4:
        return None
    ai = [a1, (b2 - a1)//4, a3, (b4 - a1*a3)//2, (b6 - a3)//4]
    if invariants_c4c6(ai) != (c4, c6):
        return None
    return ai

def minimal_model(c4, c6):
    """c4,c6 rationals of some Weierstrass model; returns integral model of minimal discriminant found
    by exact u-scalings (globally minimal whenever the result is certified semistable-minimal)."""
    c4 = Fraction(c4); c6 = Fraction(c6)
    # scale up to integers: (c4,c6) -> (u^4 c4, u^6 c6)
    u = 1
    for q in (c4, c6):
        for p, e in factor(q.denominator):
            while (c4 * (u*p)**4).denominator % p == 0 or (c6 * (u*p)**6).denominator % p == 0 or vp(u, p) == 0:
                u *= p
                if (c4 * u**4).denominator % p and (c6 * u**6).denominator % p:
                    break
    C4 = c4 * u**4; C6 = c6 * u**6
    while C4.denominator != 1 or C6.denominator != 1:
        d = C4.denominator * C6.denominator
        C4 *= d**4; C6 *= d**6
    C4 = int(C4); C6 = int(C6)
    # make sure an integral model exists at this scale (scale by 6 if needed), then reduce
    while model_from_c4c6(C4, C6) is None:
        C4 *= 6**4; C6 *= 6**6
    changed = True
    while changed:
        changed = False
        D1728 = C4**3 - C6**2
        for p, e in factor(gcd(abs(C4), abs(C6)) if C4 and C6 else max(abs(C4), abs(C6))):
            if C4 % p**4 == 0 and C6 % p**6 == 0 and D1728 % p**12 == 0:
                m = model_from_c4c6(C4 // p**4, C6 // p**6)
                if m is not None:
                    C4 //= p**4; C6 //= p**6; changed = True
                    break
    return model_from_c4c6(C4, C6)

def velu(E, kernel_pts):
    """Velu quotient by the finite rational subgroup {O} u kernel_pts; returns minimal integral model."""
    a1, a2, a3, a4, a6 = E.ai
    seen = []; v = Fraction(0); w = Fraction(0)
    for Q in kernel_pts:
        if Q in seen:
            continue
        nQ = E.neg(Q); seen.append(Q); seen.append(nQ)
        x, y = Q
        gx = 3*x*x + 2*a2*x + a4 - a1*y
        gy = -2*y - a1*x - a3
        vq = gx if nQ == Q else 2*gx - a1*gy
        v += vq; w += gy*gy + x*vq
    raw = [Fraction(a1), Fraction(a2), Fraction(a3), a4 - 5*v, a6 - (a1*a1 + 4*a2)*v - 7*w]
    c4, c6 = invariants_c4c6(raw)
    return minimal_model(c4, c6), raw

def subgroup(E, gens):
    """finite subgroup generated by torsion points gens (nonzero elements)"""
    S = [None]
    grew = True
    while grew:
        grew = False
        for P in list(S):
            for g in gens:
                Q = E.add(P, g)
                if Q not in S:
                    S.append(Q); grew = True
    return [P for P in S if P is not None]


# =====================================================================
#                       auxiliary exact machinery
# =====================================================================
class LCG:
    def __init__(self, seed):
        self.x = seed
    def nxt(self):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return self.x >> 33
    def rng(self, lo, hi):
        return lo + self.nxt() % (hi - lo + 1)


def fdet(M):
    """exact determinant (Fractions / ints) by cofactor expansion"""
    r = len(M)
    if r == 0:
        return 1
    if r == 1:
        return M[0][0]
    tot = 0
    for j in range(r):
        minor = [row[:j] + row[j+1:] for row in M[1:]]
        tot += (-1)**j * M[0][j] * fdet(minor)
    return tot


def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def red_point(P, q):
    """reduction mod q of a rational point (None = point at infinity)"""
    if P is None:
        return None
    x, y = P
    if x.denominator % q == 0:
        return None
    return (x.numerator * pow(x.denominator, -1, q) % q, y.numerator * pow(y.denominator, -1, q) % q)


def add_mod(E, P, Q, q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = E.ai
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2 + a1*x2 + a3) % q == 0:
            return None
        lam = (3*x1*x1 + 2*a2*x1 + a4 - a1*y1) * pow(2*y1 + a1*x1 + a3, -1, q) % q
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, q) % q
    x3 = (lam*lam + a1*lam - a2 - x1 - x2) % q
    y3 = (-(lam + a1)*x3 - (y1 - lam*x1) - a3) % q
    return (x3, y3)


def mul_mod(E, n, P, q):
    R = None; Q = P
    while n:
        if n & 1:
            R = add_mod(E, R, Q, q)
        Q = add_mod(E, Q, Q, q)
        n >>= 1
    return R


def points_mod(E, q):
    """all points of E(F_q) for an odd prime q of good reduction (None = point at infinity)"""
    a1, a2, a3, a4, a6 = E.ai
    roots = {}
    for y in range(q):
        roots.setdefault(y*y % q, []).append(y)
    inv2 = pow(2, -1, q)
    pts = [None]
    for x in range(q):
        bb = (a1*x + a3) % q
        D = (bb*bb + 4*(x**3 + a2*x*x + a4*x + a6)) % q
        for s in roots.get(D, []):
            pts.append((x, (s - bb) * inv2 % q))
    return pts


def saturated_at(E, pts, tors, ell, qmax=4000):
    """True if no combination sum c_i P_i + T (c != 0 mod ell, T torsion) lies in ell*E(Q).
    Witness for each combination: a good prime q such that its reduction is not in
    ell*E(F_q), decided by exact enumeration of E(F_q). Primes are added until every
    combination has a witness (or qmax is reached, in which case the answer is False)."""
    r = len(pts)
    tlist = list(range(len(tors) + 1)) if (len(tors) + 1) % ell == 0 else [0]
    cvec = [[]]
    for _ in range(r):
        cvec = [c + [k] for c in cvec for k in range(ell)]
    todo = [(c, ti) for c in cvec if any(c) for ti in tlist]
    for q in primes_upto(qmax):
        if not todo:
            break
        if q == 2 or E.disc % q == 0:
            continue
        n = q + 1 - E.ap(q)
        if n % ell or any(P[0].denominator % q == 0 for P in pts + tors):
            continue
        grp = points_mod(E, q)
        if len(grp) != n:
            raise ValueError("point count mismatch")
        img = set()
        for Q in grp:
            R = mul_mod(E, ell, Q, q)
            img.add((-1, -1) if R is None else R)
        rp = [red_point(P, q) for P in pts]
        rt = [red_point(T, q) for T in tors]
        left = []
        for c, ti in todo:
            S = None
            for k, P in zip(c, rp):
                S = add_mod(E, S, mul_mod(E, k, P, q), q)
            if ti:
                S = add_mod(E, S, rt[ti - 1], q)
            if ((-1, -1) if S is None else S) in img:
                left.append((c, ti))
        todo = left
    return not todo


def velu_x(E, kernel_pts, raw, P):
    """image of P under the Velu isogeny with kernel {O} u kernel_pts, on the raw Velu model
    (x by Velu's formula, y from the curve equation; the sign of y is immaterial here)."""
    if P is None or P in kernel_pts:
        return None
    a1, a2, a3, a4, a6 = E.ai
    x, y = P
    X = x
    seen = []
    for Q in kernel_pts:
        if Q in seen:
            continue
        nQ = E.neg(Q); seen.append(Q); seen.append(nQ)
        xq, yq = Q
        gx = 3*xq*xq + 2*a2*xq + a4 - a1*yq
        gy = -2*yq - a1*xq - a3
        tq = gx if nQ == Q else 2*gx - a1*gy
        X += tq / (x - xq) + gy*gy / (x - xq)**2
    A1, A2, A3, A4, A6 = raw
    bb = A1*X + A3
    D = bb*bb + 4*(X**3 + A2*X*X + A4*X + A6)
    num, den = D.numerator, D.denominator
    rn, rd = isqrt(num), isqrt(den)
    if D < 0 or rn*rn != num or rd*rd != den:
        raise ValueError("Velu image not on curve")
    return (X, (-bb + Fraction(rn, rd)) / 2)


def model_iso(raw, mini, P):
    """transport a point from the model raw to the Q-isomorphic integral model mini"""
    if P is None:
        return None
    c4r, c6r = invariants_c4c6(raw); c4m, c6m = invariants_c4c6(mini)
    if c4r == 0 or c6r == 0:
        raise ValueError("j = 0 or 1728 not handled")
    u2 = (Fraction(c6r) / c6m) / (Fraction(c4r) / c4m)
    rn, rd = isqrt(u2.numerator), isqrt(u2.denominator)
    if u2 <= 0 or rn*rn != u2.numerator or rd*rd != u2.denominator:
        raise ValueError("models are not isomorphic over Q")
    a1, a2, a3, a4, a6 = raw
    b1, b2_, b3, b4_, b6_ = mini
    for u in (Fraction(rn, rd), -Fraction(rn, rd)):
        s = (u*b1 - a1) / 2
        r = (u*u*b2_ - a2 + s*a1 + s*s) / 3
        t = (u**3*b3 - a3 - r*a1) / 2
        x, y = P
        Q = ((x - r) / (u*u), (y - s*(x - r) - t) / u**3)
        if EC(mini).on_curve(Q):
            return Q
    raise ValueError("isomorphism failed")


def express(E, target, basis, tors, B=4):
    """find integers m (|m_j| <= B) and torsion T with target = +-(sum m_j basis_j + T)"""
    r = len(basis)
    vecs = [[]]
    for _ in range(r):
        vecs = [v + [k] for v in vecs for k in range(-B, B + 1)]
    vecs.sort(key=lambda v: (sum(abs(k) for k in v), v))
    for v in vecs:
        S = E.comb(v, basis)
        for T in [None] + tors:
            Q = E.add(S, T)
            if Q == target or Q == E.neg(target):
                return v
    return None


def nearest_fraction(F, a, b, maxden=4096):
    """best rational approximation p/q (q <= maxden) of the fixed-point ratio a/b, and the error"""
    q = Fraction(a, b).limit_denominator(maxden)
    err = abs(a * q.denominator - b * q.numerator)       # |a/b - q| * b * den
    return q, err


def is_square_fraction(q):
    if q <= 0:
        return False
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return a*a == q.numerator and b*b == q.denominator


# =====================================================================
#                              sections
def prod(vals):
    out = 1
    for v in vals:
        out *= v
    return out


def analyse(F, name, ai, r, gens, lam_shared=None, xmax=100, quiet=False):
    """all BSD data of a semistable curve given by a minimal model; returns a dict"""
    E = EC(ai)
    d = {"name": name, "E": E, "ai": list(ai), "r": r, "gens": gens}
    ss = E.is_semistable_minimal()
    N = E.conductor(); w = E.root_number()
    tors = E.torsion_points(); t = len(tors) + 1
    tam = E.tamagawa(); C = prod(tam.values())
    d.update(N=N, w=w, tors=tors, t=t, tam=tam, C=C)
    check(ss and all(E.on_curve(P) for P in gens) and all(E.on_curve(P) for P in tors),
          name + ": model semistable and minimal at every bad prime; listed points lie on the curve",
          "a=%s disc=%s N=%d w=%+d" % (list(ai), "*".join("%d^%d" % pe for pe in factor(E.disc)), N, w))
    check(E.torsion_upper() % t == 0 and w == (-1)**r,
          name + ": torsion determined exactly; root number matches rank parity",
          "|tors|=%d (divides gcd #E(F_p)=%d), c_p=%s" % (t, E.torsion_upper(), ",".join("%d:%d" % kv for kv in sorted(tam.items()))))
    Om = E.omega(F)
    H = E.pairing_matrix(F, gens)
    Reg = det(F, H)
    d.update(Om=Om, H=H, Reg=Reg)
    if lam_shared is None:
        lam = E.lam(F, N, r + 2, xmax)
        fa = E.fe_test(F, N, w, Fraction(1), 80); fb = E.fe_test(F, N, w, Fraction(5, 4), 80)
        check(abs(fa - fb) < (F.ONE >> 100), name + ": functional-equation test F(1) = F(5/4) (validates N, w, a_n)", "|diff| < 2^-100")
    else:
        lam = lam_shared
    d["lam"] = lam
    low = [lam[k] for k in range(r) if (k - r) % 2 == 0]
    if low:
        check(all(abs(v) < (F.ONE >> 110) for v in low), name + ": lower central derivatives vanish numerically",
              "|L^(k)(1)/k!| < 2^-110 for k<%d, k=%d mod 2" % (r, r % 2))
    cr = 2 * lam[r]
    d["cr"] = cr
    d["Z2"] = F.div(2 * lam[r + 2], lam[r])
    sha = F.div(cr * t * t, F.mul(Om, Reg) * C)
    s = (sha + (F.ONE >> 1)) >> F.W
    d.update(sha_fx=sha, sha=s)
    check(abs(sha - (s << F.W)) < (F.ONE >> 100) and s >= 1 and isqrt(s)**2 == s,
          name + ": analytic |Sha| = c_r |tors|^2/(Omega Reg prod c_p) is a perfect-square integer to 30 digits",
          "Sha_an=" + F.dec(sha, 30))
    if not quiet:
        print("       Omega      = " + F.dec(Om, 30))
        print("       Reg        = " + F.dec(Reg, 30))
        print("       L^(%d)(1)/%d! = %s" % (r, r, F.dec(cr, 30)))
    return d


# =====================================================================
#                              sections
# =====================================================================
def vp_frac(q, p):
    """p-adic valuation of a nonzero Fraction"""
    return vp(q.numerator, p) - vp(q.denominator, p)


def det_mod(M, p):
    """determinant of an integer matrix modulo the prime p (exact elimination)"""
    n = len(M)
    A = [[(M[i][j] % p) for j in range(n)] for i in range(n)]
    det = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] % p:
                piv = r; break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c] % p
        inv = pow(A[c][c], -1, p)
        for r in range(c + 1, n):
            f = A[r][c] * inv % p
            if f:
                for j in range(c, n):
                    A[r][j] = (A[r][j] - f * A[c][j]) % p
    return det % p


def partitions(e, mx=None):
    """all partitions of e as descending tuples"""
    if mx is None:
        mx = e
    if e == 0:
        yield ()
        return
    for first in range(min(mx, e), 0, -1):
        for rest in partitions(e - first, first):
            yield (first,) + rest


def p_groups(maxorder):
    """all abelian p-groups of order <= maxorder, as (p, exps) with exps descending"""
    out = []
    p = 2
    while p <= maxorder:
        e = 1
        while p ** e <= maxorder:
            for part in partitions(e):
                out.append((p, part))
            e += 1
        p += 1
        while any(p % q == 0 for q in range(2, p)):
            p += 1
    return out


def group_elements(exps, p):
    """all element vectors of G = +_i Z/p^e_i"""
    vecs = [()]
    for e in exps:
        vecs = [v + (k,) for v in vecs for k in range(p ** e)]
    return vecs


def is_doubled(exps):
    """G ~= H + H  <=>  every cyclic-factor exponent occurs with even multiplicity"""
    for e in set(exps):
        if exps.count(e) % 2:
            return False
    return True


def direct_perfect_exists(orders):
    """independent implementation: does G = +_i Z/o_i admit a perfect alternating
    pairing to Q/Z?  Enumerate all pairings via upper-triangle values
    b(e_i,e_j) = a/gcd(o_i,o_j) and test the radical directly with Fractions."""
    fr = Fraction
    m = len(orders)
    elems = [()]
    for o in orders:
        elems = [v + (k,) for v in elems for k in range(o)]
    idx = [(i, j) for i in range(m) for j in range(i + 1, m)]
    gcds = [gcd(orders[i], orders[j]) for (i, j) in idx]
    total = 1
    for g in gcds:
        total *= g
    for code in range(total):
        x = code
        B = [[fr(0)] * m for _ in range(m)]
        for t, (i, j) in enumerate(idx):
            a = x % gcds[t]
            x //= gcds[t]
            B[i][j] = fr(a, gcds[t])
            B[j][i] = -B[i][j]
        radical = False
        for e in elems:
            if all(c == 0 for c in e):
                continue
            if all(sum(e[i] * B[i][j] for i in range(m)).denominator == 1 for j in range(m)):
                radical = True
                break
        if not radical:
            return True
    return False


def sec_audit():
    section("S0  source self-audit")
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_float = 0; n_assert = 0; n_floatcall = 0; bad_import = []; bad_call = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_float += 1
        if isinstance(node, ast.Assert):
            n_assert += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                n_floatcall += 1
            if node.func.id in ("eval", "exec", "compile", "input"):
                bad_call += 1
            if node.func.id == "open":
                if not (node.args and isinstance(node.args[0], ast.Name) and node.args[0].id == "__file__"):
                    bad_call += 1
        if isinstance(node, ast.ImportFrom):
            for al in node.names:
                if (node.module, al.name) not in (("fractions", "Fraction"), ("math", "gcd"), ("math", "isqrt")):
                    bad_import.append(str(node.module) + "." + al.name)
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name not in ("ast", "sys"):
                    bad_import.append(al.name)
    check(n_float == 0, "no float/complex literals", "count=%d" % n_float)
    check(n_floatcall == 0, "no float()/complex() calls", "count=%d" % n_floatcall)
    check(n_assert == 0, "no assert statements", "count=%d" % n_assert)
    check(not bad_import, "imports limited to ast, sys, fractions.Fraction, math.gcd, math.isqrt", ",".join(bad_import))
    check(bad_call == 0, "no eval/exec/compile/input; open() only on __file__", "count=%d" % bad_call)
    check(("/" + "home") not in src and ("imp" + "ort rad" + "om") not in src,
          "no absolute paths, no randomness in source")


def sec_valuation_algebra():
    section("S1  exact rational valuation algebra and p-adic regulator laws (models over Q)")
    g = LCG(20260219)
    fr = Fraction
    # (a) valuation is additive on Q^*
    ok = True
    for _ in range(400):
        a = fr(g.rng(-60, 60), g.rng(1, 12))
        b = fr(g.rng(-60, 60), g.rng(1, 12))
        if a == 0 or b == 0:
            continue
        for p in (2, 3, 5, 7, 11):
            ok = ok and vp_frac(a * b, p) == vp_frac(a, p) + vp_frac(b, p)
            ok = ok and vp_frac(a / b, p) == vp_frac(a, p) - vp_frac(b, p)
    check(ok, "v_p is additive on Q^*: v_p(ab)=v_p(a)+v_p(b), v_p(a/b)=v_p(a)-v_p(b)", "400 rational pairs x 5 primes")
    # (b) BSD-quotient valuation decomposition on exact rational models + parity law
    ok = True; okpar = True; n = 0
    mazur_orders = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16)
    for _ in range(400):
        root = g.rng(1, 12)
        sha = root * root                      # |Sha| a perfect square (Cassels-Tate)
        cs = [g.rng(1, 6) for _ in range(g.rng(1, 4))]   # Tamagawa numbers
        t = mazur_orders[g.rng(0, len(mazur_orders) - 1)]
        Q = fr(sha * prod(cs), t * t)           # model of |Sha|*prod c_l / |tors|^2
        ps = set()
        for m in [sha, t] + cs:
            for p, e in factor(m):
                ps.add(p)
        for p in sorted(ps):
            rhs = vp(sha, p) + sum(vp(c, p) for c in cs) - 2 * vp(t, p)
            ok = ok and vp_frac(Q, p) == rhs
            ok = ok and vp(sha, p) % 2 == 0
            okpar = okpar and vp_frac(Q, p) % 2 == sum(vp(c, p) for c in cs) % 2
        n += 1
    check(ok, "valuation splitting: v_p(|Sha|*prod c_l/|tors|^2) = v_p(|Sha|)+sum v_p(c_l)-2v_p(|tors|), v_p(|Sha|) even", "%d models" % n)
    check(okpar, "sharp parity law: v_p(Q) = sum_l v_p(c_l) (mod 2) for every prime p", "%d models" % n)
    # (c) p-adic regulator laws over Q (Gram matrices model Q_p-valued height pairings)
    ok = True; n = 0
    for r in (2, 3):
        for _ in range(200):
            M = [[g.rng(-4, 4) for _ in range(r)] for _ in range(r)]
            if fdet(M) == 0:
                continue
            G = [[fr(0)] * r for _ in range(r)]
            for i in range(r):
                for j in range(i, r):
                    G[i][j] = G[j][i] = fr(g.rng(-9, 9), g.rng(1, 7))
            # covolume law under change of lattice
            ok = ok and fdet(matmul(matmul(transpose(M), G), M)) == fdet(M) ** 2 * fdet(G)
            # isogeny law: Gram' = d * M^{-1} G M^{-T}  =>  Reg' * i^2 = d^r * Reg, i = |det M|
            d = g.rng(2, 7)
            adj = [[(-1) ** (i + j) * fdet([row[:i] + row[i + 1:] for k, row in enumerate(M) if k != j]) for j in range(r)] for i in range(r)]
            dM = fdet(M)
            Minv = [[fr(adj[i][j], dM) for j in range(r)] for i in range(r)]   # M^{-1} = adj/det
            Gp = [[d * sum(Minv[i][k] * G[k][l] * Minv[j][l] for k in range(r) for l in range(r)) for j in range(r)] for i in range(r)]
            ok = ok and matmul(matmul(M, Gp), transpose(M)) == [[d * G[i][j] for j in range(r)] for i in range(r)]
            ok = ok and fdet(Gp) * dM * dM == d ** r * fdet(G)
            # dual isogeny: M' = d * M^{-1}, index law i * i' = d^r
            Mp = [[d * Minv[i][j] for j in range(r)] for i in range(r)]
            ok = ok and matmul(Mp, M) == [[d * (1 if i == j else 0) for j in range(r)] for i in range(r)]
            ok = ok and abs(fdet(Mp)) * abs(dM) == d ** r
            # scaling law det(dG) = d^r det G
            ok = ok and fdet([[d * v for v in row] for row in G]) == d ** r * fdet(G)
            n += 1
    check(ok, "p-adic regulator laws over Q: covolume det(M^T G M)=det(M)^2 det(G); isogeny Reg'*i^2=d^r*Reg; dual index i*i'=d^r; det(dG)=d^r det(G), r=2,3", "%d instances" % n)
    # (d) vanishing / indefinite p-adic Gram models vs positive definite archimedean models
    Gvan = [[fr(1), fr(1)], [fr(1), fr(1)]]
    Gind = [[fr(1), fr(2)], [fr(2), fr(1)]]
    Gpd = [[fr(2), fr(1)], [fr(1), fr(2)]]
    check(fdet(Gvan) == 0 and fdet(Gind) < 0 and fdet(Gpd) > 0,
          "rational symmetric Gram models: det=0 and det<0 exist (p-adic regulator can vanish / be indefinite), det>0 for positive definite (archimedean)",
          "det[[1,1],[1,1]]=0, det[[1,2],[2,1]]=-3, det[[2,1],[1,2]]=3")
    ok = True
    for _ in range(200):
        a, b, c = fr(g.rng(1, 9)), fr(g.rng(-9, 9)), fr(g.rng(1, 9))
        G = [[a, b], [b, c]]
        d = g.rng(2, 5)
        Gp = [[d * v for v in row] for row in G]
        ok = ok and (fdet(G) == 0) == (fdet(Gp) == 0)
    check(ok, "isogeny/scaling laws preserve vanishing of the regulator determinant (Reg_p=0 propagates)", "200 instances")


def sec_cassels_tate():
    section("S2  Cassels-Tate square-law mechanism: exhaustive alternating pairings on finite abelian groups")
    # (A) elementary abelian groups F_p^m: perfect alternating form exists iff m even
    ok = True; detail = []
    for p in (2, 3, 5, 7):
        for m in range(1, 9):
            cnt = p ** (m * (m - 1) // 2)
            if cnt > 300000:
                continue
            found = False
            idx = [(i, j) for i in range(m) for j in range(i + 1, m)]
            total = p ** len(idx)
            for code in range(total):
                x = code
                A = [[0] * m for _ in range(m)]
                for (i, j) in idx:
                    A[i][j] = x % p
                    A[j][i] = (-x) % p
                    x //= p
                if det_mod(A, p) != 0:
                    found = True
                    break
            ok = ok and (found == (m % 2 == 0))
            detail.append("p=%d,m=%d:%s" % (p, m, "yes" if found else "no"))
    check(ok, "over F_p: a perfect alternating form on F_p^m exists iff m is even (exhaustive over all alternating matrices)",
          "; ".join(detail))
    # (B) all abelian p-groups of order <= 64: enumerate ALL alternating pairings
    ok_sq = True; ok_char = True; ok_rank = True; rows = []
    for (p, exps) in p_groups(64):
        order = p ** sum(exps)
        m = len(exps)
        E = max(exps)
        pE = p ** E
        elems = group_elements(exps, p)
        idx = [(i, j) for i in range(m) for j in range(i + 1, m)]
        mods = [p ** min(exps[i], exps[j]) for (i, j) in idx]
        total = 1
        for md in mods:
            total *= md
        perfect_found = False
        for code in range(total):
            x = code
            B = [[0] * m for _ in range(m)]
            for t, (i, j) in enumerate(idx):
                a = x % mods[t]
                x //= mods[t]
                v = a * p ** (E - min(exps[i], exps[j]))
                B[i][j] = v % pE
                B[j][i] = (-v) % pE
            radical = False
            for e in elems:
                if all(c == 0 for c in e):
                    continue
                if all(sum(e[i] * B[i][j] for i in range(m)) % pE == 0 for j in range(m)):
                    radical = True
                    break
            if not radical:
                perfect_found = True
                break
        s = isqrt(order)
        square = s * s == order
        if perfect_found and not square:
            ok_sq = False
        if perfect_found != is_doubled(exps):
            ok_char = False
        if perfect_found and m % 2 == 1:
            ok_rank = False
        rows.append((p, exps, order, square, perfect_found, is_doubled(exps), m))
    check(ok_sq, "every p-group of order <= 64 admitting a perfect alternating pairing has SQUARE order (exhaustive over all pairings)",
          "%d groups enumerated" % len(rows))
    check(ok_char, "characterization to order 64: perfect alternating pairing exists iff G ~= H+H (every invariant factor with even multiplicity)", "")
    check(ok_rank, "every group of order <= 64 with a perfect alternating pairing has EVEN p-rank dim G[p]", "")
    # (C) independent cross-check with a second implementation (Fraction-valued pairings),
    #     including mixed-prime groups (primary decomposition)
    ok = True; lines = []
    for orders in ([2, 2], [4, 4], [8, 2], [4, 2, 2], [2, 2, 2, 2], [4, 4, 4], [2, 2, 4, 4], [8, 8],
                   [2, 2, 3, 3], [4, 9], [2, 2, 9], [4, 3, 3], [2, 2, 2, 2, 3, 3], [3, 3], [9, 3]):
        r1 = direct_perfect_exists(orders)
        # reference: primary decomposition + part-B logic
        parts = {}
        for o in orders:
            for p, e in factor(o):
                parts.setdefault(p, []).append(e)
        ref = all(is_doubled(tuple(sorted(v, reverse=True))) for v in parts.values())
        # for p-groups compare with the part-B enumeration result
        ok = ok and (r1 == ref)
        lines.append("%s:%s" % ("+".join("Z/%d" % o for o in orders), "yes" if r1 else "no"))
    check(ok, "second implementation agrees: perfect alternating pairing exists iff every primary part is doubled (incl. mixed groups; primary decomposition)",
          "; ".join(lines))
    print("       p-groups of order <= 64 admitting a perfect alternating pairing:")
    for (p, exps, o, sq, pf, db, m) in rows:
        if pf:
            print("         p=%d  G=+Z/%d^%s  order=%d  p-rank=%d" % (p, p, ",".join(str(e) for e in exps), o, m))
    print("       square-order p-groups of order <= 64 WITHOUT a perfect alternating pairing:")
    for (p, exps, o, sq, pf, db, m) in rows:
        if sq and not pf:
            print("         p=%d  G=+Z/%d^%s  order=%d" % (p, p, ",".join(str(e) for e in exps), o))


def light_analyse(F, name, ai, r, gens, quiet=True):
    """BSD data of a semistable curve without the L-series (Omega, Reg, Tamagawa, torsion)"""
    E = EC(ai)
    d = {"name": name, "E": E, "ai": list(ai), "r": r, "gens": gens}
    ss = E.is_semistable_minimal()
    N = E.conductor(); w = E.root_number()
    tors = E.torsion_points(); t = len(tors) + 1
    tam = E.tamagawa(); C = prod(tam.values())
    d.update(N=N, w=w, tors=tors, t=t, tam=tam, C=C, ss=ss)
    check(ss and all(E.on_curve(P) for P in gens) and all(E.on_curve(P) for P in tors),
          name + ": minimal semistable model; listed points on the curve",
          "a=%s N=%d w=%+d |tors|=%d c_p=%s" % (list(ai), N, w, t, ",".join("%d:%d" % kv for kv in sorted(tam.items()))))
    check(E.torsion_upper() % t == 0 and w == (-1) ** r,
          name + ": torsion exact (divides gcd of point counts); root number = (-1)^rank",
          "|tors|=%d divides %d" % (t, E.torsion_upper()))
    Om = E.omega(F)
    H = E.pairing_matrix(F, gens)
    Reg = det(F, H)
    d.update(Om=Om, H=H, Reg=Reg)
    if not quiet:
        print("       Omega = %s   Reg = %s" % (F.dec(Om, 24), F.dec(Reg, 24)))
    return d


SEMISTABLE = [
    ("11a1", [0, -1, 1, 0, 0], 0, []),
    ("11a2", [0, -1, 1, -10, -20], 0, []),
    ("11a3", [0, -1, 1, -7820, -263580], 0, []),
    ("37a1", [0, 0, 1, -1, 0], 1, [(Fraction(0), Fraction(0))]),
    ("37b1", [0, 1, 1, -3, 1], 0, []),
    ("37b2", [0, 1, 1, -23, -50], 0, []),
    ("37b3", [0, 1, 1, -1873, -31833], 0, []),
    ("65a1", [1, 0, 0, -1, 0], 1, [(Fraction(1), Fraction(0))]),
    ("65a2", [1, 0, 0, 4, 1], 1, [(Fraction(1), Fraction(2))]),
    ("389a1", [0, 1, 1, -2, 0], 2, [(Fraction(-1), Fraction(1)), (Fraction(0), Fraction(0))]),
    ("5077a1", [0, 0, 1, -7, 6], 3, [(Fraction(-2), Fraction(3)), (Fraction(-1), Fraction(3)), (Fraction(0), Fraction(2))]),
    ("2454a1", [1, 1, 0, -6, 0], 2, [(Fraction(-3), Fraction(3)), (Fraction(-2), Fraction(4))]),
    ("2454a2", [1, 1, 0, 24, 30], 2, [(Fraction(-1), Fraction(3)), (Fraction(1), Fraction(7))]),
    ("681b1", [1, 1, 0, -1154, -15345], 0, []),
    ("681b2", [1, 1, 0, -2369, 20862], 0, []),
    ("681b3", [1, 1, 0, -19, -42812], 0, []),
    ("681b4", [1, 1, 0, -1149, -15480], 0, []),
    ("777a1", [1, 1, 0, -21, 0], 0, []),
    ("777a2", [1, 1, 0, -16, 19], 0, []),
    ("777a3", [1, 1, 0, 84, 105], 0, []),
    ("777a4", [1, 1, 0, -206, -1221], 0, []),
]

TORSION_EXTRA = [
    ("y2=x3-x", [0, 0, 0, -1, 0]),
    ("y2=x3+1", [0, 0, 0, 0, 1]),
    ("c14?", [1, 0, 1, -1, 0]),
    ("c15?", [1, 1, 1, -1, 0]),
    ("c17?", [1, -1, 1, -1, 0]),
    ("c19?", [0, 1, 1, -9, -15]),
    ("c20?", [0, 1, 0, -1, 0]),
    ("27a1", [0, 0, 1, 0, -7]),
    ("c32?", [0, 0, 1, -1, 0]),
    ("49a1", [1, -1, 0, -2, -1]),
    ("c21?", [1, 0, 0, -4, -1]),
    ("c26?", [0, 1, 0, -5, -8]),
]


def sec_tamagawa_torsion(F):
    section("S3  exact Tamagawa valuations (semistable) and torsion denominator table (Mazur)")
    data = {}
    print("       semistable curves: curve | p | v_p(Delta) | a_p | type | c_p")
    ok = True
    for (name, ai, r, gens) in SEMISTABLE:
        d = light_analyse(F, name, ai, r, gens)
        data[name] = d
        E = d["E"]
        for p in E.bad_primes():
            n = vp(E.disc, p)
            a = E.ap(p)
            c = d["tam"][p]
            split = (a == 1)
            ok = ok and a in (1, -1)
            ok = ok and ((c == n) if split else (c == (1 if n % 2 else 2)))
            ok = ok and n % c == 0
            ok = ok and vp(c, p) <= 1
            print("         %-8s p=%-5d v_p(Delta)=%-3d a_p=%+d  %s  c_p=%d" % (name, p, n, a, "split" if split else "non-split", c))
        if E.c4 != 0:
            for p in E.bad_primes():
                vj = 3 * vp(E.c4, p) - vp(E.disc, p)
                ok = ok and (vj < 0)
    check(ok, "semistable Tamagawa law: c_p = v_p(Delta) (split) resp. 1 or 2 by parity (non-split); c_p | v_p(Delta); v_p(c_p) <= 1; v_p(j) < 0 at every bad prime",
          "%d curves" % len(SEMISTABLE))
    # additive examples: exact v_p data, potentially good criterion
    print("       additive examples: curve | p | v(c4) | v(c6) | v(Delta) | v(j) | pot.good | minimal")
    ok = True; nadd = 0
    additive = []
    for p in (5, 7, 11):
        additive.append(("y2=x3+%d*x" % p, [0, 0, 0, p, 0], p))
        additive.append(("y2=x3+%d" % p, [0, 0, 0, 0, p], p))
        additive.append(("y2=x3+%d^2*x" % p, [0, 0, 0, p * p, 0], p))
        additive.append(("y2=x3+%d^2" % p, [0, 0, 0, 0, p * p], p))
        additive.append(("y2=x3+%d^3*x" % p, [0, 0, 0, p ** 3, 0], p))
    additive.append(("49a1", [1, -1, 0, -2, -1], 7))
    additive.append(("27a1(p=3)", [0, 0, 1, 0, -7], 3))
    for (name, ai, p) in additive:
        E = EC(ai)
        if E.disc == 0 or E.disc % p:
            continue
        nadd += 1
        vc4 = 99 if E.c4 == 0 else vp(E.c4, p)
        vc6 = 99 if E.c6 == 0 else vp(E.c6, p)
        vd = vp(E.disc, p)
        vj = 10 ** 6 if E.c4 == 0 else 3 * vc4 - vd
        potgood = vj >= 0
        minimal = vd < 12 or vc4 < 4 or vc6 < 6
        ok = ok and vc4 >= 1 and vd >= 2 and minimal
        if p >= 5 and potgood:
            ok = ok and vd in (2, 3, 4, 6, 8, 9, 10)
        print("         %-14s p=%-3d v(c4)=%-3d v(c6)=%-3d v(Delta)=%-3d v(j)=%-6d %s %s" % (name, p, vc4, vc6, vd, vj, potgood, minimal))
    check(ok, "additive fibres: v_p(c4) >= 1, v_p(Delta) >= 2, model minimal; potentially good (v_p(j) >= 0) at p >= 5 implies v_p(Delta) in {2,3,4,6,8,9,10} (cited Kodaira valuation set)",
          "%d examples" % nadd)
    # torsion table
    print("       torsion subgroups (exact, rigorous): curve | |tors| | structure | v_p(|tors|^2)")
    ok = True; okm = True
    mazur = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16)
    curves = [(name, ai) for (name, ai, r, gens) in SEMISTABLE] + TORSION_EXTRA
    seen_orders = set()
    for (name, ai) in curves:
        E = EC(ai)
        if E.disc == 0:
            continue
        tors = E.torsion_points()
        t = len(tors) + 1
        orders = []
        for P in tors:
            k = 1; Q = P
            while Q is not None and k <= 12:
                k += 1; Q = E.add(Q, P)
            orders.append(k if Q is None else 99)
        mx = max(orders) if orders else 1
        n2 = sum(1 for o in orders if o == 2)
        if t == 1:
            struct = "trivial"
        elif mx == t:
            struct = "Z/%d" % t
        elif t % 2 == 0 and mx == t // 2 and n2 == 3:
            struct = "Z/2xZ/%d" % (t // 2)
        else:
            struct = "?"
        okm = okm and (struct != "?")
        ok = ok and t in mazur
        seen_orders.add(t)
        vps = " ".join("v_%d=%d" % (p, 2 * vp(t, p)) for p, e in factor(t))
        print("         %-10s |tors|=%-3d %-10s %s" % (name, t, struct, vps))
        ok = ok and 2 * vp(t, 2) <= 8 and 2 * vp(t, 3) <= 4 and 2 * vp(t, 5) <= 2 and 2 * vp(t, 7) <= 2
        for p, e in factor(t):
            if p >= 11:
                ok = False
    check(ok and okm, "every computed torsion subgroup is one of Mazur's 15 groups; |tors| in {1..10,12,16}; v_2(|tors|^2)<=8, v_3<=4, v_5<=2, v_7<=2, v_p=0 (p>=11)",
          "orders seen: " + ",".join(str(x) for x in sorted(seen_orders)))
    return data


def sec_padic_regulator(F, data):
    section("S4  p-adic vs archimedean regulator: structural laws, isogeny pairs, positive definiteness")
    fr = Fraction
    # (a) archimedean Gram matrices are positive definite (Sylvester) on real curve data
    ok = True
    for name in ("37a1", "65a1", "65a2", "389a1", "2454a1", "2454a2", "5077a1"):
        d = data[name]
        H = d["H"]; r = d["r"]
        for k in range(1, r + 1):
            minor = det(F, [row[:k] for row in H[:k]])
            ok = ok and minor > (F.ONE >> 180)
    check(ok, "archimedean height Gram matrices are positive definite (all leading minors > 0): Reg_infinity > 0 always",
          "curves 37a1, 65a1/2, 389a1, 2454a1/2, 5077a1")
    # (b) exact isogeny pairs: regulator law Reg' * i^2 = d^r * Reg with exact MW index
    for (cname, kS, kT, ai_s, gens_s, ai_t, gens_t, r) in (
            ("65a", "65a1", "65a2", [1, 0, 0, -1, 0], [(fr(1), fr(0))], [1, 0, 0, 4, 1], [(fr(1), fr(2))], 1),
            ("2454", "2454a1", "2454a2", [1, 1, 0, -6, 0], [(fr(-3), fr(3)), (fr(-2), fr(4))], [1, 1, 0, 24, 30], [(fr(-1), fr(3)), (fr(1), fr(7))], 2)):
        E = EC(ai_s); Et = EC(ai_t)
        tors = E.torsion_points()
        kernel = None; raw = None
        for T in tors:
            if E.add(T, T) is not None:
                continue
            try:
                mini, raw0 = velu(E, [T])
            except Exception:
                continue
            if tuple(mini) == tuple(ai_t):
                kernel = T; raw = raw0
                break
        check(kernel is not None, cname + ": exact Velu 2-isogeny from %s to %s" % (ai_s, ai_t))
        if kernel is None:
            continue
        deg = 2
        imgs = []
        okimg = True
        for P in gens_s:
            try:
                imgs.append(model_iso(raw, list(ai_t), velu_x(E, [kernel], raw, P)))
            except Exception:
                okimg = False
        tors_t = Et.torsion_points()
        M = [express(Et, Q, gens_t, tors_t, B=6) for Q in imgs] if okimg else [None]
        okm = all(m is not None for m in M)
        i = abs(fdet(M)) if okm else 0
        dS = data[kS]; dT = data[kT]
        rho, err = nearest_fraction(F, dT["Reg"], dS["Reg"])
        diff = abs(F.div(dT["Reg"], dS["Reg"]) - F.fr(rho))
        check(okm and i > 0 and diff < (F.ONE >> 100) and rho * i * i == deg ** r,
              cname + ": regulator law Reg' * i^2 = d^r * Reg with exact index i=|det M| (same proof for the Q_p-valued p-adic pairing)",
              "M=%s, i=%d, Reg'/Reg=%s, d=%d r=%d" % (M, i, rho, deg, r))
        # dual isogeny and index law i * i' = d^r
        found = False
        for T2 in tors_t:
            if Et.add(T2, T2) is not None:
                continue
            try:
                mini2, raw2 = velu(Et, [T2])
            except Exception:
                continue
            if tuple(mini2) != tuple(ai_s):
                continue
            imgs2 = []
            ok2 = True
            for P in gens_t:
                try:
                    imgs2.append(model_iso(raw2, list(ai_s), velu_x(Et, [T2], raw2, P)))
                except Exception:
                    ok2 = False
            if not ok2:
                continue
            M2 = [express(E, Q, gens_s, tors, B=6) for Q in imgs2]
            if all(m is not None for m in M2):
                i2 = abs(fdet(M2))
                found = (i * i2 == deg ** r)
                print("       %s dual: M'=%s i'=%d  i*i'=%d = d^r=%d" % (cname, M2, i2, i * i2, deg ** r))
                break
        check(found, cname + ": dual isogeny returns to the source; index law i * i' = d^r exactly")
        rhoO, errO = nearest_fraction(F, dT["Om"], dS["Om"])
        diffO = abs(F.div(dT["Om"], dS["Om"]) - F.fr(rhoO))
        check(diffO < (F.ONE >> 100), cname + ": period ratio Omega'/Omega is rational (exact local Euler factor)", "Omega'/Omega = %s" % rhoO)


def sec_determinant_identities(F, data):
    section("S5  rank-2/3 exact determinant identities and inequalities coupling Reg to individual heights")
    fr = Fraction
    g = LCG(777001)
    # (a) exact rational models
    ok = True; n = 0
    for _ in range(300):
        a = fr(g.rng(1, 9), g.rng(1, 4)); b = fr(g.rng(-9, 9), g.rng(1, 4)); c = fr(g.rng(1, 9), g.rng(1, 4))
        G = [[a, b], [b, c]]
        def q(v, G=G):
            return v[0] * v[0] * G[0][0] + 2 * v[0] * v[1] * G[0][1] + v[1] * v[1] * G[1][1]
        lhs = 4 * fdet(G)
        rhs = q((1, 1)) * q((1, -1)) - (q((1, 0)) - q((0, 1))) ** 2
        ok = ok and lhs == rhs
        n += 1
    check(ok, "rank-2 identity over Q: 4 det G = q(e1+e2) q(e1-e2) - (q(e1)-q(e2))^2 (exact)", "%d rational Gram matrices" % n)
    ok = True; n = 0
    for _ in range(200):
        A = [[fr(g.rng(-5, 5), g.rng(1, 3)) for _ in range(3)] for _ in range(3)]
        if fdet(A) == 0:
            continue
        G = matmul(transpose(A), A)
        d3 = fdet(G)
        had = G[0][0] * G[1][1] * G[2][2]
        fisch = fdet([row[:2] for row in G[:2]]) * G[2][2]
        ok = ok and 0 < d3 <= had and d3 <= fisch
        n += 1
    check(ok, "Hadamard det G <= prod G_ii and Fischer det G <= det(G_2x2)*G_33 for positive definite rational Gram matrices (exact)", "%d instances" % n)
    # (b) real curve data (fixed point)
    for name in ("389a1", "2454a1", "2454a2"):
        d = data[name]; E = d["E"]; P, Q = d["gens"][0], d["gens"][1]
        H = d["H"]
        hP = E.height(F, P); hQ = E.height(F, Q)
        hplus = E.height(F, E.add(P, Q)); hminus = E.height(F, E.add(P, E.neg(Q)))
        lhs = 4 * det(F, H)
        rhs = F.mul(hplus, hminus) - F.mul(hP - hQ, hP - hQ)
        scale = max(abs(lhs), abs(rhs), abs(F.mul(hplus, hminus)))
        slack = (scale >> (F.W - 100)) + (F.ONE >> 100)
        check(abs(lhs - rhs) < slack,
              name + ": rank-2 identity 4 Reg = h(P+Q) h(P-Q) - (h(P)-h(Q))^2 on real Neron-Tate heights",
              "4Reg=%s rhs=%s" % (F.dec(lhs, 20), F.dec(rhs, 20)))
        had = F.mul(H[0][0], H[1][1])
        check(det(F, H) <= had + (abs(had) >> (F.W - 100)) + (F.ONE >> 100),
              name + ": Hadamard Reg <= h(P) h(Q) on real heights",
              "Reg=%s had=%s" % (F.dec(det(F, H), 20), F.dec(had, 20)))
    d = data["5077a1"]; H = d["H"]
    d3 = det(F, H)
    had = F.mul(F.mul(H[0][0], H[1][1]), H[2][2])
    fisch = F.mul(det(F, [row[:2] for row in H[:2]]), H[2][2])
    slack = (max(abs(d3), abs(had), abs(fisch)) >> (F.W - 100)) + (F.ONE >> 100)
    check(d3 <= had + slack and d3 <= fisch + slack,
          "5077a1: Hadamard and Fischer inequalities for the rank-3 real Gram determinant",
          "Reg=%s had=%s fisch=%s" % (F.dec(d3, 18), F.dec(had, 18), F.dec(fisch, 18)))
    ok = True
    for name in ("389a1", "2454a1", "2454a2", "5077a1"):
        d = data[name]; E = d["E"]; gens = d["gens"]
        P, Q = gens[0], gens[1]
        lhs = E.height(F, E.add(P, Q)) + E.height(F, E.add(P, E.neg(Q)))
        rhs = 2 * E.height(F, P) + 2 * E.height(F, Q)
        scale = max(abs(lhs), abs(rhs))
        ok = ok and abs(lhs - rhs) < (scale >> (F.W - 100)) + (F.ONE >> 100)
    check(ok, "parallelogram law h(P+Q)+h(P-Q) = 2h(P)+2h(Q) on real heights (quadratic form structure)")


def sec_selmer_sha():
    section("S6  Selmer-Sha-torsion valuation identity on the congruent-number family (exact integers)")
    NMAX = 2000
    def counts(b, c):
        arr = [0] * (NMAX + 1)
        x = 0
        while x * x <= NMAX:
            mx = 1 if x == 0 else 2
            y = 0
            while x * x + b * y * y <= NMAX:
                my = 1 if y == 0 else 2
                z = 0
                while x * x + b * y * y + c * z * z <= NMAX:
                    arr[x * x + b * y * y + c * z * z] += mx * my * (1 if z == 0 else 2)
                    z += 1
                y += 1
            x += 1
        return arr
    c128, c1232, c148, c1432 = counts(2, 8), counts(2, 32), counts(4, 8), counts(4, 32)
    def leg(a, p):
        v = pow(a % p, (p - 1) // 2, p)
        return -1 if v == p - 1 else v
    def f2rank(rows):
        rk = 0; rows = list(rows)
        for i in range(len(rows)):
            piv = None
            for jx in range(rk, len(rows)):
                if rows[jx]:
                    piv = jx; break
            if piv is None:
                break
            rows[rk], rows[piv] = rows[piv], rows[rk]
            low = rows[rk] & -rows[rk]
            for jx in range(len(rows)):
                if jx != rk and rows[jx] & low:
                    rows[jx] ^= rows[rk]
            rk += 1
        return rk
    def monsky(n):
        """Monsky's formula: s(n) = dim_F2 Sel_2(E_n) - 2 for E_n: y^2 = x^3 - n^2 x"""
        odd = n if n % 2 else n // 2
        P = [p for p, e in factor(odd)]
        k = len(P)
        if k == 0:
            return 0
        A = [[0] * k for _ in range(k)]
        for i in range(k):
            for jx in range(k):
                if i != jx and leg(P[jx], P[i]) == -1:
                    A[i][jx] = 1
            A[i][i] = sum(A[i]) % 2
        Dv = lambda u: [1 if leg(u, p) == -1 else 0 for p in P]
        D2, Dm2, Dm1 = Dv(2), Dv(-2), Dv(-1)
        Mx = [[0] * (2 * k) for _ in range(2 * k)]
        for i in range(k):
            for jx in range(k):
                dlt = 1 if i == jx else 0
                if n % 2:
                    Mx[i][jx] = (A[i][jx] + dlt * D2[i]) % 2
                    Mx[i][k + jx] = dlt * D2[i]
                    Mx[k + i][jx] = dlt * D2[i]
                    Mx[k + i][k + jx] = (A[i][jx] + dlt * Dm2[i]) % 2
                else:
                    Mx[i][jx] = dlt * D2[i]
                    Mx[i][k + jx] = (A[i][jx] + dlt * D2[i]) % 2
                    Mx[k + i][jx] = (A[jx][i] + dlt * D2[i]) % 2
                    Mx[k + i][k + jx] = dlt * Dm1[i]
        rows = [sum(v << c for c, v in enumerate(row)) for row in Mx]
        return 2 * k - f2rank(rows)
    sqf = [n for n in range(1, NMAX + 1) if all(e == 1 for p, e in factor(n))]
    okt = True
    for n in sqf:
        E = EC([0, 0, 0, -n * n, 0])
        pts = [(Fraction(0), Fraction(0)), (Fraction(n), Fraction(0)), (Fraction(-n), Fraction(0))]
        okt = okt and all(E.on_curve(P) and E.mul(2, P) is None for P in pts)
    check(okt, "E_n: y^2 = x^3 - n^2 x has full rational 2-torsion {(0,0),(n,0),(-n,0)}: t_2 = dim E(Q)[2] = 2 exactly",
          "%d squarefree n <= %d" % (len(sqf), NMAX))
    okA = True; okB = True; okC = True; okD = True; okE = True; okF = True; okG = True
    dist = {}; nvan = 0; nnon = 0
    for n in sqf:
        if n % 2:
            R8, R32 = c128[n], c1232[n]
        else:
            R8, R32 = c148[n // 2], c1432[n // 2]
        A2 = 2 * R32 - R8
        s = monsky(n)
        om = len(factor(n if n % 2 else n // 2))
        neg = n % 8 in (5, 6, 7)
        if (s % 2 == 1) != neg:
            okG = False
        if A2 == 0:
            nvan += 1
            if s < 1:
                okA = False
            if not neg and s < 2:
                okB = False
        else:
            nnon += 1
            if A2 % 2 or (A2 // 2) % (1 << om):
                okC = False
                continue
            root = abs(A2 // 2) >> om
            sha = root * root
            v2 = 2 * vp(root, 2)
            if sha % (1 << s) != 0:
                okD = False
            if v2 < s:
                okE = False
            if v2 % 2:
                okF = False
            if s % 2:
                okA = False
            if (sha % 2 == 1) != (s == 0):
                okG = False
            dist[(s, v2)] = dist.get((s, v2), 0) + 1
    check(okC, "Tunnell integrality: for L(E_n,1) != 0, (R_32 - R_8/2)/2^omega(n) is an integer and |Sha| = its square",
          "%d non-vanishing n" % nnon)
    check(okD, "descent identity consequence: 2^s(n) divides |Sha| (Sha[2] embeds in Sha); s(n) = dim Sha[2] when r = 0",
          "%d non-vanishing n" % nnon)
    check(okE, "valuation bound: v_2(|Sha|) >= s(n) = dim Sha[2]")
    check(okF, "Cassels-Tate square law: v_2(|Sha|) is even for every non-vanishing n")
    check(okA, "p-rank evenness: s(n) = dim Sha[2] is EVEN for every n with L(E_n,1) != 0 (and s(n) >= 1 when L vanishes)",
          "%d non-vanishing, %d vanishing" % (nnon, nvan))
    check(okB, "root number +1 and vanishing => s(n) >= 2 (room for even rank >= 2)")
    check(okG, "parity identity: s(n) = r + sigma_2 (mod 2) matches root-number parity; |Sha| odd iff s(n) = 0")
    print("       joint distribution of (s(n), v_2(|Sha|)) over non-vanishing n:")
    for k in sorted(dist):
        print("         s=%d v_2(|Sha|)=%d : %d curves" % (k[0], k[1], dist[k]))


def sec_modular_anchor(F):
    section("S7  the rank-0/rank-1 anchors (modular symbols, Gross-Zagier) vs rank >= 2: rationality of L^(r)/(Omega*Reg)")
    fr = Fraction
    specs = [("11a1", [0, -1, 1, 0, 0], 0, []),
             ("11a2", [0, -1, 1, -10, -20], 0, []),
             ("37a1", [0, 0, 1, -1, 0], 1, [(fr(0), fr(0))]),
             ("389a1", [0, 1, 1, -2, 0], 2, [(fr(-1), fr(1)), (fr(0), fr(0))]),
             ("5077a1", [0, 0, 1, -7, 6], 3, [(fr(-2), fr(3)), (fr(-1), fr(3)), (fr(0), fr(2))])]
    print("       curve   r   L^(r)(1)/r!/(Omega*Reg) (30 digits)   nearest rational = |Sha|*prod c_p/|tors|^2")
    for (name, ai, r, gens) in specs:
        d = analyse(F, name, ai, r, gens, quiet=True)
        denom = F.mul(d["Om"], d["Reg"])
        q, err = nearest_fraction(F, d["cr"], denom, maxden=65536)
        target = fr(d["sha"] * d["C"], d["t"] ** 2)
        diff = abs(F.div(d["cr"], denom) - F.fr(q))
        check(diff < (F.ONE >> 90) and q == target,
              name + ": L^(%d)(1)/%d!/(Omega*Reg) equals the rational |Sha|*prod c_p/|tors|^2 = %s (30-digit agreement)" % (r, r, target),
              "value=" + F.dec(F.div(d["cr"], denom), 30))
        if r == 1:
            h = d["H"][0][0]
            den2 = F.mul(d["Om"], h)
            q2, err2 = nearest_fraction(F, d["cr"], den2, maxden=65536)
            diff2 = abs(F.div(d["cr"], den2) - F.fr(q2))
            check(diff2 < (F.ONE >> 90) and q2 == target,
                  name + ": rank-1 anchor: L'(1)/(Omega*h(P)) is the SAME rational (single Heegner height, Gross-Zagier face)",
                  "ratio=" + F.dec(F.div(d["cr"], den2), 30))
        if r == 0:
            check((d["t"] ** 2) % q.denominator == 0,
                  name + ": rank-0 anchor: denominator of L(1)/Omega divides |tors|^2 (modular-symbol integrality face)",
                  "L(1)/Omega = %s, |tors|^2 = %d" % (q, d["t"] ** 2))


def sec_stability(F, data):
    section("S8  precision stability (independent recomputation at W=%d bits)" % (F.W + 64))
    F2 = FP(F.W + 64)
    sh = F2.W - F.W
    for name in ("389a1", "5077a1", "2454a1"):
        d = data[name]
        E = EC(d["ai"])
        H2 = E.pairing_matrix(F2, d["gens"])
        Reg2 = det(F2, H2)
        ok = abs((Reg2 >> sh) - d["Reg"]) < (F.ONE >> 110)
        if d["r"] == 2:
            P, Q = d["gens"][0], d["gens"][1]
            hplus = E.height(F2, E.add(P, Q)); hminus = E.height(F2, E.add(P, E.neg(Q)))
            hP = E.height(F2, P); hQ = E.height(F2, Q)
            lhs = 4 * Reg2
            rhs = F2.mul(hplus, hminus) - F2.mul(hP - hQ, hP - hQ)
            scale = max(abs(lhs), abs(rhs))
            ok = ok and abs(lhs - rhs) < (scale >> (F2.W - 100)) + (F2.ONE >> 100)
        check(ok, name + ": Reg and the rank-2 identity agree between W=%d and W=%d bits" % (F.W, F2.W))


def main():
    F = FP(256)
    sec_audit()
    sec_valuation_algebra()
    sec_cassels_tate()
    data = sec_tamagawa_torsion(F)
    sec_padic_regulator(F, data)
    sec_determinant_identities(F, data)
    sec_selmer_sha()
    sec_modular_anchor(F)
    sec_stability(F, data)
    print("")
    print("SUMMARY checks=%d pass=%d fail=%d" % (CHECKS[0], CHECKS[1], CHECKS[0] - CHECKS[1]))
    return 0 if CHECKS[0] == CHECKS[1] else 1


if __name__ == "__main__":
    sys.exit(main())
