from fractions import Fraction
from math import isqrt, gcd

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
    def torsion_points(self, B=3000):
        """all torsion points with integral x in [-B,B] or 2-torsion with 4x integral; exact."""
        pts = []
        a1, a2, a3, a4, a6 = self.ai
        cands = [Fraction(x) for x in range(-B, B + 1)] + [Fraction(n, 4) for n in range(-4*60, 4*60 + 1) if n % 4]
        for x in cands:
            # y^2 + (a1 x + a3) y - f(x) = 0
            bb = a1*x + a3
            D = bb*bb + 4*(x**3 + a2*x*x + a4*x + a6)
            if D < 0:
                continue
            num, den = D.numerator, D.denominator
            rn, rd = isqrt(num), isqrt(den)
            if rn*rn != num or rd*rd != den:
                continue
            s = Fraction(rn, rd)
            for y in {(-bb + s)/2, (-bb - s)/2}:
                P = (x, y)
                Q = P; tors = False
                for k in range(2, 13):
                    Q = self.add(Q, P)
                    if Q is None:
                        tors = True; break
                    if Q[0].denominator > 16:
                        break
                if tors:
                    pts.append(P)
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
        Q = self.mul(m, P)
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
