# Fixed-point / exact-arithmetic core (no floats).
from fractions import Fraction
from math import isqrt, gcd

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
