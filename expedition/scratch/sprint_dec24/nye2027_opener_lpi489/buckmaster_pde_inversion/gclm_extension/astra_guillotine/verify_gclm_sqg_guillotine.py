"""Independent rational checks for the two spectral notes.

No external files, floating-point operations or imported project modules.
The finite certificates below accompany the arguments in the audit.
"""
from fractions import Fraction as F


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


half = F(1, 2)
one = F(1)
zero = F(0)


def down(x, grid):
    return F((x * grid) // 1, grid)


def up(x, grid):
    return -down(-x, grid)


class Box:
    """Closed interval. Rounding is optional and always outward."""
    __slots__ = ("l", "h")

    def __init__(self, l, h=None):
        self.l = F(l)
        self.h = self.l if h is None else F(h)
        require(self.l <= self.h, "empty interval")

    def __add__(self, other):
        if isinstance(other, Box):
            return Box(self.l + other.l, self.h + other.h)
        return Box(self.l + other, self.h + other)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Box):
            if other < 0:
                return Box(self.h * other, self.l * other)
            return Box(self.l * other, self.h * other)
        p = (self.l*other.l, self.h*other.h, self.l*other.h, self.h*other.l)
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def square(self):
        a, b = self.l**2, self.h**2
        return Box(zero if self.l <= 0 <= self.h else min(a, b), max(a, b))

    def inverse(self):
        require(self.l > 0, "positive divisor needed")
        return Box(1/self.h, 1/self.l)

    def __truediv__(self, other):
        return self * (other.inverse() if isinstance(other, Box) else one/other)

    def __rtruediv__(self, other):
        return self.inverse() * other

    def round_out(self, grid=10**12):
        return Box(down(self.l, grid), up(self.h, grid))

    def halves(self):
        m = (self.l+self.h)/2
        return Box(self.l, m), Box(m, self.h)

    def within(self, l, h):
        return l <= self.l and self.h <= h


def link(s, t):
    return ((s-1)**2 + (t-1)*s)*(s+2)/(s+1)


def log_jet(x, t, depth=7):
    """Return H, (log H)_x, (log H)_xx, (log H)_t at the H^2 test.

    At all s>=7 put b=s+t-3/2. [b-1,b+1] is invariant inward.
    Upper and lower residuals are respectively
       15/4-3t/2-(5-t)/(s+1), 7/4-7t/2-(5-t)/(s+1).
    Use sections terminated at b arbitrarily far out, with 1<=t<=2.
    L=(log Q)_s decreases from a positive value, L<=2/(s-1),
    |L'|<=4/(s-1)^2 by the two unit roots and the two linear factors.
    Thus e=(log H)_s=w*(L-e_next) in [0,L], w=1-t/H.
    |e'|<=|e'_next|+5/(s-1)^2. Terminal e=1/b, e'=-1/b^2.
    |(log H)_t|<=3 follows from (H-t)*(log Q)_t <= 2.
    At Q=0 the formulas below use no log of Q. All bounds pass to differences
    of the limits by integration (no limit of derivatives required).
    """
    require(depth >= 7 and x.within(0, 1) and t.within(1, 2), "jet domain")
    b = x+depth+t-F(3, 2)
    h = b+Box(-1, 1)
    e, k, d = Box(0, F(2, depth-1)), Box(-5, 5)/(depth-2), Box(-3, 3)
    for j in reversed(range(depth)):
        s = x+j
        r = 1/(s+1)
        q = ((s-1).square()+(t-1)*s)*(1+r)
        q1 = 2*s+t-2-(5-t)*r.square()
        q2 = 2+2*(5-t)*r.square()*r
        qt = s*(1+r)
        w = 1/(t*h+q)
        a = (q1-q*e)*w
        k = ((q2-2*q1*e+q*(e.square()-k))*w-a.square()).round_out()
        d = ((h+qt-q*d)*w).round_out()
        e = a.round_out()
        h = (t+q/h).round_out()
    return h, e, k, d


def shape():
    cells = [(Box(0, half), Box(1, F(3, 2)), 0)]
    passed = 0
    while cells:
        x, t, level = cells.pop()
        _, _, k, d = log_jet(x, t)
        _, _, k1, d1 = log_jet(1-x, t)
        if (k+k1+F(8, 9)).l > 0 and (d+d1).l > 0:
            passed += 1
            continue
        require(level < 22, "inconclusive convexity or parameter derivative")
        if level % 2:
            cells.extend((x, b, level+1) for b in t.halves())
        else:
            cells.extend((b, t, level+1) for b in x.halves())
    for j in range(16):
        t = Box(1+F(j, 16), 1+F(j+1, 16))
        require(log_jet(Box(half), t)[3].l > 0, "peak parameter sign")
    print("H2 log-convexity and t monotonicity:", passed, "rectangles, peak OK")


# Polynomials in ascending order. All coefficients throughout are rational.
def translate(p, h):
    q = []
    for a in reversed(p):
        q = [a+h*(q[0] if q else zero)] + [
            q[i-1]+h*q[i] for i in range(1, len(q))
        ] + q[-1:]
    return q


def convolution(p, q, k):
    return sum((p[i]*q[k-i] for i in range(max(0, k-len(q)+1),
                                          min(k+1, len(p)))), zero)


def barriers(t, m, width, start):
    """Derive Laurent coefficients by triangular residual cancellation."""
    # Target is (s^2+(t-3)s+1)(s+2)s^m(s+1)^(m-1)
    r = translate([zero]*(m-1)+[one], one)
    b = [F(2), 2*t-5, t-1, one]
    target = [zero]*m + [convolution(r, b, j) for j in range(m+3)]
    p = [zero]*(m+1)+[one]

    def sides(sign):
        left = p.copy()
        right = p.copy()
        left[m] -= t
        left[0] += sign*width
        right[0] -= sign*width
        return left, translate(right, one)

    for i in reversed(range(m+1)):
        k = i+m+1
        u, v = sides(0)
        p[i] = (target[k]-convolution(u, v, k))/2
    for sign in (-1, 1):
        u, v = sides(sign)
        resid = [sign*(convolution(u, v, k)-a) for k, a in enumerate(target)]
        require(all(c == 0 for c in resid[m+1:]), "Laurent cancellation")
        require(min(translate(resid[:m+1], start)) > 0, "residual sign")
        require(min(translate(u, start)) > 0, "barrier below t")
    return p


def at_cut(a, x=half, depth=160, m=8, width=64, start=5, grid=10**42):
    t = 3-2/a
    p = barriers(t, m, width, start)
    s = x+depth
    require(s >= start, "invalid tail launch")
    value = zero
    for c in reversed(p):
        value = value*s+c
    h = (Box(value-width, value+width)/s**m).round_out(grid)
    for _ in range(depth):
        s -= 1
        h = (t+link(s, t)/h).round_out(grid)
    return h


def cliff():
    for n, l, h in [(10689464687299591909, -14154, -14107),
                    (10689464687299591910, 5590, 5638)]:
        diff = (at_cut(F(n, 10**19))-F(3, 2))*10**23
        print("19-place endpoint", n, "offset x 10^23 in",
              down(diff.l, 100), up(diff.h, 100))
        require((n % 10 == 9 and diff.h < 0) or
                (n % 10 == 0 and diff.l > 0), "endpoint sign")
        require(not diff.within(l, h), "160 steps should need outward rounding")
        tighter = (at_cut(F(n, 10**19), depth=161)-F(3, 2))*10**23
        require(tighter.within(l, h), "161 steps recover printed bounds")
    low = F("1.0689464687299591909715673570615821497662")
    high = low+F(1, 10**40)
    require(F(10689464687299591909, 10**19) < low < high <
            F(10689464687299591910, 10**19), "nested brackets")
    require(F("1.06894646872995919097156735706158092")+F(1, 10**35) < low,
            "incorrect long decimal must be disjoint")
    prefix = [1, 14, 1, 1, 61, 1, 9, 1, 1, 2, 2, 9, 1, 5, 2, 30, 27,
              6, 1, 3, 3, 1, 1, 1, 3]
    for a, sign in [(low, -1), (high, 1)]:
        h = at_cut(a, depth=700, m=16, width=10**7, start=20, grid=10**65)
        diff = sign*(h-F(3, 2))*10**40
        require(diff.l > 0, "long bracket")
        print("10^40 a =", a*10**40, "signed gap >", down(diff.l, 10**4))
        for d in prefix:
            require(d < a < d+1, "CF prefix")
            a = 1/(a-d)
    for a, quoted in [(one, 22205618), (F(51, 50), 26547489),
                      (F(21, 20), 35371981)]:
        for sign in [-1, 1]:
            x = F(2*quoted+sign, 2*10**8)
            diff = at_cut(a, x)*at_cut(a, 1-x)-2-x*(1-x)
            require((sign*diff).h < 0, "theta rounding")
    print("CF prefix and three theta roundings OK, printed 35-place value false")


# SQG. All discs are in the original dimensionless time of the table.
GRID = 10**34


def power_inverse(q, p):
    """q^(-p) via an exact integer-power test."""
    target = q**(-p.numerator)
    k = p.denominator
    a, b = 0, 4*GRID
    goal = GRID**k*target.numerator
    while b-a > 1:
        m = (a+b)//2
        if m**k*target.denominator <= goal:
            a = m
        else:
            b = m
    require(a**k*target.denominator <= goal < b**k*target.denominator,
            "power bracket")
    return Box(F(a, GRID), F(b, GRID))


def small_log(q):
    require(1 <= q <= 2, "log range")
    y = (q-1)/(q+1)
    n = 37
    total = zero
    for i in reversed(range(n)):
        total = total*y*y+F(2, 2*i+1)
    return Box(y*total, y*total+2*y**(2*n+1)/(1-y*y)).round_out(GRID)


LOG2 = small_log(F(2))


def gamma(j, p):
    q = (half+j)**2+F(1, 4)
    if p:
        return 1-power_inverse(q, p)
    k = 0
    while q >= 2:
        k += 1
        q /= 2
    while q < 1:
        k -= 1
        q *= 2
    return small_log(q)+k*LOG2


def invert_shift(x, y, r, a, b, c):
    """(x+iy +/- disc r) -> 1/(a+ib+c*disc), real interval c>0."""
    require(c.l > 0, "positive tail link")
    X, Y = a+c.l*x, b+c.l*y
    R = c.h*r+(c.h-c.l)*(abs(x)+abs(y))
    d = X*X+Y*Y-R*R
    require(d > 0, "reciprocal disc meets pole")
    return down(X/d, GRID), down(-Y/d, GRID), up(R/d, GRID)+F(2, GRID)


def folded(a, b, g, finite=False):
    # Re m_N >= a encloses 1/m_N in the diameter [0,1/a].
    x = r = zero if finite else 1/(2*a)
    y = zero
    for j in reversed(range(1, len(g)-1)):
        x, y, r = invert_shift(x, y, r, a, b, g[j]*g[j+1])
    mu = -g[0]
    c = mu*g[1]
    pad = Box(-r, r)*c
    return a-c*x+pad, b-c*y-mu+pad


def root_test(p, depth, real, imag):
    """Rouche on a radius 10^-12 circle against the linear Taylor term."""
    a, b = F(real), F(imag)
    g = [gamma(j, p) for j in range(depth+1)]
    r, step = F(1, 10**12), F(1, 10**8)
    x, y = folded(a, b, g)
    u, _ = folded(a+step, b, g)
    # By the resolvent bound, |F''|/2 <= mu*gamma_1 / (Re z)^3.
    curvature = (-g[0]*g[1]).h/(a-r)**3
    slope = (u.l-x.h)/step-curvature*step
    residue = max(abs(x.l), abs(x.h))+max(abs(y.l), abs(y.h))
    require(a > r and b > r and residue+curvature*r*r < slope*r,
            "root disc inconclusive for p="+str(p))
    print("SQG p =", p, "root within 1e-12 of", real, "+ i", imag)
    if p == 1:
        for n in [200, 400]:
            line = g[:n+1]
            # Terminal 1/m_{n+1}=0 leaves sites 0,...,n.
            x, y = folded(F(".496446036"), F(".703441529"),
                          line+[line[-1]], finite=True)
            res2 = (x.square()+y.square())*(x.square()+(y+2).square())
            require(res2.l > F(1, 10**22), "rounded Euler residual")
            u, v = folded(a, b, line+[line[-1]], finite=True)
            require((u.square()+v.square()).h < F(1, 10**25),
                    "unrounded Euler residual")


def sqg():
    for row in [
        (one, 400, ".496446036082213", ".703441529170895"),
        (F(3, 4), 250, ".369960506003304", ".492791618369545"),
        (half, 350, ".242641502134939", ".307256897259479"),
        (F(1, 4), 650, ".118499323512379", ".143874569444954"),
        (F(1, 20), 2300, ".023166854158103", ".027331424987711"),
        (zero, 2000, ".460501736513164", ".539717864174674")
    ]:
        root_test(*row)

    # Off-centre Euler: use one Schur step and positivity on each tail.
    x, y, b2 = F(1, 5), F(4, 5), F(7, 20)

    def g(s):
        return 1-1/(s*s+b2)

    u, v = -g(x), -g(y)
    require(u == F(61, 39) and v == F(1, 99), "two negative sites")
    z = F(1, 3)
    left = z-u*g(x+1)/(z+g(x+1)*g(x+2)/z)
    right = z-v*g(y+1)/z
    require(left < 0 < right and left*right+u*v < -F(33, 1000),
            "two-real-root sign")
    for s, mu in [(x, u), (y, v)]:
        z = F(1, 200)
        require(z-mu/(1+z/g(s+1)) < 0 and 2-mu*g(s+1)/2 > 0,
                "outer determinant signs")
    # Edge test in the folded Jacobi problem, telescoping from J=3/2.
    s = F(3, 2)
    require(1/(2*s) == F(1, 3) and
            (1/(s-1)+1/s)/8 == F(1, 3), "edge sums")
    print("Asymmetric Euler: determinant signs + - +, two real roots")


def ray_checks():
    # Scaled products -4 o_s b_{s+1}/a^2. At an integer cut the
    # leading symmetric block has zero diagonal and squared links -Q.
    def q(s, t):
        return (s*s+t*s+1)*(s+2)/(s+1)

    for k, expected in enumerate([one, F(4, 5), F(3, 5), F(8, 17),
                                  F(5, 13), F(12, 37), F(7, 25)], 1):
        a = F(2*k, k*k+1)
        require(a == expected and q(F(k), -2/a) == 0, "integer cut")
        p, d = [one], [zero, one]
        for j in range(1, k):
            c = q(F(j), -2/a)
            require(c < 0, "symmetric block")
            p, d = d, [c*v for v in p]+[zero, zero]
            for i, v in enumerate(p):
                d[i+1] += v
        require(d[k % 2] != 0 and (d[0] == 0) == bool(k % 2), "nullity")
        if k == 3:
            require(d == [zero, -F(38, 9), zero, one], "three-site block")
    print("Integer cuts 1..7 OK, a=3/5 half-index 1, floor 2")

    def iterate(s, t, steps):
        f = s+steps+t/2
        for j in reversed(range(steps)):
            f = q(s+j, t)/f
        return f

    h = F(1, 8)
    for i in range(4):
        for j in range(8):
            s, t = i*h, j*h
            if i or j:
                require(iterate(s+1, t, 6)**2 > max(q(s, t+h), q(s+h, t+h)),
                        "negative branch increment")
    lo, hi = F(69, 50), F(8, 5)
    require(iterate(one, zero, 6) > lo and iterate(1+h, h, 3) < hi and
            iterate(2+h, h, 3) < F(5, 2), "exceptional ray")
    require(hi < q(h, zero) and q(h, h) < 2 and 2/lo < F(3, 2),
            "central coefficient bounds")
    require(F(11, 10)*lo-2/lo > F(3, 50) and
            half-hi/10-F(3, 800) > F(1, 3) and
            (3*F(3, 2)**2+2*F(5, 2)**2)/400 < F(3, 50), "energy slack")
    print("Negative branch: 31 increment boxes and corrected energy OK")


def main():
    ray_checks()
    shape()
    cliff()
    sqg()
    print("ASTRA_GCLM_SQG_FINITE_CHECKS=PASS")


if __name__ == "__main__":
    main()
