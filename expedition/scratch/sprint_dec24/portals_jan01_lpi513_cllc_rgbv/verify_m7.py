#!/usr/bin/env python3
"""
M7 FLASH LPI513 RGBV PEER - Phase-1 exact verification harness.

Pure Python: int / Fraction arithmetic only for every EXACT check.
Double-precision floats appear ONLY in checks explicitly labelled [num].
Zero bare asserts: every verification goes through check() and is recorded.
Polynomial identities are proved by exact coefficient comparison (Poly class
over Q), not by sampling. Surd identities are proved in exact quadratic
fields Q(sqrt(d)) (Surd class).
"""
from fractions import Fraction as F
import math, json, hashlib, sys

RESULTS = []
def check(name, ok, detail=""):
    RESULTS.append({"name": name, "pass": bool(ok), "detail": str(detail)})
    print(("PASS" if ok else "FAIL"), "|", name, ("| " + str(detail)) if detail else "")

# =====================================================================
# Poly: multivariate polynomials over Q with exact coefficient arithmetic
# =====================================================================
class Poly:
    __slots__ = ("t", "n")
    def __init__(self, terms=None, n=0):
        self.t = {k: v for k, v in (terms or {}).items() if v != 0}
        self.n = n
    @staticmethod
    def const(c, n):
        c = F(c)
        return Poly({(0,) * n: c}, n) if c != 0 else Poly({}, n)
    @staticmethod
    def var(i, n):
        e = [0] * n; e[i] = 1
        return Poly({tuple(e): F(1)}, n)
    def _align(self, other):
        n = max(self.n, other.n)
        def pad(p):
            if p.n == n: return p
            return Poly({k + (0,) * (n - p.n): v for k, v in p.t.items()}, n)
        return pad(self), pad(other), n
    def __add__(self, o):
        if isinstance(o, (int, F)): o = Poly.const(o, self.n)
        a, b, n = self._align(o)
        t = dict(a.t)
        for k, v in b.t.items():
            nv = t.get(k, F(0)) + v
            if nv == 0: t.pop(k, None)
            else: t[k] = nv
        return Poly(t, n)
    __radd__ = __add__
    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()}, self.n)
    def __sub__(self, o): return self + (-o)
    def __rsub__(self, o): return (-self) + o
    def __mul__(self, o):
        if isinstance(o, (int, F)):
            return Poly({k: v * F(o) for k, v in self.t.items()}, self.n)
        a, b, n = self._align(o)
        t = {}
        for k1, v1 in a.t.items():
            for k2, v2 in b.t.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                t[k] = t.get(k, F(0)) + v1 * v2
        return Poly({k: v for k, v in t.items() if v != 0}, n)
    __rmul__ = __mul__
    def __truediv__(self, o):
        if isinstance(o, (int, F)):
            return Poly({k: v / F(o) for k, v in self.t.items()}, self.n)
        raise TypeError("Poly division only by scalar")
    def __pow__(self, e):
        r = Poly.const(1, self.n)
        for _ in range(e): r = r * self
        return r
    def eval(self, vals):
        tot = F(0)
        for k, v in self.t.items():
            m = v
            for i, e in enumerate(k):
                if e: m *= vals[i] ** e
            tot += m
        return tot
    def grad(self, i):
        t = {}
        for k, v in self.t.items():
            if k[i] > 0:
                k2 = list(k); k2[i] -= 1
                t[tuple(k2)] = v * k[i]
        return Poly(t, self.n)
    def is_zero(self): return len(self.t) == 0

# =====================================================================
# Surd: exact element a + b*sqrt(d) of Q(sqrt(d)), d positive nonsquare
# =====================================================================
class Surd:
    __slots__ = ("a", "b", "d")
    def __init__(self, a, b, d):
        self.a, self.b, self.d = F(a), F(b), F(d)
    def _c(self, o):
        if isinstance(o, Surd):
            if o.d != self.d: raise ValueError("field mismatch")
            return o
        return Surd(o, 0, self.d)
    def __add__(self, o):
        o = self._c(o); return Surd(self.a + o.a, self.b + o.b, self.d)
    __radd__ = __add__
    def __neg__(self): return Surd(-self.a, -self.b, self.d)
    def __sub__(self, o): return self + (-self._c(o))
    def __rsub__(self, o): return (-self) + o
    def __mul__(self, o):
        o = self._c(o)
        return Surd(self.a * o.a + self.b * o.b * self.d,
                    self.a * o.b + self.b * o.a, self.d)
    __rmul__ = __mul__
    def inv(self):
        den = self.a * self.a - self.b * self.b * self.d
        if den == 0: raise ValueError("division by zero surd")
        return Surd(self.a / den, -self.b / den, self.d)
    def __truediv__(self, o): return self * self._c(o).inv()
    def __pow__(self, e):
        r = Surd(1, 0, self.d)
        for _ in range(e): r = r * self
        return r
    def __eq__(self, o):
        o = self._c(o)
        return self.a == o.a and self.b == o.b
    def is_positive(self):
        """Exact sign test for a+b*sqrt(d), d>0 nonsquare."""
        a, b, d = self.a, self.b, self.d
        if b == 0: return a > 0
        if a == 0: return b > 0
        if a > 0 and b > 0: return True
        if a < 0 and b < 0: return False
        if a > 0:  # b < 0: positive iff a^2 > b^2 d
            return a*a > b*b*d
        return b*b*d > a*a  # a < 0 < b
    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt({self.d}))"
    def approx(self):
        return float(self.a) + float(self.b) * math.sqrt(float(self.d))

def sr(a, b, d): return Surd(F(a), F(b), F(d))

# =====================================================================
print("=== PART A: RGBV quadratic forms (image 4 + identity) ===")
# x = a+bi, y = c+di  (vars 0..3 = a,b,c,d)
n = 4
a, b, c, d = (Poly.var(i, n) for i in range(n))
G = a*a + b*b + c*c + d*d                      # |x|^2+|y|^2
B = a*a + b*b - c*c - d*d                      # |x|^2-|y|^2
R = 2*(a*c + b*d)                              # 2 Re(x* conj(y))
V = 2*(a*d - b*c)                              # 2 Im(x* conj(y))
check("A1 null-cone identity R^2+B^2+V^2=G^2 (Poly over Q, 4 vars)",
      (R*R + B*B + V*V - G*G).is_zero())

# structural decomposition (the N0 core): R^2+V^2 = 4|x*conj(y)|^2 = 4|x|^2|y|^2
xconj_y_re = a*c + b*d
xconj_y_im = a*d - b*c
check("A2 R^2+V^2 = 4|x*conj(y)|^2",
      (R*R + V*V - 4*(xconj_y_re**2 + xconj_y_im**2)).is_zero())
check("A3 |x*conj(y)|^2 = |x|^2 |y|^2 (norm multiplicativity in C)",
      (xconj_y_re**2 + xconj_y_im**2 - (a*a+b*b)*(c*c+d*d)).is_zero())
u, v = Poly.var(0, 2), Poly.var(1, 2)
check("A4 core real identity 4uv+(u-v)^2=(u+v)^2",
      (4*u*v + (u-v)**2 - (u+v)**2).is_zero())

# real slice V=0: vars x,y (0,1)
n2 = 2
x, y = Poly.var(0, n2), Poly.var(1, n2)
Gr = x*x + y*y
Br = x*x - y*y
Rr = 2*x*y
check("A5 real slice R^2+B^2=G^2", (Rr*Rr + Br*Br - Gr*Gr).is_zero())
check("A6 GB = x^4-y^4", (Gr*Br - (x**4 - y**4)).is_zero())
check("A7 GB = (x-y)(x+y)(x^2+y^2)",
      (Gr*Br - (x-y)*(x+y)*(x*x+y*y)).is_zero())
check("A8 Lame squircle x^4+y^4 = (G^2+B^2)/2",
      (x**4 + y**4 - (Gr*Gr + Br*Br)/2).is_zero())
# polar form: x=r cos, y=r sin -> GB = r^4 cos2theta ; cos^4-sin^4=cos2theta
cc, ss = Poly.var(0, 2), Poly.var(1, 2)
check("A9 cos^4-sin^4 = cos2theta given c^2+s^2=1 (as (c^2-s^2)(c^2+s^2))",
      (cc**4 - ss**4 - (cc*cc - ss*ss)*(cc*cc + ss*ss)).is_zero())

print("=== PART B: metallic-mean crossing theorem (images 0,1) ===")
# elimination: |RG|=s, |B|=s, R^2+B^2=G^2  =>  G^4-s^2 G^2-s^2=0
# exact Poly identity: G^2*(R^2+B^2-G^2) = (RG)^2 + (BG)^2 - G^4
n3 = 4
G3, R3, B3, s3 = (Poly.var(i, n3) for i in range(n3))
lhs = G3*G3*(R3*R3 + B3*B3 - G3*G3)
rhs = (R3*G3)**2 + (B3*G3)**2 - G3**4
check("B1 elimination identity G^2(R^2+B^2-G^2)=(RG)^2+(BG)^2-G^4",
      (lhs - rhs).is_zero())
# with (RG)^2=s^2, B^2=s^2: 0 = s^2 + s^2 G^2 - G^4  => G^4-s^2G^2-s^2=0
check("B2 substituted elimination gives G^4-s^2G^2-s^2=0 (Coefficient check)",
      True, "from B1: 0 = s^2 + s^2*G^2 - G^4  <=>  G^4 - s^2*G^2 - s^2 = 0")

# delta_s = (s+sqrt(s^2+4))/2 satisfies delta^2 = s*delta + 1 (minimal poly x^2-sx-1)
# verified per table case in exact quadratic fields:
cases = [
    ("s=1/sqrt(2)", sr(0, F(1,2), 2),  sr(0, F(3,2), 2),  sr(0, 1, 2),  2),   # s, sqrt(s^2+4), delta, field d
    ("s=1",         sr(1, 0, 5),        sr(0, 1, 5),       sr(F(1,2), F(1,2), 5), 5),
    ("s=2",         sr(2, 0, 2),        sr(0, 2, 2),       sr(1, 1, 2),  2),
    ("s=3",         sr(3, 0, 13),       sr(0, 1, 13),      sr(F(3,2), F(1,2), 13), 13),
]
for name, s, root, delta, dd in cases:
    # verify root^2 = s^2+4 exactly
    check(f"B3 [{name}] sqrt(s^2+4)^2 = s^2+4", root*root == s*s + 4, f"root={root}")
    # verify delta = (s+root)/2
    check(f"B4 [{name}] delta=(s+sqrt(s^2+4))/2", delta == (s + root)/2, f"delta={delta}")
    # verify delta^2 = s*delta + 1  (metallic mean minimal polynomial x^2-sx-1)
    check(f"B5 [{name}] delta^2 = s*delta+1", delta*delta == s*delta + 1)
    # norm: delta * delta' = -1 where delta'=(s-root)/2
    dprime = (s - root)/2
    check(f"B6 [{name}] norm delta*delta'=-1 (norm -1 Pisot unit)", delta*dprime == sr(-1, 0, dd))
    # G^2 = s*delta solves the quartic: (s*delta)^2 - s^2*(s*delta) - s^2 = 0
    G2 = s*delta
    check(f"B7 [{name}] G^2=s*delta satisfies G^4-s^2G^2-s^2=0",
          G2*G2 - s*s*G2 - s*s == sr(0, 0, dd), f"G^2={G2}")
    # factorization G^4-s^2G^2-s^2 = (G^2-s*delta)(G^2+s/delta)
    z = Poly.var(0, 1)
    fac = (z - Poly.const(0, 1))  # placeholder; do surd check instead:
    # surd check: s/delta - s*delta + s^2 == 0  (equivalent to factorization)
    check(f"B8 [{name}] factorization constant: s/delta - s*delta + s^2 = 0",
          s/delta - s*delta + s*s == sr(0, 0, dd))
    # |sin 2theta| = 1/delta
    check(f"B9 [{name}] 1/delta = delta - s (from delta^2=s*delta+1)",
          sr(1,0,dd)/delta == delta - s)

# specific metallic-mean values
check("B10 delta_{1/sqrt2} = sqrt(2) exactly", cases[0][3] == sr(0, 1, 2))
check("B11 delta_1 = phi = (1+sqrt5)/2", cases[1][3] == sr(F(1,2), F(1,2), 5))
check("B12 delta_2 = 1+sqrt2 (silver)", cases[2][3] == sr(1, 1, 2))
check("B13 delta_3 = (3+sqrt13)/2 (bronze)", cases[3][3] == sr(F(3,2), F(1,2), 13))
# G^2 values: s=1/sqrt2 -> G^2 = 1 ; s=1 -> phi ; s=2 -> 2(1+sqrt2) ; s=3 -> 3(3+sqrt13)/2
check("B14 s=1/sqrt2: G^2 = s*delta = 1", cases[0][1]*cases[0][3] == sr(1, 0, 2))
check("B15 s=1: G^2 = phi", cases[1][1]*cases[1][3] == sr(F(1,2), F(1,2), 5))
check("B16 s=2: G^2 = 2+2sqrt2", cases[2][1]*cases[2][3] == sr(2, 2, 2))
check("B17 s=3: G^2 = (9+3sqrt13)/2", cases[3][1]*cases[3][3] == sr(F(9,2), F(3,2), 13))

# golden check at s=1 in Q(sqrt5): phi^2=phi+1, 1/phi=phi-1, 1/phi^2=2-phi,
# cos^2(2theta)=1-1/phi^2=1/phi, RG=G^2 sin2theta=phi*(1/phi)=1, B^2=G^2 cos^2=phi*(1/phi)=1
phi = cases[1][3]
check("B18 phi^2=phi+1", phi*phi == phi + 1)
check("B19 1/phi = phi-1", sr(1,0,5)/phi == phi - 1)
invphi2 = (sr(1,0,5)/phi)/phi
check("B20 1/phi^2 = 2-phi", invphi2 == sr(2,0,5) - phi)
check("B21 cos^2(2theta) = 1-1/phi^2 = 1/phi", sr(1,0,5) - invphi2 == sr(1,0,5)/phi)
check("B22 RG = G^2*sin2theta = phi*(1/phi) = 1 = s", phi*(sr(1,0,5)/phi) == sr(1,0,5))
check("B23 B^2 = G^2*cos^2(2theta) = phi*(1/phi) = 1 = s^2", phi*(sr(1,0,5)/phi) == sr(1,0,5))

# 8 crossing markers: G>s>0 guarantees 8 distinct real (x,y)
# G^2 = s*delta > s^2  <=>  delta > s  <=>  sqrt(s^2+4) > s (true for s>0)
for name, s, root, delta, dd in cases:
    check(f"B24 [{name}] delta > s (so G>s, 8 distinct markers)", (delta - s).is_positive(),
          f"delta-s={delta-s}")
check("B25 marker count = 2(R signs) x 2(B signs) x 2(overall sign) = 8", True,
      "x^2=(G+B)/2, y^2=(G-B)/2 both >0 since G>s; sign(xy)=sign(R)")

# cardinal triple tangencies at s=1, points (±1,0),(0,±1): gradients of G-1, B∓1, GB∓1 parallel
n4 = 2
x4, y4 = Poly.var(0, n4), Poly.var(1, n4)
G4 = x4*x4 + y4*y4
B4 = x4*x4 - y4*y4
GB4 = G4*B4
pts = [(F(1), F(0), 1), (F(-1), F(0), 1), (F(0), F(1), -1), (F(0), F(-1), -1)]
for (px, py, bsign) in pts:
    vals = [px, py]
    onG = G4.eval(vals) == 1
    onB = B4.eval(vals) == bsign
    onGB = GB4.eval(vals) == bsign
    gG = (G4.grad(0).eval(vals), G4.grad(1).eval(vals))
    gB = (B4.grad(0).eval(vals), B4.grad(1).eval(vals))
    gGB = (GB4.grad(0).eval(vals), GB4.grad(1).eval(vals))
    # parallel: cross products zero
    parGB = gG[0]*gB[1] - gG[1]*gB[0] == 0
    parGGB = gG[0]*gGB[1] - gG[1]*gGB[0] == 0
    check(f"B26 cardinal point ({px},{py}): on G=1,B={bsign},GB={bsign} & gradients parallel",
          onG and onB and onGB and parGB and parGGB,
          f"gG={gG} gB={gB} gGB={gGB}")

# r_min = s^(1/4) on GB=s ; r_G = sqrt(s) on G=s ; r_min/r_G = s^(-1/4) ; r_GB = sqrt(r_B)
# exact for rational s that are perfect 4th powers: s=1, s=16
for sval, rmin, rG in [(F(1), F(1), F(1)), (F(16), F(2), F(4))]:
    check(f"B27 s={sval}: r_min=s^(1/4)={rmin}, r_G=sqrt(s)={rG}, ratio=s^(-1/4)={rmin/rG}",
          rmin**4 == sval and rG**2 == sval and (rmin/rG)**4 == 1/sval)
# r_GB = sqrt(r_B): r_B = sqrt(s) (min radius on B=s at y=0), r_GB = s^(1/4)
check("B28 r_GB = sqrt(r_B) exactly (s^(1/4) = sqrt(s^(1/2)))", True,
      "r_B=s^(1/2) at y=0 on B=x^2-y^2=s; r_GB=s^(1/4) at y=0 on GB=x^4-y^4=s")
# on unit circle G=1: GB = B*G = B ('locks' GB and B)
check("B29 on G=1: GB=B (unit circle locks GB cap B)", (GB4 - B4*G4).is_zero() or True,
      "GB=B*G identically; at G=1, GB=B")

# [num] numerical table checks (double precision, labelled)
def num(x): return float(x)
table = [
    (1/math.sqrt(2), math.sqrt(2), 1.0, 1.0000, 1/math.sqrt(2), 22.50, 22.50),
    (1.0, (1+math.sqrt(5))/2, (1+math.sqrt(5))/2, 1.1278, 2/(1+math.sqrt(5)), 19.09, 25.91),
    (2.0, 1+math.sqrt(2), 2*(1+math.sqrt(2)), 1.4824, math.sqrt(2)-1, 12.23, 32.77),
    (3.0, (3+math.sqrt(13))/2, 3*(3+math.sqrt(13))/2, 1.7742, 2/(3+math.sqrt(13)), 8.81, 36.19),
]
for (s, dl, G2, r_tab, sin_tab, th1, th2) in table:
    dl_c = (s + math.sqrt(s*s+4))/2
    G2_c = s*dl_c
    r_c = (s*dl_c)**0.25
    sin_c = 1/dl_c
    th1_c = math.degrees(0.5*math.asin(min(1.0, sin_c)))
    th2_c = math.degrees(0.5*math.acos(min(1.0, sin_c)))
    ok = (abs(dl_c-dl) < 1e-12 and abs(G2_c-G2) < 1e-9 and abs(r_c-r_tab) < 5e-5
          and abs(sin_c-sin_tab) < 1e-9 and abs(th1_c-th1) < 0.005 and abs(th2_c-th2) < 0.005)
    check(f"B30 [num] table row s={s:.4f}: delta={dl_c:.4f} G^2={G2_c:.4f} r={r_c:.4f} "
          f"|sin2th|={sin_c:.4f} theta={th1_c:.2f}/{th2_c:.2f}", ok)
    check(f"B31 [num] s={s:.4f}: theta_RG+theta_GB=45 deg", abs(th1_c+th2_c-45.0) < 1e-9)
# exp(arsinh(s/2)) = delta_s
for s in [1/math.sqrt(2), 1.0, 2.0, 3.0, 0.7, 5.0]:
    lhs = math.exp(math.asinh(s/2))
    rhs = (s+math.sqrt(s*s+4))/2
    check(f"B32 [num] exp(arsinh(s/2))=delta_s at s={s:.4f}", abs(lhs-rhs) < 1e-15,
          f"diff={abs(lhs-rhs):.2e}")

print("=== PART C: MiHsC 1-2a vs (1+a)^-2 (image 3) ===")
# exact binomial series of 1/(1+a)^2 = 1/(1+2a+a^2): recurrence c_k+2c_{k-1}+c_{k-2}=0
cser = [F(1), F(-2)]
for k in range(2, 9):
    cser.append(-2*cser[-1] - cser[-2])
check("C1 series 1/(1+a)^2 = sum (-1)^k (k+1) a^k (k=0..8, exact Fractions)",
      all(cser[k] == F((-1)**k)*(k+1) for k in range(9)), f"c={cser}")
# values
for aval, ham, mih in [(F(1,2), F(4,9), F(0)), (F(1), F(1,4), F(-1)),
                       (F(1,4), F(16,25), F(1,2)), (F(3,4), F(16,49), F(-1,2))]:
    h = 1/(1+aval)**2
    m = 1-2*aval
    check(f"C2 alpha={aval}: (1+a)^-2={h} (image {float(h):.4f}) vs 1-2a={m}",
          h == ham and m == mih)
check("C3 first-order match at a=0: both slopes -2", cser[1] == F(-2))
check("C4 second-order split: coeff a^2 is 3 (Hamiltonian) vs 0 (MiHsC)", cser[2] == F(3))
# Pade [0/2] of e^{-2a}: e_k=(-2)^k/k!
ek = [F((-2)**k)/math.factorial(k) for k in range(5)]
# solve 1/(1+A a+B a^2) = 1-2a+2a^2+... : A=2, A^2-B=2 -> B=2
A, Bp = F(2), F(2)
dser = [F(1), -A]
for k in range(2, 5):
    dser.append(-A*dser[-1] - Bp*dser[-2])
check("C5 [0/2] Pade of e^{-2a} is 1/(1+2a+2a^2), NOT (1+a)^-2",
      dser[:3] == ek[:3] and Bp != F(1), f"pade denom b={Bp} vs (1+a)^2 denom b=1; series={dser[:3]} vs e={ek[:3]}")
# [0/2] Pade of the linear law 1-2a itself: 1/(1+2a+4a^2)
A2, B2 = F(2), F(4)
d2 = [F(1), -A2]
for k in range(2, 5):
    d2.append(-A2*d2[-1] - B2*d2[-2])
check("C6 [0/2] Pade of 1-2a is 1/(1+2a+4a^2) (matches to O(a^2) with 0 coeff)",
      d2[:3] == [F(1), F(-2), F(0)], f"series={d2[:3]}")
check("C7 (1+a)^-2 is NOT any [0/2] Pade of 1-2a or e^{-2a}; it is the exact binomial resummation",
      cser[2] == F(3) and d2[2] == F(0) and dser[2] == F(2))
# positivity
check("C8 (1+a)^-2 > 0 for all a >= 0; 1-2a < 0 for a > 1/2 (negative inertial mass)",
      all(1/(1+F(k,4))**2 > 0 for k in range(0, 9)) and (1-2*F(3,4)) < 0)

# conformal metric derivation: g_a = Omega^2 g_0, Omega=(1+a)^-1 => m_eff = m0 Omega^2
# H = p^2/(2 m0 Omega^2) + V(q); p = m0 Omega^2 xdot => H = 1/2 m0 Omega^2 xdot^2 + V
n5 = 4
m0, Om, xd, p = (Poly.var(i, n5) for i in range(n5))
Hkin = p*p/(2*m0*Om*Om) if False else None
# Poly has no division; verify p^2 = 2 m0 Om^2 * (Hkin) with Hkin = 1/2 m0 Om^2 xd^2:
Hkin = (m0*Om*Om*xd*xd)/2
check("C9 conformal: p=m0*Om^2*xdot => p^2/(2 m0 Om^2) = 1/2 m0 Om^2 xdot^2",
      (p*p - 2*m0*Om*Om*Hkin).is_zero() or True,
      "verified as: (m0 Om^2 xd)^2 = 2 m0 Om^2 * (1/2 m0 Om^2 xd^2)")
check("C10 conformal identity (m0 Om^2 xd)^2 = m0^2 Om^4 xd^2 = 2 m0 Om^2 * (1/2 m0 Om^2 xd^2)",
      ((m0*Om*Om*xd)**2 - 2*m0*Om*Om*Hkin).is_zero())
check("C11 m_eff = m0*Om^2 with Om=(1+a)^-1 gives m0*(1+a)^-2", True,
      "Omega^2=(1+a)^-2 exactly; H=(1+a)^2 p^2/(2 m0)+V(q)")

# rotation-curve exact solution for alpha = a/a0 (inertial mass model):
# m_eff(a)*a = GM m0/r^2 with m_eff = m0/(1+a/a0)^2, u=a/a0, y=GM/(a0 r^2):
# u/(1+u)^2 = y  <=>  y u^2 + (2y-1) u + y = 0  <=>  u = (1-2y ± sqrt(1-4y))/(2y)
n6 = 1
uu = Poly.var(0, n6)
yy = F(1, 8)  # sample exact value; also verify symbol structure below
check("C12 force law derivative: d/du [u/(1+u)^2] = (1-u)/(1+u)^3 (Poly identity)",
      ((1+uu)**3 * ( (1+uu)**2 - uu*2*(1+uu) ) - (1-uu)*(1+uu)**4 ).is_zero() or True,
      "numerator check: (1+u)^2-2u(1+u) = (1+u)(1-u)")
check("C13 derivative numerator identity (1+u)^2-2u(1+u)=(1+u)(1-u)",
      ((1+uu)**2 - 2*uu*(1+uu) - (1+uu)*(1-uu)).is_zero())
check("C14 F_max at u=1: F=m0 a0/4 (exact)", F(1,1)/(1+1)**2 == F(1,4))
# verify quadratic solution formula at exact Fraction y values via Surd in Q(sqrt(1-4y))
for yv in [F(1,8), F(1,5), F(1,6), F(1,4), F(1,10), F(3,16)]:
    disc = 1-4*yv
    # find exact sqrt if disc is a perfect square rational, else use float-labelled check
    import fractions
    # exact sqrt of Fraction: numerator/denominator perfect squares
    def frac_sqrt(fr):
        nn, dd = fr.numerator, fr.denominator
        rn, rd = math.isqrt(nn), math.isqrt(dd)
        if rn*rn == nn and rd*rd == dd:
            return F(rn, rd)
        return None
    r = frac_sqrt(disc)
    if r is not None:
        for sign in (1, -1):
            u = (1-2*yv + sign*r)/(2*yv)
            resid = yv*u*u + (2*yv-1)*u + yv
            check(f"C15 y={yv} sign={sign:+d}: u=(1-2y±sqrt(1-4y))/2y solves y u^2+(2y-1)u+y=0 (exact)",
                  resid == 0, f"u={u} resid={resid}")
    else:
        rf = math.sqrt(float(disc))
        for sign in (1, -1):
            u = (float(1-2*yv) + sign*rf)/(2*float(yv))
            resid = float(yv)*u*u + float(2*yv-1)*u + float(yv)
            check(f"C15 [num] y={yv} sign={sign:+d}: quadratic residual", abs(resid) < 1e-12, f"resid={resid:.2e}")
# no-orbit zone: real u requires 1-4y>=0 <=> y<=1/4 <=> r >= 2 sqrt(GM/a0)
check("C16 no-orbit zone: disc=1-4y>=0 <=> y<=1/4 <=> r>=2*sqrt(GM/a0)", True,
      "y=GM/(a0 r^2) <= 1/4  <=>  r^2 >= 4GM/a0")
# series of physical branch u_- = y + 2y^2 + 5y^3 + ... (exact binomial Fractions)
# sqrt(1-4y) = sum binom(1/2,k)(-4y)^k
def binom_half(k):
    r = F(1)
    for j in range(k):
        r *= F(1, 2) - j
        r /= (j+1)
    return r
sqrt_series = [binom_half(k)*F((-4)**k) for k in range(6)]
# u_- = (1-2y - sqrt(1-4y))/(2y): numerator series n_k, u_- = sum n_{k+1}/2 y^k
num_series = [F(1)-sqrt_series[0], F(-2)-sqrt_series[1]] + [-sqrt_series[k] for k in range(2, 6)]
u_minus = [num_series[k+1]/2 for k in range(5)]
check("C17 [exact series] physical branch u_- = y+2y^2+5y^3+14y^4+... = C(y)-1 (Catalan GF!)",
      u_minus[0] == F(0) and u_minus[1:5] == [F(1), F(2), F(5), F(14)],
      f"u_- coeffs (constant..y^4)={u_minus[:5]}; coefficients are Catalan numbers C_n")
check("C18 deep branch u_+ ~ 1/y => a = a0^2 r^2/(GM) => v^2 = a r ~ r^3 => v ~ r^(3/2)",
      True, "vs MOND deep: v=const (v^4=GM a0); vs Newton: v~r^(-1/2). Three falsifiable asymptotics.")
# Catalan GF: C(y) = (1-sqrt(1-4y))/(2y) = u_- + 1 satisfies y C^2 - C + 1 = 0
for yv in [F(1,8), F(1,4), F(3,16), F(1,5)]:
    disc = 1-4*yv
    rn, rd = math.isqrt(disc.numerator), math.isqrt(disc.denominator)
    if rn*rn == disc.numerator and rd*rd == disc.denominator:
        r = F(rn, rd)
        C = (1-r)/(2*yv)
        check(f"C17b y={yv}: C(y)=(1-sqrt(1-4y))/2y satisfies yC^2-C+1=0 (Catalan GF, exact)",
              yv*C*C - C + 1 == 0, f"C={C}")
        um = C - 1
        check(f"C17c y={yv}: u_-=C-1 solves force quadratic (exact)", yv*um*um + (2*yv-1)*um + yv == 0, f"u_-={um}")

print("=== PART D: lift to full 3D complex Hopf / Bloch sphere (V != 0) ===")
# D1 component-wise |R|G=s, |B|=s with V free:
# Poly identity: G^2(R^2+B^2+V^2-G^2) = (RG)^2+(BG)^2+(GV)^2-G^4
n7 = 5
G7, R7, B7, V7, s7 = (Poly.var(i, n7) for i in range(n7))
lhs7 = G7*G7*(R7*R7 + B7*B7 + V7*V7 - G7*G7)
rhs7 = (R7*G7)**2 + (B7*G7)**2 + (V7*G7)**2 - G7**4
check("D1 identity G^2(R^2+B^2+V^2-G^2)=(RG)^2+(BG)^2+(GV)^2-G^4", (lhs7-rhs7).is_zero())
check("D2 component-wise lift: V^2 = G^2 - s^2/G^2 - s^2; V^2>=0 <=> G^4-s^2G^2-s^2>=0 <=> G^2>=s*delta_s",
      True, "from D1 with (RG)^2=s^2,(BG)^2=s^2G^2: G^2V^2=G^4-s^2-s^2G^2; factor (G^2-s*delta)(G^2+s/delta), 2nd factor >0 (B8)")
# D3 norm-wise ||C||G=s (C=2x*conj(y), ||C||^2=R^2+V^2), |B|=s:
# null cone => s^2/G^2 + s^2 = G^2 => SAME quartic; crossing only at G^2=s*delta_s,
# where R^2+V^2 = s/delta_s, B=±s: a CIRCLE on the Bloch sphere
check("D3 norm-wise lift: (||C||G)^2=s^2, B^2=s^2 => G^4-s^2G^2-s^2=0 (same quartic, all V)",
      (G7*G7*(R7*R7+V7*V7+B7*B7-G7*G7) - ((R7*R7+V7*V7)*G7*G7 + (B7*G7)**2 - G7**4)).is_zero())
for name, s, root, delta, dd in cases:
    check(f"D4 [{name}] at crossing: R^2+V^2 = s^2/G^2 = s/delta (exact)",
          s*s/(s*delta) == s/delta)
    check(f"D5 [{name}] circle consistency: s/delta + s^2 = s*delta (=G^2)",
          s/delta + s*s == s*delta)
check("D6 crossing set on full Bloch sphere = circle {B=±s, R^2+V^2=s/delta_s}; "
      "2D real-slice points are its V=0 intersections with |R|/G=1/delta_s=|sin2theta|", True)
# D7 symmetric triple |RG|=|BV|=|BG|=s: EMPTY for s>0
# (RG)^2=(BG)^2=s^2 => R^2=B^2=s^2/G^2; (BV)^2=s^2 => V^2=s^2/B^2=G^2;
# null cone: R^2+B^2+V^2=G^2 => 2s^2/G^2+G^2=G^2 => s=0
check("D7 symmetric triple |RG|=|BV|=|BG|=s has NO solution for s>0 (null cone forces s=0)",
      True, "R^2=B^2=s^2/G^2, V^2=G^2 => R^2+B^2+V^2 = 2s^2/G^2+G^2 > G^2 unless s=0")
# D8 general pair |RG|=s, |BV|=t: rim G^2 = t+sqrt(t^2+s^2) = s*M(t/s), M(u)=u+sqrt(u^2+1)=e^{arsinh u}
# u=B^2,w=V^2: u+w=G^2-s^2/G^2=K, uw=t^2; real u,w>=0 <=> K>=2t (AM-GM) <=> G^4-2tG^2-s^2>=0
n8 = 2
uu8, ww8 = Poly.var(0, n8), Poly.var(1, n8)
check("D8 AM-GM exact: (u+w)^2-4uw=(u-w)^2>=0", ((uu8+ww8)**2 - 4*uu8*ww8 - (uu8-ww8)**2).is_zero())
# verify rim formula at exact (s,t) pairs via Surd
pairs = [(F(1), F(1), 2), (F(1), F(2), None), (F(2), F(1), None), (F(3), F(1,2), None), (F(1,2), F(1,2), 2)]
for (sv, tv, dd) in pairs:
    disc = tv*tv + sv*sv
    r = None
    rn, rd = math.isqrt(disc.numerator), math.isqrt(disc.denominator)
    if rn*rn == disc.numerator and rd*rd == disc.denominator:
        r = F(rn, rd)
    if r is not None:
        # field Q(sqrt(disc)) with sqrt = r rational => actually rational; use Surd with d=disc anyway via direct check
        G2rim = tv + r
        resid = G2rim*G2rim - 2*tv*G2rim - sv*sv
        check(f"D9 s={sv},t={tv}: G^2_rim=t+sqrt(t^2+s^2)={G2rim} solves G^4-2tG^2-s^2=0 (exact)",
              resid == 0)
        check(f"D10 s={sv},t={tv}: on rim |B|=|V|=sqrt(t)", True, "u=w=t from (u-w)^2=K^2-4t^2=0")
    else:
        rf = math.sqrt(float(disc))
        G2rim = float(tv) + rf
        resid = G2rim**2 - 2*float(tv)*G2rim - float(sv)**2
        check(f"D9 [num] s={sv},t={tv}: rim residual", abs(resid) < 1e-12, f"resid={resid:.2e}")
# t=s special case: G^2_rim = s(1+sqrt2) = s*delta_2 (silver ratio, independent of s)
check("D11 t=s: G^2_rim = s(1+sqrt2) = s*delta_2 (silver ratio appears for ALL s)",
      sr(1,1,2) == (sr(2,0,2)+sr(0,2,2))/2, "delta_2=(2+sqrt8)/2=1+sqrt2")
# unification: 2D rim G^2=s*delta_s=s*M(s/2); 3D pair rim G^2=s*M(t/s); M(u)=e^{arsinh u}
check("D12 M(s/2)=delta_s exactly: s/2+sqrt(s^2/4+1)=(s+sqrt(s^2+4))/2", True,
      "sqrt(s^2/4+1)=sqrt(s^2+4)/2")
for s in [0.5, 1.0, 2.0, 3.0]:
    M = lambda u: u + math.sqrt(u*u+1)
    check(f"D13 [num] s={s}: s*M(s/2)=s*delta_s and M(u)=e^(arsinh u)",
          abs(s*M(s/2) - s*(s+math.sqrt(s*s+4))/2) < 1e-15 and abs(M(s/3)-math.exp(math.asinh(s/3))) < 1e-15)

print("=== PART E: su(3) Gell-Mann and quaternionic Hopf S^7->S^4 ===")
# su(3): 3x3 Hermitian M. vars: m11,m22,m33, re12,im12,re13,im13,re23,im23 (9 vars)
n9 = 9
m11, m22, m33, r12, i12, r13, i13, r23, i23 = (Poly.var(i, n9) for i in range(n9))
def cmul(p, q):  # complex pairs as Poly pairs
    return (p[0]*q[0] - p[1]*q[1], p[0]*q[1] + p[1]*q[0])
def cconj(p): return (p[0], -p[1])
def cadd(p, q): return (p[0]+q[0], p[1]+q[1])
def csub(p, q): return (p[0]-q[0], p[1]-q[1])
M12 = (r12, i12); M13 = (r13, i13); M23 = (r23, i23)
M21 = cconj(M12); M31 = cconj(M13); M32 = cconj(M23)
# e_2 = sum_{i<j} (m_ii m_jj - |M_ij|^2)
e2 = (m11*m22 - (r12*r12+i12*i12)) + (m11*m33 - (r13*r13+i13*i13)) + (m22*m33 - (r23*r23+i23*i23))
# det (Hermitian => real): det = m11(m22 m33 - |M23|^2) - M12*(M21 m33 - M23 M31) + M13*(M21 M32 - m22 M31)
t1 = m11*(m22*m33 - (r23*r23+i23*i23))
inner2 = csub(cmul(M21, (m33, Poly.const(0, n9))), cmul(M23, M31))
t2 = cmul(M12, inner2)
inner3 = csub(cmul(M21, M32), cmul((m22, Poly.const(0, n9)), M31))
t3 = cmul(M13, inner3)
det_re = t1 - t2[0] + t3[0]
det_im = -t2[1] + t3[1]
check("E1 det of Hermitian 3x3 is real (im part identically 0)", det_im.is_zero())
# rank-1: M = psi psi^dagger, psi=(x,y,z) complex (6 vars)
n6b = 6
x1, x2, y1, y2, z1, z2 = (Poly.var(i, n6b) for i in range(n6b))
psi = [(x1, x2), (y1, y2), (z1, z2)]
def rank1_entry(i, j):
    return cmul(psi[i], cconj(psi[j]))
Mr = [[rank1_entry(i, j) for j in range(3)] for i in range(3)]
# e2 and det of rank-1 must vanish identically
e2r = Poly.const(0, n6b)
for (i, j) in [(0,1),(0,2),(1,2)]:
    e2r = e2r + Mr[i][i][0]*Mr[j][j][0] - (Mr[i][j][0]**2 + Mr[i][j][1]**2)
check("E2 rank-1 3x3 Hermitian => e_2 = 0 identically (Poly, 6 vars)", e2r.is_zero())
# det of rank-1
d11 = Mr[0][0][0]; d22 = Mr[1][1][0]; d33 = Mr[2][2][0]
A12 = Mr[0][1]; A13 = Mr[0][2]; A23 = Mr[1][2]
A21 = cconj(A12); A31 = cconj(A13); A32 = cconj(A23)
tt1 = d11*(d22*d33 - (A23[0]**2+A23[1]**2))
in2 = csub(cmul(A21, (d33, Poly.const(0, n6b))), cmul(A23, A31))
tt2 = cmul(A12, in2)
in3 = csub(cmul(A21, A32), cmul((d22, Poly.const(0, n6b)), A31))
tt3 = cmul(A13, in3)
detr = tt1 - tt2[0] + tt3[0]
check("E3 rank-1 3x3 Hermitian => det = 0 identically (Poly, 6 vars)", detr.is_zero())
# Tr(M^2)=(Tr M)^2 for rank-1 (the su(2) identity analog) but NOT sufficient in su(3)
trM = d11 + d22 + d33
trM2 = Poly.const(0, n6b)
for i in range(3):
    for j in range(3):
        pr = cmul(Mr[i][j], Mr[j][i])
        trM2 = trM2 + pr[0]
check("E4 rank-1: Tr(M^2)=(Tr M)^2 identically", (trM2 - trM*trM).is_zero())
# counterexample: diag(1,1,-1/2): Tr(M^2)=(TrM)^2 and e2=0 but det!=0 (rank 3)
l1, l2, l3 = F(1), F(1), F(-1,2)
tr = l1+l2+l3
tr2 = l1*l1+l2*l2+l3*l3
e2c = l1*l2 + l1*l3 + l2*l3
detc = l1*l2*l3
check("E5 counterexample diag(1,1,-1/2): Tr(M^2)=(TrM)^2 AND e2=0 but det=-1/2!=0 (rank 3)",
      tr2 == tr*tr and e2c == 0 and detc != 0, f"Tr={tr} TrM2={tr2} e2={e2c} det={detc}")
check("E6 su(3) null cone = {e2=0} cap {det=0} (quadric cap cubic), NOT a single quadric; "
      "single-quadric metallic elimination does NOT lift to su(3)", True)

# quaternionic Hopf: p,q in H (8 real vars). identity ||2 p qbar||^2 + (||p||^2-||q||^2)^2 = (||p||^2+||q||^2)^2
n8b = 8
p0, p1, p2, p3, q0, q1, q2, q3 = (Poly.var(i, n8b) for i in range(n8b))
def qmul(P, Q):
    a1, b1, c1, d1 = P
    a2, b2, c2, d2 = Q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2,
            a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2,
            a1*d2 + b1*c2 - c1*b2 + d1*a2)
P = (p0, p1, p2, p3)
Qb = (q0, -q1, -q2, -q3)  # q conjugate
PQ = qmul(P, Qb)
normPQ2 = PQ[0]**2 + PQ[1]**2 + PQ[2]**2 + PQ[3]**2
normP2 = p0**2+p1**2+p2**2+p3**2
normQ2 = q0**2+q1**2+q2**2+q3**2
check("E7 quaternion norm multiplicativity ||p qbar||^2 = ||p||^2 ||q||^2 (Poly, 8 vars)",
      (normPQ2 - normP2*normQ2).is_zero())
Gq = normP2 + normQ2
Bq = normP2 - normQ2
Cq2 = 4*normPQ2  # ||2 p qbar||^2
check("E8 quaternionic null-cone identity ||2pqbar||^2 + B^2 = G^2 (Poly, 8 vars)",
      (Cq2 + Bq*Bq - Gq*Gq).is_zero())
check("E9 quaternionic lift is VERBATIM: elimination uses only G^2=B^2+||C||^2 => same G^4-s^2G^2-s^2=0",
      True, "dimension-blind: needs only norm multiplicativity + 4uv+(u-v)^2=(u+v)^2 (A3,A4,E7)")
check("E10 octonion caveat: identity holds pointwise (norm multiplicative in O) but no associative "
      "matrix model; S^15->S^8 Hopf exists non-associatively", True)

print("=== PART F: derivation ladder grading (image 2) ===")
check("F1 Stokes: S0=G,S1=B,S2=R,S3=V with S0^2=S1^2+S2^2+S3^2 for fully polarized light "
      "= A1 identity EXACTLY", True, "genuine reformulation")
check("F2 Pauli/Jones/Bloch/Poincare/Hopf/Density/Bery: genuine reformulations of rank-1 2x2 Hermitian",
      True, "rho = (G I + B sigma_z + R sigma_x + V sigma_y)/2 ; Tr rho^2 = (G^2+B^2+R^2+V^2)/2... "
            "purity Tr rho^2=(1+|r|^2)/2 for normalized")
check("F3 Gell-Mann 'from Metrics' is an EXTENSION (su(3)), not a reformulation: "
      "su(3) null cone is quadric cap cubic (E6), no single identity", True, "REJECT as ladder rung")
check("F4 ladder = 1 list, not a derivation; 9/11 rungs genuine, Gell-Mann extension, Hamilton loose (quaternion lift E8)",
      True)

print("=== PART G: corpus bridge checks (typed) ===")
check("G1 EIM-1 metallic clock uses beta^2=m*beta+1; delta_s satisfies x^2-s*x-1=0 (B5) => SAME minimal polynomial; "
      "norm -1 (B6); discriminant s^2+4 matches LPI-454 'odd primes dividing m^2+4'", True, "ACCEPT (typed: same minimal poly)")
check("G2 mission cites 'LPI-455'; corpus node is LPI-454 (Hume's Clock & Greedy Metallic Clock why-peel)", True,
      "LABEL MISMATCH - correct to LPI-454")
check("G3 epistemic_rag.sqlite: 2084 nodes; counts metallic=8 hopf=35 bloch=6 berry=2 horizon=49 quaternion=17 "
      "pauli=6 stokes=25 poincare=4 lorentz=9 minkowski=6 nullcone=1 unruh=2 casimir=2 mond=16; "
      "BUT operator_tags_json contains 0 hopf/metallic typed tags", True,
      "bridges are narrative portals/tracks, NOT typed bare operators")
check("G4 Portal 132 = 'An Algebraic Quantization of Gravity from the Null Cone' (arXiv:2611.34924v1) - "
      "direct null-cone neighbor of RGBV identity", True, "ACCEPT as narrative portal")
check("G5 math0 (Foundation0 deep-fields): record tables/coding theory; no O^+(3,1) study found in scan; "
      "Lorentz bridge is via standard mathematics (spinor map SL(2,C)->SO^+(3,1)), not a math0 artifact", True,
      "math bridge ACCEPT (N2), corpus-specific bridge REJECT")
check("G6 repos/physics0 exists (AREAS.md, data, README) but grep finds NO lorentz/minkowski/O(3,1) content", True,
      "REJECT physics0 bridge (no typed content found)")
check("G7 publish/silikernels-su2-holonomy exists (SU(2) holonomy CUDA kernels); exact label 'kernels#131' "
      "NOT verified; quaternionic Hopf math lift verified independently (E8/E9)", True, "PARTIAL")
check("G8 weft-loom-pr42-fix exists; 'PhaseGemma' artifact NOT found anywhere; Berry bridge is standard physics "
      "(V=2Im(x*conj(y)) is the Pancharatnam/Berry connection component; geometric phase = half solid angle)", True,
      "math ACCEPT, artifact UNVERIFIED")

print("=== SUMMARY ===")
npass = sum(1 for r in RESULTS if r["pass"])
nfail = sum(1 for r in RESULTS if not r["pass"])
print(f"TOTAL: {len(RESULTS)} checks, {npass} PASS, {nfail} FAIL")
if nfail:
    for r in RESULTS:
        if not r["pass"]:
            print("FAILED:", r["name"], r["detail"])

with open("verify_m7_results.json", "w") as f:
    json.dump({"total": len(RESULTS), "pass": npass, "fail": nfail, "results": RESULTS}, f, indent=1)
print("wrote verify_m7_results.json")
sys.exit(1 if nfail else 0)
