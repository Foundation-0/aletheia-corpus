"""Clean check: (1) is G = 1.5 sigma^2 - E - V exactly preserved by the code system
(on G=0)? (2) corrected numerical trajectory: constraint residual, sign of s,
doc-formula vs code-formula comparison at consistent points."""
import sympy as sp
from mpmath import mp, mpf, sqrt, sin, cos, log, exp

# ---------- symbolic ----------
phi, Ec, Q, w = sp.symbols("phi E_c Q w", positive=True)
y0, sig = sp.symbols("y0 sigma", real=True)
E = Ec * sp.sin(w * phi) ** 2
K = -sp.sin(2 * w * phi) / (2 * w)
q2 = Q ** 2 * sp.exp(-2 * y0)
N = 1 / (sp.Rational(3, 2) * sig ** 2 + E / 2 + q2)
dy0 = N * (2 * K / 3 - sig)
dsig = -K * N * sig + (1 - sp.Rational(3, 2) * E * N) / 3 - N * q2
V = 2 * sp.exp(-y0) - 2 * Q ** 2 * sp.exp(-2 * y0)
G = sp.Rational(3, 2) * sig ** 2 - E - V
dG = sp.Rational(3, 2) * 2 * sig * dsig - sp.diff(E, phi) - sp.diff(V, y0) * dy0
# substitute the constraint: sig^2 = (E+V)/1.5 -> replace sig^2
dG_on = sp.simplify(dG.subs(sig ** 2, (E + V) / sp.Rational(3, 2)))
print("dG/dphi on G=0 (after substituting sig^2):")
sp.pprint(sp.simplify(sp.expand(dG_on)))
print()

# ---------- numeric ----------
mp.dps = 40
Q = mpf("0.5")
Eover = mpf("1e6")
d = sqrt(1 - Q * Q)
c1 = d / (1 - d) ** 3
Ec = c1 * Eover
w = sqrt(2 / (3 * Ec))
r0 = (3 + sqrt(9 - 8 * Q * Q)) / 4
rm = 1 - d


def rhs(phi, y0, sig):
    q2l = Q * Q * exp(-2 * y0)
    El = Ec * sin(w * phi) ** 2
    Kl = -sin(2 * w * phi) / (2 * w)
    Nl = 1 / (mpf("1.5") * sig * sig + El / 2 + q2l)
    return (Nl * (2 * Kl / 3 - sig), -Kl * Nl * sig + (1 - mpf("1.5") * El * Nl) / 3 - Nl * q2l)


phi_star = (9 * Ec * c1) ** mpf("0.25")
h = phi_star / 40000
y0, sig = 2 * log(r0), sqrt((2 / r0**2 - 2 * Q * Q / r0**4) / mpf("1.5"))
phi = mpf(0)
print("%-10s %-12s %-12s %-12s %-12s %-12s" % ("phi", "u", "s", "G", "doc", "code"))
for i in range(80001):
    # record at consistent point BEFORE step
    if i % 4000 == 0:
        El = Ec * sin(w * phi) ** 2
        Kl = -sin(2 * w * phi) / (2 * w)
        R2 = exp(y0)
        Vl = 2 / R2 - 2 * Q * Q / (R2 * R2)
        s = sig / 2
        Gl = mpf("1.5") * sig * sig - El - Vl
        code = rhs(phi, y0, sig)[0]
        if El > 0:
            doc = sqrt(2 * El / 3) * (sqrt(1 + Vl / El) - sqrt(1 - El / Ec)) / (mpf("1.5") * El + Vl + Q * Q / (R2 * R2))
        else:
            doc = mpf("nan")
        print("%-10s %-12s %-12s %-12s %-12s %-12s" % tuple(mp.nstr(x, 6) for x in (phi, y0 - 2 * log(rm), s, Gl, doc, code)))
    k1 = rhs(phi, y0, sig)
    k2 = rhs(phi + h / 2, y0 + h / 2 * k1[0], sig + h / 2 * k1[1])
    k3 = rhs(phi + h / 2, y0 + h / 2 * k2[0], sig + h / 2 * k2[1])
    k4 = rhs(phi + h, y0 + h * k3[0], sig + h * k3[1])
    y0 = y0 + h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
    sig = sig + h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    phi = phi + h
    if phi > 2.2 * phi_star:
        break
