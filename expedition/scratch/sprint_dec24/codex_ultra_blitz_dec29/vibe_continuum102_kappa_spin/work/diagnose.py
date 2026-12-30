"""Diagnose along the exact trajectory: sign of s, constraint preservation,
and reconciliation of CHARGE_AND_SPIN.md's du/dphi formula with the code's."""
from mpmath import mp, mpf, sqrt, sin, cos, log, exp, sinh, cosh, asinh

mp.dps = 40

Q = mpf("0.5")
Eover = mpf("1e6")
d = sqrt(1 - Q * Q)
c1 = d / (1 - d) ** 3
Ec = c1 * Eover
w = sqrt(2 / (3 * Ec))
r = (3 + sqrt(9 - 8 * Q * Q)) / 4
rm = 1 - d


def rhs(phi, y0, sig):
    q2 = Q * Q * exp(-2 * y0)
    E = Ec * sin(w * phi) ** 2
    K = -sin(2 * w * phi) / (2 * w)
    N = 1 / (mpf("1.5") * sig * sig + E / 2 + q2)
    return (N * (2 * K / 3 - sig), -K * N * sig + (1 - mpf("1.5") * E * N) / 3 - N * q2, E, K, N, q2)


# integrate in phi directly with fine steps (RK4), record trajectory
phi_star = (9 * Ec * c1) ** mpf("0.25")
h = phi_star / 20000
y0, sig = 2 * log(r), sqrt((2 / r**2 - 2 * Q * Q / r**4) / mpf("1.5"))
phi = mpf(0)
rows = []
umin = y0
for i in range(60000):
    k1 = rhs(phi, y0, sig)
    k2 = rhs(phi + h / 2, y0 + h / 2 * k1[0], sig + h / 2 * k1[1])
    k3 = rhs(phi + h / 2, y0 + h / 2 * k2[0], sig + h / 2 * k2[1])
    k4 = rhs(phi + h, y0 + h * k3[0], sig + h * k3[1])
    y0 += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
    sig += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    phi += h
    if i % 2000 == 0:
        E, K, N, q2 = k1[2], k1[3], k1[4], k1[5]
        R2 = exp(y0)
        s = sig / 2
        V = 2 / R2 - 2 * Q * Q / R2**2
        G = 6 * s * s - E - V  # constraint residual
        # doc formula: du/dphi = sqrt(2E/3)[sqrt(1+V/E) - sqrt(1-E/Ec)] / (3E/2 + V + Q^2/R^4)
        if E > 0:
            doc = sqrt(2 * E / 3) * (sqrt(1 + V / E) - sqrt(1 - E / Ec)) / (mpf("1.5") * E + V + Q * Q / R2**2)
        else:
            doc = mpf("nan")
        code = k1[0]
        rows.append((phi, y0 - 2 * log(rm), s, G, doc, code, E, K))
    if y0 < umin:
        umin = y0
        phimin = phi
    if phi > 2.5 * phi_star:
        break

print("phi* =", mp.nstr(phi_star, 8), " phimin =", mp.nstr(phimin, 8))
print("%-12s %-14s %-12s %-12s %-14s %-14s" % ("phi", "u=lnA/A-", "s", "G=6s2-E-V", "doc_dudphi", "code_dudphi"))
for row in rows:
    print("%-12s %-14s %-12s %-12s %-14s %-14s" % tuple(mp.nstr(x, 6) for x in row[:6]))
