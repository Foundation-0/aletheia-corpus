"""Symbolic analysis of the spinless 2-ODE system: find dG/dphi for candidate
constraints G, and look for an exactly preserved quantity."""
import sympy as sp

phi, Ec, Q, w = sp.symbols("phi E_c Q w", positive=True)
y0, sig = sp.symbols("y0 sigma", real=True)

E = Ec * sp.sin(w * phi) ** 2
K = -sp.sin(2 * w * phi) / (2 * w)
q2 = Q ** 2 * sp.exp(-2 * y0)
N = 1 / (sp.Rational(3, 2) * sig ** 2 + E / 2 + q2)

dy0 = N * (2 * K / 3 - sig)
dsig = -K * N * sig + (1 - sp.Rational(3, 2) * E * N) / 3 - N * q2

# candidate constraint G1 = 1.5 sig^2 - E - V, V = 2/R^2 - 2Q^2/R^4, R^2 = exp(y0)
V = 2 * sp.exp(-y0) - 2 * Q ** 2 * sp.exp(-2 * y0)
G1 = sp.Rational(3, 2) * sig ** 2 - E - V

dE = sp.diff(E, phi)
dG1 = sp.simplify(sp.Rational(3, 2) * 2 * sig * dsig - dE - sp.diff(V, y0) * dy0)
print("dG1/dphi =")
sp.pprint(sp.simplify(dG1))
print()

# Try to see if dG1 is proportional to something simple. Substitute N denominator D:
D = sp.Rational(3, 2) * sig ** 2 + E / 2 + q2
dG1_D = sp.simplify(dG1 * D)
print("dG1/dphi * D =")
sp.pprint(sp.expand(dG1_D))
