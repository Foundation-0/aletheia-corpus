"""Sympy re-derivation of the log term, fixed w-substitution.

E = Ec sin^2(w phi) = (2/3)phi^2 - (4/27)phi^4/Ec + (16/1215)phi^6/Ec^2 - ...
K = -sin(2w phi)/(2w) = -phi + (4/9)phi^3/Ec - (8/135)phi^5/Ec^2 + ...
F = du/dphi = [sqrt(2(E+V)/3) + 2K/3] / (3E/2 + 2/R^2 - Q^2/R^4), R^2 = rm^2 e^u.
Expand F = F0 + F1/Ec + F2/Ec^2; creep-expand F1 (u = c1/phi^2 leading) in x = 1/phi.
The x^1 term of F1 integrates to ln phi -> the log in kappa.
"""
import sympy as sp

phi, u, Ec, Q, rm, c1, d = sp.symbols("phi u E_c Q r_m c1 d", positive=True)

# exact series in 1/Ec (derived from w^2 = 2/(3Ec))
E0 = sp.Rational(2, 3) * phi ** 2
E1 = -sp.Rational(4, 27) * phi ** 4
E2 = sp.Rational(16, 1215) * phi ** 6
K0 = -phi
K1 = sp.Rational(4, 9) * phi ** 3
K2 = -sp.Rational(8, 135) * phi ** 5

R2 = rm ** 2 * sp.exp(u)
V = 2 / R2 - 2 * Q ** 2 / R2 ** 2

E = E0 + E1 / Ec + E2 / Ec ** 2
K = K0 + K1 / Ec + K2 / Ec ** 2
phidot = sp.Rational(3, 2) * E + 2 / R2 - Q ** 2 / R2 ** 2
num = sp.sqrt(sp.Rational(2, 3) * (E + V)) + sp.Rational(2, 3) * K
F = num / phidot

F_ser = sp.series(F, Ec, sp.oo, 3).removeO()
F0 = sp.simplify(F_ser.coeff(Ec, 0))
F1 = sp.simplify(F_ser.coeff(Ec, -1))
F2 = sp.simplify(F_ser.coeff(Ec, -2))
print("F1 =")
sp.pprint(F1)
print("\nF2 =")
sp.pprint(F2)

# creep expansion of F1: substitute u = c1/phi^2, params Q^2 = 2rm-rm^2, c1 = d/rm^3, d = 1-rm
subs_params = {Q ** 2: 2 * rm - rm ** 2, c1: d / rm ** 3, d: 1 - rm}


def creep_series(expr, order=5):
    e = expr.subs(u, c1 / phi ** 2).subs(subs_params)
    e = sp.simplify(e)
    x = sp.symbols("x", positive=True)
    e = e.subs(phi, 1 / x)
    return sp.series(e, x, 0, order).removeO()


print("\nF1 creep series in x = 1/phi:")
sp.pprint(sp.expand(creep_series(F1, 6)))
print("\nF2 creep series in x = 1/phi:")
sp.pprint(sp.expand(creep_series(F2, 6)))
print("\nF0 creep series in x = 1/phi:")
sp.pprint(sp.expand(creep_series(F0, 8)))
