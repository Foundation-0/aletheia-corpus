"""First-order wall perturbation around the GR trajectory, at rational Q=3/5
(rm=1/5, d=4/5, c1=100). Creep series in x = 1/phi of:
  F0_u = dF0/du on the GR trajectory (u = c1 x^2 + c2 x^4 + ...)
  F1   = first 1/Ec coefficient of du/dphi on the GR trajectory
The linearized ODE g' = F0_u g + F1 then gives the log coefficient of g.
"""
import sympy as sp

x, u, Ec = sp.symbols("x u E_c", positive=True)
phi = 1 / x

# rational parameters
Q = sp.Rational(3, 5)
rm = sp.Rational(1, 5)
d = sp.Rational(4, 5)
c1 = d / rm ** 3          # 100
Q2 = Q ** 2               # 9/25 = 2rm - rm^2 check
assert sp.simplify(Q2 - (2 * rm - rm ** 2)) == 0

# GR link coefficients (amin_attack, exact for a=0):
# u_GR = c1/K^2 + c2/K^4 + ..., K = -phi in GR -> u_GR = c1 x^2 + c2 x^4 + ...
c2 = -7 * d ** 2 / (12 * rm ** 6) - d / (12 * rm ** 5)
print("c1 =", c1, " c2 =", c2, "=", sp.nsimplify(c2))

R2 = rm ** 2 * sp.exp(u)
V = 2 / R2 - 2 * Q2 / R2 ** 2

# GR field (Ec -> inf): E = 2phi^2/3, K = -phi
E0 = sp.Rational(2, 3) * phi ** 2
K0 = -phi
phidot0 = sp.Rational(3, 2) * E0 + 2 / R2 - Q2 / R2 ** 2
F0 = (sp.sqrt(sp.Rational(2, 3) * (E0 + V)) + sp.Rational(2, 3) * K0) / phidot0

# first 1/Ec coefficients
E1 = -sp.Rational(4, 27) * phi ** 4
K1 = sp.Rational(4, 9) * phi ** 3
# F = num/phidot; dF/d(1/Ec) at 0:
# num = sqrt(2/3 (E+V)) + 2K/3 ; dnum = (2/3)E1/(2 sqrt(2/3(E0+V))) + 2K1/3
# phidot = phidot0 + (3/2)E1/Ec ; F1 = dnum/phidot0 - num0*(3/2)E1/phidot0^2
sqrt0 = sp.sqrt(sp.Rational(2, 3) * (E0 + V))
num0 = sqrt0 + sp.Rational(2, 3) * K0
dnum = sp.Rational(2, 3) * E1 / (2 * sqrt0) + sp.Rational(2, 3) * K1
F1 = dnum / phidot0 - num0 * (sp.Rational(3, 2) * E1) / phidot0 ** 2
F0_u = sp.diff(F0, u)

# substitute the GR trajectory u = c1 x^2 + c2 x^4 (creep), expand in x
u_GR = c1 * x ** 2 + c2 * x ** 4


def creep(expr, order):
    e = expr.subs(u, u_GR)
    e = sp.simplify(e)
    return sp.series(e, x, 0, order).removeO()


print("\nF0 on GR trajectory, creep series (should be -2c1 x^3 + ...):")
sp.pprint(sp.expand(creep(F0, 8)))
print("\nF0_u on GR trajectory, creep series:")
sp.pprint(sp.expand(creep(F0_u, 6)))
print("\nF1 on GR trajectory, creep series:")
sp.pprint(sp.expand(creep(F1, 6)))
