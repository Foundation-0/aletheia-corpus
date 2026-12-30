"""Sympy re-derivation of the log term in kappa from the exact a=0 ODE (s<0 branch).

Exact ODE (verified == code system on the preserved constraint, s<0 regime):
  du/dphi = [ sqrt(2(E+V)/3) + 2K/3 ] / phidot
  E = Ec sin^2(w phi), K = -sin(2 w phi)/(2w), w^2 = 2/(3 Ec)
  V = 2/R^2 - 2Q^2/R^4, R^2 = rm^2 e^u
  phidot = 3E/2 + 2/R^2 - Q^2/R^4

Step 1: expand F = du/dphi to first order in 1/Ec (w -> 0, Ec w^2 = 2/3 fixed).
Step 2: evaluate on the leading creep solution u = c1/phi^2, expand for large phi
         (small c1/phi^2, small u), extract terms ~ 1/(Ec phi) -> integrate to log.
Compare with the doc's claim: (2c1/3 - Q^2/(6 rm^4)) * ln(phi^2) / (3 Ec).
"""
import sympy as sp

phi, u, Ec, Q, rm, c1, d = sp.symbols("phi u E_c Q r_m c1 d", positive=True)
w = sp.symbols("w", positive=True)

# exact E, K with w^2 = 2/(3Ec); expand in w (i.e. in 1/Ec)
E_exact = Ec * sp.sin(w * phi) ** 2
K_exact = -sp.sin(2 * w * phi) / (2 * w)

# series in w to order w^4 (E to w^4 ~ 1/Ec^2; we need first order in 1/Ec = w^2)
E_ser = sp.series(E_exact, w, 0, 4).removeO()      # Ec*(w^2 phi^2 - w^4 phi^4/3)
K_ser = sp.series(K_exact, w, 0, 5).removeO()      # -phi + (2/3) w^2 phi^3 - ...
E_ser = sp.expand(E_ser.subs(w ** 2, sp.Rational(2, 3) / Ec))
K_ser = sp.expand(K_ser.subs(w ** 2, sp.Rational(2, 3) / Ec))
# keep terms up to 1/Ec
E1 = sp.expand(E_ser).coeff(Ec, -1)   # coefficient of 1/Ec
E0 = sp.expand(E_ser).coeff(Ec, 0)
K1 = sp.expand(K_ser).coeff(Ec, -1)
K0 = sp.expand(K_ser).coeff(Ec, 0)
print("E0 =", E0, " E1/Ec =", E1, "/Ec")
print("K0 =", K0, " K1/Ec =", K1, "/Ec")

R2 = rm ** 2 * sp.exp(u)
V = 2 / R2 - 2 * Q ** 2 / R2 ** 2
phidot = sp.Rational(3, 2) * (E0 + E1 / Ec) + 2 / R2 - Q ** 2 / R2 ** 2

num = sp.sqrt(sp.Rational(2, 3) * ((E0 + E1 / Ec) + V)) + sp.Rational(2, 3) * (K0 + K1 / Ec)
F = num / phidot

# expand F to first order in 1/Ec: F = F0 + F1/Ec
F_ser = sp.series(F, Ec, sp.oo, 2).removeO()
F0 = sp.simplify(F_ser.coeff(Ec, 0))
F1 = sp.simplify(F_ser.coeff(Ec, -1))
print("\nF0 =")
sp.pprint(F0)
print("\nF1 =")
sp.pprint(F1)

# Step 2: creep expansion. Substitute u = c1/phi^2 (leading GR link), rm, Q, c1, d relations:
# c1 = d/rm^3, Q^2 = 2rm - rm^2, d = 1 - rm.
# Expand F1 for large phi: small parameters c1/phi^2 and u.
# First substitute u = c1/phi^2, then series in 1/phi.
F1_creep = F1.subs(u, c1 / phi ** 2)
F1_creep = F1_creep.subs({Q ** 2: 2 * rm - rm ** 2, c1: d / rm ** 3, d: 1 - rm})
F1_creep = sp.simplify(F1_creep)
print("\nF1 on creep (u = c1/phi^2), params substituted:")
sp.pprint(F1_creep)

# series in 1/phi: substitute phi = 1/x, expand x -> 0
x = sp.symbols("x", positive=True)
F1_x = sp.simplify(F1_creep.subs(phi, 1 / x))
ser = sp.series(F1_x, x, 0, 4).removeO()
print("\nF1 creep series in x=1/phi (terms x^1..x^3):")
sp.pprint(sp.expand(ser))
