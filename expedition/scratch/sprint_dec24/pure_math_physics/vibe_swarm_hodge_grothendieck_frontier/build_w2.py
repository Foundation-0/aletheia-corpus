#!/usr/bin/env python3
"""WITNESS 2 (d=2), Weil-consistent B3 countermodel.
(B),(C),(D),(Hdg_0) hold; (Hdg_1) FAILS (Hodge index); (W) FAILS.
A^1 = Q^3 with B = hyperbolic(h1,h2) + positive(h3)  [signature (2,1), indefinite]
L = cup(h3).  Phi: 1->1, h1->h1, h2->16 h2, h3->4 h3, t->16 t  (q=4, factor q^d=16).
Eigenvalues on A^1: 1,16,4 ; purity wants |a|^2 = q^2 = 16 ; 1 and 16 are impure.
This is OPUS-70 Thm 7(f)'s hyperbolic counterexample, Weil-consistent."""
import sys
sys.path.insert(0, '.')
from hr2_tannakian_core import *
from fractions import Fraction as F

q = F(4)
D = 2
basis = [(0, "1"), (1, "h1"), (1, "h2"), (1, "h3"), (2, "t")]
idx = {n: i for i, (k, n) in enumerate(basis)}
ONE, H1, H2, H3, T = idx["1"], idx["h1"], idx["h2"], idx["h3"], idx["t"]

# B on A^1: hyperbolic(h1,h2) + positive(h3)
B = {(H1, H2): F(1), (H2, H1): F(1), (H3, H3): F(1)}

mult = {}
def setcup(i, j, tgt, c):
    mult[(i, j)] = {tgt: c} if c != 0 else {}
    mult[(j, i)] = {tgt: c} if c != 0 else {}
for i in range(5):
    setcup(ONE, i, i, F(1))
for (i, j), b in B.items():
    setcup(i, j, T, b)

# L = cup(h3)
L = {}
for i in range(5):
    L[i] = dict(mult.get((i, H3), {}))

pair = {(ONE, T): F(1), (T, ONE): F(1)}
for (i, j), b in B.items():
    pair[(i, j)] = b

Phi = {ONE: {ONE: F(1)}, H1: {H1: F(1)}, H2: {H2: F(16)}, H3: {H3: F(4)}, T: {T: F(16)}}

ga = GradedAlgebra(D, basis, mult, L, pair, Phi=Phi, name="Witness2")
print("=== WITNESS 2 (d=2, A^1=Q^3, hyperbolic+positive) ===")
print("dims:", ga.summary()["dims"])
print("associative:", ga.check_associativity()[0])
print("commutative:", ga.check_commutativity()[0])
print("poincare duality (D):", ga.check_poincare_duality()[0])
print("hard Lefschetz (B):", ga.check_hard_lefschetz()[0])
for k in range(0, D // 2 + 1):
    holds, inertia, dimP, _st = ga.check_HR(k)
    print(f"HR_{k}: holds={holds} signed_inertia={inertia} dimP={dimP}")
print("numerical radical (D):", ga.numerical_radical()[0])
print("check_C enriched:", ga.check_C()[0], ga.check_C()[1])
print("similitude factor q^d=16:", ga.check_similitude(q ** D)[0])
w_ok, _, w_probs = ga.check_weil_purity(q, lambda k: 2 * k)
print("Weil purity (W) q=4 weight=2k:", w_ok)
for p in w_probs:
    print("   impure:", p)
