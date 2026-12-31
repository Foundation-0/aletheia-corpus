#!/usr/bin/env python3
"""Build & verify the GOOD example: A* = H*((P^1)^4; Q) in complex-degree
convention.  All six axioms (B, Hdg1, Hdg2, C, D, W, Sp) must HOLD.
This calibrates the sign conventions of hr2_tannakian_core."""
import sys
sys.path.insert(0, '.')
from hr2_tannakian_core import *
from fractions import Fraction as F
from itertools import combinations

N = 4  # (P^1)^4, complex dimension d=4
D = N

# basis: squarefree monomials = subsets of {0,1,2,3}; degree = size
basis = []
for k in range(0, D + 1):
    for S in combinations(range(N), k):
        basis.append((k, "h" + "".join(str(i + 1) for i in S) if S else "1"))
idx = {b[1]: i for i, b in enumerate(basis)}
# map subset -> index
sub_idx = {}
for i, (k, name) in enumerate(basis):
    if name == "1":
        sub_idx[()] = i
    else:
        sub = tuple(int(c) - 1 for c in name[1:])
        sub_idx[tuple(sorted(sub))] = i

def mul_sub(s1, s2):
    """cup of two squarefree monomials (as sorted tuples); None if repeats."""
    s = set(s1) | set(s2)
    if len(s) != len(s1) + len(s2):
        return None  # repeated factor -> h_i^2 = 0
    return tuple(sorted(s))

# multiplication table
mult = {}
for i, (ki, ni) in enumerate(basis):
    si = () if ni == "1" else tuple(sorted(int(c) - 1 for c in ni[1:]))
    for j, (kj, nj) in enumerate(basis):
        sj = () if nj == "1" else tuple(sorted(int(c) - 1 for c in nj[1:]))
        m = mul_sub(si, sj)
        if m is None:
            mult[(i, j)] = {}
        else:
            mult[(i, j)] = {sub_idx[m]: F(1)}

# Lefschetz L = cup with (h1+h2+h3+h4):  L(e_S) = sum_i e_{S cup {i}} (if i not in S)
L = {}
for i, (k, name) in enumerate(basis):
    si = () if name == "1" else tuple(sorted(int(c) - 1 for c in name[1:]))
    d = {}
    for a in range(N):
        if a not in si:
            m = tuple(sorted(si + (a,)))
            j = sub_idx[m]
            d[j] = d.get(j, F(0)) + F(1)
    L[i] = d

# Poincare pairing: S(e_S, e_T) = 1 if S disjoint T and S cup T = full set, else 0
FULL = tuple(range(N))
pair = {}
for i, (ki, ni) in enumerate(basis):
    si = () if ni == "1" else tuple(sorted(int(c) - 1 for c in ni[1:]))
    for j, (kj, nj) in enumerate(basis):
        sj = () if nj == "1" else tuple(sorted(int(c) - 1 for c in nj[1:]))
        if ki + kj == D:
            m = mul_sub(si, sj)
            pair[(i, j)] = F(1) if (m is not None and m == FULL) else F(0)

# Frobenius-like Phi: on A^k act as q^k * id  (q = 2)
q = F(2)
Phi = {}
for i, (k, name) in enumerate(basis):
    Phi[i] = {i: q ** k}

ga = GradedAlgebra(D, basis, mult, L, pair, Phi=Phi, name="(P^1)^4")

print("dims:", ga.summary()["dims"])
print("associative:", ga.check_associativity()[0])
print("commutative:", ga.check_commutativity()[0])
print("poincare duality:", ga.check_poincare_duality())
print("hard Lefschetz (B):", ga.check_hard_lefschetz())
for k in range(0, D // 2 + 1):
    holds, inertia, dimP, _st = ga.check_HR(k)
    print(f"HR_{k}: holds={holds} inertia(signed)={inertia} dim P^{k}={dimP}")
print("numerical radical (D):", ga.check_numerical_radical() if hasattr(ga,'check_numerical_radical') else ga.numerical_radical()[0])
print("similitude (factor q^d=%s):" % (q ** D), ga.check_similitude(q ** D)[0])
# Weil purity: weight(k) = 2k (real degree), similitude factor q^d
print("Weil purity (W), weight=2k:", ga.check_weil_purity(q, lambda k: 2 * k)[0],
      ga.check_weil_purity(q, lambda k: 2 * k)[2])
