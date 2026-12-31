#!/usr/bin/env python3
"""WITNESS 1 (d=4) — full build & verify.
(B),(Hdg_0),(Hdg_1),(C) hold; (Hdg_2),(D),(W) FAIL.
Base: A*=Q[l,x]/(l^3+lx^2, x^3+2l^2x), top=l^2x^2, L=l+x.
D fails via square-zero nilpotent n=ll+lx (n^2=0 in top degree).
W fails via a Weil-consistent (factor q^d=16, q=2) similitude Phi whose A^2
block has impure eigenvalues (8,2) on the indefinite A^2 form."""
import sys
sys.path.insert(0, '.')
from quotient_algebra import build_quotient
from hr2_tannakian_core import *
from fractions import Fraction as F

q = F(2)
rules = [((0, 0, 0), {(0, 1, 1): F(-1)}), ((1, 1, 1), {(0, 0, 1): F(-2)})]
g = build_quotient([1, 1], rules, 4, (0, 0, 1, 1), {0: F(1), 1: F(1)}, name="W1")
names = g.names
idx = {nm: i for i, nm in enumerate(names)}
N = g.n

# ---- build global Phi (factor q^d = 16) ----
# A^2 orthogonal basis: e1=lx, e2=ll, e3=ll+xx  (form diag(1,-1,-1))
# Phi_orth (scaled x2 for factor 16): [[5,3,0],[3,5,0],[0,0,4]] on (e1,e2,e3)
# original A^2 basis order = indices I2 = [ll,lx,xx]
I2 = g.indices_of_degree(2)
# change-of-basis B: columns e1,e2,e3 in (ll,lx,xx) coords
# e1=lx=(0,1,0); e2=ll=(1,0,0); e3=ll+xx=(1,0,1)
B = [[F(0), F(1), F(1)],
     [F(1), F(0), F(0)],
     [F(0), F(0), F(1)]]
# B^{-1}: solve.  B maps orth-coords -> orig.  Compute inverse exactly.
def mat_inv(M):
    n = len(M)
    Aug = [M[i][:] + [F(1) if j == i else F(0) for j in range(n)] for i in range(n)]
    R, piv = rref(Aug)
    inv = zero_mat(n, n)
    for i in range(n):
        for j in range(n):
            inv[i][j] = R[i][n + j]
    return inv
Binv = mat_inv(B)
Phi_orth = [[F(5), F(3), F(0)],
            [F(3), F(5), F(0)],
            [F(0), F(0), F(4)]]
Phi_A2_orth_basis = mat_mul(mat_mul(B, Phi_orth), Binv)  # in (ll,lx,xx) coords
# sanity: Phi_A2^T M Phi_A2 = 16 M ?
M2, _, _ = g.pairing_matrix(2)
chk = mat_mul(mat_mul(transpose(Phi_A2_orth_basis), M2), Phi_A2_orth_basis)
print("A^2 similitude factor check (should be 16*M):",
      chk == mat_scale(M2, F(16)))
roots, rem = eigenvalues_rational(Phi_A2_orth_basis)
print("A^2 Phi eigenvalues:", [str(r) for r in roots], "rem deg", len(rem) - 1)

# ---- assemble global Phi ----
Phi = {}
# A^0: 1 -> 1 ; A^4: top -> 16*top  (c0*c4=16)
Phi[idx["1"]] = {idx["1"]: F(1)}
Phi[idx["llxx"]] = {idx["llxx"]: F(16)}
# A^1 (l,x): scalar 1 ; A^3 (llx,lxx): scalar 16  (c1*c3=16)
for nm in ["l", "x"]:
    Phi[idx[nm]] = {idx[nm]: F(1)}
for nm in ["llx", "lxx"]:
    Phi[idx[nm]] = {idx[nm]: F(16)}
# A^2: Phi_A2 in (ll,lx,xx) coords.  Framework convention: g.Phi[i][j] =
# coeff of e_j in Phi(e_i) = M_std[j][i]  (column convention), so transpose.
Phi_A2_T = transpose(Phi_A2_orth_basis)
for a, i in enumerate(I2):
    row = {}
    for b, j in enumerate(I2):
        if Phi_A2_T[a][b] != 0:
            row[j] = Phi_A2_T[a][b]
    Phi[i] = row
g.Phi = Phi

print("\n=== WITNESS 1 (d=4) TRUTH TABLE ===")
print("assoc:", g.check_associativity()[0], "comm:", g.check_commutativity()[0])
print("PD:", g.check_poincare_duality()[0], " B(hard Lefschetz):", g.check_hard_lefschetz()[0])
for k in range(3):
    h, i, dp, _st = g.check_HR(k)
    print(f"HR_{k}: holds={h} signed_inertia={i} dimP={dp}")
print("C (enriched):", g.check_C()[0])
dH, ddet = g.check_D()
print("D:", dH, ddet)
print("similitude factor 16:", g.check_similitude(F(16))[0])
wok, _, wprobs = g.check_weil_purity(q, lambda k: 2 * k)
print("W (q=2,weight=2k):", wok)
for p in wprobs:
    print("   impure:", p)
