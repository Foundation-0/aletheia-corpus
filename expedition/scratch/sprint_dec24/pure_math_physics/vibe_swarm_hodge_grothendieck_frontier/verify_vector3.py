#!/usr/bin/env python3
"""Consolidated exact-Q verification of VECTOR3 witnesses.
Runs the good example, Witness 1, Witness 2 and prints the 6-axiom truth table.
Pure stdlib + Fraction; zero floats.  Seed for @adversary-oracle's R4 suite."""
import sys
sys.path.insert(0, '.')
from hr2_tannakian_core import *
from quotient_algebra import build_quotient
from fractions import Fraction as F
from itertools import combinations

def run_good():
    N = 4; D = N
    basis = []
    for k in range(0, D + 1):
        for S in combinations(range(N), k):
            basis.append((k, "h" + "".join(str(i + 1) for i in S) if S else "1"))
    sub_idx = {}
    for i, (k, name) in enumerate(basis):
        sub = () if name == "1" else tuple(sorted(int(c) - 1 for c in name[1:]))
        sub_idx[sub] = i
    def mul_sub(s1, s2):
        s = set(s1) | set(s2)
        return None if len(s) != len(s1) + len(s2) else tuple(sorted(s))
    mult = {}; L = {}; pair = {}
    FULL = tuple(range(N))
    for i, (ki, ni) in enumerate(basis):
        si = () if ni == "1" else tuple(sorted(int(c) - 1 for c in ni[1:]))
        for j, (kj, nj) in enumerate(basis):
            sj = () if nj == "1" else tuple(sorted(int(c) - 1 for c in nj[1:]))
            m = mul_sub(si, sj)
            mult[(i, j)] = {} if m is None else {sub_idx[m]: F(1)}
            if ki + kj == D:
                pair[(i, j)] = F(1) if (m is not None and m == FULL) else F(0)
        d = {}
        for a in range(N):
            if a not in si:
                d[sub_idx[tuple(sorted(si + (a,)))]] = F(1)
        L[i] = d
    q = F(2)
    Phi = {i: {i: q ** k} for i, (k, nm) in enumerate(basis)}
    return GradedAlgebra(D, basis, mult, L, pair, Phi=Phi, name="GOOD (P1)^4"), q, (lambda k: 2 * k), q ** D

def run_w1():
    q = F(2)
    rules = [((0, 0, 0), {(0, 1, 1): F(-1)}), ((1, 1, 1), {(0, 0, 1): F(-2)})]
    g = build_quotient([1, 1], rules, 4, (0, 0, 1, 1), {0: F(1), 1: F(1)}, name="W1")
    names = g.names; idx = {nm: i for i, nm in enumerate(names)}; N = g.n
    I2 = g.indices_of_degree(2)
    B = [[F(0), F(1), F(1)], [F(1), F(0), F(0)], [F(0), F(0), F(1)]]
    def mat_inv(M):
        n = len(M); Aug = [M[i][:] + [F(1) if j == i else F(0) for j in range(n)] for i in range(n)]
        R, _ = rref(Aug); return [[R[i][n + j] for j in range(n)] for i in range(n)]
    Binv = mat_inv(B)
    Po = [[F(5), F(3), F(0)], [F(3), F(5), F(0)], [F(0), F(0), F(4)]]
    PA2 = transpose(mat_mul(mat_mul(B, Po), Binv))
    Phi = {idx["1"]: {idx["1"]: F(1)}, idx["llxx"]: {idx["llxx"]: F(16)}}
    for nm in ["l", "x"]: Phi[idx[nm]] = {idx[nm]: F(1)}
    for nm in ["llx", "lxx"]: Phi[idx[nm]] = {idx[nm]: F(16)}
    for a, i in enumerate(I2):
        Phi[i] = {j: PA2[a][b] for b, j in enumerate(I2) if PA2[a][b] != 0}
    g.Phi = Phi
    # Declare the algebraic subalgebra = span{1, n} with n = ll+lx (isotropic,
    # n^2=0).  n is then a nonzero algebraic class with S(n,n)=0 => numerically
    # trivial within the algebraic subalgebra => axiom (D) FAILS.  This is
    # caused by Hdg_2 failing (the A^2 form is indefinite, admitting the
    # isotropic n).  A^2 basis order = I2 = [ll,lx,xx]; n=(1,1,0).
    g.alg_subspace = {0: [[F(1)]], 2: [[F(1), F(1), F(0)]], 4: []}
    return g, q, (lambda k: 2 * k), F(16)

def run_w2():
    q = F(4); D = 2
    basis = [(0, "1"), (1, "h1"), (1, "h2"), (1, "h3"), (2, "t")]
    idx = {n: i for i, (k, n) in enumerate(basis)}
    ONE, H1, H2, H3, T = idx["1"], idx["h1"], idx["h2"], idx["h3"], idx["t"]
    B = {(H1, H2): F(1), (H2, H1): F(1), (H3, H3): F(1)}
    mult = {}
    def setcup(i, j, tgt, c):
        mult[(i, j)] = {tgt: c} if c != 0 else {}; mult[(j, i)] = {tgt: c} if c != 0 else {}
    for i in range(5): setcup(ONE, i, i, F(1))
    for (i, j), b in B.items(): setcup(i, j, T, b)
    L = {i: dict(mult.get((i, H3), {})) for i in range(5)}
    pair = {(ONE, T): F(1), (T, ONE): F(1)}
    for (i, j), b in B.items(): pair[(i, j)] = b
    Phi = {ONE: {ONE: F(1)}, H1: {H1: F(1)}, H2: {H2: F(16)}, H3: {H3: F(4)}, T: {T: F(16)}}
    return GradedAlgebra(D, basis, mult, L, pair, Phi=Phi, name="W2"), q, (lambda k: 2 * k), q ** D

def truth_table(g, q, weight, simfactor):
    row = {"name": g.name}
    row["assoc"] = g.check_associativity()[0]
    row["PD"] = g.check_poincare_duality()[0]
    row["B"] = g.check_hard_lefschetz()[0]
    for k in range(0, g.d // 2 + 1):
        h, i, dp, st = g.check_HR(k)
        row[f"Hdg{k}"] = h if st == "ok" else ("vac" if st == "vacuous" else "undef")
    row["C"] = g.check_C()[0]
    row["D"] = g.check_D()[0]
    row["sim"] = g.check_similitude(simfactor)[0]
    row["W"] = g.check_weil_purity(q, weight)[0]
    return row

rows = []
for fn in (run_good, run_w1, run_w2):
    g, q, w, sf = fn()
    rows.append(truth_table(g, q, w, sf))

keys = ["name", "assoc", "PD", "B", "Hdg0", "Hdg1", "Hdg2", "C", "D", "sim", "W"]
print("=== VECTOR3 6-AXIOM TRUTH TABLE (exact Q) ===")
print(("%-16s" % "axiom") + "".join("%-18s" % r["name"] for r in rows))
for k in keys[1:]:
    print(("%-16s" % k) + "".join("%-18s" % str(r.get(k, "-")) for r in rows))
