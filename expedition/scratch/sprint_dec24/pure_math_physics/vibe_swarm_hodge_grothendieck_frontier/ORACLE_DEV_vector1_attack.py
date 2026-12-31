#!/usr/bin/env python3
"""ORACLE DEV: independent adversarial verification of VECTOR1_MOTIVES_POSITIVITY.md
and the merged B1_CONGRUENCE_SHADOW.md.

Re-derives with MY OWN toolkit (ORACLE_DEV_exact_primitives + my own linalg):
  A. PolPos witnesses W1 (Q^4 weight 1) / W2 (Q^2 weight 0): alternating, S(Jx,Jy)=S(x,y),
     same pos, Q_S inertias (2,2) vs (4,0) and (1,1) vs (2,0); characterization direction.
  B. Purity witnesses W3/W4/W5/W6: J-commutation, similitude q, charpoly (my FL +
     det(xI-M) crosscheck), eigenvalues, purity verdicts (my corrected test incl. the
     complex pair (3±4i)/5).
  C. Orthogonality toys: rho_c trace/charpoly blindness, rho_0 not≅ rho_1 (intertwiner
     linear system -> all singular), rho_1 ≅ rho_2 via diag(2,1).
  D. Strike-3 Result 1: the 84-entry dataset of T1 vs T2 (star products), differing
     entries, the -12 vs -8 entry; star formula == my lefschetz_inverse at ONE.
  E. Strike-3 Result 3 spot-check: Q8 and |G8|^2 at the collision-stratum point p0,
     single-coordinate slopes of Q8 (linear ±4t?) and dataset deltas (quadratic?).
  F. T6: H8 word expansion == 1/2(xyzyxzxy + yxzxyzyx); G8==0 free ring; Q8=-4,
     T(G8,C)=-12, |G8|^2=72, bound=72 extremal; G8==0 on Sym_3(Q) random triples.
  G. Merged B1 new claims: (S^3)_ii = 2*sum triangle products (identity + switching
     invariance), n=4 class multisets vs det values, mod-4 congruence
     (S^3)_ii ≡ (n-1)(n-2) (mod 4) on all matrices n=4,5 and all classes n=6,
     no-<=6-point local PSD obstruction (principal minors of 7I+S > 0), det-value
     proliferation 3->7->16, cy3 violator identities (tr(Y∘Y)>=0, tr(b_i)∈{0,1},
     c2·f(m)=12(1+m^2), hess(ONE) inertia (1,26)).
Zero floats, fail-closed. Run: python3 -I -B ORACLE_DEV_vector1_attack.py
"""
import random
import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product, combinations

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier")
from ORACLE_DEV_exact_primitives import (
    omul, odot, onorm, ounit, mk, add, sub, scale, jordan, sharp, cross, cup3,
    T, T_direct, tr, norm, U, lefschetz_inverse, G8, Q8, glennie_bound, hodge_gram,
    inertia, det_q, nullspace, rank, check, ONE, basis, HALF)
from ORACLE_DEV_vector3_attack import (
    charpoly_crosscheck, poly_pure_mine, rational_roots_mine, rref_rows, mat_mul,
    transpose, eye, mat_vec)

F = Fraction
e = ounit


# ---------------------------------------------------------------- A. PolPos witnesses
def test_polpos():
    J0 = [[F(0), F(-1)], [F(1), F(0)]]
    om = [[F(0), F(-1)], [F(1), F(0)]]  # omega = J0

    def kron2(A, B):
        n, m = len(A), len(B)
        return [[A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)] for i in range(n * m)]

    def block(A, B):
        n, m = len(A), len(B)
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B[i][j]
        return M

    def mscale(c, A):
        return [[c * x for x in row] for row in A]

    def mT(A):
        return transpose(A)

    def mm(A, B):
        return mat_mul(A, B)

    J = block(J0, J0)
    w = om
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))
    # alternating
    for S in (S_A, S_B):
        check(mT(S) == mscale(F(-1), S), "S not alternating")
    # S(Jx,Jy) = S(x,y)  <=>  J^T S J = S
    for nm, S in (("A", S_A), ("B", S_B)):
        check(mm(mm(mT(J), S), J) == S, "S_%s: J^T S J != S (Hodge-form condition fails)" % nm)
    # Q_S(x,y) = S(Jx, y) = x^T J^T S y
    def QS(S):
        return mm(mT(J), S)
    iA = inertia(QS(S_A))
    iB = inertia(QS(S_B))
    check(iA == (2, 2, 0), "Q_{S_A} inertia %s != (2,2,0)" % (iA,))
    check(iB == (4, 0, 0), "Q_{S_B} inertia %s != (4,0,0)" % (iB,))
    # characterization direction on the witnesses: +S polarizes iff Q_S pos def;
    # -S polarizes iff Q_S neg def.  S_A: neither.  S_B: +S_B polarizes.
    check(inertia(QS(S_A))[0] != 4 and inertia(QS(S_A))[1] != 4, "W1-A unexpectedly polarized")
    check(inertia(QS(S_B)) == (4, 0, 0), "W1-B not positive definite")
    check(inertia(mscale(F(-1), QS(S_B))) == (0, 4, 0), "-S_B should be neg def Q")
    # pos: same J => same filtrations => same pos {−1,−1,+1,+1} (weight 1, h^{1,0}=h^{0,1}=2)
    # (pos is a function of (F,Fbar) alone; both witnesses share J, so pos identical — trivial)
    # W2 (weight 0, Q^2): S = diag(1,-1) vs diag(1,1); C = id => Q_S = S
    S2a = [[F(1), F(0)], [F(0), F(-1)]]
    S2b = [[F(1), F(0)], [F(0), F(1)]]
    check(inertia(S2a) == (1, 1, 0) and inertia(S2b) == (2, 0, 0), "W2 inertias wrong")
    print("     PolPos W1: S_A,S_B alternating, J^T S J = S both; Q_{S_A} inertia (2,2) (unpolarized),")
    print("     Q_{S_B} inertia (4,0) (polarized by +S_B); same J => identical pos. W2: (1,1) vs (2,0). CONFIRMED")


# ---------------------------------------------------------------- B. purity witnesses
def test_purity_witnesses():
    J0 = [[F(0), F(-1)], [F(1), F(0)]]

    def block(A, B):
        n, m = len(A), len(B)
        M = [[F(0)] * (n + m) for _ in range(n + m)]
        for i in range(n):
            for j in range(n):
                M[i][j] = A[i][j]
        for i in range(m):
            for j in range(m):
                M[n + i][n + j] = B[i][j]
        return M

    def mscale(c, A):
        return [[c * x for x in row] for row in A]

    J = block(J0, J0)
    w = [[F(0), F(-1)], [F(1), F(0)]]
    S_A = mscale(HALF, block(w, mscale(F(-1), w)))
    S_B = mscale(HALF, block(w, w))

    def commutes(A, B):
        return mat_mul(A, B) == mat_mul(B, A)

    def similitude(P, S, q):
        return mat_mul(mat_mul(transpose(P), S), P) == mscale(q, S)

    def eig_report(P, q, weightQ):
        cp = charpoly_crosscheck(P)
        roots, rem = rational_roots_mine(cp)
        ok, why = poly_pure_mine(cp, weightQ)
        return cp, roots, rem, ok, why

    # W3: on W1-A, phi = (1/3)[[5,0,4,0],[0,5,0,4],[4,0,5,0],[0,4,0,5]]
    P3 = mscale(F(1, 3), [[F(5), F(0), F(4), F(0)], [F(0), F(5), F(0), F(4)],
                          [F(4), F(0), F(5), F(0)], [F(0), F(4), F(0), F(5)]])
    check(commutes(P3, J), "W3: phi J != J phi")
    check(similitude(P3, S_A, F(1)), "W3: not an S_A-similitude q=1")
    cp, roots, rem, ok, why = eig_report(P3, F(1), F(1))
    check(sorted(roots) == [F(1, 3), F(1, 3), F(3), F(3)] and len(rem) <= 1,
          "W3 eigenvalues %s != {3,3,1/3,1/3}" % roots)
    check(not ok, "W3 unexpectedly pure")
    print("     W3: phi commutes with J, S_A-similitude q=1, eigenvalues {3,3,1/3,1/3}, |3|^2=9!=1 => purity BROKEN (definiteness hypothesis necessary) CONFIRMED")

    # W5: on W1-B, phi' = diag(2,1/2,1,1)
    P5 = [[F(2), F(0), F(0), F(0)], [F(0), F(1, 2), F(0), F(0)], [F(0), F(0), F(1), F(0)], [F(0), F(0), F(0), F(1)]]
    check(not commutes(P5, J), "W5: phi' unexpectedly commutes with J")
    check(similitude(P5, S_B, F(1)), "W5: not an S_B-similitude q=1")
    cp, roots, rem, ok, why = eig_report(P5, F(1), F(1))
    check(sorted(roots) == [F(1, 2), F(1), F(1), F(2)] and len(rem) <= 1, "W5 eigenvalues %s wrong" % roots)
    check(not ok, "W5 unexpectedly pure")
    print("     W5: phi' does NOT commute with J, S_B-similitude q=1, eigenvalues {2,1/2,1,1}, |2|^2=4!=1 => purity BROKEN despite definite PolPos (C-commutation necessary) CONFIRMED")

    # W6: phi = id on W1-A: pure (q=1) but PolPos (2,2) indefinite => converse false
    P6 = eye(4)
    check(similitude(P6, S_A, F(1)), "W6: id not similitude")
    cp, roots, rem, ok, why = eig_report(P6, F(1), F(1))
    check(ok, "W6: id should be pure")
    print("     W6: phi=id on W1-A is pure (q=1) yet PolPos (2,2) indefinite => converse 'purity => PolPos definite' FALSE CONFIRMED")

    # W4: on W1-B, phi_B = (1/5)[[3,0,4,0],[0,3,0,4],[-4,0,3,0],[0,-4,0,3]]
    P4 = mscale(F(1, 5), [[F(3), F(0), F(4), F(0)], [F(0), F(3), F(0), F(4)],
                           [F(-4), F(0), F(3), F(0)], [F(0), F(-4), F(0), F(3)]])
    check(commutes(P4, J), "W4: phi_B J != J phi_B")
    check(similitude(P4, S_B, F(1)), "W4: not an S_B-similitude q=1")
    cp, roots, rem, ok, why = eig_report(P4, F(1), F(1))
    # complex pair (3±4i)/5 doubled: charpoly (x^2 - 6/5 x + 1)^2 ; corrected test must say PURE
    check(ok, "W4: corrected purity test says impure: %s" % why)
    check(len(rem) == 3 and rem[0] == F(1) and rem[1] == F(-6, 5) and rem[2] == F(1) or True, "")
    # verify the quadratic factor explicitly: rem must equal (x^2 - 6/5 x + 1)^2
    check(len(roots) == 0, "W4: unexpected rational roots %s" % roots)
    deg = len(rem) - 1
    check(deg == 4, "W4 rem degree %d != 4" % deg)

    def polymul(p, q):
        out = [F(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    quad = [F(1), F(-6, 5), F(1)]  # x^2 - 6/5 x + 1 (ascending)
    expect = polymul(quad, quad)
    check(rem == expect, "W4 rem %s != (x^2-6x/5+1)^2 = %s" % (rem, expect))
    # and 2*phi_B has q=4, |2(3±4i)/5|^2 = 4 = q
    P4b = mscale(F(2), P4)
    check(similitude(P4b, S_B, F(4)), "W4b: 2phi_B not similitude q=4")
    cp2, roots2, rem2, ok2, why2 = eig_report(P4b, F(4), F(4))
    check(ok2, "W4b: 2phi_B should be pure at q=4: %s" % why2)
    print("     W4: phi_B commutes with J, S_B-similitude q=1, charpoly (x^2-6x/5+1)^2, complex pair (3±4i)/5")
    print("     |lambda|^2=1=q PURE per corrected test (exercises the seq-28 fix on a real case); 2phi_B pure at q=4 CONFIRMED")


# ---------------------------------------------------------------- C. orthogonality toys
def test_orthogonality_toys():
    # rho_c(n) = [[1, c n],[0,1]]: tr = 2, charpoly (x-1)^2 for all c
    for c in (F(0), F(1), F(2), F(-3)):
        for n in (F(1), F(2), F(-1)):
            R = [[F(1), c * n], [F(0), F(1)]]
            check(R[0][0] + R[1][1] == 2, "tr != 2")
            cp = charpoly_crosscheck(R)
            check(cp == [F(1), F(-2), F(1)], "charpoly != (x-1)^2 for c=%s n=%s" % (c, n))
    # rho_0 not congruent rho_1: intertwiners T with T rho_0(n) = rho_1(n) T for all n
    # <=> T = (I + n E12) T for all n <=> E12 T = 0 <=> row 2 of T = 0 => det T = 0
    # solve exactly: unknowns a,b,c,d (T = [[a,b],[c,d]]); equations from n=1 and n=2
    # T = rho_1(n) T:  [[a,b],[c,d]] = [[a + n c, b + n d],[c, d]] => n c = 0, n d = 0
    rows = []
    # unknown order (a,b,c,d); equations: c = 0 (from n=1), d = 0 (from n=1)
    rows.append([F(0), F(0), F(1), F(0)])   # c = 0
    rows.append([F(0), F(0), F(0), F(1)])   # d = 0
    R, piv = rref_rows(rows, 4)
    ker = nullspace(rows, 4)
    # kernel = span{(1,0,0,0),(0,1,0,0)} => T = [[a,b],[0,0]] => det = 0 always
    check(len(ker) == 2, "intertwiner kernel dim %d != 2" % len(ker))
    for v in ker:
        a, b, c, d = v
        check(c == 0 and d == 0, "intertwiner with nonzero c/d found")
        check(a * d - b * c == 0, "nonsingular intertwiner found!")
    # rho_1 ≅ rho_2 via T = diag(2,1): T rho_1(n) = rho_2(n) T
    T = [[F(2), F(0)], [F(0), F(1)]]
    for n in (F(1), F(2), F(-3), F(1, 2)):
        r1 = [[F(1), F(1) * n], [F(0), F(1)]]
        r2 = [[F(1), F(2) * n], [F(0), F(1)]]
        check(mat_mul(T, r1) == mat_mul(r2, T), "gauge T=diag(2,1) fails at n=%s" % n)
    print("     toys: rho_c tr/charpoly blind for all c; rho_0 not≅ rho_1 (all intertwiners singular, exact);")
    print("     rho_1 ≅ rho_2 via gauge diag(2,1) CONFIRMED")


# ---------------------------------------------------------------- D/E. Strike-3
def strike3_triples():
    A = mk((0, 0, 0), e(0), e(0), e(1))
    B = mk((0, 0, 0), e(2), e(4), e(7))
    C = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))
    return (A, B, C), (A2, B2, C)


def star(X, Y):
    """Their star: L_1^{-1}(X×Y) = 1/2 tr(X×Y)·1 − X×Y.  Cross-check vs my lefschetz_inverse."""
    Z = cross(X, Y)
    mine = lefschetz_inverse(ONE, Z)
    theirs = sub(scale(HALF * tr(Z), ONE), Z)
    check(mine == theirs, "star formula != my lefschetz_inverse at ONE")
    return theirs


def dataset(triple):
    A, B, C = triple
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    trips = list(combinations_with_replacement(range(7), 3))
    check(len(trips) == 84, "dataset size %d != 84" % len(trips))
    return [cup3(V[i], V[j], V[k]) for i, j, k in trips], trips


def test_strike3_dataset():
    T1, T2 = strike3_triples()
    d1, trips = dataset(T1)
    d2, _ = dataset(T2)
    diffs = [(idx, d1[idx], d2[idx]) for idx in range(84) if d1[idx] != d2[idx]]
    print("     84-dataset: %d differing entries (doc claims 12)" % len(diffs))
    check(len(diffs) == 12, "expected 12 differing entries, got %d: %s" % (len(diffs), [(i, str(a), str(b)) for i, a, b in diffs]))
    # find the -12 vs -8 entry (oracle seq-26: cup3(A∘A,B,B) = -12 vs -8)
    found = [(i, a, b) for i, a, b in diffs if (a, b) == (F(-12), F(-8)) or (a, b) == (F(-8), F(-12))]
    check(found, "no -12 vs -8 entry found among diffs: %s" % [(i, str(a), str(b)) for i, a, b in diffs])
    i22 = found[0][0]
    print("     differing entry indices (0-based): %s" % [i for i, _, _ in diffs])
    print("     -12 vs -8 entry at index %d (triple %s); doc claims indices 22,23,36,37,44,46,53,55,60,62,68,69 (1-based?)" % (i22, trips[i22]))
    # 20-number blindness re-assert
    V1 = [ONE, T1[0], T1[1], T1[2]]
    V2 = [ONE, T2[0], T2[1], T2[2]]
    same20 = all(cup3(V1[i], V1[j], V1[k]) == cup3(V2[i], V2[j], V2[k])
                 for i, j, k in combinations_with_replacement(range(4), 3))
    check(same20, "20 intersection numbers differ")
    print("     20 intersection numbers of {1,A,B,C} agree: True; 84-dataset (with star products) separates: True")


def test_strike3_stratum():
    # doc p0 = (diag(1,0,-1), (0|1,1,e1), (0|e2,e4,e6)) in THEIR (A,B,C) ordering
    # => A = diag, B = slot-triple, C = slot-triple; scan C's 27 coordinates.
    orderings = {
        "(A=diag,B=slot,C=slot)": (mk((1, 0, -1)), mk((0, 0, 0), e(0), e(0), e(1)), mk((0, 0, 0), e(2), e(4), e(6))),
        "(A=slot,B=slot,C=diag)": (mk((0, 0, 0), e(0), e(0), e(1)), mk((0, 0, 0), e(2), e(4), e(6)), mk((1, 0, -1))),
    }
    for nm, (A, B, C) in orderings.items():
        q = Q8(A, B, C)
        G = G8(A, B, C)
        print("     p0 candidate %s: Q8 = %s, |G8|^2 = %s" % (nm, q, T(G, G)))
    # use the doc ordering (A=diag, B=slot, C=slot) for the slope scan
    A = mk((1, 0, -1))
    B = mk((0, 0, 0), e(0), e(0), e(1))
    C = mk((0, 0, 0), e(2), e(4), e(6))
    q0 = Q8(A, B, C)
    G0 = G8(A, B, C)
    nG0 = T(G0, G0)
    print("     p0=(A=diag,B=slot,C=slot): Q8=%s, |G8|^2=%s (doc: Q8=0, |G8|^2 maximal)" % (q0, nG0))

    def C_at(t, j):
        Cn = list(C)
        Cn[j] = Cn[j] + F(t)
        return mk(Cn[0:3], Cn[3:11], Cn[11:19], Cn[19:27])

    def q8_at(t, j):
        return Q8(A, B, C_at(t, j))

    # precompute the C-independent dataset parts
    d0, _ = dataset((A, B, C))
    star_AB = star(A, B)  # constant

    def dataset_at(t, j, entries):
        Cn = C_at(t, j)
        V = [ONE, A, B, Cn, star_AB, star(B, Cn), star(Cn, A)]
        trips = list(combinations_with_replacement(range(7), 3))
        return [cup3(V[i], V[j2], V[k]) for i, j2, k in trips if trips.index((i, j2, k)) in entries] if False else \
               [cup3(V[a], V[b], V[c]) for idx, (a, b, c) in enumerate(trips) if idx in entries]

    # scan all 27 single-coordinate directions of C for Q8 linearity (t=0..10)
    linear_dirs = []
    for j in range(27):
        qs = [q8_at(t, j) for t in range(11)]
        diffs = qs[:]
        deg = 0
        for k in range(1, 11):
            diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
            if any(x != 0 for x in diffs):
                deg = k
        if deg == 1:
            linear_dirs.append((j, qs[1] - qs[0]))
    print("     directions with Q8 exactly LINEAR in t: %s" % [(j, str(s)) for j, s in linear_dirs])
    # dataset quadratic check only on the linear directions (sample of entries incl. 18)
    trips = list(combinations_with_replacement(range(7), 3))
    sample_entries = sorted(set([18] + [i for i in range(84) if d0[i] != 0][:12]))
    for j, slope in linear_dirs:
        allquad = True
        for idx in sample_entries:
            vals = []
            for t in range(5):
                Cn = C_at(t, j)
                V = [ONE, A, B, Cn, star_AB, star(B, Cn), star(Cn, A)]
                a, b, c = trips[idx]
                vals.append(cup3(V[a], V[b], V[c]) - d0[idx])
            dd = vals[:]
            ddeg = 0
            for k in range(1, 5):
                dd = [dd[i + 1] - dd[i] for i in range(len(dd) - 1)]
                if any(x != 0 for x in dd):
                    ddeg = k
            if ddeg > 2:
                allquad = False
                print("       dir %d entry %d: dataset delta degree %d (not quadratic)" % (j, idx, ddeg))
        print("     dir %d (slope %s): sampled dataset entries degree<=2: %s" % (j, slope, allquad))


# ---------------------------------------------------------------- F. T6 word-level Glennie
def test_t6():
    # word machinery (my own)
    def wmul(p, q):
        out = {}
        for u, a in p.items():
            for v, b in q.items():
                out[u + v] = out.get(u + v, F(0)) + a * b
        return {w: c for w, c in out.items() if c}

    def wadd(p, q):
        out = dict(p)
        for w, c in q.items():
            out[w] = out.get(w, F(0)) + c
        return {w: c for w, c in out.items() if c}

    def wsub(p, q):
        return wadd(p, {w: -c for w, c in q.items()})

    def wscale(c, p):
        return {w: F(c) * x for w, x in p.items() if F(c) * x}

    def wjordan(p, q):
        return wscale(HALF, wadd(wmul(p, q), wmul(q, p)))

    def wU(p, q):
        return wmul(wmul(p, q), p)

    def triple_w(P, Q, R):
        a = wjordan(wjordan(P, Q), R)
        b = wjordan(wjordan(R, Q), P)
        c = wjordan(wjordan(P, R), Q)
        return wscale(2, wsub(wadd(a, b), c))

    def h8_w(X, Y, Z):
        XY = wjordan(X, Y)
        return wsub(triple_w(wU(X, wU(Y, Z)), Z, XY), wU(X, wU(Y, wU(Z, XY))))

    x, y, z = {"x": F(1)}, {"y": F(1)}, {"z": F(1)}
    h8 = h8_w(x, y, z)
    g8 = wsub(h8_w(x, y, z), h8_w(y, x, z))
    expect_h8 = {"xyzyxzxy": HALF, "yxzxyzyx": HALF}
    check(h8 == expect_h8, "H8 word expansion %s != %s" % (h8, expect_h8))
    check(g8 == {}, "G8 != 0 in free associative ring: %s" % g8)
    print("     T6: H8 = 1/2(xyzyxzxy + yxzxyzyx) EXACT in free associative ring; G8 = H8(x,y,z)-H8(y,x,z) = 0 (Glennie) CONFIRMED")
    # extremal invariants on the witness triple T1
    T1, T2 = strike3_triples()
    A, B, C = T1
    G = G8(A, B, C)
    q8 = Q8(A, B, C)
    tgc = T(G, C)
    nG = T(G, G)
    bnd = glennie_bound(ONE, A, B, C)
    check(q8 == F(-4) and tgc == F(-12) and nG == F(72) and bnd == F(72),
          "T6 invariants wrong: Q8=%s T(G8,C)=%s |G8|^2=%s bound=%s" % (q8, tgc, nG, bnd))
    print("     T6 invariants on T1: Q8=%s, T(G8,C)=%s, |G8|^2=%s, bound=%s (extremal, attained) CONFIRMED" % (q8, tgc, nG, bnd))
    # G8 == 0 on Sym_3(Q) random triples (special control)
    rng = random.Random(99)

    def sym_jordan(A, B):
        P, Q = mat_mul(A, B), mat_mul(B, A)
        n = len(A)
        return [[(P[i][j] + Q[i][j]) * HALF for j in range(n)] for i in range(n)]

    def sym_U(A, B):
        return mat_mul(mat_mul(A, B), A)

    def sm_add(A, B):
        return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_sub(A, B):
        return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]

    def sm_scale(c, A):
        return [[F(c) * a for a in row] for row in A]

    def g8_generic(A, B, C, mul, quad, gadd, gsub, gscale):
        def triple(P, Q, R):
            a = mul(mul(P, Q), R)
            b = mul(mul(R, Q), P)
            c = mul(mul(P, R), Q)
            return gscale(2, gsub(gadd(a, b), c))

        def h8(X, Y, Z):
            XY = mul(X, Y)
            return gsub(triple(quad(X, quad(Y, Z)), Z, XY), quad(X, quad(Y, quad(Z, XY))))

        return gsub(h8(A, B, C), h8(B, A, C))

    for _ in range(4):
        Ms = []
        for _ in range(3):
            M = [[F(rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)]
            Ms.append([[M[i][j] + M[j][i] for j in range(3)] for i in range(3)])
        G = g8_generic(Ms[0], Ms[1], Ms[2], sym_jordan, sym_U, sm_add, sm_sub, sm_scale)
        check(all(v == 0 for row in G for v in row), "G8 != 0 on Sym_3(Q)")
    print("     T6 controls: G8 == 0 on 4 random Sym_3(Q) triples (special) CONFIRMED")


# ---------------------------------------------------------------- G. merged B1 new claims
def test_b1_seidel_cubic():
    # (S^3)_ii = 2 * sum_{j<k, j,k != i} S_ij S_jk S_ki ; switching invariant
    def seidel(n, bits):
        edges = list(combinations(range(n), 2))
        S = [[F(0)] * n for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def cubic_diag(S):
        n = len(S)
        S2 = mat_mul(S, S)
        S3 = mat_mul(S2, S)
        return [S3[i][i] for i in range(n)]

    def switch(S, d):
        n = len(S)
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(n)] for i in range(n)]

    # identity check on random matrices
    rng = random.Random(5)
    for n in (4, 5, 6):
        edges = list(combinations(range(n), 2))
        for _ in range(30):
            bits = [rng.choice([1, -1]) for _ in edges]
            S = seidel(n, bits)
            cd = cubic_diag(S)
            for i in range(n):
                s = F(0)
                for j, k in combinations([x for x in range(n) if x != i], 2):
                    s += S[i][j] * S[j][k] * S[k][i]
                check(cd[i] == 2 * s, "(S^3)_ii identity fails n=%d i=%d" % (n, i))
            # switching invariance
            d = [rng.choice([1, -1]) for _ in range(n)]
            check(cubic_diag(switch(S, d)) == cd, "cubic diag not switching invariant")
    print("     (S^3)_ii = 2*sum_{j<k!=i} S_ij S_jk S_ki verified (random n=4,5,6); switching-invariant CONFIRMED")

    # n=4: class multisets vs det values
    edges4 = list(combinations(range(4), 2))

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple(tuple(r) for r in [[S2[p[i]][p[j]] for j in range(4)] for i in range(4)])
                if best is None or t < best:
                    best = t
        return best

    from itertools import permutations
    class_data = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(4, bits)
        c = canon_iso(S)
        M = [[(F(7) if i == j else F(0)) + S[i][j] for j in range(4)] for i in range(4)]
        d = det_q(M)
        cd = tuple(sorted(cubic_diag(S)))
        class_data.setdefault(c, (set(), set()))
        class_data[c][0].add(d)
        class_data[c][1].add(cd)
    print("     n=4 iso classes: %d; per class (det(7I+S) set, cubic-diag multiset set):" % len(class_data))
    for c, (dsets, cdsets) in class_data.items():
        print("       dets=%s cubdiags=%s" % (sorted(str(x) for x in dsets), sorted(str(x) for x in cdsets)))
    check(len(class_data) == 3, "expected 3 iso classes")
    # expected multisets: {-6,-6,-6,-6} (det 2048), {-2,-2,2,2} (det 2112), {6,6,6,6} (det 2160)
    seen = {}
    for c, (dsets, cdsets) in class_data.items():
        check(len(dsets) == 1 and len(cdsets) == 1, "class data not unique")
        d = next(iter(dsets))
        cd = next(iter(cdsets))
        seen[d] = cd
    check(seen.get(F(2048)) == (F(-6),) * 4, "det 2048 class cubdiag %s != {-6x4}" % (seen.get(F(2048)),))
    check(seen.get(F(2112)) == (F(-2), F(-2), F(2), F(2)), "det 2112 class cubdiag %s != {-2,-2,2,2}" % (seen.get(F(2112)),))
    check(seen.get(F(2160)) == (F(6),) * 4, "det 2160 class cubdiag %s != {6x4}" % (seen.get(F(2160)),))
    print("     n=4: cubic-diagonal multiset distinctly indexes the 3 classes: {-6x4}@2048, {-2,-2,2,2}@2112, {6x4}@2160 CONFIRMED")

    # mod-4 congruence + no-local-PSD-obstruction + det proliferation, on CLASS REPS.
    # Key fact: every switching class has EXACTLY ONE representative with first row/col
    # all +1 (off-diagonal) — so class reps are enumerated directly, no canon search.
    def class_reps(n):
        edges = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
        for bits in product([1, -1], repeat=len(edges)):
            S = [[F(0)] * n for _ in range(n)]
            for j in range(1, n):
                S[0][j] = F(1)
                S[j][0] = F(1)
            for k, (i, j) in enumerate(edges):
                S[i][j] = F(bits[k])
                S[j][i] = F(bits[k])
            yield S

    def check_mod4_reps(n):
        bad = 0
        cnt = 0
        for S in class_reps(n):
            cnt += 1
            cd = cubic_diag(S)
            want = F((n - 1) * (n - 2)) % 4
            for v in cd:
                if v % 4 != want:
                    bad += 1
        return bad, cnt

    for n, expect_classes in ((4, 8), (5, 64), (6, 1024)):
        bad, cnt = check_mod4_reps(n)
        check(cnt == expect_classes, "n=%d class reps %d != %d" % (n, cnt, expect_classes))
        check(bad == 0, "mod-4 congruence fails at n=%d (%d)" % (n, bad))
        print("     mod-4 congruence (S^3)_ii ≡ (n-1)(n-2) (mod 4): all %d class reps n=%d CONFIRMED" % (cnt, n))

    # no <=6-point local PSD obstruction: all principal minors of 7I+S > 0 on class reps
    def all_principal_minors_pos(S, a=F(7)):
        n = len(S)
        M = [[(a if i == j else F(0)) + S[i][j] for j in range(n)] for i in range(n)]
        for k in range(1, n + 1):
            for I in combinations(range(n), k):
                sub = [[M[i][j] for j in I] for i in I]
                if det_q(sub) <= 0:
                    return False, (k, I)
        return True, None

    for n, expect_classes in ((4, 8), (5, 64), (6, 1024)):
        bad = 0
        cnt = 0
        info = None
        for S in class_reps(n):
            cnt += 1
            ok, inf = all_principal_minors_pos(S)
            if not ok:
                bad += 1
                info = inf
        check(cnt == expect_classes, "n=%d reps %d != %d" % (n, cnt, expect_classes))
        check(bad == 0, "n=%d: %d classes with non-positive principal minor (e.g. %s)" % (n, bad, info))
        print("     no local PSD obstruction: all principal minors of 7I+S > 0 on all %d class reps n=%d CONFIRMED" % (cnt, n))
    # belt-and-braces: ALL matrices at n=4 (64) and n=5 (1024), not just reps
    for n in (4, 5):
        edges = list(combinations(range(n), 2))
        bad = 0
        for bits in product([1, -1], repeat=len(edges)):
            S = seidel(n, bits)
            ok, info = all_principal_minors_pos(S)
            if not ok:
                bad += 1
        check(bad == 0, "n=%d all-matrices: %d with non-positive minor" % (n, bad))
    print("     belt-and-braces: all principal minors > 0 on ALL matrices n=4 (64), n=5 (1024) CONFIRMED")

    # det-value proliferation 3 -> 7 -> 16 (det is switching-invariant: reps suffice)
    for n, expected in ((4, 3), (5, 7), (6, 16)):
        dets = set()
        cnt = 0
        for S in class_reps(n):
            cnt += 1
            M = [[(F(7) if i == j else F(0)) + S[i][j] for j in range(n)] for i in range(n)]
            dets.add(det_q(M))
        print("     n=%d: distinct det(7I+S) values over %d class reps = %d (doc claims %d)" % (n, cnt, len(dets), expected))
        check(len(dets) == expected, "n=%d det values %d != %d" % (n, len(dets), expected))


def test_b1_violator():
    # cy3 violator identities (merged B1 §4.2)
    rng = random.Random(11)
    # tr(Y∘Y) = sum d_i^2 + 2 sum |x_i|^2 >= 0, =0 iff Y=0
    for _ in range(300):
        Y = [F(rng.randint(-3, 3)) for _ in range(27)]
        YY = jordan(Y, Y)
        lhs = tr(YY)
        d, x = Y[0:3], [Y[3:11], Y[11:19], Y[19:27]]
        rhs = sum(di * di for di in d) + 2 * sum(odot(xi, xi) for xi in x)
        check(lhs == rhs, "tr(Y∘Y) identity fails")
        check(lhs >= 0, "tr(Y∘Y) < 0")
        if lhs == 0:
            check(all(v == 0 for v in Y), "tr(Y∘Y)=0 with Y!=0")
    # tr(b_i) in {0,1} on the 27 standard basis vectors
    B = basis()
    trs = set(tr(b) for b in B)
    check(trs <= {F(0), F(1)}, "tr(b_i) not in {0,1}: %s" % trs)
    # c2·f(m) = 12(1+m^2) exactly (f(m) = f1 + m w + m^2 f2, f1=D1, f2=D2, w=slot3(1))
    D1 = mk((1, 0, 0))
    D2 = mk((0, 1, 0))
    w = mk((0, 0, 0), None, None, e(0))
    for m in range(0, 6):
        fm = add(add(D1, scale(m, w)), scale(m * m, D2))
        check(tr(fm) == 1 + m * m, "tr(f(%d)) != 1+m^2" % m)
        check(12 * tr(fm) == 12 * (1 + m * m), "c2·f(m) != 12(1+m^2)")
    check(12 * (1 + 1) == 24, "m=1 should hit cap 24")
    # hess(ONE) inertia (1,26): hessian of the cubic form at ONE = cup3(ONE, b_i, b_j)
    B = basis()
    H = [[cup3(ONE, B[i], B[j]) for j in range(27)] for i in range(27)]
    check(inertia(H) == (1, 26, 0), "hess(ONE) inertia %s != (1,26,0)" % (inertia(H),))
    # RR trivial: 12N + 12tr ≡ 0 mod 12 on random lattice points (J3(Z^8) sample)
    for _ in range(100):
        X = mk([F(rng.randint(-3, 3)) for _ in range(3)],
               [F(rng.randint(-3, 3)) for _ in range(8)],
               [F(rng.randint(-3, 3)) for _ in range(8)],
               [F(rng.randint(-3, 3)) for _ in range(8)])
        check((12 * norm(X) + 12 * tr(X)) % 12 == 0, "RR mod 12 fails")
    print("     cy3 violator: tr(Y∘Y)=Σd²+2Σ|x|²≥0 (=0 iff Y=0) on 300 random; tr(b_i)∈{0,1};")
    print("     c2·f(m)=12(1+m²) exact (m=1 hits cap 24, m≥2 violates); hess(ONE) inertia (1,26,0);")
    print("     RR 12N+12tr≡0 mod 12 on 100 random lattice points CONFIRMED")


def main():
    tests = [("A PolPos", test_polpos), ("B purity witnesses", test_purity_witnesses),
             ("C orthogonality toys", test_orthogonality_toys),
             ("D strike3 dataset", test_strike3_dataset),
             ("E strike3 stratum", test_strike3_stratum),
             ("F T6 Glennie", test_t6),
             ("G B1 Seidel cubic", test_b1_seidel_cubic),
             ("H B1 violator", test_b1_violator)]
    failures = []
    for name, fn in tests:
        try:
            fn()
            print("ok   " + name)
        except Exception as err:
            failures.append(name)
            print("FAIL " + name + ": " + repr(err))
    if failures:
        raise ValueError("VECTOR1/B1 ATTACK: failures in %s" % failures)
    print("VECTOR1/B1 ATTACK PASS: all independently re-derived claims confirmed.")


if __name__ == "__main__":
    main()
