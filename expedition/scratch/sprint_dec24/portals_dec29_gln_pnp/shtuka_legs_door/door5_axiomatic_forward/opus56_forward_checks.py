"""Exact checks for OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md (LPI-425).

Run:  uv run --no-project --with sympy python -I opus56_forward_checks.py
All arithmetic is exact (sympy Rationals / symbols). Seeded; deterministic.

C1  pos() exactly as Results/Clauses/Shtukas/Defs.lean:60-68; pos(P,Q)=0^n <-> P=Q;
    pos(0,P)=weights(P); GL_n-invariance of pos under JetFiltration.comp.
C2  Classification Thm 4.1, "if" direction: every band function built from a chain
    0=P_0,...,P_m=0 with pos(P_{i-1},P_i)=l_i satisfies ShtukaCondition.modification
    at all probe points; extra non-leg jumps are detected (the "only if" direction is a proof).
C3  Degree formula rk T = -sum_i deg(l_i) log a_i  (exact coefficient comparison).
C4  Labelled-excursion criterion holds for random NON-split chains.
C5  Continuous moduli: n=2, m=5, cross-ratio is a GL_2 invariant of solutions.
C6  left_const is load-bearing: Q-coset counterexample (exact, with sqrt(2)).
C7  Trace-form radical = Jacobson radical; Kummer and Selmer image algebras are not Frobenius
    (det of every form lambda(xy) vanishes identically); semisimple control cases nondegenerate.
C10 Orders Z_l<E11,E22,l^-k E12> are rings for all k (no maximal order in the Kummer algebra).
C8  Model 1 (Bruhat-Tits): M_n(Z) is trace-unimodular, Iwahori order has disc -l^2;
    invariant forms: dim 1 for irreducible S_3 rep, dim 2 for triv+sign (Schur).
C9  HN / R-filtration encoding into ShtukaCondition with rk = deg - n log b.
"""
import random
from fractions import Fraction as Fr
from itertools import permutations, product

import sympy as sp

random.seed(20261229)
OK = []


def ok(name, cond, info=""):
    if not cond:
        raise SystemExit(f"FAIL {name} {info}")
    OK.append(name)


# ---------- linear algebra over Q on row spaces ----------
def rowspace(rows, n):
    if not rows:
        return sp.zeros(0, n)
    M = sp.Matrix(rows).rref()[0]
    r = M.rank()
    return M[:r, :]


def dim(S):
    return S.rows


def add(S, T, n):
    rows = [list(S.row(i)) for i in range(S.rows)] + [list(T.row(i)) for i in range(T.rows)]
    return rowspace(rows, n)


def dim_meet(S, T, n):
    return dim(S) + dim(T) - dim(add(S, T, n))


# a jet filtration = list W[0..N] of row spaces, W[0]=everything, W[N]=0
def jet(weights, basis):
    n = len(weights)
    top = max(weights) if weights else 0
    return tuple(rowspace([basis[k] for k in range(n) if weights[k] >= j], n) for j in range(top + 2))


def rand_basis(n):
    while True:
        B = [[random.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        if sp.Matrix(B).det() != 0:
            return B


def rand_jet(n, maxw=3):
    return jet([random.randint(0, maxw) for _ in range(n)], rand_basis(n))


def zero_jet(n):
    return jet([0] * n, [[int(i == j) for j in range(n)] for i in range(n)])


def W(A, j, n):
    return A[j] if j < len(A) else sp.zeros(0, n)


def key(A, n):
    # canonical form for equality testing
    L = max(len(A), 1)
    out = []
    for j in range(L + 1):
        S = W(A, j, n)
        out.append(tuple(S) if S.rows else ())
        if not S.rows:
            break
    return tuple(out)


def pos(A, B, n):
    """Defs.lean:60-68 verbatim: m_ij = d_ij - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}; multiplicity of j-i."""
    N = max(len(A), len(B)) + 1
    d = [[dim_meet(W(A, i, n), W(B, j, n), n) for j in range(N + 1)] for i in range(N + 1)]
    out = []
    for i in range(N):
        for j in range(N):
            m = d[i][j] - d[i + 1][j] - d[i][j + 1] + d[i + 1][j + 1]
            assert m >= 0, "negative m_ij (toNat would truncate)"
            out += [j - i] * m
    return tuple(sorted(out))


def weights(A, n):
    return tuple(sorted(j for j in range(1, len(A)) for _ in range(dim(W(A, j, n)) - dim(W(A, j + 1, n)))) + [0] * 0)


def cdeg(A, n):  # JetFiltration.c = sum_{j>=1} dim W j
    return sum(dim(W(A, j, n)) for j in range(1, len(A)))


def comp(A, G, n):  # (A.W j).map gamma.dualMap : form r |-> r*G
    Gm = sp.Matrix(G)
    return tuple(rowspace([list(sp.Matrix([list(S.row(i))]) * Gm) for i in range(S.rows)], n) for S in A)


# ---------- C1 ----------
for n in (1, 2, 3, 4):
    Z = zero_jet(n)
    for _ in range(25):
        P, Q = rand_jet(n), rand_jet(n)
        pPQ = pos(P, Q, n)
        ok("C1.size", len(pPQ) == n)
        ok("C1.diag", (pPQ == (0,) * n) == (key(P, n) == key(Q, n)), (pPQ,))
        ok("C1.self", pos(P, P, n) == (0,) * n)
        wP = tuple(sorted(j for j in range(1, len(P)) for _ in range(dim(W(P, j, n)) - dim(W(P, j + 1, n)))))
        wP = tuple(sorted(wP + (0,) * (n - len(wP))))
        ok("C1.from0", pos(Z, P, n) == wP)
        ok("C1.to0", pos(P, Z, n) == tuple(sorted(-x for x in wP)))
        ok("C1.moment", sum(pPQ) == cdeg(Q, n) - cdeg(P, n))
        G = rand_basis(n)
        ok("C1.GLinv", pos(comp(P, G, n), comp(Q, G, n), n) == pPQ)


# ---------- band functions ----------
def band_eval(P, a, mu):
    return P[sum(1 for x in a if x < mu)]


def check_modification(P, a, l, n, ts):
    """Defs.lean:230-232 at probe points, eps chosen so windows are disjoint."""
    probes = set()
    for t in ts:
        for x in a:
            for y in (x, x * t, (x + x * t) / 2, x * (1 + (t - 1) / 7), x / t, x * t * Fr(1001, 1000)):
                probes.add(y)
        for x, y in zip([Fr(0)] + a, a + [a[-1] * 3]):
            probes.add((x + y) / 2)
            probes.add(y * Fr(999, 1000))
    for t in ts:
        for mu in probes:
            hit = [i for i, x in enumerate(a) if x < mu <= t * x]
            L, R = band_eval(P, a, mu / t), band_eval(P, a, mu)
            if hit:
                if pos(L, R, n) != l[hit[0]]:
                    return False
            elif key(L, n) != key(R, n):
                return False
    return True


def rand_chain(n, m):
    Z = zero_jet(n)
    while True:
        P = [Z] + [rand_jet(n, 2) for _ in range(m - 1)] + [Z]
        if all(key(P[i], n) != key(P[i + 1], n) for i in range(m)):
            return P


# ---------- C2, C3, C4 ----------
def walk_exists(types, n):
    states = {(0,) * n}
    for lt in types:
        nxt = set()
        for w in states:
            for v in set(permutations(lt)):
                q = tuple(x + y for x, y in zip(w, v))
                if min(q) >= 0:
                    nxt.add(q)
        states = nxt
    return (0,) * n in states


for n, m in [(1, 2), (1, 4), (2, 2), (2, 3), (2, 5), (3, 3), (3, 4)]:
    for _ in range(6):
        P = rand_chain(n, m)
        a = sorted(set(Fr(random.randint(1, 60), random.randint(1, 9)) for _ in range(m)))
        while len(a) < m:
            a = sorted(set(a + [Fr(random.randint(1, 60), 7)]))
        a = a[:m]
        l = [pos(P[i], P[i + 1], n) for i in range(m)]
        ok("C2.type_ne", all(x != (0,) * n for x in l))
        epsmax = min([Fr(1, 2)] + [(y / x - 1) / 2 for x, y in zip(a, a[1:])])
        ts = [1 + epsmax * Fr(k, 11) for k in (1, 5, 10)]
        ok("C2.if", check_modification(P, a, l, n, ts))
        # detection of a spurious jump at a non-leg c inside band 1..m-1 (or 0)
        i = random.randrange(m)
        lo = Fr(0) if i == 0 else a[i - 1]
        c = (lo + a[i]) / 2 if i > 0 else a[0] / 2
        Q = rand_jet(n, 2)
        if key(Q, n) != key(P[i], n):
            P2 = P[:i] + [Q] + P[i:]
            a2 = a[:i] + [c] + a[i:]
            l2 = l[:i] + [pos(P[i], Q, n)] + l[i:]  # declared legs a only, but T has extra jump
            # T has jump at c; test against legs a (without c): clause (A) must fail near c
            bad = False
            for t in ts:
                mu = c * (1 + (t - 1) / 3)
                if not any(x < mu <= t * x for x in a):
                    if key(band_eval(P2, a2, mu / t), n) != key(band_eval(P2, a2, mu), n):
                        bad = True
            ok("C2.only_if_detects_extra_jump", bad)
        # C3 degree formula: coefficients of log a_i
        coef = [0] * m
        for k in range(1, m):
            coef[k] += cdeg(P[k], n)      # + c(P_k) log a_{k+1} -> index k (0-based a[k])
            coef[k - 1] -= cdeg(P[k], n)  # - c(P_k) log a_k
        ok("C3.rk", coef == [-sum(x) for x in l], (coef, l))
        ok("C3.deg0", sum(sum(x) for x in l) == 0)
        ok("C4.walk", walk_exists(l, n))

# ---------- C5 cross-ratio moduli ----------
def line(x, y):
    return jet([1, 0], [[x, y], [-y, x] if (x, y) != (0, 0) else [1, 0]])


def cr(pts):
    d = lambda p, q: p[0] * q[1] - p[1] * q[0]
    (p1, p2, p3, p4) = pts
    return Fr(d(p1, p3) * d(p2, p4), d(p1, p4) * d(p2, p3))


Z2 = zero_jet(2)
seen = set()
for cval in (2, 3, Fr(1, 2), -1, 5):
    pts = [(1, 0), (0, 1), (1, 1), (1, cval)]
    P = [Z2] + [jet([1, 0], [list(p), [-p[1], p[0]]]) for p in pts] + [Z2]
    l = [pos(P[i], P[i + 1], 2) for i in range(5)]
    ok("C5.types", l == [(0, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 0)], l)
    G = rand_basis(2)
    Gm = sp.Matrix(G)
    img = [tuple(sp.Matrix([list(p)]) * Gm) for p in pts]
    ok("C5.inv", cr(pts) == cr([(int(u), int(v)) for u, v in img]))
    PG = [comp(A, G, 2) for A in P]
    ok("C5.solution_preserved", [pos(PG[i], PG[i + 1], 2) for i in range(5)] == l)
    seen.add(cr(pts))
ok("C5.distinct_orbits", len(seen) == 5)

# ---------- C6 left_const counterexample (n=2, Tcal=Q>0, legs 1<2) ----------
s2 = sp.sqrt(2)
L1 = jet([1, 0], [[1, 0], [0, 1]])
L2 = jet([1, 0], [[0, 1], [1, 0]])


def Tq(mu):
    if 1 < mu <= 2:
        return L1 if sp.nsimplify(mu).is_rational else L2
    return Z2


aq = [sp.Integer(1), sp.Integer(2)]
lq = [(0, 1), (-1, 0)]
good = True
for t in [sp.Rational(101, 100), sp.Rational(11, 10), sp.Rational(5, 4)]:
    for mu in [sp.Rational(1), sp.Rational(21, 20), s2 * sp.Rational(3, 4), s2, sp.Rational(3, 2), s2 * sp.Rational(7, 5),
               sp.Rational(2), s2 * sp.Rational(29, 20), sp.Rational(201, 100), t, 2 * t, s2 * t * sp.Rational(5, 7)]:
        hit = [i for i, x in enumerate(aq) if x < mu <= t * x]
        Lf, Rt = Tq(mu / t), Tq(mu)
        if hit:
            good &= pos(Lf, Rt, 2) == lq[hit[0]]
        else:
            good &= key(Lf, 2) == key(Rt, 2)
ok("C6.modification_holds_without_left_const", good)
ok("C6.not_piecewise_constant", key(Tq(sp.Rational(3, 2)), 2) != key(Tq(s2 * sp.Rational(21, 20)), 2))

# ---------- C7 trace radical / Frobenius forms ----------
def algebra_span(gens, n):
    vec = lambda M: list(M.reshape(1, n * n))
    basis = rowspace([vec(sp.eye(n))] + [vec(g) for g in gens], n * n)
    while True:
        mats = [sp.Matrix(n, n, list(basis.row(i))) for i in range(basis.rows)]
        new = rowspace([list(basis.row(i)) for i in range(basis.rows)] + [vec(x * y) for x in mats for y in mats], n * n)
        if new.rows == basis.rows:
            return mats
        basis = new


def form_det(mats, n, use_trace=False):
    d = len(mats)
    lam = sp.symbols(f"l0:{d}")
    V = sp.Matrix([list(M.reshape(1, n * n)) for M in mats]).T  # columns = basis
    def coords(M):
        sol = V.solve_least_squares(sp.Matrix(list(M.reshape(1, n * n))))
        assert V * sol == sp.Matrix(list(M.reshape(1, n * n)))
        return sol
    G = sp.zeros(d, d)
    for i in range(d):
        for j in range(d):
            P = mats[i] * mats[j]
            G[i, j] = P.trace() if use_trace else sum(c * l for c, l in zip(coords(P), lam))
    return sp.expand(G.det())


rq = lambda: sp.Rational(random.randint(-9, 9), random.randint(1, 5))
kummer = [sp.Matrix([[rq() + 2, rq()], [0, 1]]) for _ in range(4)]
B = algebra_span(kummer, 2)
ok("C7.kummer_dim3", len(B) == 3)
ok("C7.kummer_no_frobenius_form", form_det(B, 2) == 0)
ok("C7.kummer_trace_degenerate", form_det(B, 2, use_trace=True) == 0)
selmer = []
for _ in range(4):
    A = sp.Matrix(2, 2, [random.randint(-4, 4) for _ in range(4)])
    while A.det() == 0:
        A = sp.Matrix(2, 2, [random.randint(-4, 4) for _ in range(4)])
    v = [random.randint(-3, 3) for _ in range(2)]
    selmer.append(sp.Matrix([[A[0, 0], A[0, 1], v[0]], [A[1, 0], A[1, 1], v[1]], [0, 0, 1]]))
Sel = algebra_span(selmer, 3)
ok("C7.selmer_dim7", len(Sel) == 7)
ok("C7.selmer_no_frobenius_form", form_det(Sel, 3) == 0)
# semisimple control: same 2x2 blocks with v=0 -> M_2 x Q, trace form of the 3-dim rep nondegenerate
ss = algebra_span([sp.diag(M[:2, :2], sp.Matrix([[1]])) for M in selmer], 3)
ok("C7.ss_dim5", len(ss) == 5)
ok("C7.ss_trace_nondeg", form_det(ss, 3, use_trace=True) != 0)
# dual numbers {a + bN}: Frobenius (form b) but trace-degenerate
Nm = sp.Matrix([[0, 1], [0, 0]])
dual = [sp.eye(2), Nm]
ok("C7.dualnumbers_frobenius_generic", form_det(dual, 2) != 0)
ok("C7.dualnumbers_trace_degenerate", form_det(dual, 2, use_trace=True) == 0)
# Dieudonne: radical of trace form on B equals strictly upper triangular
Gt = sp.Matrix(3, 3, lambda i, j: (B[i] * B[j]).trace())
rad = Gt.nullspace()
radmats = [sum((c * M for c, M in zip(v, B)), sp.zeros(2, 2)) for v in rad]
ok("C7.radical_is_N", len(radmats) == 1 and radmats[0][1, 0] == 0 and radmats[0][0, 0] == 0
   and radmats[0][1, 1] == 0 and radmats[0][0, 1] != 0)

# ---------- C8 Model 1 ----------
ell = sp.Symbol("ell", positive=True)
E = lambda i, j: sp.Matrix(2, 2, lambda a, b: int((a, b) == (i, j)))
Mn = [E(0, 0), E(0, 1), E(1, 0), E(1, 1)]
ok("C8.Mn_unimodular", abs(sp.Matrix(4, 4, lambda i, j: (Mn[i] * Mn[j]).trace()).det()) == 1)
Iw = [E(0, 0), E(0, 1), ell * E(1, 0), E(1, 1)]
ok("C8.iwahori_disc", sp.simplify(sp.Matrix(4, 4, lambda i, j: (Iw[i] * Iw[j]).trace()).det() + ell**2) == 0)


def invariant_forms(gens):
    h = sp.symbols("h0:3")
    H = sp.Matrix([[h[0], h[1]], [h[1], h[2]]])
    eqs = []
    for g in gens:
        eqs += list(g.T * H * g - H)
    A, _ = sp.linear_eq_to_matrix(eqs, h)
    return 3 - A.rank()


# S_3 on {x in Q^3 : sum x = 0}, basis e1-e2, e2-e3
s12 = sp.Matrix([[-1, 1], [0, 1]])
s23 = sp.Matrix([[1, 0], [1, -1]])
ok("C8.schur_irreducible_dim1", invariant_forms([s12, s23]) == 1)
ok("C8.reducible_triv_sign_dim2", invariant_forms([sp.diag(1, -1)]) == 2)

# ---------- C9 HN / R-filtration encoding ----------
for _ in range(10):
    n = random.randint(2, 4)
    k = random.randint(1, n)
    cuts = sorted(random.sample(range(1, n), k - 1))
    ranks = [b - a for a, b in zip([0] + cuts, cuts + [n])]
    xs = sorted(set(Fr(random.randint(-20, 20), 3) for _ in range(k)))
    if len(xs) < k:
        continue
    basis = rand_basis(n)
    blocks, s = [], 0
    for r in ranks:
        blocks.append(list(range(s, s + r)))
        s += r
    logb = xs[0] - 1
    legs = [logb] + xs  # log-coordinates of legs, increasing
    # band j: (legs[j], legs[j+1]] ; W^1 = span of pieces with x >= mu
    P = [zero_jet(n)]
    for j in range(1, len(legs)):
        alive = [kk for blk, x in zip(blocks, xs) if x >= legs[j] for kk in blk]
        wts = [1 if kk in alive else 0 for kk in range(n)]
        P.append(jet(wts, basis))
    P.append(zero_jet(n))
    P = P[:len(legs) + 1]
    P[-1] = zero_jet(n)
    l = [pos(P[i], P[i + 1], n) for i in range(len(legs))]
    ok("C9.bottom_type", l[0] == (1,) * n)
    ok("C9.drop_types", all(l[j + 1] == tuple(sorted([-1] * r + [0] * (n - r))) for j, r in enumerate(ranks)))
    rk = -sum(sum(t) * x for t, x in zip(l, legs))
    ok("C9.rk_eq_deg", rk == sum(r * x for r, x in zip(ranks, xs)) - n * logb)

# ---------- C10 Model I(orders): orders containing the Kummer order are unbounded ----------
# O_k = Z_l-span{E11, E22, l^-k E12} is a ring for every k (non-semisimple => no maximal order),
for kk in range(0, 6):
    gens = [E(0, 0), E(1, 1), ell**(-kk) * E(0, 1)]
    V = sp.Matrix([[g[0, 0], g[0, 1], g[1, 1]] for g in gens]).T
    closed = True
    for x in gens:
        for y in gens:
            P = x * y
            if P[1, 0] != 0:
                closed = False
                continue
            sol = V.solve(sp.Matrix([P[0, 0], P[0, 1], P[1, 1]]))
            closed &= all(sp.simplify(c) in (0, 1) for c in sol)  # integral structure constants
    ok("C10.kummer_orders_unbounded", closed)

from collections import Counter
print("PASS", len(OK), "checks:", dict(sorted(Counter(n.split('.')[0] for n in OK).items())))
