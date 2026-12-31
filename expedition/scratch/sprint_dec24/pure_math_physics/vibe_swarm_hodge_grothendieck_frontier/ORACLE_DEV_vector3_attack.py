#!/usr/bin/env python3
"""ORACLE DEV: independent adversarial verification of VECTOR3_HR2_TANNAKIAN_LAB.md.

Rebuilds GOOD (P1)^4, W1, W2 from scratch with MY OWN exact-Q toolkit (no reuse of
hr2_tannakian_core / quotient_algebra for the verdicts), re-derives every axiom
verdict including all (W) verdicts with the CORRECTED purity test, cross-checks
their patched poly_pure, enumerates the Seidel classes at a=7, and verifies the
pair-disjointness spectrum. Zero floats, fail-closed.

Run: python3 -I -B ORACLE_DEV_vector3_attack.py
"""
import random
import sys
from fractions import Fraction
from itertools import combinations, product, permutations

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/vibe_swarm_hodge_grothendieck_frontier")
from ORACLE_DEV_exact_primitives import (
    echelon, rank, nullspace, det_q, inertia, check, meet)

F = Fraction


# ---------------------------------------------------------------- my own toolkit
def rref_rows(rows, ncols):
    """Dense RREF over Q. Returns (R, pivots)."""
    M = [[F(x) for x in r[:ncols]] + [F(0)] * (ncols - len(r)) for r in rows]
    M = [r for r in M if any(x != 0 for x in r)]
    pivots = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        t = M[r][c]
        M[r] = [x / t for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], pivots


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def mat_vec(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]


def eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def charpoly_fl(A):
    """My own Faddeev-LeVerrier charpoly (ascending coeffs, monic)."""
    n = len(A)
    coeffs = [F(0)] * (n + 1)
    coeffs[n] = F(1)
    B = eye(n)
    for k in range(1, n + 1):
        AB = mat_mul(A, B)
        tr = sum(AB[i][i] for i in range(n))
        c = -tr / F(k)
        coeffs[n - k] = c
        B = [[AB[i][j] + (c if i == j else F(0)) for j in range(n)] for i in range(n)]
    return coeffs


def charpoly_crosscheck(A):
    """Cross-check charpoly against det(xI - A) at n+1 rational points."""
    n = len(A)
    cp = charpoly_fl(A)
    for x in [F(t) for t in range(-1, n + 2)]:
        M = [[(x if i == j else F(0)) - A[i][j] for j in range(n)] for i in range(n)]
        val = F(0)
        for i, c in enumerate(cp):
            val += c * x ** i
        check(val == det_q(M), "charpoly crosscheck failed at x=%s" % x)
    return cp


def poly_eval(cp, x):
    r = F(0)
    for c in reversed(cp):
        r = r * x + c
    return r


def rational_roots_mine(cp):
    """All rational roots with multiplicity (exact, rational root theorem)."""
    from math import gcd
    cs = [F(c) for c in cp]
    while len(cs) > 1 and cs[-1] == 0:
        cs.pop()
    roots = []
    while len(cs) > 1 and cs[0] == 0:
        roots.append(F(0))
        cs = cs[1:]
    if len(cs) <= 1:
        return roots, cs
    dens = [c.denominator for c in cs if c != 0]
    l = 1
    for d in dens:
        l = l * d // gcd(l, d)
    ints = [int(c * l) for c in cs]
    a0, an = ints[0], ints[-1]

    def divs(x):
        x = abs(x)
        if x == 0:
            return [1]
        out = []
        i = 1
        while i * i <= x:
            if x % i == 0:
                out.append(i)
                if i != x // i:
                    out.append(x // i)
            i += 1
        return out

    cands = set()
    for p in divs(a0):
        for q in divs(an):
            for s in (1, -1):
                cands.add(F(s * p, q))
    for r in sorted(cands):
        while len(cs) > 1 and poly_eval(cs, r) == 0:
            roots.append(r)
            # divide by (x - r)
            n = len(cs) - 1
            q = [F(0)] * n
            acc = cs[n]
            q[n - 1] = acc
            for i in range(n - 1, 0, -1):
                acc = cs[i] + acc * r
                q[i - 1] = acc
            cs = q
            while len(cs) > 1 and cs[-1] == 0:
                cs.pop()
    return roots, cs


def pstrip(p):
    p = [F(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def pdivmod(a, b):
    """a = q*b + r over Q (ascending coeffs)."""
    a, b = pstrip(a), pstrip(b)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("poly division by zero")
    if len(a) < len(b):
        return [F(0)], a
    q = [F(0)] * (len(a) - len(b) + 1)
    r = a[:]
    db = len(b) - 1
    lb = b[-1]
    for i in range(len(a) - 1, db - 1, -1):
        c = r[i] / lb
        q[i - db] = c
        if c != 0:
            for j in range(db + 1):
                r[i - db + j] -= c * b[j]
    return pstrip(q), pstrip(r[:db] if db > 0 else [F(0)])


def pgcd(a, b):
    """Monic GCD over Q."""
    a, b = pstrip(a), pstrip(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = pdivmod(a, b)
        a, b = b, r
    if len(a) == 1 and a[0] == 0:
        return [F(1)]
    lead = a[-1]
    return [c / lead for c in a]


def pderiv(p):
    d = [F(i) * p[i] for i in range(1, len(p))]
    return pstrip(d) if d else [F(0)]


def squarefree_factors(f, mult=1):
    """Exact squarefree factorization over Q: list of (squarefree monic factor, multiplicity).
    f = prod fac_i^mult_i; each fac_i squarefree with the same irreducible factors as f."""
    f = pstrip(f)
    if len(f) <= 1:
        return []
    lead = f[-1]
    f = [c / lead for c in f]
    g = pgcd(f, pderiv(f))
    if len(g) <= 1:
        return [(f, mult)]
    s = pdivmod(f, g)[0]  # distinct irreducible factors, each once (squarefree)
    out = [(s, mult)]
    out += squarefree_factors(g, mult + 1)
    return out


def pure_squarefree(f, Q):
    """Purity test for a SQUAREFREE monic factor f against target Q>0."""
    roots, rem = rational_roots_mine(f)
    for r in roots:
        if r * r != Q:
            return False, "rational root r=%s, r^2=%s != Q=%s" % (r, r * r, Q)
    rem = pstrip(rem)
    deg = len(rem) - 1
    if deg <= 0:
        return True, "all rational roots pure"
    if deg == 1:
        r = -rem[0]
        return (r * r == Q), "linear root r=%s, r^2=%s vs Q=%s" % (r, r * r, Q)
    if deg == 2:
        n, t = rem[0], -rem[1]  # x^2 - t x + n
        if n == Q and t * t - 4 * n < 0:
            return True, "complex pair |alpha|^2 = n = Q"
        if n == -Q and t == 0:
            return True, "real pair +-sqrt(Q)"
        return False, "quadratic impure: n=%s t=%s Q=%s" % (n, t, Q)
    return False, "unproven squarefree factor of degree %d (fail-closed)" % deg


def poly_pure_mine(cp, Q):
    """MY corrected exact purity test (oracle seq-28), upgraded with exact squarefree
    factorization so REPEATED pure factors (e.g. (x^2-6x/5+1)^2) are handled exactly.
    Pure iff every irreducible factor is: linear (x-r) with r^2==Q, or quadratic
    x^2-tx+n with (n==Q and t^2-4n<0) or (n==-Q and t==0). Fail-closed otherwise."""
    cs = pstrip(cp)
    if len(cs) <= 1:
        return True, "constant"
    lead = cs[-1]
    cs = [c / lead for c in cs]
    for fac, mult in squarefree_factors(cs):
        ok, why = pure_squarefree(fac, Q)
        if not ok:
            return False, "factor (mult %d) [%s]: %s" % (mult, ",".join(str(c) for c in fac), why)
    return True, "all squarefree factors pure"


# ---------------------------------------------------------------- graded algebra kit
class GA:
    """My own minimal graded commutative PD algebra with Lefschetz operator."""

    def __init__(self, d, degs, mult, L, pair, name=""):
        """degs: list of degrees per basis index. mult: (i,j)->{k:coeff}.
        L: i->{j:coeff} (cup with L). pair: (i,j)->coeff (S)."""
        self.d = d
        self.degs = degs
        self.n = len(degs)
        self.mult = mult
        self.L = L
        self.pair = pair
        self.name = name
        self.idx_of_deg = {}
        for i, k in enumerate(degs):
            self.idx_of_deg.setdefault(k, []).append(i)

    def cup(self, u, v):
        """u, v: dicts index->coeff. Returns dict."""
        out = {}
        for i, a in u.items():
            for j, b in v.items():
                for k, c in self.mult.get((i, j), {}).items():
                    out[k] = out.get(k, F(0)) + a * b * c
        return {k: c for k, c in out.items() if c != 0}

    def cup_basis(self, i, j):
        return self.mult.get((i, j), {})

    def L_vec(self, u):
        out = {}
        for i, a in u.items():
            for j, c in self.L.get(i, {}).items():
                out[j] = out.get(j, F(0)) + a * c
        return {k: c for k, c in out.items() if c != 0}

    def L_power_vec(self, u, e):
        for _ in range(e):
            u = self.L_vec(u)
        return u

    def S(self, u, v):
        s = F(0)
        for i, a in u.items():
            for j, b in v.items():
                s += a * b * self.pair.get((i, j), self.pair.get((j, i), F(0)))
        return s

    def basis_vec(self, i):
        return {i: F(1)}

    def check_assoc(self):
        for i in range(self.n):
            for j in range(self.n):
                for k in range(self.n):
                    lhs = self.cup(self.cup_basis(i, j), self.basis_vec(k))
                    rhs = self.cup(self.basis_vec(i), self.cup_basis(j, k))
                    if lhs != rhs:
                        return False, (i, j, k)
        return True, None

    def check_comm(self):
        for i in range(self.n):
            for j in range(self.n):
                if self.cup_basis(i, j) != self.cup_basis(j, i):
                    return False, (i, j)
        return True, None

    def pairing_matrix(self, k):
        I = self.idx_of_deg.get(k, [])
        J = self.idx_of_deg.get(self.d - k, [])
        M = [[self.pair.get((i, j), self.pair.get((j, i), F(0))) for j in J] for i in I]
        return M, I, J

    def check_PD(self):
        for k in range(self.d + 1):
            M, I, J = self.pairing_matrix(k)
            if len(I) != len(J):
                return False, ("dim mismatch", k, len(I), len(J))
            if I and det_q(M) == 0:
                return False, ("degenerate pairing", k)
            # pairing must vanish off complementary degrees
        for i in range(self.n):
            for j in range(self.n):
                if self.degs[i] + self.degs[j] != self.d:
                    if self.pair.get((i, j), self.pair.get((j, i), F(0))) != 0:
                        return False, ("off-degree pairing", i, j)
        return True, None

    def L_matrix(self, k, e):
        """Matrix of L^e : A^k -> A^{k+e} (rows = target, cols = source)."""
        I = self.idx_of_deg.get(k, [])
        J = self.idx_of_deg.get(k + e, [])
        M = [[F(0)] * len(I) for _ in range(len(J))]
        for a, i in enumerate(I):
            w = self.L_power_vec(self.basis_vec(i), e)
            for j, c in w.items():
                if j in J:
                    M[J.index(j)][a] += c
                else:
                    return None, I, J  # L^e leaves the graded piece: fail
        return M, I, J

    def check_HL(self):
        for k in range(0, self.d // 2 + 1):
            e = self.d - 2 * k
            M, I, J = self.L_matrix(k, e)
            if M is None:
                return False, ("L^e leaves grade", k)
            if len(I) != len(J):
                return False, ("dim mismatch", k, len(I), len(J))
            if I and det_q(M) == 0:
                return False, ("L^%d not iso at k=%d" % (e, k))
        return True, None

    def primitive_basis(self, k):
        """Basis of P^k = ker(L^{d-2k+1} : A^k -> A^{d-k+1}) as coord vectors over A^k basis."""
        e = self.d - 2 * k + 1
        I = self.idx_of_deg.get(k, [])
        if not I:
            return [], I
        if e <= 0:
            return [], I  # e==0: ker(id)=0; e<0: undefined -> treat as empty (fail-closed upstream)
        M, I2, J = self.L_matrix(k, e)
        if M is None:
            return None, I
        # kernel of M (rows = target J, cols = source I): vectors over I
        rows = [[M[r][c] for c in range(len(I))] for r in range(len(J))]
        ker = nullspace(rows, len(I))
        return ker, I

    def HR_form_matrix(self, k, prim, I):
        """Q_k on primitive basis: Q_k(a,b) = S(a*b*L^{d-2k})."""
        e = self.d - 2 * k
        if e < 0:
            return None
        m = len(prim)
        M = [[F(0)] * m for _ in range(m)]
        for a in range(m):
            va = {I[t]: prim[a][t] for t in range(len(I)) if prim[a][t] != 0}
            for b in range(a, m):
                vb = {I[t]: prim[b][t] for t in range(len(I)) if prim[b][t] != 0}
                prod = self.cup(va, vb)
                prodL = self.L_power_vec(prod, e)
                s = self.S(prodL, {i: F(1) for i in self.idx_of_deg.get(0, [])})
                M[a][b] = s
                M[b][a] = s
        return M

    def check_HR(self, k):
        """(Hdg_k): (-1)^k Q_k pos def on P^k. Returns (holds, inertia, dimP, status)."""
        if 2 * k > self.d:
            return False, None, 0, "undefined:k>d/2"
        prim, I = self.primitive_basis(k)
        if prim is None:
            return False, None, 0, "L-power leaves grade"
        if len(prim) == 0:
            return True, (0, 0, 0), 0, "vacuous"
        M = self.HR_form_matrix(k, prim, I)
        if k % 2 == 1:
            M = [[-x for x in row] for row in M]
        ine = inertia(M)
        holds = (ine[1] == 0 and ine[2] == 0)
        return holds, ine, len(prim), "ok"

    def check_similitude(self, Phi, factor):
        """Phi: i->{j:coeff}. Verify S(Phi x, Phi y) = factor * S(x,y) on all basis pairs."""
        for i in range(self.n):
            for j in range(self.n):
                Pi = Phi.get(i, {})
                Pj = Phi.get(j, {})
                s = F(0)
                for a, ca in Pi.items():
                    for b, cb in Pj.items():
                        s += ca * cb * self.pair.get((a, b), self.pair.get((b, a), F(0)))
                rhs = factor * self.pair.get((i, j), self.pair.get((j, i), F(0)))
                if s != rhs:
                    return False, (i, j, s, rhs)
        return True, None

    def Phi_matrix(self, Phi, k):
        I = self.idx_of_deg.get(k, [])
        Iset = set(I)
        M = [[F(0)] * len(I) for _ in range(len(I))]
        for a, i in enumerate(I):
            for j, cj in Phi.get(i, {}).items():
                if cj == 0:
                    continue
                if j not in Iset:
                    raise ValueError("Phi off-degree component %d->%d" % (self.degs[i], self.degs[j]))
                M[I.index(j)][a] += cj
        return M, I

    def check_W(self, Phi, q, weight):
        """(W) with MY corrected purity test. Returns (holds, problems)."""
        problems = []
        for k in range(0, self.d + 1):
            I = self.idx_of_deg.get(k, [])
            if not I:
                continue
            M, _ = self.Phi_matrix(Phi, k)
            Q = q ** weight(k)
            cp = charpoly_crosscheck(M)
            ok, reason = poly_pure_mine(cp, Q)
            if not ok:
                problems.append((k, reason, "Q=%s" % Q))
        return (len(problems) == 0), problems


# ---------------------------------------------------------------- GOOD (P1)^4
def build_good():
    N = 4
    basis = []
    for k in range(0, N + 1):
        for S in combinations(range(N), k):
            basis.append((k, S))
    idx = {S: i for i, (k, S) in enumerate(basis)}
    degs = [k for k, S in basis]
    mult = {}
    for i, (ki, si) in enumerate(basis):
        for j, (kj, sj) in enumerate(basis):
            u = set(si) | set(sj)
            if len(u) == ki + kj:
                mult[(i, j)] = {idx[tuple(sorted(u))]: F(1)}
            else:
                mult[(i, j)] = {}
    L = {}
    for i, (ki, si) in enumerate(basis):
        d = {}
        for a in range(N):
            if a not in si:
                d[idx[tuple(sorted(si + (a,)))]] = F(1)
        L[i] = d
    FULL = tuple(range(N))
    pair = {}
    for i, (ki, si) in enumerate(basis):
        for j, (kj, sj) in enumerate(basis):
            if ki + kj == N:
                u = set(si) | set(sj)
                pair[(i, j)] = F(1) if (len(u) == ki + kj and tuple(sorted(u)) == FULL) else F(0)
    q = F(2)
    Phi = {i: {i: q ** k} for i, (k, S) in enumerate(basis)}
    return GA(N, degs, mult, L, pair, name="GOOD"), Phi, q, (lambda k: 2 * k), q ** N


def test_good():
    g, Phi, q, weight, factor = build_good()
    ok, info = g.check_assoc()
    check(ok, "GOOD not associative: %s" % (info,))
    ok, info = g.check_comm()
    check(ok, "GOOD not commutative")
    ok, info = g.check_PD()
    check(ok, "GOOD PD fails: %s" % (info,))
    dims = [len(g.idx_of_deg.get(k, [])) for k in range(g.d + 1)]
    check(dims == [1, 4, 6, 4, 1], "GOOD dims %s != (1,4,6,4,1)" % dims)
    ok, info = g.check_HL()
    check(ok, "GOOD hard Lefschetz fails: %s" % (info,))
    h0, i0, d0, s0 = g.check_HR(0)
    check(h0 and d0 == 1, "GOOD Hdg0 fails")
    h1, i1, d1, s1 = g.check_HR(1)
    check(h1 and d1 == 3 and i1 == (3, 0, 0), "GOOD Hdg1: holds=%s inertia=%s dimP=%s (want True,(3,0,0),3)" % (h1, i1, d1))
    h2, i2, d2, s2 = g.check_HR(2)
    check(h2 and d2 == 2 and i2 == (2, 0, 0), "GOOD Hdg2: holds=%s inertia=%s dimP=%s (want True,(2,0,0),2)" % (h2, i2, d2))
    ok, info = g.check_similitude(Phi, factor)
    check(ok, "GOOD similitude factor %s fails: %s" % (factor, info))
    wok, probs = g.check_W(Phi, q, weight)
    check(wok, "GOOD W fails: %s" % probs)
    # D: full algebra declared algebraic -> radical of pairing = 0 (PD perfect)
    for k in range(g.d + 1):
        M, I, J = g.pairing_matrix(k)
        if I:
            check(det_q(M) != 0, "GOOD D: degenerate pairing at k=%d" % k)
    print("     GOOD (P1)^4: assoc/comm/PD/HL ok, dims (1,4,6,4,1), Hdg0 ok, Hdg1 (3,0,0) dimP=3,")
    print("     Hdg2 (2,0,0) dimP=2, similitude factor 16 ok, W pure (all degrees), D radical 0")


# ---------------------------------------------------------------- W1 via exact quotient
def build_w1_mine():
    """A* = Q[l,x]/(l^3+lx^2, x^3+2l^2x), d=4, top=l^2x^2, L=l+x.
    Built by degree-wise exact linear algebra (NO rewriting)."""
    # monomials as counts (a,b) = l^a x^b, degree a+b; l-first order
    def mons(k):
        return [(k - a, a) for a in range(k + 1)]

    rels = [{(3, 0): F(1), (1, 2): F(1)},   # l^3 + l x^2
            {(0, 3): F(1), (2, 1): F(2)}]   # x^3 + 2 l^2 x

    def rel_rows(k):
        """Rows of I ∩ Mon_k over monomial basis mons(k)."""
        mk = mons(k)
        pos = {m: i for i, m in enumerate(mk)}
        rows = []
        if k >= 3:
            for m in mons(k - 3):
                for rel in rels:
                    row = [F(0)] * len(mk)
                    for rm, rc in rel.items():
                        mm = (m[0] + rm[0], m[1] + rm[1])
                        row[pos[mm]] += rc
                    rows.append(row)
        return rows, mk

    quot = {}   # k -> (basis_mons, reduce_fn)
    for k in range(0, 7):
        rows, mk = rel_rows(k)
        R, pivots = rref_rows(rows, len(mk))
        free = [c for c in range(len(mk)) if c not in pivots]
        check(len(free) + len(pivots) == len(mk), "rref pivot count mismatch")
        quot[k] = (mk, R, pivots, free)

    dims = {k: len(quot[k][3]) for k in quot}
    check([dims[k] for k in range(5)] == [1, 2, 3, 2, 1], "W1 dims %s != (1,2,3,2,1)" % [dims[k] for k in range(5)])
    check(dims[5] == 0 and dims[6] == 0, "W1 A^5/A^6 not zero: %s" % dims)

    def reduce_poly(k, poly):
        """poly: dict mon->coeff over mons(k). Returns coords over free cols."""
        mk, R, pivots, free = quot[k]
        pos = {m: i for i, m in enumerate(mk)}
        v = [F(0)] * len(mk)
        for m, c in poly.items():
            v[pos[m]] += c
        for row, p in zip(R, pivots):
            if v[p] != 0:
                f = v[p]
                v = [a - f * b for a, b in zip(v, row)]
        return {mk[free[t]]: v[free[t]] for t in range(len(free)) if v[free[t]] != 0}

    # basis: free monomials per degree, global index
    basis = []
    for k in range(0, 5):
        for m in quot[k][3]:
            basis.append((k, quot[k][0][m]))
    degs = [k for k, m in basis]
    bidx = {(k, m): i for i, (k, m) in enumerate(basis)}

    def mon_mul(m1, m2):
        return (m1[0] + m2[0], m1[1] + m2[1])

    mult = {}
    for i, (ki, mi) in enumerate(basis):
        for j, (kj, mj) in enumerate(basis):
            k = ki + kj
            if k > 4:
                mult[(i, j)] = {}
                continue
            red = reduce_poly(k, {mon_mul(mi, mj): F(1)})
            out = {}
            for m, c in red.items():
                out[bidx[(k, m)]] = out.get(bidx[(k, m)], F(0)) + c
            mult[(i, j)] = {kk: c for kk, c in out.items() if c != 0}

    # L = l + x
    L = {}
    for i, (ki, mi) in enumerate(basis):
        acc = {}
        for g in ((1, 0), (0, 1)):
            k = ki + 1
            if k > 4:
                continue
            red = reduce_poly(k, {mon_mul(mi, g): F(1)})
            for m, c in red.items():
                acc[bidx[(k, m)]] = acc.get(bidx[(k, m)], F(0)) + c
        L[i] = {kk: c for kk, c in acc.items() if c != 0}

    # pairing: S(alpha,beta) = coeff of top class in alpha*beta (complementary degrees)
    topk = 4
    topfree = quot[4][3]
    check(len(topfree) == 1, "W1 top not 1-dim")
    topmon = quot[4][0][topfree[0]]
    pair = {}
    for i, (ki, mi) in enumerate(basis):
        for j, (kj, mj) in enumerate(basis):
            if ki + kj != 4:
                continue
            red = reduce_poly(4, {mon_mul(mi, mj): F(1)})
            c = red.get(topmon, F(0))
            if c != 0:
                pair[(i, j)] = c
    g = GA(4, degs, mult, L, pair, name="W1-mine")
    # TOP-CLASS NORMALIZATION (sign-convention trap): the quotient's free top
    # monomial need not be the declared top l^2x^2, and the pairing scale is free.
    # Pin it EXACTLY as the doc declares: S(1, [l^2x^2]) = +1, and verify the
    # positive-volume hypothesis S(L^4) > 0 (which is what makes Hdg verdicts
    # well-defined rather than sign-choice artifacts).
    idx1 = bidx[(0, (0, 0))]
    # class of the declared top l^2x^2 in free-monomial coordinates (l^2x^2 may be a
    # pivot/dependent monomial, so look it up via reduction, not via bidx)
    red_top = reduce_poly(4, {(2, 2): F(1)})
    c = F(0)
    for m, coeff in red_top.items():
        j = bidx[(4, m)]
        c += coeff * pair.get((idx1, j), pair.get((j, idx1), F(0)))
    check(c != 0, "W1: S(1, [l^2x^2]) = 0 — top class not paired")
    scale = F(1) / c
    pair = {k: v * scale for k, v in pair.items()}
    g = GA(4, degs, mult, L, pair, name="W1-mine")
    # positive volume check: S(L^4) > 0
    L4 = g.L_power_vec({idx1: F(1)}, 4)
    vol = g.S(L4, {idx1: F(1)})
    check(vol > 0, "W1 positive volume fails: S(L^4) = %s" % vol)
    return g, basis, bidx, reduce_poly, quot, vol


def test_w1():
    g, basis, bidx, reduce_poly, quot, vol = build_w1_mine()
    print("     W1 top normalization pinned: S(1,[l^2x^2])=+1, positive volume S(L^4)=%s > 0" % vol)
    names = {(k, m): ("l" * m[0] + "x" * m[1] if m != (0, 0) else "1") for (k, m) in basis}
    ok, info = g.check_assoc()
    check(ok, "W1 not associative: %s" % (info,))
    ok, info = g.check_comm()
    check(ok, "W1 not commutative")
    ok, info = g.check_PD()
    check(ok, "W1 PD fails: %s" % (info,))
    ok, info = g.check_HL()
    check(ok, "W1 hard Lefschetz fails: %s" % (info,))
    # explicit expected numbers (analytically derived by oracle)
    idx = {names[(k, m)]: i for i, (k, m) in enumerate(basis)}
    M2, I2, J2 = g.pairing_matrix(2)
    # A^2 basis order = free monomials of degree 2 = [ll, lx, xx] (leftmost pivots l^3? no—deg2 has no relations)
    check(I2 == [idx["ll"], idx["lx"], idx["xx"]], "W1 A^2 basis order unexpected: %s" % [names[(g.degs[i], basis[i][1])] for i in I2])
    check(M2 == [[F(-1), F(0), F(1)], [F(0), F(1), F(0)], [F(1), F(0), F(-2)]],
          "W1 A^2 form M = %s != [[-1,0,1],[0,1,0],[1,0,-2]]" % M2)
    check(inertia(M2) == (1, 2, 0), "W1 A^2 form inertia %s != (1,2,0)" % (inertia(M2),))
    M13, I1, J3 = g.pairing_matrix(1)
    check(det_q(M13) != 0, "W1 A^1xA^3 pairing degenerate (PD fails)")
    # basis-element pairing facts (independent of basis order)
    def Sb(a, b):
        return g.pair.get((idx[a], idx[b]), g.pair.get((idx[b], idx[a]), F(0)))
    check(Sb("l", "lxx") == 1, "W1 S(l,lx^2) = %s != 1" % Sb("l", "lxx"))
    check(Sb("x", "xxx") == -2, "W1 S(x,x^3) = %s != -2" % Sb("x", "xxx"))
    check(Sb("l", "xxx") == 0 and Sb("x", "lxx") == 0, "W1 off-pairings nonzero")
    # HR verdicts
    h0, i0, d0, _ = g.check_HR(0)
    check(h0 and d0 == 1, "W1 Hdg0 fails")
    h1, i1, d1, _ = g.check_HR(1)
    check(h1 and d1 == 1 and i1 == (1, 0, 0), "W1 Hdg1: holds=%s inertia=%s dimP=%s (want True,(1,0,0),1)" % (h1, i1, d1))
    h2, i2, d2, _ = g.check_HR(2)
    check((not h2) and d2 == 1 and i2 == (0, 1, 0), "W1 Hdg2: holds=%s inertia=%s dimP=%s (want False,(0,1,0),1)" % (h2, i2, d2))
    # explicit Q1/Q2 values on explicit primitive generators (basis-independent)
    one = {idx["1"]: F(1)}
    v1 = {idx["l"]: F(1), idx["x"]: F(-2)}          # l - 2x
    check(not g.L_power_vec(v1, 3), "W1: l-2x not in ker(L^3)")
    q1 = g.S(g.L_power_vec(g.cup(v1, v1), 2), one)
    check(q1 == F(-12), "W1 Q1(l-2x,l-2x) = %s != -12" % q1)
    v2 = {idx["ll"]: F(3), idx["lx"]: F(1), idx["xx"]: F(2)}   # 3ll+lx+2xx
    check(not g.L_vec(v2), "W1: 3ll+lx+2xx not in ker(L)")
    q2 = g.S(g.cup(v2, v2), one)
    check(q2 == F(-4), "W1 Q2(3ll+lx+2xx) = %s != -4" % q2)
    # and the primitive dims from check_HR are basis-independent
    # D: declared algebraic subalgebra span{1, n}, n = ll + lx
    n_vec = {idx["ll"]: F(1), idx["lx"]: F(1)}
    n2 = g.cup(n_vec, n_vec)
    check(not n2, "W1 n^2 != 0 (n not nilpotent)")
    check(g.S(n_vec, n_vec) == 0, "W1 S(n,n) != 0")
    check(any(n_vec.values()), "W1 n is zero")
    print("     W1 (my exact quotient build): assoc/comm/PD/HL ok, dims (1,2,3,2,1), A^5=A^6=0,")
    print("     M(A^2)=[[-1,0,1],[0,1,0],[1,0,-2]] inertia (1,2,0); Hdg1 HOLDS (Q1=-12 on P^1=span(l-2x),")
    print("     signed inertia (1,0,0)); Hdg2 FAILS (Q2=-4 on P^2, signed inertia (0,1,0));")
    print("     n=ll+lx nonzero with n^2=0, S(n,n)=0 => D FAILS under declared span{1,n}")
    # ---- Phi (their exact matrices from verify_vector3.py), assembled basis-agnostically ----
    q = F(2)
    B = [[F(0), F(1), F(1)], [F(1), F(0), F(0)], [F(0), F(0), F(1)]]
    Po = [[F(5), F(3), F(0)], [F(3), F(5), F(0)], [F(0), F(0), F(4)]]
    Aug = [B[i][:] + [F(1) if j == i else F(0) for j in range(3)] for i in range(3)]
    R, piv = rref_rows(Aug, 6)
    Binv = [[R[i][3 + j] for j in range(3)] for i in range(3)]
    check(mat_mul(B, Binv) == eye(3), "B inverse wrong")
    PA2 = transpose(mat_mul(mat_mul(B, Po), Binv))
    Phi = {}
    # A^0: 1 -> 1 ; A^1: identity ; A^3: 16*identity ; A^4: 16*identity (their Phi)
    Phi[idx["1"]] = {idx["1"]: F(1)}
    for i in g.idx_of_deg[1]:
        Phi[i] = {i: F(1)}
    for i in g.idx_of_deg[3]:
        Phi[i] = {i: F(16)}
    for i in g.idx_of_deg[4]:
        Phi[i] = {i: F(16)}
    # A^2: PA2 in basis (ll,lx,xx) — verify my A^2 basis order matches, then apply
    I2mine = g.idx_of_deg[2]
    names_I2 = [names[(g.degs[i], basis[i][1])] for i in I2mine]
    check(names_I2 == ["ll", "lx", "xx"], "W1 my A^2 basis order %s != [ll,lx,xx]" % names_I2)
    for a, i in enumerate(I2mine):
        Phi[i] = {j: PA2[a][b] for b, j in enumerate(I2mine) if PA2[a][b] != 0}
    ok, info = g.check_similitude(Phi, F(16))
    check(ok, "W1 Phi similitude factor 16 fails: %s" % (info,))
    # A^2 eigenvalues of PA2 (row convention: Phi(e_a) = sum_b PA2[a][b] e_b -> matrix P with P[a][b];
    # eigenvalues of the linear map = eigenvalues of P^T; Po symmetric so same set)
    Pmat = [[PA2[a][b] for b in range(3)] for a in range(3)]
    cp = charpoly_crosscheck(transpose(Pmat))
    roots, rem = rational_roots_mine(cp)
    check(sorted(roots) == [F(2), F(4), F(8)] and len(rem) <= 1,
          "W1 A^2 Phi eigenvalues %s rem %s != {2,4,8}" % (roots, rem))
    # orthogonal-basis similitude identity
    Dg = [[F(1), F(0), F(0)], [F(0), F(-1), F(0)], [F(0), F(0), F(-1)]]
    chk = mat_mul(mat_mul(transpose(Po), Dg), Po)
    check(chk == [[F(16), F(0), F(0)], [F(0), F(-16), F(0)], [F(0), F(0), F(-16)]],
          "W1 orth similitude identity fails: %s" % chk)
    # W verdict with MY corrected test
    wok, probs = g.check_W(Phi, q, lambda k: 2 * k)
    check(not wok, "W1 W unexpectedly holds")
    ks = sorted(p[0] for p in probs)
    check(ks == [1, 2, 3], "W1 W impure degrees %s != [1,2,3]" % ks)
    print("     W1 Phi: similitude factor 16 VERIFIED on all pairs; A^2 eigenvalues {8,2,4};")
    print("     W FAILS with corrected test on degrees %s (impure); pure on degrees 0,4" % ks)
    for p in probs:
        print("       impure:", p[0], p[1])
    # cross-check their mult table (rewriting builder) against my exact quotient,
    # at the level of quotient CLASSES (basis-independent)
    try:
        from quotient_algebra import build_quotient
        rules = [((0, 0, 0), {(0, 1, 1): F(-1)}), ((1, 1, 1), {(0, 0, 1): F(-2)})]
        g2 = build_quotient([1, 1], rules, 4, (0, 0, 1, 1), {0: F(1), 1: F(1)}, name="W1-theirs")
        bl = g2._basis_list  # tuples of generator indices (0=l, 1=x)

        def myclass(mon):
            a, b = mon.count(0), mon.count(1)
            k = a + b
            if k > 4:
                return {}
            return reduce_poly(k, {(a, b): F(1)})

        bad = []
        for i, mi in enumerate(bl):
            for j, mj in enumerate(bl):
                k = len(mi) + len(mj)
                lhs = myclass(mi + mj) if k <= 4 else {}
                rhs = {}
                for kk, c in g2.mult.get((i, j), {}).items():
                    for m, cc in myclass(bl[kk]).items():
                        rhs[m] = rhs.get(m, F(0)) + c * cc
                rhs = {m: c for m, c in rhs.items() if c != 0}
                lhs = {m: c for m, c in lhs.items() if c != 0}
                if lhs != rhs:
                    bad.append((mi, mj, lhs, rhs))
        check(not bad, "W1 mult table mismatch vs their builder: %s" % bad[:3])
        print("     W1 mult table: their rewriting builder == my exact quotient on all 81 pairs (class-level)")
    except ImportError as e:
        print("     (their builder not importable: %s)" % e)
    return g, Phi, idx


# ---------------------------------------------------------------- W2
def build_w2_mine():
    basis = [(0, "1"), (1, "h1"), (1, "h2"), (1, "h3"), (2, "t")]
    idx = {nm: i for i, (k, nm) in enumerate(basis)}
    degs = [k for k, nm in basis]
    ONE, H1, H2, H3, T = idx["1"], idx["h1"], idx["h2"], idx["h3"], idx["t"]
    B = {(H1, H2): F(1), (H2, H1): F(1), (H3, H3): F(1)}
    mult = {}
    def setcup(i, j, tgt, c):
        mult[(i, j)] = {tgt: c} if c != 0 else {}
        mult[(j, i)] = {tgt: c} if c != 0 else {}
    for i in range(5):
        setcup(ONE, i, i, F(1))
    for (i, j), b in B.items():
        setcup(i, j, T, b)
    L = {i: dict(mult.get((i, H3), {})) for i in range(5)}
    pair = {(ONE, T): F(1), (T, ONE): F(1)}
    for (i, j), b in B.items():
        pair[(i, j)] = b
    q = F(4)
    Phi = {ONE: {ONE: F(1)}, H1: {H1: F(1)}, H2: {H2: F(16)}, H3: {H3: F(4)}, T: {T: F(16)}}
    return GA(2, degs, mult, L, pair, name="W2-mine"), Phi, q, (lambda k: 2 * k), q ** 2, idx


def test_w2():
    g, Phi, q, weight, factor, idx = build_w2_mine()
    ok, info = g.check_assoc()
    check(ok, "W2 not associative: %s" % (info,))
    ok, info = g.check_comm()
    check(ok, "W2 not commutative")
    ok, info = g.check_PD()
    check(ok, "W2 PD fails: %s" % (info,))
    ok, info = g.check_HL()
    check(ok, "W2 hard Lefschetz fails: %s" % (info,))
    h0, i0, d0, _ = g.check_HR(0)
    check(h0 and d0 == 1, "W2 Hdg0 fails")
    h1, i1, d1, _ = g.check_HR(1)
    check((not h1) and d1 == 2 and i1 == (1, 1, 0), "W2 Hdg1: holds=%s inertia=%s dimP=%s (want False,(1,1,0),2)" % (h1, i1, d1))
    h2, i2, d2, st2 = g.check_HR(2)
    check(st2 == "undefined:k>d/2", "W2 Hdg2 status %s != undefined" % st2)
    # D: full algebra algebraic; A^1 form B nondegenerate (det -1... hyperbolic+positive: det = -1)
    M1, I1, J1 = g.pairing_matrix(1)
    check(det_q(M1) != 0, "W2 A^1 form degenerate")
    check(inertia(M1) == (2, 1, 0), "W2 A^1 form inertia %s != (2,1,0)" % (inertia(M1),))
    ok, info = g.check_similitude(Phi, factor)
    check(ok, "W2 similitude factor 16 fails: %s" % (info,))
    wok, probs = g.check_W(Phi, q, weight)
    check(not wok, "W2 W unexpectedly holds")
    ks = sorted(p[0] for p in probs)
    check(ks == [1], "W2 W impure degrees %s != [1]" % ks)
    # A^1 eigenvalues 1,16,4
    M, I = g.Phi_matrix(Phi, 1)
    cp = charpoly_crosscheck(M)
    roots, rem = rational_roots_mine(cp)
    check(sorted(roots) == [F(1), F(4), F(16)] and len(rem) <= 1, "W2 A^1 eigenvalues %s != {1,4,16}" % roots)
    print("     W2: assoc/comm/PD/HL ok; Hdg0 holds; Hdg1 FAILS (Q1 hyperbolic on P^1=span(h1,h2),")
    print("     signed inertia (1,1,0)); A^1 form inertia (2,1,0) nondegenerate => D HOLDS (full alg);")
    print("     similitude factor 16 ok; W FAILS on A^1 (eigenvalues 1,16,4 vs Q=16; |1|^2=1, |16|^2=256)")


# ---------------------------------------------------------------- Seidel / Gram data (Target 3A)
def test_seidel():
    a = F(7)
    edges = list(combinations(range(4), 2))

    def seidel(bits):
        S = [[F(0)] * 4 for _ in range(4)]
        for k, (i, j) in enumerate(edges):
            S[i][j] = F(bits[k])
            S[j][i] = F(bits[k])
        return S

    def switch(S, d):
        return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(4)] for i in range(4)]

    def permute(S, p):
        return [[S[p[i]][p[j]] for j in range(4)] for i in range(4)]

    def canon_flip(S):
        best = None
        for d in product([1, -1], repeat=4):
            t = tuple(tuple(r) for r in switch(S, d))
            if best is None or t < best:
                best = t
        return best

    def canon_iso(S):
        best = None
        for d in product([1, -1], repeat=4):
            S2 = switch(S, d)
            for p in permutations(range(4)):
                t = tuple(tuple(r) for r in permute(S2, p))
                if best is None or t < best:
                    best = t
        return best

    classes_flip = {}
    classes_iso = {}
    dets = {}
    for bits in product([1, -1], repeat=6):
        S = seidel(bits)
        cf = canon_flip(S)
        ci = canon_iso(S)
        M = [[(F(1) if i == j else F(0)) + S[i][j] / a for j in range(4)] for i in range(4)]
        d = det_q(M)
        # switching invariance of det: verify against a flipped copy
        S2 = switch(S, [1, -1, 1, -1])
        M2 = [[(F(1) if i == j else F(0)) + S2[i][j] / a for j in range(4)] for i in range(4)]
        check(det_q(M2) == d, "det Gram not switching-invariant")
        # PSD check (realizability as unit vectors)
        check(inertia(M)[1] == 0 and inertia(M)[2] == 0, "Gram not PD for bits %s" % (bits,))
        classes_flip.setdefault(cf, set()).add(d)
        classes_iso.setdefault(ci, set()).add(d)
        dets.setdefault(d, 0)
        dets[d] += 1
    print("     Seidel 4x4: labeled switching classes (flips only) = %d, iso classes (flip+perm) = %d"
          % (len(classes_flip), len(classes_iso)))
    check(len(classes_flip) == 8, "expected 8 labeled switching classes (two-graphs on 4 labeled vertices), got %d" % len(classes_flip))
    check(len(classes_iso) == 3, "expected 3 iso classes, got %d" % len(classes_iso))
    check(all(len(s) == 1 for s in classes_flip.values()), "det not constant within a labeled switching class")
    check(all(len(s) == 1 for s in classes_iso.values()), "det not constant within an iso class")
    vals = sorted(set(d for s in classes_iso.values() for d in s))
    print("     det(I+S/7) per iso class: %s" % [sorted(str(x) for x in s) for s in classes_iso.values()])
    expect = {F(2048, 2401), F(2112, 2401), F(2160, 2401)}
    check(set(vals) == expect, "det values %s != %s" % (set(vals), expect))
    check(all(v > 0 for v in vals), "some det Gram <= 0")
    print("     det Gram values {2048/2401, 2112/2401, 2160/2401} all > 0, one per iso class: CONFIRMED")
    print("     NOTE: '3 switching classes' in the doc = 3 up to ISOMORPHISM; labeled switching classes = 8")
    print("     all 64 Gram matrices positive definite (inertia checked) => realizable as unit vectors")


def test_disjointness():
    for n in (4, 5, 6, 7):
        pairs = list(combinations(range(n), 2))
        m = len(pairs)
        pidx = {p: i for i, p in enumerate(pairs)}
        D = [[F(1) if set(pairs[i]).isdisjoint(set(pairs[j])) else F(0) for j in range(m)] for i in range(m)]
        P0 = pairs[0]
        basis = []
        for p in pairs[1:]:
            v = [F(0)] * m
            v[pidx[p]] = F(1)
            v[pidx[P0]] = F(-1)
            basis.append(v)
        # restrict D to sum-zero subspace: coords of D*v in basis = (D*v)[p] for p != P0
        def applyD(v):
            return [sum(D[i][j] * v[j] for j in range(m)) for i in range(m)]
        rb = [applyD(v) for v in basis]
        Mrestr = [[rb[b][pidx[p]] for b in range(len(basis))] for p in pairs[1:]]
        cp = charpoly_crosscheck(Mrestr)
        roots, rem = rational_roots_mine(cp)
        check(len(rem) <= 1, "n=%d: disjointness restricted charpoly has irrational factor deg %d" % (n, len(rem) - 1))
        from collections import Counter
        cnt = Counter(roots)
        expect = {F(-(n - 3)): n - 1, F(1): m - 1 - (n - 1)}
        check(dict(cnt) == expect, "n=%d: eigenvalues %s != %s" % (n, dict(cnt), expect))
        print("     n=%d: dim primitive=%d, eigenvalues %s (want {-(n-3)=%s mult %d, +1 mult %d})"
              % (n, len(basis), dict(cnt), -(n - 3), n - 1, m - n))


def test_switching_invariance_random():
    rng = random.Random(7)
    for _ in range(20):
        dim = 5
        vecs = [[F(rng.randint(-3, 3)) for _ in range(dim)] for _ in range(4)]
        G = [[sum(vecs[i][k] * vecs[j][k] for k in range(dim)) for j in range(4)] for i in range(4)]
        d0 = det_q(G)
        for flips in product([1, -1], repeat=4):
            G2 = [[F(flips[i]) * G[i][j] * F(flips[j]) for j in range(4)] for i in range(4)]
            check(det_q(G2) == d0, "switching invariance fails")
    print("     det Gram invariant under all 16 sign-flip patterns on 20 random rational Gram matrices")


# ---------------------------------------------------------------- cross-check their patched poly_pure
def test_their_polypure():
    try:
        import hr2_tannakian_core as H
    except ImportError as e:
        print("     (their core not importable: %s)" % e)
        return
    # their patched poly_pure must agree with mine on a battery of cases
    cases = [
        ([F(1), F(0), F(1)], F(1), True),                    # x^2+1, Q=1: complex pair |i|^2=1 pure
        ([F(1), F(-6, 5), F(1)], F(1), True),                # x^2-(6/5)x+1: (3±4i)/5 pure
        ([F(4), F(-2), F(1)], F(4), True),                   # x^2-2x+4: 1±i√3, |.|^2=4 pure
        ([F(-1), F(0), F(1)], F(1), True),                   # x^2-1: ±1, r^2=1 pure
        ([F(-2), F(0), F(1)], F(2), True),                   # x^2-2: ±√2, r^2=2 pure
        ([F(1), F(0), F(1)], F(2), False),                   # x^2+1 vs Q=2: |i|^2=1≠2 impure
        ([F(4), F(-2), F(1)], F(1), False),                  # |.|^2=4 ≠ 1 impure
        ([F(-4), F(0), F(1)], F(4), True),                   # x^2-4: ±2, r^2=4 pure
        ([F(-4), F(2), F(1)], F(4), False),                  # x^2+2x-4: roots -1±√5 real, product -4=-Q but t≠0 impure
        ([F(1), F(-3), F(1)], F(1), False),                  # x^2-3x+1: real irrational pair, product 1=Q but t≠0 -> impure
    ]
    for cp, Q, want in cases:
        got_mine, why_mine = poly_pure_mine(cp, Q)
        got_theirs, why_theirs = H.poly_pure([F(c) for c in cp], Q)
        check(got_mine == want, "my poly_pure wrong on %s Q=%s: got %s (%s) want %s" % (cp, Q, got_mine, why_mine, want))
        check(got_theirs == want, "THEIR poly_pure wrong on %s Q=%s: got %s (%s) want %s" % (cp, Q, got_theirs, why_theirs, want))
        check(got_mine == got_theirs, "poly_pure disagreement on %s Q=%s: mine %s theirs %s" % (cp, Q, got_mine, got_theirs))
    print("     poly_pure cross-check: my corrected test == their patched poly_pure on %d cases (incl. seq-28 counterexamples)" % len(cases))
    # repeated-factor battery: MY test must be exactly right; record whether THEIRS agrees
    rep_cases = [
        ([F(1), F(-12, 5), F(86, 25), F(-12, 5), F(1)], F(1), True),   # (x^2-6x/5+1)^2 pure at Q=1 (W4!)
        ([F(1), F(0), F(2), F(0), F(1)], F(1), True),                   # (x^2+1)^2 pure at Q=1
        ([F(1), F(0), F(2), F(0), F(1)], F(2), False),                  # (x^2+1)^2 impure at Q=2
        ([F(1), F(-2), F(2), F(-2), F(1)], F(1), True),                 # (x-1)^2(x^2+1) pure at Q=1
        ([F(1), F(-2), F(2), F(-2), F(1)], F(4), False),                # same poly impure at Q=4
    ]
    disagree = 0
    for cp, Q, want in rep_cases:
        got_mine, why_mine = poly_pure_mine(cp, Q)
        got_theirs, why_theirs = H.poly_pure([F(c) for c in cp], Q)
        check(got_mine == want, "my poly_pure wrong on repeated case %s Q=%s: got %s (%s) want %s" % (cp, Q, got_mine, why_mine, want))
        if got_theirs != want:
            disagree += 1
            print("     FINDING: their poly_pure fail-closes on repeated pure factor %s Q=%s (got %s: %s) — mine says %s (correct)" % (cp, Q, got_theirs, why_theirs, got_mine))
    print("     repeated-factor battery: my squarefree-upgraded test correct on all %d; their patched poly_pure disagrees (fail-closed) on %d — remaining gap to document/extend" % (len(rep_cases), disagree))


def main():
    tests = [("GOOD", test_good), ("W1", test_w1), ("W2", test_w2),
             ("Seidel a=7", test_seidel), ("disjointness", test_disjointness),
             ("switching invariance", test_switching_invariance_random),
             ("their poly_pure", test_their_polypure)]
    failures = []
    for name, fn in tests:
        try:
            fn()
            print("ok   " + name)
        except Exception as err:
            failures.append(name)
            print("FAIL " + name + ": " + str(err))
    if failures:
        raise ValueError("VECTOR3 ATTACK: failures in %s" % failures)
    print("VECTOR3 ATTACK PASS: all independently re-derived verdicts confirmed.")


if __name__ == "__main__":
    main()
