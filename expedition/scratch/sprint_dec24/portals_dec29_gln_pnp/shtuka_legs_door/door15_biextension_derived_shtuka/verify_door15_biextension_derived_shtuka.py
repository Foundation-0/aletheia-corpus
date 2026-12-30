#!/usr/bin/env python3
"""verify_door15_biextension_derived_shtuka.py -- Door 15 exact verification oracle.

Pure mathematics. Standard library only (sys, fractions, math). Every number is an
int or a fractions.Fraction. No floats, no randomness, no bare asserts. Every claim
goes through check(); the exit code is nonzero on any FAIL.

Run:  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_door15_biextension_derived_shtuka.py

Sections
  A  Q1, 3x3 Heisenberg-Kummer-Massey extension (gr = Z_l(2), Z_l(1), Z_l) in the
     Bruhat-Tits building of PGL_3(Q_l): brute-force Fix(H) over HNF lattice balls,
     the closed-form region (truncated Weyl sector), tip sets, gauge translation,
     the gauge-invariant modulus zeta = z/(a b), unit-corner blindness, Hom-spaces,
     the l = 3 eigenvalue collision, the pure-unipotent spill-out.
  B  Q1, 4x4 elliptic biextension (gr = Z_l(1), T_l E, Z_l) in B(PGL_4(Q_l)): Fix(H)
     lies in the Levi flat {k2 = k3}; same truncated-sector law; Klingen (GSp_4)
     self-duality of E_{P,P}; E_{P,Q} not self-dual; unit-corner blindness.
  C  Q2, product formula versus archimedean data: apex-coordinate collapse, heights
     on P^1 as sums of local Busemann terms, archimedean metric non-uniqueness,
     dynamical (Tate) selection, Kummer/G_m toy, Kempf-Ness non-attainment for the
     3-step Heisenberg (corner-blind limit), corner killed by a real splitting,
     Door 6 quaternionic metric uniqueness and the weight-1 Hodge J, and the rank-1
     curve 37a1: EDS, trivial torsion, vanishing finite local heights of P0,
     rigorous rational enclosure of lambda_infinity(P0) by Tate's series,
     quadraticity consistency for nP0 (n <= 6).
  D  Q3, Model II for DerivedShtukaOf: axioms DS1-DS5 as decidable predicates,
     positive models (irreducible, Kummer, E_{P,P}), countermodels for each axiom
     (independence matrix), backward compatibility to ShtukaOf.
  E  Q3, Expectation 8.1 comparison ledger: each T4 row is tied to passing checks.
"""
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt

PASS = 0
FAIL = 0
REG = {}
INF = 10 ** 9


def check(name, cond, detail=""):
    global PASS, FAIL
    ok = bool(cond)
    if ok:
        PASS += 1
        tag = "PASS"
    else:
        FAIL += 1
        tag = "FAIL"
    REG[name] = REG.get(name, True) and ok
    print("  [%s] %s%s" % (tag, name, ("  (" + detail + ")") if detail else ""))
    return ok


def section(title):
    print("")
    print("=" * 78)
    print(title)
    print("=" * 78)


# ----------------------------------------------------------------------------
# valuations and exact linear algebra over Q
# ----------------------------------------------------------------------------
def vl(x, ell):
    x = Fr(x)
    if x == 0:
        return INF
    n, d = abs(x.numerator), x.denominator
    v = 0
    while n % ell == 0:
        n //= ell
        v += 1
    while d % ell == 0:
        d //= ell
        v -= 1
    return v


def unit_part(x, ell):
    return Fr(x) / Fr(ell) ** vl(x, ell)


def Mx(rows):
    return [[Fr(x) for x in r] for r in rows]


def ident(n):
    return [[Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]


def zeros(n, m=None):
    m = n if m is None else m
    return [[Fr(0)] * m for _ in range(n)]


def diag(*vals):
    n = len(vals)
    D = zeros(n)
    for i in range(n):
        D[i][i] = Fr(vals[i])
    return D


def Eij(n, i, j, val=1):
    M = ident(n)
    M[i][j] = M[i][j] + Fr(val)
    return M


def mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), Fr(0)) for j in range(m)] for i in range(n)]


def mmuls(*Ms):
    R = Ms[0]
    for M in Ms[1:]:
        R = mmul(R, M)
    return R


def madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mscale(A, s):
    return [[Fr(s) * x for x in r] for r in A]


def transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def meq(A, B):
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mtrace(A):
    return sum((A[i][i] for i in range(len(A))), Fr(0))


def minv(A):
    n = len(A)
    M = [list(A[i]) + ident(n)[i] for i in range(n)]
    for c in range(n):
        p = None
        for r in range(c, n):
            if M[r][c] != 0:
                p = r
                break
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def mdet(A):
    n = len(A)
    M = [list(r) for r in A]
    d = Fr(1)
    for c in range(n):
        p = None
        for r in range(c, n):
            if M[r][c] != 0:
                p = r
                break
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f != 0:
                M[r] = [M[r][j] - f * M[c][j] for j in range(n)]
    return d


def rank_of(rows, ncols):
    M = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        p = None
        for r in range(rk, len(M)):
            if M[r][c] != 0:
                p = r
                break
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[rk][j] for j in range(ncols)]
        rk += 1
    return rk


def nullspace(rows, ncols):
    M = [list(r) for r in rows]
    piv = []
    rk = 0
    for c in range(ncols):
        p = None
        for r in range(rk, len(M)):
            if M[r][c] != 0:
                p = r
                break
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        pv = M[rk][c]
        M[rk] = [x / pv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[rk][j] for j in range(ncols)]
        piv.append(c)
        rk += 1
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][f]
        basis.append(v)
    return basis


def hom_dim(gens1, gens2):
    """dim of {T : T g1 = g2 T for all paired generators} over Q."""
    n = len(gens1[0])
    m = len(gens2[0])
    rows = []
    for g1, g2 in zip(gens1, gens2):
        for i in range(m):
            for j in range(n):
                row = [Fr(0)] * (m * n)
                for b in range(n):
                    row[i * n + b] += g1[b][j]
                for a in range(m):
                    row[a * n + j] -= g2[i][a]
                rows.append(row)
    return len(nullspace(rows, m * n))


def equivariant_forms(gens, chis, twist):
    """basis of {psi : g^T psi g = chi(g)^twist psi for all generators}."""
    n = len(gens[0])
    rows = []
    for g, chi in zip(gens, chis):
        c = Fr(chi) ** twist
        for i in range(n):
            for j in range(n):
                row = [Fr(0)] * (n * n)
                for a in range(n):
                    for b in range(n):
                        row[a * n + b] += g[a][i] * g[b][j]
                row[i * n + j] -= c
                rows.append(row)
    return [[[v[i * n + j] for j in range(n)] for i in range(n)] for v in nullspace(rows, n * n)]


def l_integral(A, ell):
    return all(vl(x, ell) >= 0 for r in A for x in r)


def l_unimodular(A, ell):
    return l_integral(A, ell) and vl(mdet(A), ell) == 0


# ----------------------------------------------------------------------------
# Bruhat-Tits vertices: column-HNF lattices, fast integral stability test
# ----------------------------------------------------------------------------
def tuples(r, n):
    if n == 0:
        return [()]
    return [(e,) + t for e in range(r + 1) for t in tuples(r, n - 1)]


def upper_inverse_adj(B):
    n = len(B)
    inv = [[Fr(0)] * n for _ in range(n)]
    for i in range(n - 1, -1, -1):
        inv[i][i] = Fr(1, B[i][i])
        for j in range(i + 1, n):
            s = sum((B[i][k] * inv[k][j] for k in range(i + 1, j + 1)), Fr(0))
            inv[i][j] = -s / B[i][i]
    det = 1
    for i in range(n):
        det *= B[i][i]
    adj = [[int(inv[i][j] * det) for j in range(n)] for i in range(n)]
    return adj, det


def enum_hnf(n, ell, r):
    """All primitive sublattices of Z_l^n in column HNF with diagonal l^e_i, 0<=e_i<=r.
    Each homothety class meeting this window appears exactly once."""
    out = []
    pos = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for exps in tuples(r, n):
        ranges = [ell ** exps[i] for (i, j) in pos]
        total = 1
        for rg in ranges:
            total *= rg
        for code in range(total):
            B = [[0] * n for _ in range(n)]
            for i in range(n):
                B[i][i] = ell ** exps[i]
            c = code
            for (i, j), rg in zip(pos, ranges):
                B[i][j] = c % rg
                c //= rg
            if not any(B[i][j] % ell for i in range(n) for j in range(i, n)):
                continue
            adj, det = upper_inverse_adj(B)
            out.append((B, adj, sum(exps), exps))
    return out


def lat_key(lat):
    return tuple(tuple(r) for r in lat[0])


def is_diag_lat(lat):
    B = lat[0]
    n = len(B)
    return all(B[i][j] == 0 for i in range(n) for j in range(i + 1, n))


def gen_prep(g, ell, Kmax=40):
    s = 0
    for r in g:
        for x in r:
            if x != 0:
                s = max(s, -vl(x, ell))
    M = ell ** Kmax
    G = []
    for r in g:
        row = []
        for x in r:
            y = Fr(x) * Fr(ell) ** s
            row.append(y.numerator * pow(y.denominator, -1, M) % M)
        G.append(row)
    return (G, s)


def stable(lat, gp, ell):
    B, adj, E, _ = lat
    G, s = gp
    mod = ell ** (E + s)
    n = len(B)
    GB = [[sum(G[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if sum(adj[i][k] * GB[k][j] for k in range(n)) % mod:
                return False
    return True


def fix_set(lats, gens, ell):
    gps = [gen_prep(g, ell) for g in gens]
    return [lat for lat in lats if all(stable(lat, gp, ell) for gp in gps)]


def keyset(lats):
    return set(lat_key(l) for l in lats)


# ============================================================================
# Section A: 3x3 Heisenberg-Kummer-Massey extension in B(PGL_3(Q_l))
# ============================================================================
def heis_gens(ell, u, alpha=None, beta=None, nu=None, cunit=1):
    """t = diag(u^2,u,1) (graded pieces Z(2),Z(1),Z with chi = u); A: Kummer class a
    in slot (1,2) of size l^alpha; B: Kummer class b in slot (2,3) of size l^beta;
    C: corner (1,3) of size cunit*l^nu."""
    gens = [diag(u * u, u, 1)]
    if alpha is not None:
        gens.append(Eij(3, 0, 1, Fr(ell) ** alpha))
    if beta is not None:
        gens.append(Eij(3, 1, 2, Fr(ell) ** beta))
    if nu is not None:
        gens.append(Eij(3, 0, 2, Fr(cunit) * Fr(ell) ** nu))
    return gens


def inreg(x, y, alpha, beta, nu):
    a = INF if alpha is None else alpha
    b = INF if beta is None else beta
    n = INF if nu is None else nu
    gam = min(n, a + b)
    return x >= -a and y >= -b and x + y >= -gam


def region3(e, alpha, beta, nu):
    return inreg(e[1] - e[0], e[2] - e[1], alpha, beta, nu)


def tips(alpha, beta, nu, R=14):
    pts = set((x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if inreg(x, y, alpha, beta, nu))
    return sorted((x, y) for (x, y) in pts if (x - 1, y) not in pts and (x, y - 1) not in pts)


def words(gens, maxlen):
    letters = list(gens) + [minv(g) for g in gens]
    out = [ident(len(gens[0]))]
    frontier = [ident(len(gens[0]))]
    for _ in range(maxlen):
        nxt = []
        for w in frontier:
            for g in letters:
                nxt.append(mmul(w, g))
        out.extend(nxt)
        frontier = nxt
    return out


def section_A():
    section("A. Q1: 3x3 Heisenberg-Kummer-Massey extension, Fix(H) in B(PGL_3(Q_l))")
    data = {}
    for ell, r, u in ((5, 2, 2), (7, 1, 3)):
        lats = enum_hnf(3, ell, r)
        dlats = [l for l in lats if is_diag_lat(l)]
        print("  l=%d: %d primitive HNF vertices in window r=%d, %d apartment vertices" % (ell, len(lats), r, len(dlats)))
        t = diag(u * u, u, 1)
        res = sorted(set([u * u % ell, u % ell, 1]))
        check("A1 l=%d: torus residues u^2,u,1 pairwise distinct mod l" % ell, len(res) == 3, "u=%d" % u)
        fixt = fix_set(lats, [t], ell)
        check("A1 l=%d: Fix(t) = standard apartment exactly (brute force)" % ell,
              keyset(fixt) == keyset(dlats), "%d fixed" % len(fixt))
        data[ell] = (lats, dlats, fixt, u)

    # case table at l = 5, r = 2 (restricted to Fix(t), which is the apartment)
    ell = 5
    lats, dlats, fixt, u = data[5]
    cases = [
        ("(i) split", None, None, None, 1),
        ("(ii-a) only a non-split", 0, None, None, 1),
        ("(ii-b) a,b non-split, corner forced", 0, 0, None, 1),
        ("(iii) corner nu=-1", 0, 0, -1, 1),
        ("(iii) corner nu=-2", 0, 0, -2, 1),
        ("(iii) alpha=beta=1, nu=1", 1, 1, 1, 1),
        ("corner nu=3 >= alpha+beta", 0, 0, 3, 1),
        ("corner nu=-1, unit 2", 0, 0, -1, 2),
        ("corner nu=-1, unit 1+l", 0, 0, -1, 6),
        ("corner nu=-2, unit 3", 0, 0, -2, 3),
    ]
    fixes = {}
    for name, a, b, n, cu in cases:
        gens = heis_gens(ell, u, a, b, n, cu)
        fh = fix_set(fixt, gens[1:], ell)
        pred = [l for l in dlats if region3(l[3], a, b, n)]
        fixes[name] = keyset(fh)
        check("A2 l=5 %s: brute-force Fix = closed-form region" % name, keyset(fh) == keyset(pred),
              "%d vertices" % len(fh))
    check("A3 corner with v(z) >= alpha+beta is invisible: Fix(nu=3) = Fix(no corner)",
          fixes["corner nu=3 >= alpha+beta"] == fixes["(ii-b) a,b non-split, corner forced"])
    check("A3 corner nu=-1 visible: Fix(nu=-1) strictly smaller than Fix(no corner)",
          fixes["(iii) corner nu=-1"] < fixes["(ii-b) a,b non-split, corner forced"])
    for nm in ("corner nu=-1, unit 2", "corner nu=-1, unit 1+l"):
        check("A4 unit-scaled corner leaves Fix unchanged: %s" % nm, fixes[nm] == fixes["(iii) corner nu=-1"])
    check("A4 unit-scaled corner leaves Fix unchanged: nu=-2, unit 3",
          fixes["corner nu=-2, unit 3"] == fixes["(iii) corner nu=-2"])

    # l = 7 window
    lats7, dlats7, fixt7, u7 = data[7]
    for name, a, b, n in (("(ii-b)", 0, 0, None), ("(iii) nu=-1", 0, 0, -1), ("(ii-a)", 0, None, None)):
        gens = heis_gens(7, u7, a, b, n)
        fh = fix_set(fixt7, gens[1:], 7)
        pred = [l for l in dlats7 if region3(l[3], a, b, n)]
        check("A2 l=7 %s: brute-force Fix = closed-form region" % name, keyset(fh) == keyset(pred), "%d" % len(fh))

    # Hom / End dimensions over Q (free group on the generators)
    g_split = heis_gens(5, 2)
    g_a = heis_gens(5, 2, 0)
    g_ab = heis_gens(5, 2, 0, 0)
    g_abc = heis_gens(5, 2, 0, 0, -1)
    check("A5 End(split) has dim 3 (not a division algebra)", hom_dim(g_split, g_split) == 3)
    check("A5 End(only a) has dim 2 (not a division algebra)", hom_dim(g_a, g_a) == 2)
    check("A5 End(a,b) has dim 1 (division)", hom_dim(g_ab, g_ab) == 1)
    check("A5 End(a,b,corner) has dim 1 (division)", hom_dim(g_abc, g_abc) == 1)
    for cu in (2, 6, Fr(3, 7)):
        g2 = heis_gens(5, 2, 0, 0, -1, cu)
        check("A4 Hom(rho, rho_u) = 0 for corner unit u=%s (non-isomorphic, same Fix)" % cu,
              hom_dim(g_abc, g2) == 0)
    check("A4 Hom(rho, rho) = 1 for corner unit u=1", hom_dim(g_abc, heis_gens(5, 2, 0, 0, -1, 1)) == 1)

    # trace blindness of the corner
    W1 = words(g_abc, 3)
    W2 = words(heis_gens(5, 2, 0, 0, -1, 2), 3)
    W3 = words(g_ab + [ident(3)], 3)
    check("A11 traces of all %d words (|w|<=3) equal for corner u=1 and u=2" % len(W1),
          all(mtrace(x) == mtrace(y) for x, y in zip(W1, W2)))
    check("A11 traces equal with corner replaced by identity",
          all(mtrace(x) == mtrace(y) for x, y in zip(W1, W3)))

    # commutator forces the corner: [A,B] = I + l^(alpha+beta) E13
    for al, be in ((0, 0), (1, 2), (2, 1), (-1, 3)):
        A = Eij(3, 0, 1, Fr(5) ** al)
        B = Eij(3, 1, 2, Fr(5) ** be)
        comm = mmuls(A, B, minv(A), minv(B))
        check("A6 [A,B] = I + l^(%d) E13 (cup product forces a corner of valuation alpha+beta)" % (al + be),
              meq(comm, Eij(3, 0, 2, Fr(5) ** (al + be))))

    # tip sets, barycentres: the truncated Weyl sector
    cnt = 0
    okall = True
    okbary = True
    okvert = True
    for a in range(0, 3):
        for b in range(0, 3):
            for n in range(-3, 6):
                T = tips(a, b, n)
                tau = max(0, a + b - n)
                cnt += 1
                if len(T) != tau + 1:
                    okall = False
                bx = Fr(sum(p[0] for p in T), len(T))
                by = Fr(sum(p[1] for p in T), len(T))
                if (bx, by) != (Fr(-a) + Fr(tau, 2), Fr(-b) + Fr(tau, 2)):
                    okbary = False
                if ((bx.denominator == 1) != (tau % 2 == 0)):
                    okvert = False
    check("A7 tip set has exactly tau+1 vertices, tau = max(0, alpha+beta-nu) (%d parameter triples)" % cnt, okall)
    check("A7 barycentre of tip set = (-alpha + tau/2, -beta + tau/2): corner shifts it along (1,1)", okbary)
    check("A7 canonical barycentre is a vertex iff tau is even", okvert)
    check("A7 tau = 0: unique apex (-alpha,-beta) for alpha=1,beta=2,nu=5", tips(1, 2, 5) == [(-1, -2)])
    check("A7 split / one-sided cases have no tip inside the window (unbounded below)",
          all(abs(p[0]) == 14 or abs(p[1]) == 14 for p in tips(None, None, None)) and
          all(abs(p[0]) == 14 or abs(p[1]) == 14 for p in tips(0, None, None)))
    T110 = tips(1, 1, 0)
    check("A7 Fix is unbounded: tip + N(1,0) and tip + N(0,1) stay in the region (sector directions)",
          len(T110) == 3 and all(inreg(p[0] + N, p[1], 1, 1, 0) and inreg(p[0], p[1] + N, 1, 1, 0)
                                 for p in T110 for N in range(0, 40)), "tips %s" % T110)

    # gauge: diagonal automorphisms of the graded pieces
    def entries(gens):
        return gens[1][0][1], gens[2][1][2], gens[3][0][2]
    base = heis_gens(5, 2, 1, 0, -1, 2)
    a0, b0, z0 = entries(base)
    zeta0 = z0 / (a0 * b0)
    tau0 = max(0, vl(a0, 5) + vl(b0, 5) - vl(z0, 5))
    ok_tr = True
    ok_tau = True
    ok_zeta = True
    gauges = [(0, 1, 3), (2, 0, -1), (-2, 1, 1), (1, 1, 1), (3, -2, 0)]
    for dl in gauges:
        D = diag(*[Fr(5) ** d for d in dl])
        g2 = [mmuls(minv(D), g, D) for g in base]
        a1, b1, z1 = entries(g2)
        al1, be1, nu1 = vl(a1, 5), vl(b1, 5), vl(z1, 5)
        for x in range(-6, 7):
            for y in range(-6, 7):
                e = (0, x, x + y)
                e_shift = (e[0] + dl[0], e[1] + dl[1], e[2] + dl[2])
                if region3(e, al1, be1, nu1) != region3(e_shift, 1, 0, -1):
                    ok_tr = False
        if max(0, al1 + be1 - nu1) != tau0:
            ok_tau = False
        if z1 / (a1 * b1) != zeta0:
            ok_zeta = False
    check("A8 diagonal l-power gauge translates Fix by -delta (5 gauges, 169 apartment points each)", ok_tr)
    check("A8 truncation depth tau is gauge invariant", ok_tau)
    check("A8 zeta = z/(a b) is invariant under l-power gauges", ok_zeta)
    ok_z2 = True
    for dv in ((Fr(3, 7), Fr(10), Fr(-2, 9)), (Fr(11), Fr(1, 13), Fr(4)), (Fr(-1), Fr(25, 3), Fr(6, 5))):
        D = diag(*dv)
        g2 = [mmuls(minv(D), g, D) for g in base]
        a1, b1, z1 = entries(g2)
        if z1 / (a1 * b1) != zeta0:
            ok_z2 = False
    check("A8 zeta invariant under arbitrary rational diagonal gauges (non-units included)", ok_z2,
          "zeta = %s" % zeta0)
    check("A8 Fix reads only v_l(zeta) = nu - alpha - beta = -tau", vl(zeta0, 5) == -tau0, "v=%d" % vl(zeta0, 5))
    bu = heis_gens(5, 2, 1, 0, -1, 1)
    a2, b2, z2 = entries(bu)
    check("A8 unit-scaled corner multiplies zeta by the unit (2): unit part is invisible to Fix",
          z0 / (a0 * b0) == 2 * (z2 / (a2 * b2)) and unit_part(zeta0, 5) != unit_part(z2 / (a2 * b2), 5))

    # l = 3: chi^2 = 1 mod 3 forces a collision
    check("A9 l=3: u^2 = 1 mod 3 for every 3-adic unit residue (gr Z(2) and Z collide mod 3)",
          all((uu * uu) % 3 == 1 for uu in (1, 2, 4, 5, 7, 8)))
    lats3 = enum_hnf(3, 3, 2)
    f3 = fix_set(lats3, [diag(4, 2, 1)], 3)
    nd3 = [l for l in f3 if not is_diag_lat(l)]
    check("A9 l=3: Fix(diag(4,2,1)) leaves the apartment (non-apartment fixed vertices exist)",
          len(nd3) > 0, "%d of %d fixed vertices off the apartment" % (len(nd3), len(f3)))

    # pure unipotent (no torus): spill-out
    fu = fix_set(lats, heis_gens(5, 2, 0, 0)[1:], 5)
    ndu = [l for l in fu if not is_diag_lat(l)]
    check("A10 without the torus, Fix(<A,B>) is not contained in an apartment", len(ndu) > 0,
          "%d off-apartment of %d" % (len(ndu), len(fu)))


# ============================================================================
# Section B: 4x4 elliptic biextension E_{P,Q} in B(PGL_4(Q_l))
# ============================================================================
PSI4 = Mx([[0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]])


def U_klingen(c2, c3):
    """Klingen unipotent: column c = (c2,c3) in slots (2,4),(3,4); row r = (-c3, c2)."""
    U = ident(4)
    U[1][3] = Fr(c2)
    U[2][3] = Fr(c3)
    U[0][1] = Fr(-c3)
    U[0][2] = Fr(c2)
    return U


def bi_gens(ell, alpha=None, beta=None, nu=None, cunit=1, sd_beta=None):
    gens = [diag(8, 2, 4, 1), Eij(4, 1, 2), Eij(4, 2, 1)]
    chis = [8, 1, 1]
    if alpha is not None:
        gens.append(Eij(4, 0, 1, Fr(ell) ** alpha))
        chis.append(1)
    if beta is not None:
        gens.append(Eij(4, 1, 3, Fr(ell) ** beta))
        chis.append(1)
    if sd_beta is not None:
        gens.append(U_klingen(Fr(ell) ** sd_beta, 0))
        chis.append(1)
    if nu is not None:
        gens.append(Eij(4, 0, 3, Fr(cunit) * Fr(ell) ** nu))
        chis.append(1)
    return gens, chis


def region4(e, alpha, beta, nu):
    if e[1] != e[2]:
        return False
    return inreg(e[1] - e[0], e[3] - e[1], alpha, beta, nu)


def section_B():
    section("B. Q1: 4x4 elliptic biextension (gr Z_l(1), T_l E, Z_l) in B(PGL_4(Q_l))")
    ell = 5
    lats = enum_hnf(4, ell, 1)
    dl = [l for l in lats if is_diag_lat(l)]
    print("  l=5: %d primitive HNF vertices (r=1), %d apartment vertices" % (len(lats), len(dl)))
    check("B1 torus diag(8,2,4,1): residues 3,2,4,1 mod 5 pairwise distinct, and 2*4 = 8 (det T_l E = chi)",
          len(set([8 % 5, 2, 4, 1])) == 4 and 2 * 4 == 8)
    ft = fix_set(lats, [diag(8, 2, 4, 1)], ell)
    check("B1 Fix(t) = standard apartment of PGL_4 (brute force)", keyset(ft) == keyset(dl), "%d" % len(ft))
    fm = fix_set(ft, [Eij(4, 1, 2), Eij(4, 2, 1)], ell)
    slice_ = [l for l in dl if l[3][1] == l[3][2]]
    check("B2 adding middle SL_2 forces k2 = k3: Fix lies in the Levi flat (unique T_l E lattice)",
          keyset(fm) == keyset(slice_), "%d" % len(fm))
    cases = [
        ("split", None, None, None, 1, None),
        ("2-step row+column", 0, 0, None, 1, None),
        ("3-step corner nu=-1", 0, 0, -1, 1, None),
        ("3-step corner nu=-1 unit 2", 0, 0, -1, 2, None),
        ("self-dual E_{P,P} (Klingen) nu=-1", None, None, -1, 1, 0),
        ("self-dual E_{P,P} nu=0 (corner invisible)", None, None, 0, 1, 0),
    ]
    fx = {}
    for name, a, b, n, cu, sd in cases:
        gens, chis = bi_gens(ell, a, b, n, cu, sd)
        fh = fix_set(fm, gens[3:], ell)
        aa, bb = (a, b) if sd is None else (sd, sd)
        pred = [l for l in slice_ if region4(l[3], aa, bb, n)]
        fx[name] = keyset(fh)
        check("B3 %s: brute-force Fix = closed-form truncated sector" % name, keyset(fh) == keyset(pred),
              "%d" % len(fh))
    check("B4 unit-scaled corner leaves Fix unchanged", fx["3-step corner nu=-1"] == fx["3-step corner nu=-1 unit 2"])
    gs, _ = bi_gens(ell)
    g2, _ = bi_gens(ell, 0, 0)
    g3, _ = bi_gens(ell, 0, 0, -1)
    g3u, _ = bi_gens(ell, 0, 0, -1, 2)
    check("B4 End(split biextension) has dim 3", hom_dim(gs, gs) == 3)
    check("B4 End(2-step) has dim 1", hom_dim(g2, g2) == 1)
    check("B4 End(3-step) has dim 1", hom_dim(g3, g3) == 1)
    check("B4 Hom(rho, rho_u) = 0 for corner unit 2: same Fix, non-isomorphic", hom_dim(g3, g3u) == 0)

    # self-duality (Klingen / GSp_4)
    gsd, csd = bi_gens(ell, None, None, -1, 1, 0)
    okeq = all(meq(mmuls(transpose(g), PSI4, g), mscale(PSI4, c)) for g, c in zip(gsd, csd))
    check("B5 E_{P,P} generators satisfy g^T psi g = chi(g) psi (psi alternating, antidiagonal)", okeq)
    forms = equivariant_forms(gsd, csd, 1)
    check("B5 E_{P,P}: space of twist-(1) equivariant pairings is 1-dimensional", len(forms) == 1)
    if len(forms) == 1:
        f = forms[0]
        lam = None
        for i in range(4):
            for j in range(4):
                if PSI4[i][j] != 0:
                    lam = f[i][j] / PSI4[i][j]
        check("B5 the unique pairing is a multiple of psi and alternating",
              lam is not None and meq(f, mscale(PSI4, lam)) and meq(transpose(f), mscale(f, -1)))
    gpq, cpq = bi_gens(ell, 0, 1, -1)
    check("B5 E_{P,Q} (independent row/column): no twist-(1) self-duality (dim 0)",
          len(equivariant_forms(gpq, cpq, 1)) == 0)
    check("B5 psi is integrally perfect on the standard lattice: det = 1", mdet(PSI4) == 1)
    Bt = diag(1, 1, 1, 5)
    check("B5 on diag(1,1,1,l) the pairing has v(det) = 2, not = 0 mod 4: no rescaling makes it perfect",
          vl(mdet(mmuls(transpose(Bt), PSI4, Bt)), 5) == 2)
    U1 = U_klingen(1, 0)
    U2 = U_klingen(0, 1)
    cm = mmuls(U1, U2, minv(U1), minv(U2))
    D = madd(cm, ident(4), -1)
    nz = [(i, j) for i in range(4) for j in range(4) if D[i][j] != 0]
    check("B6 [U_(1,0), U_(0,1)] is central: only the corner (1,4) is non-zero (Weil-pairing cup)",
          nz == [(0, 3)], "corner = %s" % (D[0][3] if nz else 0))



# ============================================================================
# Section C: Q2 -- product formula versus archimedean data
# ============================================================================
def factor_small(n):
    n = abs(int(n))
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def primes_of(*xs):
    ps = set()
    for x in xs:
        x = Fr(x)
        if x != 0:
            ps |= set(factor_small(x.numerator)) | set(factor_small(x.denominator))
    return sorted(ps)


def abs_p(x, p):
    return Fr(p) ** (-vl(x, p))


def pf_product(c):
    c = Fr(c)
    prod = abs(c)
    for p in primes_of(c):
        prod *= abs_p(c, p)
    return prod


# -- rigorous rational enclosures of natural logarithms (no floats) ----------
PREC = 2 ** 128


def rdown(x):
    return Fr((x.numerator * PREC) // x.denominator, PREC)


def rup(x):
    return Fr(-((-x.numerator * PREC) // x.denominator), PREC)


def atanh_ln(f, J=44):
    """enclosure of ln f for rational 1 <= f <= 2 via ln f = 2 atanh((f-1)/(f+1))."""
    s = (f - 1) / (f + 1)
    s2 = s * s
    term = s
    S = Fr(0)
    for j in range(J):
        S += term / (2 * j + 1)
        term *= s2
    tail = 2 * term / ((2 * J + 1) * (1 - s2))
    return rdown(2 * S), rup(2 * S + tail)


LN2 = atanh_ln(Fr(2))


def ln_int(m):
    m = int(m)
    k = m.bit_length() - 1
    if k <= 90:
        lo, hi = atanh_ln(Fr(m, 2 ** k))
    else:
        q = m >> (k - 90)
        lo = atanh_ln(Fr(q, 2 ** 90))[0]
        hi = atanh_ln(Fr(q + 1, 2 ** 90))[1]
    return rdown(k * LN2[0] + lo), rup(k * LN2[1] + hi)


def ln_enc(x):
    x = Fr(x)
    nl, nh = ln_int(x.numerator)
    dl, dh = ln_int(x.denominator)
    return nl - dh, nh - dl


# -- elliptic curve arithmetic (long Weierstrass form) ----------------------
def ec_add(P, Q, a):
    a1, a2, a3, a4, a6 = a
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def b_inv(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def disc(a):
    b2, b4, b6, b8 = b_inv(a)
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def shift_x(a, r):
    """substitution x = x' + r."""
    a1, a2, a3, a4, a6 = a
    return (a1, a2 + 3 * r, a3 + r * a1, a4 + 2 * r * a2 + 3 * r * r, a6 + r * a4 + r * r * a2 + r ** 3)


def on_curve(P, a):
    a1, a2, a3, a4, a6 = a
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def poly_eval(cs, x):
    v = Fr(0)
    for c in cs:
        v = v * x + c
    return v


def root_brackets(cs, lo, hi, step, iters):
    out = []
    x = Fr(lo)
    prev = poly_eval(cs, x)
    while x < hi:
        x2 = x + step
        cur = poly_eval(cs, x2)
        if prev == 0 or prev * cur < 0:
            a, b = x, x2
            fa = prev
            for _ in range(iters):
                m = (a + b) / 2
                fm = poly_eval(cs, m)
                if fa == 0:
                    b = a
                    break
                if fa * fm <= 0:
                    b = m
                else:
                    a, fa = m, fm
            out.append((a, b))
        x, prev = x2, cur
    return out


def poly_bounds_pos(cs_low, s0, s1):
    """bounds of sum c_k s^k on [s0,s1], 0 <= s0 <= s1 (monotone monomials)."""
    lo = Fr(0)
    hi = Fr(0)
    for k, c in enumerate(cs_low):
        if c >= 0:
            lo += c * s0 ** k
            hi += c * s1 ** k
        else:
            lo += c * s1 ** k
            hi += c * s0 ** k
    return lo, hi


def tate_lambda(xp, N, bp, Mb):
    """enclosure of the archimedean local height (Silverman normalisation) via Tate's
    series on a model where x' > 0 on E(R); returns (lo, hi, ok)."""
    b2, b4, b6, b8 = [int(Fr(b)) for b in bp]
    xp = Fr(xp)
    A, B = xp.numerator, xp.denominator
    ok = A > 0 and B > 0
    lo, hi = ln_enc(xp)
    lo, hi = lo / 2, hi / 2
    for n in range(N):
        phi = A ** 4 - b4 * A * A * B * B - 2 * b6 * A * B ** 3 - b8 * B ** 4
        if phi <= 0 or A <= 0:
            ok = False
            break
        pl, ph = ln_int(phi)
        al, ah = ln_int(A)
        w = Fr(1, 8 * 4 ** n)
        lo += w * (pl - 4 * ah)
        hi += w * (ph - 4 * al)
        psi = B * (4 * A ** 3 + b2 * A * A * B + 2 * b4 * A * B * B + b6 * B ** 3)
        g = gcd(phi, psi)
        A, B = phi // g, psi // g
        if B < 0:
            A, B = -A, -B
        lo, hi = rdown(lo), rup(hi)
    tail = Fr(1, 4 ** N) * Mb / 6
    return lo - tail, hi + tail, ok


def section_C():
    section("C. Q2: product formula versus archimedean data")
    # C1 product formula and the apex-coordinate functional
    cs = [Fr(12), Fr(3, 50), Fr(-7, 18), Fr(2) ** 106, Fr(1001, 1024), Fr(-37)]
    check("C1 product formula prod_v |c|_v = 1 exactly for 6 rationals", all(pf_product(c) == 1 for c in cs))
    okk = True
    for c in cs:
        k0 = {p: -vl(c, p) for p in primes_of(c)}
        val = abs(c)
        for p, k in k0.items():
            val *= Fr(p) ** k
        if val != 1:
            okk = False
    check("C1 completed apex functional prod_l l^{k0(l)} * |c|_inf = 1 (k0 = -v_l(c)): identically 0 in log",
          okk)
    okg = all(pf_product(lam * c) == pf_product(c) for lam in (Fr(2), Fr(5, 3), Fr(-11)) for c in cs)
    check("C1 global gauge c -> lambda c leaves the completed functional fixed (it was already 0)", okg)
    idele = {2: Fr(2), 3: Fr(1), 5: Fr(1)}
    nrm = Fr(1)
    for p, cv in idele.items():
        nrm *= abs_p(cv, p)
    check("C1 independent local normalisations (an idele, here c_2 = 2) give norm 1/2 != 1: not an invariant",
          nrm == Fr(1, 2))
    check("C1 local unit gauges are invisible (|7|_3 = 1): only non-unit local gauges move the sum",
          abs_p(7, 3) == 1 and abs_p(9, 3) == Fr(1, 9))

    # C2 heights on P^1 as sums of local Busemann terms
    def ord_L(B, w, p):
        Bi = minv(B)
        co = [Bi[0][0] * w[0] + Bi[0][1] * w[1], Bi[1][0] * w[0] + Bi[1][1] * w[1]]
        return min(vl(co[0], p), vl(co[1], p))

    def H_sq(w, lat=None, arch="max"):
        """square of the adelic height of [w0:w1] (exact rational)."""
        ps = set(primes_of(w[0], w[1]))
        if lat is not None:
            ps.add(lat[0])
        fin = Fr(1)
        for p in sorted(ps):
            if lat is not None and p == lat[0]:
                o = ord_L(lat[1], w, p)
            else:
                o = min(vl(w[0], p), vl(w[1], p))
            fin *= Fr(p) ** (-o)
        if arch == "max":
            ar = max(w[0] * w[0], w[1] * w[1])
        elif arch == "L2":
            ar = w[0] * w[0] + w[1] * w[1]
        else:
            A = arch
            ar = A[0][0] * w[0] * w[0] + 2 * A[0][1] * w[0] * w[1] + A[1][1] * w[1] * w[1]
        return fin * fin * ar

    pts = [(Fr(1), Fr(0)), (Fr(3), Fr(4)), (Fr(-5), Fr(12)), (Fr(7), Fr(2)), (Fr(1), Fr(1)), (Fr(9), Fr(-25))]
    lams = [Fr(2), Fr(3, 5), Fr(-7), Fr(1, 12), Fr(250)]
    Lx = (3, Mx([[3, 1], [0, 1]]))
    Ah = Mx([[2, 1], [1, 3]])
    okinv = True
    for w in pts:
        for lam in lams:
            lw = (lam * w[0], lam * w[1])
            for lat in (None, Lx):
                for arch in ("max", "L2", Ah):
                    if H_sq(lw, lat, arch) != H_sq(w, lat, arch):
                        okinv = False
    check("C2 adelic heights are independent of the representative w (product formula): 6 pts x 5 lambda x 6 metrics",
          okinv)
    tree = [(Mx(l[0]), l[3]) for l in enum_hnf(2, 3, 3)]
    L0 = ident(2)
    okb = True
    cntb = 0
    for B, ex in tree:
        M = mmul(minv(L0), B)
        emin = min(vl(x, 3) for r in M for x in r)
        dist = vl(mdet(M), 3) - 2 * emin
        for w in pts:
            dlt = ord_L(B, w, 3) - ord_L(L0, w, 3)
            cntb += 1
            if abs(dlt) > dist:
                okb = False
    check("C2 changing the lattice at l=3 changes the local height by at most d(L,L0) log 3 (%d cases)" % cntb, okb)

    # C3 archimedean metric non-uniqueness
    prim = [(Fr(a), Fr(b)) for a in range(-6, 7) for b in range(-6, 7) if gcd(a, b) == 1]
    ratios = set()
    okr = True
    for w in prim:
        r2 = H_sq(w, None, "L2") / H_sq(w, None, "max")
        ratios.add(r2)
        if not (1 <= r2 <= 2):
            okr = False
    check("C3 H_L2^2 / H_max^2 lies in [1,2] for all %d primitive points" % len(prim), okr)
    check("C3 the ratio is not constant (%d distinct values): no global scalar reconciles the two metrics" % len(ratios),
          len(ratios) > 1)

    # C4 dynamical selection: squaring map = [2] on G_m
    def sq(w):
        return (w[0] * w[0], w[1] * w[1])
    okd = True
    okl2 = True
    okt = True
    for w in prim:
        if H_sq(sq(w)) != H_sq(w) ** 2:
            okd = False
        if w[0] != 0 and w[1] != 0:
            q = H_sq(sq(w), None, "L2") / H_sq(w, None, "L2") ** 2
            if not (Fr(1, 2) <= q < 1):
                okl2 = False
        v = w
        for n in range(1, 6):
            v = sq(v)
            q2 = H_sq(v, None, "L2") / H_sq(v, None, "max")
            if not (1 <= q2 <= 2):
                okt = False
    check("C4 max-metric is phi-invariant: H_max(phi w) = H_max(w)^2 exactly (phi = squaring)", okd)
    check("C4 L2-metric is not phi-invariant: defect ratio in [1/2, 1), never 1 off the axes", okl2)
    check("C4 Tate limit: H_L2(phi^n w)^2 / H_max(phi^n w)^2 in [1,2] for n <= 5, so 2^-n h_L2 -> h_max", okt)

    # C4b Kummer / G_m toy
    def mdiv(b, ell):
        f = {}
        for p, e in factor_small(Fr(b).numerator).items():
            f[p] = e
        for p, e in factor_small(Fr(b).denominator).items():
            f[p] = -e
        g = 0
        for e in f.values():
            g = gcd(g, e)
        return vl(g, ell) if g else INF

    def Hgm(b):
        b = Fr(b)
        return max(abs(b.numerator), b.denominator)
    bs = [Fr(2), Fr(3), Fr(6), Fr(5, 3), Fr(3, 5)]
    check("C4b coefficient-place data: m_l(b) = 0 for l in {3,5,7} and all five b (identical Kummer images)",
          all(mdiv(b, l) == 0 for b in bs for l in (3, 5, 7)))
    check("C4b yet the heights H(b) = 2, 3, 6, 5, 5 are not all equal", [Hgm(b) for b in bs] == [2, 3, 6, 5, 5])
    check("C4b b in {2,3,6}: every finite local height log+|b|_p vanishes; the height is purely archimedean",
          all(max(0, -vl(b, p)) == 0 for b in bs[:3] for p in primes_of(b)))
    check("C4b G_m: |b|_inf = prod_p p^{v_p(b)} (signed finite data fix the archimedean log via PF)",
          all(abs(b) == eval_signed(b) for b in bs))
    check("C4b toric canonical height is linear: H(b^n) = H(b)^|n| for n in {2,3,-2,5}",
          all(Hgm(b ** n) == Hgm(b) ** abs(n) for b in bs for n in (2, 3, -2, 5)))

    # C5 Kempf-Ness for the real 3-step Heisenberg
    for hc in (Fr(0), Fr(1), Fr(5, 2)):
        Ms = [Eij(3, 0, 1), Eij(3, 1, 2), Eij(3, 0, 2, hc)] if hc != 0 else [Eij(3, 0, 1), Eij(3, 1, 2)]
        base = 3 * len(Ms)

        def Phi(H):
            Hi = minv(H)
            return sum((mtrace(mmuls(H, M, Hi, transpose(M))) for M in Ms), Fr(0))
        vals = []
        okf = True
        for k in range(1, 9):
            t = Fr(1, 2 ** k)
            v = Phi(diag(t * t, t, 1))
            vals.append(v)
            if v != base + 2 * t + (hc * hc * t * t if hc != 0 else 0):
                okf = False
        check("C5 h=%s: Phi(diag(t^2,t,1)) = %d + 2t + h^2 t^2 exactly (corner enters only at order t^2)" % (hc, base),
              okf)
        check("C5 h=%s: Phi > %d strictly and decreasing along t = 2^-k: infimum approached, not attained" % (hc, base),
              all(v > base for v in vals) and all(vals[i] > vals[i + 1] for i in range(len(vals) - 1)))
        oks = True
        for Aq in (Mx([[1, 2, 0], [0, 1, 3], [1, 0, 1]]), Mx([[2, 1, 1], [1, 3, 0], [0, 1, 1]]), Mx([[1, 1, 1], [0, 2, 1], [0, 0, 3]])):
            H = mmul(transpose(Aq), Aq)
            if Phi(H) < base:
                oks = False
        check("C5 h=%s: Schur bound Phi(H) >= %d on three non-diagonal SPD samples" % (hc, base), oks)
    rows = []
    idx = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

    def symH(v):
        H = zeros(3)
        for (i, j), x in zip(idx, v):
            H[i][j] = x
            H[j][i] = x
        return H
    for M in (Eij(3, 0, 1), Eij(3, 1, 2)):
        cols = []
        for k in range(6):
            v = [Fr(0)] * 6
            v[k] = Fr(1)
            H = symH(v)
            D = madd(mmul(H, M), mmul(transpose(M), H), -1)
            cols.append([D[i][j] for i in range(3) for j in range(3)])
        for r in range(9):
            rows.append([cols[k][r] for k in range(6)])
    ns = nullspace(rows, 6)
    check("C5 normality equations H M = M^T H for both Kummer generators force H_11 = 0: no positive-definite minimizer",
          all(v[0] == 0 for v in ns), "solution space dim %d" % len(ns))

    # C6 a real splitting can kill the corner
    okc = True
    for (a, b, z) in ((Fr(1), Fr(0), Fr(3)), (Fr(0), Fr(2), Fr(-1)), (Fr(2), Fr(5), Fr(7, 3))):
        g = Mx([[1, a, z], [0, 1, b], [0, 0, 1]])
        for T in (Fr(0), Fr(1), Fr(-13, 4)):
            if a != 0:
                p, q = Fr(0), (T - z) / a
            else:
                p, q = (z - T) / b, Fr(0)
            uu = Mx([[1, p, Fr(1, 2)], [0, 1, q], [0, 0, 1]])
            g2 = mmuls(minv(uu), g, uu)
            if g2[0][2] != T or g2[0][1] != a or g2[1][2] != b:
                okc = False
    check("C6 non-split (a,b) != 0: a unipotent change of real splitting sets the corner to any value (0, 1, -13/4)",
          okc)
    okf = True
    for (p, q, r) in ((Fr(1), Fr(2), Fr(3)), (Fr(-5, 2), Fr(7), Fr(0)), (Fr(4), Fr(-1, 3), Fr(9))):
        uu = Mx([[1, p, r], [0, 1, q], [0, 0, 1]])
        for (a, b, z) in ((Fr(2), Fr(3), Fr(5)), (Fr(-1), Fr(4), Fr(0))):
            g = Mx([[1, a, z], [0, 1, b], [0, 0, 1]])
            if mmuls(minv(uu), g, uu)[0][2] != z + a * q - p * b:
                okf = False
    check("C6 corner transforms as z -> z + a q - p b under the splitting change (p, q, r)", okf)
    okinv = all(mmuls(minv(Mx([[1, p, r], [0, 1, q], [0, 0, 1]])), Mx([[1, 0, Fr(11, 7)], [0, 1, 0], [0, 0, 1]]),
                      Mx([[1, p, r], [0, 1, q], [0, 0, 1]]))[0][2] == Fr(11, 7)
                for p in (Fr(1), Fr(-2)) for q in (Fr(3), Fr(1, 5)) for r in (Fr(0), Fr(4)))
    check("C6 split 2-step pieces (a = b = 0): the corner is invariant (a genuine Ext^1(R(0),R(2)) class)", okinv)

    # C7 quaternionic metric (Door 6) and the weight-1 Hodge structure
    def cm(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def cj(x):
        return (x[0], -x[1])

    def herm(h, v, w):
        s = (Fr(0), Fr(0))
        for i in range(2):
            for j in range(2):
                t = cm(cm(v[i], h[i][j]), cj(w[j]))
                s = (s[0] + t[0], s[1] + t[1])
        return s

    def compat_space(Jop):
        tests = [((Fr(1), Fr(0)), (Fr(0), Fr(0))), ((Fr(0), Fr(0)), (Fr(1), Fr(0))),
                 ((Fr(1), Fr(0)), (Fr(1), Fr(0))), ((Fr(1), Fr(0)), (Fr(0), Fr(1)))]
        unk = [(Fr(1), Fr(0), Fr(0), Fr(0)), (Fr(0), Fr(1), Fr(0), Fr(0)),
               (Fr(0), Fr(0), Fr(1), Fr(0)), (Fr(0), Fr(0), Fr(0), Fr(1))]
        cols = []
        for (p, r_, q1, q2) in unk:
            h = [[(p, Fr(0)), (q1, q2)], [(q1, -q2), (r_, Fr(0))]]
            col = []
            for v in tests:
                for w in tests:
                    lhs = herm(h, Jop(v), Jop(w))
                    rhs = cj(herm(h, v, w))
                    col += [lhs[0] - rhs[0], lhs[1] - rhs[1]]
            cols.append(col)
        rows_ = [[cols[k][i] for k in range(4)] for i in range(len(cols[0]))]
        return nullspace(rows_, 4)

    def Jstd(v):
        return ((-v[1][0], v[1][1]), (v[0][0], -v[0][1]))
    ns = compat_space(Jstd)
    check("C7 Door 6 J(z,w) = (-conj w, conj z): J-compatible Hermitian forms are exactly R * I (dim 1)",
          len(ns) == 1 and ns[0][0] == ns[0][1] and ns[0][2] == 0 and ns[0][3] == 0)
    v0 = ((Fr(2), Fr(1)), (Fr(-1), Fr(3)))
    JJ = Jstd(Jstd(v0))
    check("C7 J^2 = -1 on a test vector", JJ == ((-v0[0][0], -v0[0][1]), (-v0[1][0], -v0[1][1])))
    Qf = Mx([[0, 1], [-1, 0]])
    hs = []
    for (x, y) in ((Fr(0), Fr(1)), (Fr(1, 2), Fr(2)), (Fr(-1, 3), Fr(3, 2))):
        C = Mx([[-x / y, 1 / y], [-(x * x + y * y) / y, x / y]])
        om = ((Fr(1), Fr(0)), (x, y))
        Com = (cm((C[0][0], Fr(0)), om[0]), cm((C[0][1], Fr(0)), om[1]))
        Com = ((Com[0][0] + Com[1][0], Com[0][1] + Com[1][1]),)
        Com1 = (cm((C[1][0], Fr(0)), om[0]), cm((C[1][1], Fr(0)), om[1]))
        Com1 = (Com1[0][0] + Com1[1][0], Com1[0][1] + Com1[1][1])
        iom = (cm((Fr(0), Fr(1)), om[0]), cm((Fr(0), Fr(1)), om[1]))
        okw = Com[0] == iom[0] and Com1 == iom[1]
        h = mmul(transpose(C), Qf)
        hs.append(h)

        def JH(v, C=C):
            a_ = cj(v[0])
            b_ = cj(v[1])
            return ((C[0][0] * a_[0] + C[0][1] * b_[0], C[0][0] * a_[1] + C[0][1] * b_[1]),
                    (C[1][0] * a_[0] + C[1][1] * b_[0], C[1][0] * a_[1] + C[1][1] * b_[1]))
        hc_ = [[(h[0][0], Fr(0)), (h[0][1], Fr(0))], [(h[1][0], Fr(0)), (h[1][1], Fr(0))]]
        tv = [((Fr(1), Fr(2)), (Fr(-3), Fr(1))), ((Fr(0), Fr(1)), (Fr(2), Fr(0)))]
        okc2 = all(herm(hc_, JH(v), JH(w)) == cj(herm(hc_, v, w)) for v in tv for w in tv)
        ns2 = compat_space(JH)
        check("C7 tau = %s + %s i: Weil operator C has C(1,tau) = i(1,tau), C^2 = -1, h = C^T Q is SPD with det 1"
              % (x, y), okw and meq(mmul(C, C), mscale(ident(2), -1)) and h[0][0] > 0 and mdet(h) == 1
              and h[0][1] == h[1][0])
        check("C7 tau = %s + %s i: h is J_tau-compatible (J_tau = C o conj) and unique up to scale" % (x, y),
              okc2 and len(ns2) == 1)
    check("C7 the quaternionic J (hence the metric) depends on the Hodge datum tau: h_i != h_{1/2+2i}",
          not meq(hs[0], hs[1]))

    # C9 the rank-one curve 37a1: y^2 + y = x^3 - x, P0 = (0,0)
    a = (Fr(0), Fr(0), Fr(1), Fr(-1), Fr(0))
    check("C9 37a1: discriminant = 37", disc(a) == 37)
    P0 = (Fr(0), Fr(0))
    mult = {}
    Q = None
    for n in range(1, 25):
        Q = ec_add(Q, P0, a)
        mult[n] = Q
    check("C9 nP0 on the curve and != O for n <= 24", all(mult[n] is not None and on_curve(mult[n], a) for n in mult))
    Dn = {}
    oksq = True
    for n, (x, y) in mult.items():
        d = x.denominator
        r_ = isqrt(d)
        if r_ * r_ != d:
            oksq = False
        Dn[n] = r_
    check("C9 x(nP0) = A_n / D_n^2 with D_n an integer (n <= 24)", oksq)
    check("C9 D_n = 1,1,1,1,2,1,3,5,7,4,23,29 for n = 1..12",
          [Dn[n] for n in range(1, 13)] == [1, 1, 1, 1, 2, 1, 3, 5, 7, 4, 23, 29])
    check("C9 strong divisibility gcd(D_m, D_n) = D_gcd(m,n) for m, n <= 24 (elliptic divisibility sequence)",
          all(gcd(Dn[m], Dn[n]) == Dn[gcd(m, n)] for m in range(1, 25) for n in range(1, 25)))
    cnt2 = 1 + sum(1 for x in range(2) for y in range(2) if (y * y + y - x ** 3 + x) % 2 == 0)
    cnt3 = 1 + sum(1 for x in range(3) for y in range(3) if (y * y + y - x ** 3 + x) % 3 == 0)
    check("C9 #E(F_2) = 5 and #E(F_3) = 7 (good primes): E(Q)_tors = 0, so P0 has infinite order",
          cnt2 == 5 and cnt3 == 7 and gcd(cnt2, cnt3) == 1)
    sing = [(x, y) for x in range(37) for y in range(37)
            if (y * y + y - x ** 3 + x) % 37 == 0 and (2 * y + 1) % 37 == 0 and (1 - 3 * x * x) % 37 == 0]
    check("C9 the reduction mod 37 has a unique singular point (5,18)", sing == [(5, 18)])
    okns = True
    for n in range(1, 13):
        x, y = mult[n]
        if x.denominator % 37 == 0:
            continue
        xr = x.numerator * pow(x.denominator, -1, 37) % 37
        yr = y.numerator * pow(y.denominator, -1, 37) % 37
        if (xr, yr) == (5, 18):
            okns = False
    check("C9 nP0 (n <= 12) never reduces to the node: every finite local height is (1/2)max(0, log|x|_p)", okns)
    check("C9 finite local heights of nP0 vanish for n = 1,2,3,4,6 (D_n = 1): sum_p lambda_p = 0",
          all(Dn[n] == 1 for n in (1, 2, 3, 4, 6)))
    for u_ in (Fr(6), Fr(5, 2)):
        Dp = Fr(disc(a)) / u_ ** 12
        check("C9 model change u = %s: Delta' = Delta / u^12 still has prod_v |Delta'|_v = 1 (PF kills the (1/12)log|Delta|_v normalisation)" % u_,
              pf_product(Dp) == 1)

    # C10 Tate's series on the shifted model x' = x + 2
    ash = shift_x(a, Fr(-2))
    check("C10 shifted model x' = x + 2: y^2 + y = x'^3 - 6x'^2 + 11x' - 6 = (x'-1)(x'-2)(x'-3)",
          ash == (Fr(0), Fr(-6), Fr(1), Fr(11), Fr(-6)))
    bp = b_inv(ash)
    check("C10 shifted b-invariants (b2,b4,b6,b8) = (-24, 22, -23, 17)", bp == (-24, 22, -23, 17))
    okshift = all(on_curve((mult[n][0] + 2, mult[n][1]), ash) for n in range(1, 13))
    check("C10 (x+2, y) lies on the shifted model for nP0, n <= 12", okshift)
    psi_c = [4, bp[0], 2 * bp[1], bp[2]]
    br = root_brackets(psi_c, Fr(-4), Fr(6), Fr(1, 8), 44)
    check("C10 psi'(x') = 4x'^3 - 24x'^2 + 44x' - 23 has three real roots, bracketed to width 2^-47",
          len(br) == 3 and all(b_ - a_ <= Fr(1, 2 ** 47) for a_, b_ in br))
    (a1r, b1r), (a2r, b2r), (a3r, b3r) = br
    check("C10 smallest root > 0 (x' >= %s > 0 on E(R)): Tate's series applies" % rdown(a1r).limit_denominator(1000),
          a1r > 0 and poly_eval(psi_c, Fr(0)) < 0)
    cl = [Fr(1), Fr(0), Fr(-bp[1]), Fr(-2 * bp[2]), Fr(-bp[3])]
    hstep = Fr(1, 2 ** 13)
    mins = []
    maxs = []
    for (s_lo, s_hi) in ((1 / b2r, 1 / a1r), (Fr(0), 1 / a3r)):
        s0 = Fr((s_lo.numerator * 2 ** 13) // s_lo.denominator, 2 ** 13)
        while s0 < s_hi:
            lo_, hi_ = poly_bounds_pos(cl, s0, s0 + hstep)
            mins.append(lo_)
            maxs.append(hi_)
            s0 += hstep
    zmin = min(mins)
    zmax = max(maxs)
    check("C10 z(Q) = 1 - b4' s^2 - 2 b6' s^3 - b8' s^4 (s = 1/x') is bounded below by %s > 0 on E(R)"
          % rdown(zmin).limit_denominator(10 ** 4), zmin > 0, "%d interval pieces" % len(mins))
    Mb = max(ln_enc(1 / zmin)[1], ln_enc(zmax)[1])
    check("C10 rigorous sup |log z| <= M with M < 5", Mb < 5, "M <= %s" % rup(Mb).limit_denominator(1000))
    lam = {}
    Nterms = {1: 12, 2: 11, 3: 10, 4: 10, 5: 9, 6: 9, 7: 8, 8: 8}
    okt = True
    for n, N in Nterms.items():
        lo, hi, ok = tate_lambda(mult[n][0] + 2, N, bp, Mb)
        lam[n] = (lo, hi)
        okt = okt and ok
    check("C10 Tate series well defined along the doubling orbits (x' > 0, z > 0 at every step)", okt)
    lo1, hi1 = lam[1]
    check("C10 lambda_inf(P0) enclosed in an interval of width < 2*10^-7", hi1 - lo1 < Fr(2, 10 ** 7),
          "[%s, %s]" % (rdown(lo1).limit_denominator(10 ** 12), rup(hi1).limit_denominator(10 ** 12)))
    check("C10 lambda_inf(P0) > 0: the entire canonical height of P0 is archimedean", lo1 > 0)
    lit = Fr(511114082, 10 ** 10)
    check("C10 2*lambda_inf(P0) contains the literature regulator 0.0511114082 of 37a1 (BSD normalisation)",
          2 * lo1 <= lit <= 2 * hi1)
    okq = True
    for n in range(2, 9):
        dl_, dh_ = ln_int(Dn[n])
        lo_n, hi_n = lam[n][0] + dl_, lam[n][1] + dh_
        if not (lo_n <= n * n * hi1 and n * n * lo1 <= hi_n):
            okq = False
    check("C10 quadraticity: lambda_inf(nP0) + log D_n overlaps n^2 lambda_inf(P0) for n = 2..8", okq)
    okfal = True
    for n in (5, 7, 8):
        if lam[n][0] <= n * n * hi1 and n * n * lo1 <= lam[n][1]:
            okfal = False
    check("C10 dropping the finite term log D_n (n = 5,7,8) breaks quadraticity: the finite part is exactly log D_n",
          okfal)
    for n in (2, 3, 4, 6):
        check("C10 n=%d (D_n = 1): lambda_inf(nP0) alone overlaps n^2 lambda_inf(P0) (finite data contribute 0)" % n,
              lam[n][0] <= n * n * hi1 and n * n * lo1 <= lam[n][1])
    check("C10 naive archimedean term (1/2)log max(1,|x(P0)|) = 0 differs from lambda_inf(P0) > 0 (Neron correction)",
          max(Fr(1), abs(mult[1][0])) == 1 and lo1 > 0)

    # C11 a second rank-one curve with the SAME (trivial) finite-place data: 43a1
    b43 = (Fr(0), Fr(1), Fr(1), Fr(0), Fr(0))
    check("C11 43a1: y^2 + y = x^3 + x^2 has discriminant -43", disc(b43) == -43)
    Q43 = (Fr(0), Fr(0))
    m43 = {}
    Q = None
    for n in range(1, 9):
        Q = ec_add(Q, Q43, b43)
        m43[n] = Q
    check("C11 43a1: x(nP0) integral for n = 1,2,3,4,7 (D_n = 1)",
          all(m43[n][0].denominator == 1 for n in (1, 2, 3, 4, 7)))
    sing43 = [(x, y) for x in range(43) for y in range(43)
              if (y * y + y - x ** 3 - x * x) % 43 == 0 and (2 * y + 1) % 43 == 0 and (-3 * x * x - 2 * x) % 43 == 0]
    okns43 = len(sing43) == 1 and all(
        (m43[n][0].numerator * pow(m43[n][0].denominator, -1, 43) % 43,
         m43[n][1].numerator * pow(m43[n][1].denominator, -1, 43) % 43) != sing43[0]
        for n in range(1, 9) if m43[n][0].denominator % 43 != 0)
    check("C11 43a1: unique node mod 43 and nP0 (n <= 8) avoids it: all finite local heights of P0 vanish", okns43)
    cnt = {}
    for p_ in (2, 3, 5, 7):
        cnt[p_] = 1 + sum(1 for x in range(p_) for y in range(p_) if (y * y + y - x ** 3 - x * x) % p_ == 0)
    b2_, b4_, b6_, b8_ = [int(v) for v in b_inv(b43)]
    divs = [d_ for d_ in range(1, abs(b6_) + 1) if b6_ % d_ == 0]
    cands = [Fr(sg * d_, w_) for sg in (1, -1) for d_ in divs for w_ in (1, 2, 4)]
    no2 = all(poly_eval([4, b2_, 2 * b4_, b6_], c_) != 0 for c_ in cands)
    check("C11 43a1: E(Q)_tors = 0 (odd part: #E(F_2) = 5, 5 does not divide #E(F_3) = 6; 2-part: 4x^3+4x^2+1 has no rational root)",
          cnt[2] == 5 and cnt[3] == 6 and no2)
    ash43 = shift_x(b43, Fr(-2))
    bp43 = b_inv(ash43)
    check("C11 43a1 shifted model x' = x + 2: (b2,b4,b6,b8) = (-20, 16, -15, 11)", bp43 == (-20, 16, -15, 11))
    br43 = root_brackets([4, bp43[0], 2 * bp43[1], bp43[2]], Fr(-4), Fr(6), Fr(1, 8), 44)
    check("C11 43a1: psi' has one real root, bracketed in (0, oo): x' > 0 on E(R)", len(br43) == 1 and br43[0][0] > 0)
    cl43 = [Fr(1), Fr(0), Fr(-bp43[1]), Fr(-2 * bp43[2]), Fr(-bp43[3])]
    mins43 = []
    maxs43 = []
    s0 = Fr(0)
    s_hi = 1 / br43[0][0]
    while s0 < s_hi:
        lo_, hi_ = poly_bounds_pos(cl43, s0, s0 + hstep)
        mins43.append(lo_)
        maxs43.append(hi_)
        s0 += hstep
    check("C11 43a1: z bounded below by a positive rational on E(R)", min(mins43) > 0,
          "z >= %s" % rdown(min(mins43)).limit_denominator(10 ** 4))
    Mb43 = max(ln_enc(1 / min(mins43))[1], ln_enc(max(maxs43))[1])
    lo43, hi43, ok43 = tate_lambda(Fr(2), 12, bp43, Mb43)
    check("C11 43a1: lambda_inf(P0) enclosed, width < 2*10^-7, contains 0.0628165070/2 (literature regulator)",
          ok43 and hi43 - lo43 < Fr(2, 10 ** 7) and 2 * lo43 <= Fr(628165070, 10 ** 10) <= 2 * hi43,
          "[%s, %s]" % (dec(lo43, 12), dec(hi43, 12)))
    check("C11 identical finite-place data (all lambda_p = 0, primitive generators) yet disjoint height enclosures: "
          "hhat(37a1,P0) < hhat(43a1,P0)", hi1 < lo43)
    lam[43] = (lo43, hi43)
    return lam


def eval_signed(b):
    b = Fr(b)
    val = Fr(1)
    for p in primes_of(b):
        val *= Fr(p) ** vl(b, p)
    return abs(val)


def dec(x, k=10):
    x = Fr(x)
    s = "-" if x < 0 else ""
    x = abs(x)
    n = (x.numerator * 10 ** k) // x.denominator
    return "%s%d.%0*d" % (s, n // 10 ** k, k, n % 10 ** k)


# ============================================================================
# Section D: Model II for DerivedShtukaOf -- axioms DS1-DS5 as predicates
# ============================================================================
def block_ranges(blocks):
    out = []
    s = 0
    for b in blocks:
        out.append(list(range(s, s + b)))
        s += b
    return out


def sub(M, I, J):
    return [[M[i][j] for j in J] for i in I]


def DS1(D):
    """graded rigidity: each graded piece is residually irreducible (so its stable lattice
    class is unique, the ShtukaOf canonical lattice) and L_i is stable."""
    ell = D["ell"]
    for b, I in enumerate(block_ranges(D["blocks"])):
        L = D["Lgr"][b]
        Li = minv(L)
        Xs = []
        for g in D["gens"]:
            X = mmuls(Li, sub(g, I, I), L)
            if not l_unimodular(X, ell):
                return False
            Xs.append([[int(x.numerator * pow(x.denominator, -1, ell)) % ell for x in r] for r in X])
        n = len(I)
        if n == 1:
            continue
        if n != 2:
            return False
        lines = [(1, m) for m in range(ell)] + [(0, 1)]
        for v in lines:
            if all((v[0] * (X[1][0] * v[0] + X[1][1] * v[1]) - v[1] * (X[0][0] * v[0] + X[0][1] * v[1])) % ell == 0
                   for X in Xs):
                return False
    return True


def DS2(D):
    """integral filtered realisation: L_tot is block upper triangular with graded pieces
    exactly the rigidified L_i (not up to homothety) and is stable under all of rho."""
    ell = D["ell"]
    B = D["Ltot"]
    R = block_ranges(D["blocks"])
    for a_, I in enumerate(R):
        for b_, J in enumerate(R):
            if b_ < a_ and any(x != 0 for r in sub(B, I, J) for x in r):
                return False
    for b_, I in enumerate(R):
        if not l_unimodular(mmul(minv(sub(B, I, I)), D["Lgr"][b_]), ell):
            return False
    Bi = minv(B)
    return all(l_integral(mmuls(Bi, g, B), ell) for g in D["gens"])


def DS3(D, twist=1):
    """shifted twisted duality: a rho-equivariant pairing V x V -> Q_l(twist), W-compatible
    (block-antidiagonal), integrally perfect on L_tot after rescaling."""
    ell = D["ell"]
    forms = equivariant_forms(D["gens"], D["chis"], twist)
    if len(forms) == 0:
        return False
    if len(forms) == 1:
        psi = forms[0]
    else:
        psi = D.get("psi")
        if psi is None:
            return False
        if not all(meq(mmuls(transpose(g), psi, g), mscale(psi, Fr(c) ** twist)) for g, c in zip(D["gens"], D["chis"])):
            return False
    R = block_ranges(D["blocks"])
    k = len(R)
    for a_, I in enumerate(R):
        for b_, J in enumerate(R):
            if a_ + b_ != k - 1 and any(x != 0 for r in sub(psi, I, J) for x in r):
                return False
    dt = mdet(mmuls(transpose(D["Ltot"]), psi, D["Ltot"]))
    n = len(psi)
    return dt != 0 and vl(dt, ell) % n == 0


def is_spd(h):
    n = len(h)
    if not meq(h, transpose(h)):
        return False
    return all(mdet([r[:m] for r in h[:m]]) > 0 for m in range(1, n + 1))


def DS4(D):
    """archimedean Hodge datum: a real splitting s of W, SPD metrics on the graded pieces,
    and on odd-weight pieces a quaternionic J (J^2 = -1) for which the metric is J-compatible."""
    A = D["arch"]
    s = A["s"]
    R = block_ranges(D["blocks"])
    for a_, I in enumerate(R):
        for b_, J in enumerate(R):
            blk = sub(s, I, J)
            if a_ == b_ and not meq(blk, ident(len(I))):
                return False
            if b_ < a_ and any(x != 0 for r in blk for x in r):
                return False
    for b_, I in enumerate(R):
        h = A["h"][b_]
        if not is_spd(h):
            return False
        if D["weights"][b_] % 2 != 0:
            Jm = A["J"].get(b_)
            if Jm is None or len(I) % 2 != 0:
                return False
            if not meq(mmul(Jm, Jm), mscale(ident(len(I)), -1)):
                return False
            if not meq(mmuls(transpose(Jm), h, Jm), h):
                return False
    return True


def DS5(D):
    """adelic product-formula normalisation: every local readout of the base section has
    weight one under global rescaling, so the total is independent of the section."""
    rd = D["readouts"]

    def total(lam):
        lam = Fr(lam)
        ps = set(primes_of(lam)) | set(p for p in rd if p != "inf")
        t = Fr(1)
        for p in sorted(ps):
            base, tr_ = rd.get(p, (Fr(1), True))
            t *= base * (abs_p(lam, p) if tr_ else 1)
        base, tr_ = rd["inf"]
        t *= base * (abs(lam) if tr_ else 1)
        return t
    t1 = total(1)
    return all(total(l) == t1 for l in (Fr(2), Fr(3), Fr(5, 7), Fr(12), Fr(-1, 10)))


C_J = Mx([[0, 1], [-1, 0]])
STD_RD = {"inf": (Fr(1), True), 5: (Fr(1), True)}


def model_P1():
    return dict(name="P1 irreducible T_l E stand-in (k=1)", ell=5,
                gens=[diag(2, 4), Mx([[1, 1], [0, 1]]), Mx([[1, 0], [1, 1]])], chis=[8, 1, 1],
                blocks=[2], weights=[-1], Lgr=[ident(2)], Ltot=ident(2),
                arch=dict(s=ident(2), h=[ident(2)], J={0: C_J}), readouts=dict(STD_RD))


def model_P2(c=5):
    return dict(name="P2 Kummer E_a (k=2)", ell=5,
                gens=[diag(2, 1), Mx([[1, c], [0, 1]])], chis=[2, 1],
                blocks=[1, 1], weights=[-2, 0], Lgr=[ident(1), ident(1)], Ltot=ident(2),
                arch=dict(s=ident(2), h=[ident(1), ident(1)], J={}), readouts=dict(STD_RD))


def model_P3():
    gens, chis = bi_gens(5, None, None, 0, 1, 0)
    return dict(name="P3 biextension E_{P,P} (k=3)", ell=5, gens=gens, chis=chis,
                blocks=[1, 2, 1], weights=[-2, -1, 0], Lgr=[ident(1), ident(2), ident(1)], Ltot=ident(4),
                arch=dict(s=ident(4), h=[ident(1), ident(2), ident(1)], J={1: C_J}), readouts=dict(STD_RD))


def countermodels():
    out = []
    m1 = dict(name="M1 reducible graded piece", ell=5, gens=[diag(2, 1)], chis=[2], blocks=[2], weights=[0],
              Lgr=[ident(2)], Ltot=ident(2), psi=Mx([[0, 1], [-1, 0]]),
              arch=dict(s=ident(2), h=[ident(2)], J={}), readouts=dict(STD_RD))
    out.append((m1, 1))
    m2 = model_P2(Fr(1, 5))
    m2["name"] = "M2 non-integral class w.r.t. rigidified graded lattices"
    out.append((m2, 2))
    m3 = model_P3()
    m3["name"] = "M3a E_{P,P} with rigidification Z_l(1), T, lZ_l (imperfect pairing)"
    m3["Lgr"] = [ident(1), ident(2), Mx([[5]])]
    m3["Ltot"] = diag(1, 1, 1, 5)
    out.append((m3, 3))
    hg = heis_gens(5, 2, 0, 0, 0)
    m3b = dict(name="M3b mixed Tate Heisenberg Z(2),Z(1),Z with system twist (1)", ell=5, gens=hg, chis=[2, 1, 1, 1],
               blocks=[1, 1, 1], weights=[-4, -2, 0], Lgr=[ident(1)] * 3, Ltot=ident(3),
               arch=dict(s=ident(3), h=[ident(1)] * 3, J={}), readouts=dict(STD_RD))
    out.append((m3b, 3))
    m4 = model_P3()
    m4["name"] = "M4a E_{P,P} with J-incompatible metric diag(1,2) on T"
    m4["arch"] = dict(s=ident(4), h=[ident(1), diag(1, 2), ident(1)], J={1: C_J})
    out.append((m4, 4))
    m4b = model_P3()
    m4b["name"] = "M4b E_{P,P} with Lorentzian metric diag(1,-1) on T (Door 9)"
    m4b["arch"] = dict(s=ident(4), h=[ident(1), diag(1, -1), ident(1)], J={1: C_J})
    out.append((m4b, 4))
    m5 = model_P3()
    m5["name"] = "M5 E_{P,P} with scale-free archimedean readout"
    m5["readouts"] = {"inf": (Fr(1), False), 5: (Fr(1), True)}
    out.append((m5, 5))
    return out


def section_D():
    section("D. Q3: Model II for DerivedShtukaOf -- axioms, independence, backward compatibility")
    preds = [DS1, DS2, DS3, DS4, DS5]
    print("  %-72s %s" % ("model", "DS1 DS2 DS3 DS4 DS5"))
    for D in (model_P1(), model_P2(), model_P3()):
        row = [p(D) for p in preds]
        print("  %-72s %s" % (D["name"], "  ".join("T" if x else "F" for x in row)))
        check("D1 %s satisfies DS1-DS5" % D["name"], all(row))
    for D, k in countermodels():
        row = [p(D) for p in preds]
        print("  %-72s %s" % (D["name"], "  ".join("T" if x else "F" for x in row)))
        check("D2 %s fails exactly DS%d" % (D["name"], k),
              [i + 1 for i, x in enumerate(row) if not x] == [k])
    hg = heis_gens(5, 2, 0, 0, 0)
    f1 = equivariant_forms(hg, [2, 1, 1, 1], 1)
    f2 = equivariant_forms(hg, [2, 1, 1, 1], 2)
    check("D2 the Heisenberg Z(2),Z(1),Z: its only twist-(1) pairing is degenerate (rank 2, the Kummer quotient); none with twist (2)",
          len(f1) == 1 and rank_of(f1[0], 3) == 2 and len(f2) == 0)
    # backward compatibility (k = 1)
    P1 = model_P1()
    tree = enum_hnf(2, 5, 3)
    f = fix_set(tree, P1["gens"], 5)
    check("D3 backward compatibility: for irreducible V the stable lattice is unique (Fix = one vertex, %d checked)"
          % len(tree), keyset(f) == set([((1, 0), (0, 1))]))
    fm = equivariant_forms(P1["gens"], P1["chis"], 1)
    check("D3 the twisted pairing on irreducible V is unique up to scalar and perfect after rescaling",
          len(fm) == 1 and vl(mdet(fm[0]), 5) % 2 == 0)
    check("D3 k = 1 carries no extension blocks: L_tot = L_1 and s = I (DS2, DS4 reduce to the ShtukaOf lattice)",
          meq(P1["Ltot"], P1["Lgr"][0]) and meq(P1["arch"]["s"], ident(2)))
    check("D3 End_G(V) = Q for the irreducible model (division algebra)", hom_dim(P1["gens"], P1["gens"]) == 1)
    # ShtukaOf (Door 5 A7(iii)) fails on the Kummer model while DS1-DS5 hold
    P2 = model_P2()
    alg = [Mx([[1, 0], [0, 0]]), Mx([[0, 1], [0, 0]]), Mx([[0, 0], [0, 1]])]
    N = mscale(madd(P2["gens"][1], ident(2), -1), Fr(1, 5))
    check("D4 Kummer image algebra contains E12 = (A - 1)/l", meq(N, alg[1]))
    check("D4 E12 lies in the trace radical: tr(E12 X) = 0 for the basis of the image algebra (A7(iii) collapses)",
          all(mtrace(mmul(alg[1], X)) == 0 for X in alg))
    check("D4 so Door 5's ShtukaOf is unsatisfiable on E_a, while DerivedShtukaOf (DS1-DS5) holds on it",
          REG.get("D1 P2 Kummer E_a (k=2) satisfies DS1-DS5", False))


# ============================================================================
# Section E: Expectation 8.1 comparison ledger
# ============================================================================
LEDGER = [
    ("E in D_qc(U) (objects)", "DS2 integral filtered perfect realisation", "T4-model",
     ["A2 l=5", "B3 ", "D1 "]),
    ("RHom(-, G_m): Cartier dual, G_m <-> Z_l(1) = T_l G_m", "DS3 twisted pairing", "T4-model",
     ["B5 E_{P,P}: space", "B5 psi is integrally", "D2 M3a"]),
    ("line bundle L = Z_p(1) in coefficient direction (p. 58)", "DS3 system twist (1)", "T4-model",
     ["B5 E_{P,Q}", "D2 M3b", "D2 the Heisenberg"]),
    ("shift [1]", "DS3 shift [1] (cd-1 dimension shadow)", "T4-shadow",
     ["E1 "]),
    ("twistor-P^1 = SB(H) at the real place (Def. 9.2)", "DS4 odd-grade J", "T4-linear-algebra",
     ["C7 "]),
    ("Exp. 9.1 real fibre: Cartier dual of R is R[-1]", "DS4 + DS5", "OPEN", []),
    ("archimedean boundary removed in 8.1", "DS4 + DS5 live exactly there", "OPEN (mismatch)", []),
    ("tautological leg removed in 8.1", "not modelled", "OPEN", []),
    ("collision diagonal / leg fusion", "DS6 candidate (not in minimal system)", "OPEN", []),
    ("compatibility with base change in T", "not modelled", "OPEN", []),
    ("heights: biextension corner + product formula", "DS4 + DS5 (+ Neron/Hodge datum)", "T4-toys",
     ["C1 ", "C5 ", "C6 ", "C10 lambda_inf(P0) > 0", "C11 identical"]),
]


def shift_shadow():
    """cd-1 shadow of shifted duality for an unramified Frobenius F acting on M:
    H^0 = ker(F-1), H^1 = coker(F-1); dual M^v with F^{-T}. dim H^i(M) = dim H^{1-i}(M^v)."""
    ok = True
    cases = []
    for F in (Eij(3, 0, 1), mmul(Eij(3, 0, 1), Eij(3, 1, 2)), diag(1, 1, 2), mmuls(diag(1, 1, 1), Eij(3, 0, 2, 5)),
              mmul(Eij(4, 1, 3), Eij(4, 0, 2))):
        n = len(F)
        Fd = transpose(minv(F))
        r = rank_of(madd(F, ident(n), -1), n)
        rd = rank_of(madd(Fd, ident(n), -1), n)
        h0, h1 = n - r, n - r
        h0d, h1d = n - rd, n - rd
        cases.append((h0, h1))
        if not (h0 == h1d and h1 == h0d):
            ok = False
    return ok, cases


def section_E():
    section("E. Q3: Expectation 8.1 comparison ledger")
    ok, cases = shift_shadow()
    check("E1 cd-1 Frobenius model: dim H^i(M) = dim H^{1-i}(M^v) for 5 unipotent/biextension modules", ok,
          "(h0,h1) = %s" % cases)
    ok_all = True
    for label, ax, status, req in LEDGER:
        if status.startswith("T4"):
            hits = [k for k in REG if any(k.startswith(p) for p in req)]
            good = len(hits) > 0 and all(REG[k] for k in hits) and all(any(k.startswith(p) for k in REG) for p in req)
            print("  %-58s | %-44s | %-18s | %d checks" % (label, ax, status, len(hits)))
            if not good:
                ok_all = False
        else:
            print("  %-58s | %-44s | %-18s |" % (label, ax, status))
    check("E2 every T4 row of the 8.1 ledger is backed by passing checks", ok_all)
    n_t4 = sum(1 for r in LEDGER if r[2].startswith("T4"))
    n_open = sum(1 for r in LEDGER if r[2].startswith("OPEN"))
    check("E2 ledger: %d rows bridged at model level, %d rows OPEN" % (n_t4, n_open), n_t4 + n_open == len(LEDGER))


def main():
    print("Door 15 oracle: 3-step biextension heights, archimedean product-formula completion,")
    print("and the DerivedShtukaOf axiom system. Exact arithmetic only.")
    section_A()
    section_B()
    lam = section_C()
    lo1, hi1 = lam[1]
    print("  lambda_inf(P0) in [%s, %s]   (Silverman normalisation)" % (dec(lo1, 12), dec(hi1, 12)))
    print("  hhat_BSD(P0) = 2 lambda_inf(P0) in [%s, %s]" % (dec(2 * lo1, 12), dec(2 * hi1, 12)))
    lo4, hi4 = lam[43]
    print("  43a1: hhat_BSD(P0) = 2 lambda_inf(P0) in [%s, %s]" % (dec(2 * lo4, 12), dec(2 * hi4, 12)))
    section_D()
    section_E()
    print("")
    print("SUMMARY: %d PASS, %d FAIL" % (PASS, FAIL))
    print("RESULT: %s" % ("ALL CHECKS PASS" if FAIL == 0 else "FAILURES PRESENT"))
    return 0 if FAIL == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
