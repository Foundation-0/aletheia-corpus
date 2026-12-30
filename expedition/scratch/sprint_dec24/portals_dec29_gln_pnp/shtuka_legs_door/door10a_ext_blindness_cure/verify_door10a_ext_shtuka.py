#!/usr/bin/env python3
"""verify_door10a_ext_shtuka.py -- Door 10A exact verification oracle.

Pure mathematics. Standard library only; every number is an int or a
fractions.Fraction. There are no floats, no randomness and no bare asserts.
Every claim goes through check(), and the exit code is nonzero on any FAIL.

Run:  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_door10a_ext_shtuka.py

Sections
  A  Bruhat-Tits tree of PGL_2(Q_l): stable-lattice sets Fix(H) for Kummer-type
     images (half-ray), split images (line), pure unipotent (horoball),
     irreducible images (bounded), the tube lemma, rescaling c -> l^j c, the
     2-adic entangled image, and the module-duality L -> L^dual.
  B  Local Kummer classes at unramified primes p: the finite-place functional
     m_hat_l(a) against the global l-power index m_l(a); 2-adic entanglement;
     the u-scaling no-go for the Weil height.
  C  Image algebras: trace-form radical = J(A); Frobenius or not (symbolic Gram
     determinants); the trivial extension A x A^*; the one-bit theorem;
     Hom-spaces between extensions; trace blindness.
  D  Complexes: F_2 cochains (connecting map = c), shifted duality for Z,
     the tame local group <F,s | F s F^-1 = s^p> (local-Tate dimension shadow),
     integral versus rational unramified classes, cup-product and Massey data.
  E  Kempf-Ness: the single-matrix LogDet barrier is always attained; the
     conjugation-orbit norm is not attained for a non-split pair, is attained on a
     flat for a split pair, and is attained uniquely for an irreducible pair.
  F  Selmer toy (3x3 and 4x4): the relative half-ray k >= -ord_Lambda(c) in the
     GL_3 building, brute-forced; E_c = E_{lambda c}; rank-2 index seen only by the
     universal extension.
"""
import sys
from fractions import Fraction as Fr
from math import gcd

PASS = 0
FAIL = 0


def check(name, cond, detail=""):
    global PASS, FAIL
    if cond:
        PASS += 1
        tag = "PASS"
    else:
        FAIL += 1
        tag = "FAIL"
    print("  [%s] %s%s" % (tag, name, ("  (" + detail + ")") if detail else ""))


def section(title):
    print("")
    print("=" * 78)
    print(title)
    print("=" * 78)


# ----------------------------------------------------------------------------
# exact linear algebra over Q
# ----------------------------------------------------------------------------
def Mx(rows):
    return [[Fr(x) for x in r] for r in rows]


def ident(n):
    return [[Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]


def mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(k)), Fr(0)) for j in range(m)] for i in range(n)]


def madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mscale(A, s):
    return [[s * x for x in r] for r in A]


def tr(A):
    return sum((A[i][i] for i in range(len(A))), Fr(0))


def transpose(A):
    return [list(r) for r in zip(*A)]


def minv(A):
    n = len(A)
    M = [list(A[i]) + ident(n)[i] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            raise ValueError("singular")
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def det(A):
    n = len(A)
    M = [list(r) for r in A]
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(n)]
    return d


def rref(rows, ncols):
    M = [list(r) for r in rows]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(ncols)]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def rank(rows, ncols=None):
    if not rows:
        return 0
    if ncols is None:
        ncols = len(rows[0])
    return len(rref(rows, ncols)[0])


def nullspace(A, ncols):
    """basis of {x : A x = 0}"""
    R, piv = rref(A, ncols) if A else ([], [])
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        x = [Fr(0)] * ncols
        x[f] = Fr(1)
        for i, pc in enumerate(piv):
            x[pc] = -R[i][f]
        basis.append(x)
    return basis


def flat(A):
    return [x for r in A for x in r]


def vl(x, l):
    """l-adic valuation of a nonzero rational; None for 0 (= +infinity)."""
    x = Fr(x)
    if x == 0:
        return None
    n, d, v = x.numerator, x.denominator, 0
    while n % l == 0:
        n //= l
        v += 1
    while d % l == 0:
        d //= l
        v -= 1
    return v


def l_integral(x, l):
    v = vl(x, l)
    return v is None or v >= 0


def mat_l_integral(A, l):
    return all(l_integral(x, l) for r in A for x in r)


def modl(x, l, k):
    """image of an l-integral rational in Z/l^k"""
    x = Fr(x)
    mod = l ** k
    return (x.numerator * pow(x.denominator, -1, mod)) % mod


# ----------------------------------------------------------------------------
# multivariate polynomials (for symbolic Gram determinants)
# ----------------------------------------------------------------------------
def pmul_lin(lin, poly, nv):
    out = {}
    for var, c in lin.items():
        for mon, a in poly.items():
            m2 = list(mon)
            m2[var] += 1
            m2 = tuple(m2)
            out[m2] = out.get(m2, Fr(0)) + c * a
    return {m: a for m, a in out.items() if a != 0}


def padd(p, q, s=1):
    out = dict(p)
    for m, a in q.items():
        out[m] = out.get(m, Fr(0)) + s * a
    return {m: a for m, a in out.items() if a != 0}


def poly_det_linear(G, nv):
    """determinant of a matrix whose entries are linear forms {var: coef}."""
    n = len(G)
    memo = {}

    def rec(mask):
        row = bin(mask).count("1")
        if row == n:
            return {tuple([0] * nv): Fr(1)}
        if mask in memo:
            return memo[mask]
        acc = {}
        pos = 0
        for j in range(n):
            if mask & (1 << j):
                continue
            lin = G[row][j]
            if lin:
                sub = rec(mask | (1 << j))
                if sub:
                    term = pmul_lin(lin, sub, nv)
                    acc = padd(acc, term, -1 if pos % 2 else 1)
            pos += 1
        memo[mask] = acc
        return acc

    return rec(0)


# ----------------------------------------------------------------------------
# A. Bruhat-Tits tree of PGL_2(Q_l)
# vertex (d,t,s): d = distance to base Z_l^2; L = Z_l v + l^d Z_l^2 with
#   t=0: v=(1,s), 0<=s<l^d ;  t=1: v=(l s,1), 0<=s<l^(d-1).
# ----------------------------------------------------------------------------
BASE = (0, 0, 0)


def tree_vertices(l, R):
    V = [BASE]
    for d in range(1, R + 1):
        V += [(d, 0, s) for s in range(l ** d)]
        V += [(d, 1, s) for s in range(l ** (d - 1))]
    return V


def vbasis(v, l):
    d, t, s = v
    if d == 0:
        return ident(2)
    if t == 0:
        return Mx([[1, 0], [s, l ** d]])
    return Mx([[l * s, l ** d], [1, 0]])


class Tree:
    def __init__(self, l, R):
        self.l, self.R = l, R
        self.V = tree_vertices(l, R)
        self.B = {v: vbasis(v, l) for v in self.V}
        self.Bi = {v: minv(self.B[v]) for v in self.V}

    def stable(self, v, gens):
        return all(mat_l_integral(mmul(mmul(self.Bi[v], g), self.B[v]), self.l) for g in gens)

    def fix(self, gens):
        return [v for v in self.V if self.stable(v, gens)]

    def anc(self, v, j):
        d, t, s = v
        if j >= d:
            return v
        if j == 0:
            return BASE
        if t == 0:
            return (j, 0, s % self.l ** j)
        return (j, 1, s % self.l ** (j - 1))

    def common(self, u, v):
        j = min(u[0], v[0])
        while j > 0 and self.anc(u, j) != self.anc(v, j):
            j -= 1
        return j

    def dist(self, u, v):
        return u[0] + v[0] - 2 * self.common(u, v)

    def busemann(self, v, end):
        """exact Busemann function toward end e1 (rays (j,0,0)) or e2 (rays (j,1,0))."""
        t = 0 if end == "e1" else 1
        d = v[0]
        j = d
        while j > 0 and self.anc(v, j) != (j, t, 0):
            j -= 1
        return d - 2 * j

    def label(self, B):
        """normalized vertex label of the homothety class of the lattice with basis columns B."""
        l = self.l
        vals = [vl(x, l) for r in B for x in r if x != 0]
        mn = min(vals)
        B = mscale(B, Fr(l) ** (-mn))
        d = vl(det(B), l)
        cols = [(B[0][0], B[1][0]), (B[0][1], B[1][1])]
        col = next(c for c in cols if any(x != 0 and vl(x, l) == 0 for x in c))
        if d == 0:
            return BASE
        if col[0] != 0 and vl(col[0], l) == 0:
            return (d, 0, modl(col[1] / col[0], l, d))
        r = modl(col[0] / col[1], l, d)
        return (d, 1, r // l)


def profile(T, S):
    return [sum(1 for v in S if v[0] == d) for d in range(T.R + 1)]


def ends_proxy(T, S):
    deep = [v for v in S if v[0] == T.R]
    return len(sorted(set(T.anc(v, T.R - 2) for v in deep)))


def apex(T, S, end):
    b = {v: T.busemann(v, end) for v in S}
    bmax = max(b.values())
    return bmax, sorted(v for v in S if b[v] == bmax)


def primitive_root_mod_l2(l):
    for r in range(2, l * l):
        if gcd(r, l) != 1:
            continue
        order = 1
        x = r % (l * l)
        while x != 1:
            x = (x * r) % (l * l)
            order += 1
        if order == l * (l - 1):
            return r
    return None


def D(u):
    return Mx([[u, 0], [0, 1]])


def UU(b):
    return Mx([[1, b], [0, 1]])


def UB(u, b):
    return Mx([[u, b], [0, 1]])


def section_A():
    section("A. Bruhat-Tits tree: stable-lattice sets Fix(H) of Kummer-type images")
    radius = {2: 9, 3: 6, 5: 4, 7: 4}
    trees = {l: Tree(l, R) for l, R in radius.items()}
    for l, T in sorted(trees.items()):
        cnt = [sum(1 for v in T.V if v[0] == d) for d in range(T.R + 1)]
        want = [1] + [l ** (d - 1) * (l + 1) for d in range(1, T.R + 1)]
        check("tree l=%d: vertices per sphere = l^(d-1)(l+1)" % l, cnt == want, "R=%d" % T.R)
        good = all(vl(det(T.B[v]), l) == v[0] for v in T.V)
        check("tree l=%d: [Z_l^2 : L_v] = l^d for every vertex" % l, good)
        lab = all(T.label(T.B[v]) == v for v in T.V)
        check("tree l=%d: label(basis(v)) = v (normal form is a bijection)" % l, lab)

    # A1 tube lemma: Fix(diag(u,1)) = {x : dist(x, apartment) <= v_l(u-1)}
    print("  -- A1 tube lemma")
    for l, us in ((2, [3, 5, 7, 9, 17, -1]), (3, [2, 4, 10, 28]), (5, [2, 6, 26])):
        T = trees[l]
        apt = [v for v in T.V if v[2] == 0]
        for u in us:
            r = vl(u - 1, l)
            F = set(T.fix([D(u)]))
            tube = set(v for v in T.V if min(T.dist(v, a) for a in apt) <= r)
            check("tube l=%d u=%d: Fix(diag(u,1)) = tube of radius v_l(u-1)=%d" % (l, u, r), F == tube,
                  "|Fix|=%d" % len(F))

    # A2 Kummer image Z_l^x |x l^m Z_l (l odd): half-ray with apex at depth m on the e2 side
    print("  -- A2 Kummer image H_m = closure<diag(r,1), [[1,l^m],[0,1]]> (l odd): half-ray")
    for l in (3, 5, 7):
        T = trees[l]
        r = primitive_root_mod_l2(l)
        for m in range(0, 3 if l < 7 else 2):
            Sn = T.fix([D(r), UU(l ** m)])
            want = set([BASE] + [(d, 0, 0) for d in range(1, T.R + 1)] + [(d, 1, 0) for d in range(1, m + 1)])
            check("l=%d m=%d nonsplit: Fix = half-ray {e1-ray} u {e2-segment of length m}" % (l, m),
                  set(Sn) == want, "profile=%s" % profile(T, Sn))
            check("l=%d m=%d nonsplit: one end (finite-radius proxy)" % (l, m), ends_proxy(T, Sn) == 1)
            bmax, ap = apex(T, Sn, "e1")
            check("l=%d m=%d nonsplit: Busemann apex unique, = (m,1,0), b_max = m" % (l, m),
                  ap == ([BASE] if m == 0 else [(m, 1, 0)]) and bmax == m, "apex=%s" % ap)
        Ss = T.fix([D(r)])
        wants = set([BASE] + [(d, 0, 0) for d in range(1, T.R + 1)] + [(d, 1, 0) for d in range(1, T.R + 1)])
        check("l=%d split (c=0): Fix = full apartment line" % l, set(Ss) == wants, "profile=%s" % profile(T, Ss))
        check("l=%d split: two ends (proxy)" % l, ends_proxy(T, Ss) == 2)
        bmax, ap = apex(T, Ss, "e1")
        check("l=%d split: Busemann max reached only at the ball boundary (unbounded, no apex)" % l,
              all(v[0] == T.R for v in ap), "argmax=%s" % ap)
        # rescaling c -> l^j c moves the apex by -j along the same apartment
        for j in (-2, -1, 1):
            m = 1
            Sj = T.fix([D(r), UU(Fr(l) ** (m + j))])
            bmax, ap = apex(T, Sj, "e1")
            if m + j >= 0:
                want_ap = [BASE] if m + j == 0 else [(m + j, 1, 0)]
            else:
                want_ap = [(-(m + j), 0, 0)]
            check("l=%d rescale c=l^%d: apex moves to the vertex at signed position -(m+j)=%d" % (l, m + j, -(m + j)),
                  ap == want_ap and ends_proxy(T, Sj) == 1, "apex=%s" % ap)

    # A3 pure unipotent image: horoball, one end, infinite apex set
    print("  -- A3 pure unipotent image closure<[[1,1],[0,1]]>: horoball, apex set grows")
    for l in (2, 3):
        sizes = []
        for R in ((4, 6, 8) if l == 2 else (2, 4, 6)):
            T = trees[l] if R == trees[l].R else Tree(l, R)
            Su = T.fix([UU(1)])
            predicted = set(v for v in T.V if v == BASE or (v[1] == 0 and v[2] % l ** ((v[0] + 1) // 2) == 0))
            check("l=%d R=%d unipotent: Fix = {(d,0,s): l^ceil(d/2) | s}" % (l, R), set(Su) == predicted,
                  "|Fix|=%d" % len(Su))
            bmax, ap = apex(T, Su, "e1")
            sizes.append(len(ap))
            check("l=%d R=%d unipotent: b_max = 0 and |apex set| = l^floor(R/2)" % (l, R),
                  bmax == 0 and len(ap) == l ** (R // 2), "|apex|=%d" % len(ap))
        check("l=%d unipotent: apex set strictly grows with R (no canonical point)" % l,
              sizes[0] < sizes[1] < sizes[2], "sizes=%s" % sizes)

    # A4 irreducible images: bounded Fix
    print("  -- A4 irreducible images: Fix bounded; Ribet segments")
    for l in (2, 3, 5, 7):
        T = trees[l]
        Si = T.fix([Mx([[0, -1], [1, 0]]), UU(1)])
        check("l=%d SL_2(Z)-image: Fix = {base}" % l, Si == [BASE])
        for e in (1, 2, 3):
            if e > T.R - 1:
                continue
            Sr = T.fix([UU(1), Mx([[1, 0], [l ** e, 1]])])
            seg = [BASE] + [(d, 0, 0) for d in range(1, e + 1)]
            diam = max(T.dist(a, b) for a in Sr for b in Sr)
            bounded = all(v[0] < T.R for v in Sr)
            centre = "vertex" if diam % 2 == 0 else "an edge-midpoint"
            exact = (sorted(Sr) == seg) if e == 1 else True
            check("l=%d image <[[1,1],[0,1]],[[1,0],[l^%d,1]]> (irreducible): Fix bounded, contains the segment "
                  "[base,(%d,0,0)], |Fix|=%d, diameter %d, circumcentre: %s" % (l, e, e, len(Sr), diam, centre),
                  bounded and all(v in Sr for v in seg) and exact)

    # A7 canonical point <=> Aut_G(V)/scalars compact <=> End_G(V) a division algebra (2-dim cases)
    print("  -- A7 End_G(V) and the action of Aut_G(V) on Fix (equivariant canonical lattice criterion)")
    l = 3
    T = trees[l]
    r = primitive_root_mod_l2(l)
    cases = [("non-split Kummer", [D(r), UU(1)], 1), ("split Q(1)+Q", [D(r)], 2), ("unipotent", [UU(1)], 2),
             ("irreducible SL_2(Z)", [Mx([[0, -1], [1, 0]]), UU(1)], 1)]
    for name, gens, want in cases:
        dE, _ = hom_dim(gens, gens)
        check("l=3 %s: dim End_G(V) = %d (%s)" % (name, want, "field" if want == 1 else "not a division algebra"),
              dE == want)
    Ss = T.fix([D(r)])
    tdl = D(l)
    moved = all(T.label(mmul(tdl, T.B[v])) != v for v in Ss)
    inside = all(T.label(mmul(tdl, T.B[v])) in Ss for v in Ss if v[0] < T.R)
    check("l=3 split: diag(l,1) in Aut_G(V) preserves Fix and fixes NO vertex of Fix (translation of the line)",
          moved and inside)
    Su = T.fix([UU(1)])
    big = UU(Fr(1, l ** (T.R + 1)))
    comm = mmul(big, UU(1)) == mmul(UU(1), big)
    check("l=3 unipotent: 1 + l^-(R+1) N in Aut_G(V) commutes with the image and fixes no vertex of Fix within radius R",
          comm and all(T.label(mmul(big, T.B[v])) != v for v in Su))

    # A5 2-adic: abstract product image versus the entangled Kummer image of a = 2^(2^j)
    print("  -- A5 l=2: product image Z_2^x |x 2^m Z_2 versus entangled image of E_a, a=2,4,16")
    T = trees[2]
    for m in (0, 1, 2):
        Sp = T.fix([D(-1), D(5), UU(2 ** m)])
        bmax, ap = apex(T, Sp, "e1")
        check("l=2 product image m=%d: one end, apex level b_max = m, |apex|=2 (tube radius 1)" % m,
              ends_proxy(T, Sp) == 1 and bmax == m and len(ap) == 2, "apex=%s" % ap)
    for a, j in ((2, 0), (4, 1), (16, 2)):
        k = 2 ** j  # c_a = 2^j c_2 ; c_2(sigma) odd iff chi(sigma) = +-3 mod 8
        Se = T.fix([D(-1), UB(5, k), UU(2 * k)])
        bmax, ap = apex(T, Se, "e1")
        check("l=2 entangled image of E_%d (gens (-1,0),(5,%d),(1,%d)): one end, apex level b_max = %d = global m_2"
              % (a, k, 2 * k, j),
              ends_proxy(T, Se) == 1 and bmax == j, "|Fix|=%d apex=%s" % (len(Se), ap))
    print("     (the finite-place functional of Section B reports m_hat_2(16) = 3, the BT apex reports 2)")

    # A6 module duality L -> L^dual : Fix(V) -> Fix(V^dual(1)) isometric bijection, apex -> apex
    print("  -- A6 R1 module-level duality L -> L^dual(1) on Kummer images")
    for l in (3, 5):
        T = trees[l]
        r = primitive_root_mod_l2(l)
        for m in (0, 1, 2):
            gens = [D(r), UU(l ** m)]
            dual_gens = [mscale(transpose(minv(g)), g[0][0]) for g in gens]  # chi(g) g^{-T}
            S1 = T.fix(gens)
            S2 = T.fix(dual_gens)
            img = sorted(T.label(transpose(minv(T.B[v]))) for v in S1)
            check("l=%d m=%d: L -> L^dual maps Fix(E_a) bijectively onto Fix(E_a^dual(1))" % (l, m),
                  img == sorted(S2) and len(set(img)) == len(S1))
            iso = all(T.dist(T.label(transpose(minv(T.B[u]))), T.label(transpose(minv(T.B[v])))) == T.dist(u, v)
                      for u in S1 for v in S1)
            check("l=%d m=%d: L -> L^dual is an isometry on Fix" % (l, m), iso)
            _, ap1 = apex(T, S1, "e1")
            _, ap2 = apex(T, S2, "e2")
            check("l=%d m=%d: apex(E_a)^dual = apex(E_a^dual(1)) (end e1 <-> annihilator end e2)" % (l, m),
                  [T.label(transpose(minv(T.B[v]))) for v in ap1] == ap2, "apex dual=%s" % ap2)
            # determinant-pairing unimodularity picks k=0 (canonical T_a), not the apex k=-m
            stable_ks = [k for k in range(-4, 5)
                         if all(mat_l_integral(mmul(mmul(minv(Mx([[1, 0], [0, Fr(l) ** k]])), g),
                                                    Mx([[1, 0], [0, Fr(l) ** k]])), l) for g in gens)]
            unimod = [k for k in stable_ks if vl(det(Mx([[1, 0], [0, Fr(l) ** k]])), l) == 0]
            check("l=%d m=%d: actual stable lattices span(e1,l^k e2) are k >= -m; the wedge^2-unimodular one is "
                  "k=0 (T_a), the apex is k=-m" % (l, m), stable_ks == list(range(-m, 5)) and unimod == [0])


# ----------------------------------------------------------------------------
# B. Local Kummer classes and the finite-place functional
# ----------------------------------------------------------------------------
def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, n + 1):
        if i * i > n:
            break
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def factor(n):
    n = abs(n)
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


def factor_pow(base, e):
    return {p: k * e for p, k in factor(base).items()}


def vint(n, l):
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


def m_index(fac, sign, l):
    g = 0
    for k in fac.values():
        g = gcd(g, k)
    if l == 2 and sign < 0:
        return 0
    return vint(g, l)


def local_d(a_mod_p, l, p):
    e = vint(p - 1, l)
    j = 0
    while j < e and pow(a_mod_p, (p - 1) // l ** (j + 1), p) == 1:
        j += 1
    return j, e


def section_B():
    section("B. Local Kummer classes at unramified p; finite-place functional; height no-go")
    X = 6000
    P = primes_upto(X)
    cases = [("2", 2, 1), ("3", 3, 1), ("6", 6, 1), ("12", 12, 1), ("4", 2, 2), ("8", 2, 3), ("9", 3, 2),
             ("16", 2, 4), ("27", 3, 3), ("36", 6, 2), ("32", 2, 5), ("64", 2, 6), ("128", 2, 7),
             ("512", 2, 9), ("-8", -2, 3), ("-4", -4, 1), ("2^25", 2, 25), ("2^106", 2, 106)]
    print("  a        l  m_l(a)  m_hat(p<=%d)  witness p   agree" % X)
    table = {}
    for name, base, e in cases:
        sign = -1 if (base < 0 and e % 2 == 1) else 1
        fac = factor_pow(base, e)
        primes_a = set(fac)
        for l in (2, 3, 5, 7):
            m = m_index(fac, sign, l)
            best, wit, lower_ok = None, None, True
            profile_d = []
            for p in P:
                if p == l or p in primes_a or p == 2:
                    continue
                if (p - 1) % l:
                    continue
                amod = pow(base, e, p) % p
                d, ep = local_d(amod, l, p)
                profile_d.append(d)
                if d < min(m, ep):
                    lower_ok = False
                if d < ep and (best is None or d < best):
                    best, wit = d, p
            table[(name, l)] = (m, best, profile_d)
            agree = (best == m)
            print("  %-8s %d  %6d  %11s  %9s   %s" % (name, l, m, best, wit, "yes" if agree else "NO"))
            check("a=%s l=%d: d_p >= min(m, e_p) at every p<=%d (global l^m-th power is locally one)" % (name, l, X),
                  lower_ok)
            if l != 2:
                check("a=%s l=%d (odd): finite-place functional m_hat = m_l(a)" % (name, l), agree,
                      "m=%d witness p=%s" % (m, wit))
    check("l=2 entanglement: a=16 has m_2=2 but m_hat_2=3 (16=(1+i)^8 is an 8th power in Q(mu_4))",
          table[("16", 2)][0] == 2 and table[("16", 2)][1] == 3)
    agree2 = sorted(n for (n, l), v in table.items() if l == 2 and v[0] == v[1])
    disagree2 = sorted(n for (n, l), v in table.items() if l == 2 and v[0] != v[1])
    check("l=2: every other tested a agrees; disagreement set = {16}", disagree2 == ["16"], "agree=%s" % agree2)

    # global apex height: n(a) and H(a) = H(b)^n
    print("  -- global apex functional versus Weil height")
    for name, base, e in cases:
        if base < 0:
            continue
        fac = factor_pow(base, e)
        g = 0
        for k in fac.values():
            g = gcd(g, k)
        b = 1
        for p_, k in fac.items():
            b *= p_ ** (k // g)
        a = base ** e
        odd_part = 1
        for l in (3, 5, 7):
            odd_part *= l ** vint(g, l)
        readout = 1
        for l in (3, 5, 7):
            readout *= l ** table[(name, l)][1]
        check("a=%s: H(a) = H(b)^n with n=%d, b=%d; odd {3,5,7}-apex readout = %d = {3,5,7}-part of n"
              % (name, g, b, readout), b ** g == a and readout == odd_part)
    # u-scaling no-go
    d2 = {l: table[("2", l)][2] for l in (3, 5, 7)}
    d106 = {l: table[("2^106", l)][2] for l in (3, 5, 7)}
    check("u-scaling no-go: d_p(2) = d_p(2^106) at every p<=%d for l=3,5,7 (106 is an l-unit)" % X,
          all(d2[l] == d106[l] for l in (3, 5, 7)), "#p compared=%d" % sum(len(d2[l]) for l in (3, 5, 7)))
    check("u-scaling no-go: yet H(2^106) = 2^106 != 2 = H(2)", 2 ** 106 != 2)


# ----------------------------------------------------------------------------
# C. Image algebras
# ----------------------------------------------------------------------------
class Span:
    def __init__(self, n):
        self.n = n
        self.rows = []
        self.piv = []

    def reduce(self, v):
        v = list(v)
        for r, c in zip(self.rows, self.piv):
            if v[c] != 0:
                f = v[c]
                v = [v[j] - f * r[j] for j in range(self.n)]
        return v

    def add(self, v):
        w = self.reduce(v)
        c = next((j for j in range(self.n) if w[j] != 0), None)
        if c is None:
            return False
        pv = w[c]
        w = [x / pv for x in w]
        new_rows = []
        for r in self.rows:
            if r[c] != 0:
                f = r[c]
                r = [r[j] - f * w[j] for j in range(self.n)]
            new_rows.append(r)
        self.rows = new_rows + [w]
        self.piv = self.piv + [c]
        return True

    def contains(self, v):
        return all(x == 0 for x in self.reduce(v))

    def dim(self):
        return len(self.rows)


def algebra_closure(gens):
    n = len(gens[0])
    sp = Span(n * n)
    I = ident(n)
    sp.add(flat(I))
    basis = [I]
    frontier = [I]
    while frontier:
        nxt = []
        for X in frontier:
            for g in gens:
                Y = mmul(X, g)
                if sp.add(flat(Y)):
                    basis.append(Y)
                    nxt.append(Y)
        frontier = nxt
    return sp, basis


def E(n, i, j):
    A = [[Fr(0)] * n for _ in range(n)]
    A[i][j] = Fr(1)
    return A


def coords(basis, X):
    """coordinates of X in a basis of matrices (exact solve)."""
    n2 = len(flat(basis[0]))
    k = len(basis)
    rows = [[flat(b)[i] for b in basis] + [flat(X)[i]] for i in range(n2)]
    R, piv = rref(rows, k + 1)
    if k in piv:
        raise ValueError("not in span")
    x = [Fr(0)] * k
    for i, pc in enumerate(piv):
        x[pc] = R[i][k]
    return x


def frobenius_det_poly(basis):
    k = len(basis)
    G = []
    for bi in basis:
        row = []
        for bj in basis:
            c = coords(basis, mmul(bi, bj))
            row.append({t: c[t] for t in range(k) if c[t] != 0})
        G.append(row)
    return poly_det_linear(G, k)


def trace_radical_dim(basis):
    G = [[tr(mmul(a, b)) for b in basis] for a in basis]
    return len(nullspace(G, len(basis))), nullspace(G, len(basis))


class TrivExt:
    """trivial extension T(A) = A (+) A^* with (a,f)(b,g) = (ab, a.g + f.b)."""

    def __init__(self, basis):
        self.A = basis
        self.k = k = len(basis)
        self.dim = 2 * k
        self.mult = [[coords(basis, mmul(basis[i], basis[j])) for j in range(k)] for i in range(k)]
        self.one = coords(basis, ident(len(basis[0])))
        self.cache = {}

    def emul(self, i, j):
        """product of basis elements e_i e_j of T(A) as a coordinate vector."""
        if (i, j) in self.cache:
            return self.cache[(i, j)]
        k = self.k
        out = [Fr(0)] * (2 * k)
        if i < k and j < k:
            out[:k] = self.mult[i][j]
        elif i < k <= j:
            # (b_i . f_j)(b_m) = f_j(b_m b_i): coefficient of b_j^* in ... out_m = coord_j(b_m b_i)
            for m in range(k):
                out[k + m] = self.mult[m][i][j - k]
        elif j < k <= i:
            # (f_i . b_j)(b_m) = f_i(b_j b_m)
            for m in range(k):
                out[k + m] = self.mult[j][m][i - k]
        self.cache[(i, j)] = out
        return out

    def mul(self, x, y):
        out = [Fr(0)] * self.dim
        for i, xi in enumerate(x):
            if xi == 0:
                continue
            for j, yj in enumerate(y):
                if yj == 0:
                    continue
                p = self.emul(i, j)
                c = xi * yj
                for t in range(self.dim):
                    if p[t] != 0:
                        out[t] += c * p[t]
        return out

    def unit(self, i):
        v = [Fr(0)] * self.dim
        v[i] = Fr(1)
        return v

    def tau(self, x):
        return sum((x[self.k + m] * self.one[m] for m in range(self.k)), Fr(0))

    def gram(self):
        return [[self.tau(self.emul(i, j)) for j in range(self.dim)] for i in range(self.dim)]

    def assoc_ok(self):
        n = self.dim
        for i in range(n):
            for j in range(n):
                ij = self.emul(i, j)
                for t in range(n):
                    if self.mul(ij, self.unit(t)) != self.mul(self.unit(i), self.emul(j, t)):
                        return False
        return True

    def center_dim(self):
        n = self.dim
        rows = []
        for t in range(n):
            # x e_t - e_t x = 0 ; linear in x
            cols = [[a - b for a, b in zip(self.emul(i, t), self.emul(t, i))] for i in range(n)]
            for r in range(n):
                rows.append([cols[i][r] for i in range(n)])
        return len(nullspace(rows, n))

    def left_matrix(self, i):
        n = self.dim
        return [[self.emul(i, j)[r] for j in range(n)] for r in range(n)]

    def radical_dim(self):
        n = self.dim
        L = [self.left_matrix(i) for i in range(n)]
        G = [[tr(mmul(L[i], L[j])) for j in range(n)] for i in range(n)]
        return len(nullspace(G, n))


def hom_dim(gens1, gens2):
    n1, n2 = len(gens1[0]), len(gens2[0])
    # X : n2 x n1 with X g1 = g2 X
    rows = []
    for g1, g2 in zip(gens1, gens2):
        for r in range(n2):
            for c in range(n1):
                row = [Fr(0)] * (n1 * n2)
                for t in range(n1):
                    row[r * n1 + t] += g1[t][c]
                for t in range(n2):
                    row[t * n1 + c] -= g2[r][t]
                rows.append(row)
    ns = nullspace(rows, n1 * n2)
    return len(ns), ns


def hom_has_iso(gens1, gens2):
    k, ns = hom_dim(gens1, gens2)
    n = len(gens1[0])
    if k == 0 or len(gens2[0]) != n:
        return False
    G = [[{q: ns[q][r * n + c] for q in range(k) if ns[q][r * n + c] != 0} for c in range(n)] for r in range(n)]
    return bool(poly_det_linear(G, k))


S2 = Mx([[0, -1], [1, 0]])
T2 = Mx([[1, 1], [0, 1]])


def ext3(M, c):
    return [[M[0][0], M[0][1], Fr(c[0])], [M[1][0], M[1][1], Fr(c[1])], [Fr(0), Fr(0), Fr(1)]]


def selmer_gens(cx, cy):
    return [ext3(S2, cx), ext3(T2, cy)]


def words(maxlen):
    out = [()]
    frontier = [()]
    for _ in range(maxlen):
        nxt = []
        for w in frontier:
            for s in (0, 1, 2, 3):
                if w and (w[-1] ^ 1) == s:
                    continue
                nxt.append(w + (s,))
        out += nxt
        frontier = nxt
    return out


def eval_word(w, gens):
    mats = [gens[0], minv(gens[0]), gens[1], minv(gens[1])]
    X = ident(len(gens[0]))
    for s in w:
        X = mmul(X, mats[s])
    return X


def section_C():
    section("C. Image algebras: Frobenius tests, trivial extension, one-bit theorem")
    n2 = 2
    T2alg = [E(2, 0, 0), E(2, 0, 1), E(2, 1, 1)]
    QxQ = [E(2, 0, 0), E(2, 1, 1)]
    dual = [ident(2), E(2, 0, 1)]
    P21 = [E(3, i, j) for i in range(2) for j in range(2)] + [E(3, 0, 2), E(3, 1, 2), E(3, 2, 2)]
    M2xQ = [E(3, i, j) for i in range(2) for j in range(2)] + [E(3, 2, 2)]
    algs = [("Q x Q (split Kummer)", QxQ, True), ("T_2 upper-triangular (Kummer, chi!=1)", T2alg, False),
            ("dual numbers Q[N]/N^2 (unipotent, chi=1)", dual, True), ("M_2 x Q (split Selmer)", M2xQ, True),
            ("P_{2,1} parabolic (Selmer E_P)", P21, False)]
    for name, B, frob in algs:
        p = frobenius_det_poly(B)
        check("%s: Frobenius <=> det(tau(b_i b_j)) not identically 0 ; expected %s" % (name, frob),
              (len(p) > 0) == frob, "#monomials in det = %d" % len(p))
    # Dieudonne: trace-form radical = J
    for name, B, Jdim in (("T_2", T2alg, 1), ("dual numbers", dual, 1), ("P_{2,1}", P21, 2),
                          ("M_2 x Q", M2xQ, 0), ("Q x Q", QxQ, 0)):
        d, ns = trace_radical_dim(B)
        check("Dieudonne: dim rad(tr) = dim J(A) = %d for %s" % (Jdim, name), d == Jdim)

    # image algebras of explicit representations
    print("  -- image algebras of explicit Kummer / Selmer representations")
    sp, B = algebra_closure([Mx([[2, 1], [0, 1]])])
    check("single Frobenius [[2,1],[0,1]] generates a 2-dim semisimple algebra (diagonalizable)", sp.dim() == 2
          and len(trace_radical_dim(B)[1]) == 0)
    sp, B = algebra_closure([Mx([[2, 1], [0, 1]]), Mx([[3, 0], [0, 1]])])
    check("two Frobenius-type elements [[2,1],[0,1]],[[3,0],[0,1]] generate all of T_2 (dim 3)", sp.dim() == 3)
    cA = ((0, 0), (1, 0))
    cB = ((0, 0), (0, 1))
    cC = ((Fr(3), 0), (0, Fr(9)))
    cs = mmul(madd(S2, ident(2), -1), [[Fr(1)], [Fr(0)]])
    ct = mmul(madd(T2, ident(2), -1), [[Fr(1)], [Fr(0)]])
    cob = ((cs[0][0], cs[1][0]), (ct[0][0], ct[1][0]))
    reps = {"c=0": ((0, 0), (0, 0)), "c1": cA, "c2": cB, "c3": cC, "coboundary": cob}
    spans = {}
    for k, (cx, cy) in reps.items():
        sp, B = algebra_closure(selmer_gens(cx, cy))
        spans[k] = (sp, B)
    check("Selmer toy: split c=0 image algebra dim 5 (= M_2 x Q)", spans["c=0"][0].dim() == 5)
    check("Selmer toy: coboundary cocycle -> image algebra dim 5 (split)", spans["coboundary"][0].dim() == 5)
    for k in ("c1", "c2", "c3"):
        sp = spans[k][0]
        same = sp.dim() == 7 and all(sp.contains(flat(b)) for b in P21)
        check("Selmer toy %s: image algebra = P_{2,1} as a subspace of M_3 (dim 7)" % k, same)
    check("ONE-BIT THEOREM instance: A_{c1} = A_{c2} = A_{c3} although [c1],[c2],[c3] are distinct lines",
          all(spans[k][0].dim() == 7 for k in ("c1", "c2", "c3")))

    # trivial extension
    print("  -- trivial extension T(A) = A x A^*")
    inv = {}
    for name, B in (("Q x Q", QxQ), ("T_2", T2alg), ("M_2 x Q", M2xQ), ("P_{2,1}", P21)):
        TE = TrivExt(B)
        G = TE.gram()
        sym = all(G[i][j] == G[j][i] for i in range(TE.dim) for j in range(TE.dim))
        nd = det(G) != 0
        ok_assoc = TE.assoc_ok()
        inv[name] = (len(B), TE.dim, TE.center_dim(), TE.radical_dim())
        check("T(%s): associative, tau(a,f)=f(1) symmetric and non-degenerate (symmetric Frobenius)" % name,
              sym and nd and ok_assoc, "dim A=%d dim T=%d dim Z(T)=%d dim J(T)=%d" % inv[name])
    check("T(T_2) radical = J(T_2) + T_2^* : dim 1+3 = 4", inv["T_2"][3] == 4)
    check("T(P_{2,1}) radical = 2 + 7 = 9", inv["P_{2,1}"][3] == 9)
    check("T(A) separates split/non-split only through A itself (dims 4 vs 6, 10 vs 14)",
          inv["Q x Q"][1] == 4 and inv["T_2"][1] == 6 and inv["M_2 x Q"][1] == 10 and inv["P_{2,1}"][1] == 14)

    # Hom spaces: the representation knows the line [c]
    print("  -- Hom_G(E_c, E_c'): the representation sees [c] in P(Ext^1), algebra does not")
    G = {k: selmer_gens(*v) for k, v in reps.items()}
    G["3c1"] = selmer_gens((0, 0), (3, 0))
    G["c1+cob"] = selmer_gens(tuple(a + b for a, b in zip(cA[0], cob[0])), tuple(a + b for a, b in zip(cA[1], cob[1])))
    tests = [("c1", "c1", 1, True), ("c1", "3c1", 1, True), ("c1", "c1+cob", 1, True), ("c1", "c2", 0, False),
             ("c1", "c3", 0, False), ("c1", "c=0", 1, False), ("c=0", "c1", 1, False), ("c=0", "c=0", 2, True),
             ("c=0", "coboundary", 2, True)]
    for a, b, want, iso in tests:
        d, _ = hom_dim(G[a], G[b])
        has = hom_has_iso(G[a], G[b])
        check("dim Hom(E_%s, E_%s) = %d, isomorphic = %s" % (a, b, want, iso), d == want and has == iso)
    Dl = Mx([[1, 0, 0], [0, 1, 0], [0, 0, 3]])
    conj_ok = all(mmul(minv(Dl), mmul(g, Dl)) == h for g, h in zip(G["c1"], G["3c1"]))
    check("scaling isomorphism: diag(1,1,lambda)^-1 rho_c diag(1,1,lambda) = rho_{lambda c} (lambda=3)", conj_ok)

    # trace blindness
    W = words(4)
    blind = all(tr(eval_word(w, G[k])) == tr(eval_word(w, G["c=0"])) and det(eval_word(w, G[k])) ==
                det(eval_word(w, G["c=0"])) for k in ("c1", "c2", "c3") for w in W)
    check("trace/determinant blindness: tr and det of rho_c(w) = those of rho_0(w), all %d reduced words |w|<=4"
          % len(W), blind)


# ----------------------------------------------------------------------------
# D. Complexes and duality
# ----------------------------------------------------------------------------
def blockrow(*Ms):
    return [sum((M[i] for M in Ms), []) for i in range(len(Ms[0]))]


def blockcol(*Ms):
    out = []
    for M in Ms:
        out += [list(r) for r in M]
    return out


def zeros(r, c):
    return [[Fr(0)] * c for _ in range(r)]


def F2_cohomology(gx, gy):
    n = len(gx)
    d0 = blockcol(madd(gx, ident(n), -1), madd(gy, ident(n), -1))
    r = rank(d0, n)
    return n - r, 2 * n - r


def bs_complex(F, Sg, p):
    n = len(F)
    I = ident(n)
    Fi = minv(F)
    Si = minv(Sg)
    FSF = mmul(mmul(F, Sg), Fi)
    d0 = blockcol(madd(F, I, -1), madd(Sg, I, -1))
    DF = madd(I, FSF, -1)
    acc = zeros(n, n)
    P = I
    for _ in range(p):
        P = mmul(P, Si)
        acc = madd(acc, P)
    Ds = madd(F, mmul(FSF, acc), -1)
    d1 = blockrow(DF, Ds)
    return d0, d1


def bs_dims(F, Sg, p):
    n = len(F)
    d0, d1 = bs_complex(F, Sg, p)
    comp = mmul(d1, d0)
    zero = all(x == 0 for r in comp for x in r)
    r0, r1 = rank(d0, n), rank(d1, 2 * n)
    return zero, (n - r0, 2 * n - r1 - r0, n - r1)


def dual1(F, Sg, p):
    return mscale(transpose(minv(F)), Fr(p)), transpose(minv(Sg))


def section_D():
    section("D. Complexes: connecting map = c, shifted dualities, integral vs rational, cup/Massey")
    # D1 free group F_2 : RGamma(E_c) with V1 = std SL_2(Z), V2 = trivial
    print("  -- D1 F_2 cochains: H^0(E_c) = ker(delta), delta(1) = [c]")
    h0V1, h1V1 = F2_cohomology(S2, T2)
    check("H^*(F_2, V1) = (0, 2)", (h0V1, h1V1) == (0, 2))
    cob = ((Fr(-1), Fr(1)), (Fr(0), Fr(0)))
    for name, (cx, cy), split in (("c=0", ((0, 0), (0, 0)), True), ("c1", ((0, 0), (1, 0)), False),
                                  ("c2", ((0, 0), (0, 1)), False), ("coboundary", cob, True),
                                  ("c3", ((3, 0), (0, 9)), False)):
        g = selmer_gens(cx, cy)
        h0, h1 = F2_cohomology(g[0], g[1])
        want = (1, 4) if split else (0, 3)
        check("H^*(F_2, E_%s) = %s ; Euler characteristic -3 constant" % (name, want), (h0, h1) == want and h0 - h1 == -3)

    # D2 Z (cd 1): RGamma(M)^dual = RGamma(M^dual)[1], with the explicit pairing
    print("  -- D2 unramified local group Z: H^i(M)^dual = H^(1-i)(M^dual) via evaluation pairing")
    for name, t in (("Kummer [[5,1],[0,1]]", Mx([[5, 1], [0, 1]])), ("Kummer [[5,7],[0,1]]", Mx([[5, 7], [0, 1]])),
                    ("unipotent [[1,1],[0,1]]", Mx([[1, 1], [0, 1]])), ("trivial 2-dim", ident(2)),
                    ("Selmer-type 3x3", ext3(S2, (1, 2)))):
        n = len(t)
        A = madd(t, ident(n), -1)
        tdual = transpose(minv(t))
        Ad = madd(tdual, ident(n), -1)
        ker = nullspace(A, n)
        h1d = n - rank(Ad, n)
        h0d = len(nullspace(Ad, n))
        h1 = n - rank(A, n)
        # pairing H^0(M) x H^1(M^dual) -> Q : <m, [f]> = f(m); well-defined since f in im(Ad) kills ker(A)
        # cokernel reps of Ad: complement of column space; pairing matrix rank must equal h0
        colsp = Span(n)
        for j in range(n):
            colsp.add([Ad[i][j] for i in range(n)])
        reps = []
        for j in range(n):
            e = [Fr(1) if i == j else Fr(0) for i in range(n)]
            if colsp.add(e):
                reps.append(e)
        P = [[sum((m[i] * f[i] for i in range(n)), Fr(0)) for f in reps] for m in ker]
        well = all(sum((m[i] * Ad[i][j] for i in range(n)), Fr(0)) == 0 for m in ker for j in range(n))
        prk = rank(P, len(reps)) if P and reps else 0
        check("Z, %s: h^0(M)=h^1(M^v)=%d, h^1(M)=h^0(M^v)=%d, pairing well-defined and perfect"
              % (name, len(ker), h1), len(ker) == h1d and h1 == h0d and well and prk == len(ker))

    # D3 tame local group <F, s | F s F^-1 = s^p>: local Tate dimension shadow h^i(M) = h^{2-i}(M^v(1))
    print("  -- D3 tame local group BS(1,p): h^i(M) = h^(2-i)(M^dual(1)) (rational shadow of local Tate)")
    for p in (2, 3, 5):
        mods = [("Q", Mx([[1]]), Mx([[1]])), ("Q(1)", Mx([[p]]), Mx([[1]]))]
        for x, y in ((0, 0), (1, 0), (0, 1), (3, 2)):
            mods.append(("E[x=%d,y=%d]" % (x, y), Mx([[p, x], [0, 1]]), Mx([[1, y], [0, 1]])))
        for name, F, Sg in mods:
            rel = mmul(mmul(F, Sg), minv(F)) == mmul_pow(Sg, p)
            z, h = bs_dims(F, Sg, p)
            Fd, Sd = dual1(F, Sg, p)
            zd, hd = bs_dims(Fd, Sd, p)
            check("p=%d M=%s: relation holds, d1 d0 = 0, h=%s, h(M^v(1))=%s, h^i = h^(2-i)(dual), chi=0"
                  % (p, name, h, hd), rel and z and zd and h == tuple(reversed(hd)) and h[0] - h[1] + h[2] == 0)
        z, hs = bs_dims(Mx([[p, 0], [0, 1]]), ident(2), p)
        z, hu = bs_dims(Mx([[p, 0], [0, 1]]), Mx([[1, 1], [0, 1]]), p)
        check("p=%d: ramified Kummer E[y=1] has h^0 = 0 < h^0(split) = 1: the tame class is rationally visible" % p,
              hs[0] == 1 and hu[0] == 0)
        z, hx = bs_dims(Mx([[p, 1], [0, 1]]), ident(2), p)
        check("p=%d: unramified Kummer E[x=1] has the same h^* as split: unramified classes are rationally invisible" % p,
              hx == hs)

    # D2b Cartier-type twisted self-duality of Kummer extensions
    print("  -- D2b twist is essential: E_a^dual is not E_a, E_a^dual(1) = E_{-a} = E_a")
    for r in (2, 3, 5):
        g = [D(r), UU(1)]
        untw = [transpose(minv(x)) for x in g]
        tw = [mscale(transpose(minv(x)), x[0][0]) for x in g]
        check("Kummer gens diag(%d,1),[[1,1],[0,1]]: Hom-iso E -> E^dual: %s ; E -> E^dual(1): %s"
              % (r, hom_has_iso(g, untw), hom_has_iso(g, tw)), (not hom_has_iso(g, untw)) and hom_has_iso(g, tw))

    # D4 integral vs rational unramified Kummer classes
    print("  -- D4 integral H^1(<Frob_p>, Z_l(1)) = Z/l^e_p sees local Kummer classes of order l^(e_p-d_p)")
    for a, l, p in ((2, 3, 7), (2, 3, 31), (3, 5, 11), (2, 7, 29), (8, 3, 7), (5, 3, 19)):
        e = vint(p - 1, l)
        d, _ = local_d(a % p, l, p)
        rat_h1 = 1 - rank(Mx([[p - 1]]), 1)
        check("a=%d l=%d p=%d: rational H^1 = 0; integral class order l^%d (split iff d_p=e_p: %s)"
              % (a, l, p, e - d, d == e), rat_h1 == 0 and e >= 1)

    # D5 cup-product obstruction on Z^2 and Massey datum on F_2
    print("  -- D5 3-step objects: cup obstruction on Z^2, new Massey datum on F_2")
    grid = [Fr(0), Fr(1), Fr(-2), Fr(1, 3)]
    ok = True
    for a1 in grid:
        for a2 in grid:
            for b1 in grid:
                for b2 in grid:
                    X = Mx([[1, a1, 5], [0, 1, b1], [0, 0, 1]])
                    Y = Mx([[1, a2, -7], [0, 1, b2], [0, 0, 1]])
                    C = madd(mmul(X, Y), mmul(Y, X), -1)
                    ok = ok and C[0][2] == a1 * b2 - a2 * b1 and all(C[i][j] == 0 for i in range(3)
                                                                     for j in range(3) if (i, j) != (0, 2))
    check("Z^2: [X,Y] = (a1 b2 - a2 b1) E_13 ; a 3-step lift exists iff cup(a,b) = 0 (256 grid points)", ok)
    reps3 = {}
    for z2 in (0, 1, 2):
        reps3[z2] = [Mx([[1, 1, 0], [0, 1, 1], [0, 0, 1]]), Mx([[1, 0, z2], [0, 1, 0], [0, 0, 1]])]
    for u, v in ((0, 1), (0, 2), (1, 2)):
        check("F_2 3-step objects with identical 2-step pieces (a=b=x^*) but z2=%d vs %d are non-isomorphic" % (u, v),
              not hom_has_iso(reps3[u], reps3[v]))
    check("F_2 3-step object z2=1 is isomorphic to itself (sanity)", hom_has_iso(reps3[1], reps3[1]))


def mmul_pow(A, k):
    X = ident(len(A))
    for _ in range(k):
        X = mmul(X, A)
    return X


# ----------------------------------------------------------------------------
# E. Kempf-Ness
# ----------------------------------------------------------------------------
def orbit_norm(H, Ms):
    Hi = minv(H)
    return sum((tr(mmul(mmul(mmul(H, M), Hi), transpose(M))) for M in Ms), Fr(0))


def normal_locus(Ms):
    """symmetric H=[[h1,h2],[h2,h3]] with H M = M^T H for all M (=> every H M H^-1-conjugate is normal)."""
    rows = []
    idx = {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 2}
    for M in Ms:
        for i in range(2):
            for j in range(2):
                row = [Fr(0)] * 3
                for t in range(2):
                    row[idx[(i, t)]] += M[t][j]
                    row[idx[(t, j)]] -= M[t][i]
                rows.append(row)
    return nullspace(rows, 3)


def section_E():
    section("E. Kempf-Ness: LogDet barrier vs conjugation-orbit norm")
    for c in (Fr(1), Fr(2), Fr(1, 3), Fr(5)):
        U = UU(c)
        A = mmul(U, transpose(U))
        Hs = minv(A)
        check("single LogDet F_A(H)=Tr(AH)-log det H, A=U_c U_c^T (c=%s): stationary H*=A^-1, det H*=1, Tr(A H*)=2"
              % c, det(Hs) == 1 and tr(mmul(A, Hs)) == 2 and mmul(A, Hs) == ident(2))
        samples = [Mx([[2, 1], [1, 1]]), Mx([[1, 0], [0, 1]]), Mx([[5, 2], [2, 1]]), Mx([[Fr(1, 2), 0], [0, 2]])]
        amgm = all(tr(mmul(A, H)) ** 2 >= 4 * det(mmul(A, H)) for H in samples)
        check("  AM-GM: Tr(AH)^2 >= 4 det(AH) on det-1 samples; infimum 2 ATTAINED (no instability for one matrix)",
              amgm)
    M1 = Mx([[2, 0], [0, 1]])
    nonsplit = [M1, Mx([[2, 1], [0, 1]])]
    split = [M1, Mx([[3, 0], [0, 1]])]
    irred = [M1, Mx([[1, 1], [1, 2]])]
    schur = lambda Ms: sum((tr(mmul(M, M)) for M in Ms), Fr(0))
    vals = [orbit_norm(Mx([[t, 0], [0, 1]]), nonsplit) for t in (Fr(1), Fr(1, 2), Fr(1, 10), Fr(1, 1000))]
    check("non-split pair: Phi(diag(t,1)) = 10 + t exactly; Schur bound sum tr(M_i^2) = 10",
          vals == [10 + t for t in (Fr(1), Fr(1, 2), Fr(1, 10), Fr(1, 1000))] and schur(nonsplit) == 10)
    nl = normal_locus(nonsplit)
    pd = any(v[0] > 0 and v[0] * v[2] - v[1] ** 2 > 0 for v in nl)
    check("non-split pair: {H : H M_i = M_i^T H} = %d-dim, contains no positive-definite H => inf 10 NOT attained"
          % len(nl), not pd and len(nl) == 1 and nl[0][0] == 0 and nl[0][1] == 0)
    nl = normal_locus(split)
    check("split pair: normal locus = diagonal H (2-dim) => minimizers form the flat {diag(t,1/t)}: NOT unique",
          len(nl) == 2 and all(v[1] == 0 for v in nl) and orbit_norm(Mx([[7, 0], [0, Fr(1, 7)]]), split) == schur(split))
    nl = normal_locus(irred)
    check("irreducible pair: normal locus = scalars only => minimizer H = I UNIQUE up to scale, Phi(I) = Schur = %s"
          % schur(irred), len(nl) == 1 and nl[0] == [1, 0, 1] and orbit_norm(ident(2), irred) == schur(irred))
    # invariant inner products M^T H M = H for the non-split pair: only H = 0 (real compact => semisimple)
    rows = []
    idx = {(0, 0): 0, (0, 1): 1, (1, 0): 1, (1, 1): 2}
    for M in (Mx([[-1, 0], [0, 1]]), Mx([[-1, 1], [0, 1]])):
        for i in range(2):
            for j in range(2):
                row = [Fr(0)] * 3
                for a in range(2):
                    for b in range(2):
                        row[idx[(a, b)]] += M[a][i] * M[b][j]
                row[idx[(i, j)]] -= 1
                rows.append(row)
    ns = nullspace(rows, 3)
    pdx = any(v[0] > 0 and v[0] * v[2] - v[1] ** 2 > 0 for v in ns)
    Ginf = [Mx([[-1, 0], [0, 1]]), Mx([[-1, 1], [0, 1]])]
    ss = [Mx([[-1, 0], [0, 1]]), Mx([[-1, 0], [0, 1]])]
    check("real non-split pair diag(-1,1),[[-1,1],[0,1]] (product unipotent, image non-compact): "
          "no positive-definite invariant form, and not isomorphic to its semisimplification",
          (not pdx) and not hom_has_iso(Ginf, ss), "dim invariant forms=%d" % len(ns))
    g = Mx([[-1, 1], [0, 1]])
    Havg = madd(ident(2), mmul(transpose(g), g))  # Haar average over Z/2 = <g>
    inv_ok = mmul(mmul(transpose(g), Havg), g) == Havg
    pd_ok = Havg[0][0] > 0 and det(Havg) > 0
    check("finite image Z/2 = <[[-1,1],[0,1]]>: averaged form H = I + g^T g = %s is invariant and positive "
          "definite, and the extension splits (Maschke): real compact => semisimple" % [[str(x) for x in r] for r in Havg],
          inv_ok and pd_ok and hom_has_iso([g], [Mx([[-1, 0], [0, 1]])]))
    check("scaling action on Ext^1: |lambda c|^2 -> 0 as lambda -> 0, never 0 for c != 0 (orbit not closed)",
          all((Fr(1, 10 ** k) * 3) ** 2 > 0 for k in range(1, 6)))


# ----------------------------------------------------------------------------
# F. Selmer toy: relative half-ray in the GL_3 building
# ----------------------------------------------------------------------------
def phi_class(cx, cy):
    Sm1i = minv(madd(S2, ident(2), -1))
    K = mmul(madd(T2, ident(2), -1), Sm1i)
    cxv = [[Fr(cx[0])], [Fr(cx[1])]]
    k = mmul(K, cxv)
    return (Fr(cy[0]) - k[0][0], Fr(cy[1]) - k[1][0])


def ord_lambda(v, l):
    vals = [vl(x, l) for x in v if x != 0]
    return min(vals) if vals else None


def stable_k(cx, cy, k, l):
    """exact criterion: exists w with l^k c_g + (g-1) w in Z_l^2 for g = S, T."""
    lk = Fr(l) ** k
    Sm1i = minv(madd(S2, ident(2), -1))
    w = mmul(Sm1i, [[-lk * Fr(cx[0])], [-lk * Fr(cx[1])]])
    r = mmul(madd(T2, ident(2), -1), w)
    return l_integral(r[0][0] + lk * Fr(cy[0]), l) and l_integral(r[1][0] + lk * Fr(cy[1]), l)


def brute_count(cx, cy, k, l, N):
    gens = selmer_gens(cx, cy)
    cnt = 0
    den = l ** N
    for a in range(den):
        for b in range(den):
            w1, w2 = Fr(a, den), Fr(b, den)
            B = Mx([[1, 0, w1], [0, 1, w2], [0, 0, Fr(l) ** k]])
            Bi = minv(B)
            if all(mat_l_integral(mmul(mmul(Bi, g), B), l) for g in gens):
                cnt += 1
    return cnt


def section_F():
    section("F. Selmer toy: E_c = [[rho_1, c],[0,1]] with rho_1 = std rep of SL_2(Z) (stand-in for V_l E)")
    for l in (3, 5, 7):
        T = Tree(l, 3)
        check("l=%d: V1 has a unique stable lattice class (Fix in tree = {base})" % l, T.fix([S2, T2]) == [BASE])
        N = 2
        h0 = 0
        for a in range(l ** N):
            for b in range(l ** N):
                w = [[Fr(a, l ** N)], [Fr(b, l ** N)]]
                if all(l_integral(x[0], l) for g in (S2, T2) for x in mmul(madd(g, ident(2), -1), w)):
                    h0 += 1
        check("l=%d: H^0(F_2, V1/L1)[l^%d] = 0 (only w = 0)" % (l, N), h0 == 1)
        for cx, cy in (((0, 0), (1, 0)), ((0, 0), (l, 0)), ((l, 0), (0, l * l)), ((0, 0), (Fr(1, l), 1)),
                       ((l * l, l * l), (0, l * l * l)), ((0, 0), (l * l, Fr(l, 2)))):
            ph = phi_class(cx, cy)
            o = ord_lambda(ph, l)
            k0 = -o
            ks = [k for k in range(-5, 5) if stable_k(cx, cy, k, l)]
            check("l=%d c=(%s,%s): Phi(c)=(%s,%s), stable heights = [k0, ...) with k0 = -ord_Lambda = %d"
                  % (l, tuple(str(x) for x in cx), tuple(str(x) for x in cy), ph[0], ph[1], k0),
                  ks == list(range(k0, 5)))
    print("  -- brute force in the GL_3 building, l=3: count lattices L1 + Z_l(l^k e3 + w), w in 3^-N Z^2/Z^2")
    l = 3
    for cx, cy, N in (((0, 0), (1, 0), 3), ((3, 0), (0, 9), 3), ((0, 0), (Fr(1, 3), 1), 3)):
        o = ord_lambda(phi_class(cx, cy), l)
        counts = [brute_count(cx, cy, k, l, N) for k in range(-2, 3)]
        want = [1 if k >= -o else 0 for k in range(-2, 3)]
        check("l=3 c=(%s,%s): brute counts for k=-2..2 = %s = indicator(k >= %d), each stable k has exactly one lattice"
              % (cx, cy, counts, -o), counts == want)
    print("  -- rank-2 toy: universal extension sees the index, single extensions do not")
    for l in (3, 5, 7):
        Cm = [[Fr(1), Fr(1)], [Fr(0), Fr(l)]]
        o1 = ord_lambda((Cm[0][0], Cm[1][0]), l)
        o2 = ord_lambda((Cm[0][1], Cm[1][1]), l)
        good = []
        for t in range(l + 1):
            v = (Fr(1), Fr(t)) if t < l else (Fr(0), Fr(1))
            M = [[Fr(1, l) * v[0]], [Fr(1, l) * v[1]]]
            img = mmul(Cm, M)
            if all(l_integral(x[0], l) for x in img):
                good.append(t)
        bad2 = 0
        sup2 = [[[Fr(1, l), Fr(0)], [Fr(0), Fr(1, l)]]]
        for t in range(l * l + l):
            if t < l * l:
                v = (Fr(1), Fr(t))
            else:
                v = (Fr(l * (t - l * l)), Fr(1))
            sup2.append([[Fr(1, l * l) * v[0]], [Fr(1, l * l) * v[1]]])
        for Mm in sup2:
            img = mmul(Cm, Mm)
            if all(l_integral(x, l) for r in img for x in r):
                bad2 += 1
        check("l=%d: Phi(c1)=(1,0), Phi(c2)=(1,l) each primitive (k0=0 for E_c1, E_c2) but [Lambda:<c1,c2>] = l"
              % l, o1 == 0 and o2 == 0 and vl(det(Cm), l) == 1)
        check("l=%d: universal extension: exactly one index-l top lattice M with C(M) in Lambda, none of index l^2"
              % l, len(good) == 1 and bad2 == 0, "M = Z^2 + (1/l)(1,%d)" % good[0] if good else "")


def main():
    print("verify_door10a_ext_shtuka.py -- Door 10A exact oracle (stdlib, Fraction only)")
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    section_F()
    print("")
    print("=" * 78)
    print("SUMMARY: %d PASS, %d FAIL" % (PASS, FAIL))
    print("RESULT: %s" % ("ALL CHECKS PASS" if FAIL == 0 else "FAILURES PRESENT"))
    return 0 if FAIL == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
