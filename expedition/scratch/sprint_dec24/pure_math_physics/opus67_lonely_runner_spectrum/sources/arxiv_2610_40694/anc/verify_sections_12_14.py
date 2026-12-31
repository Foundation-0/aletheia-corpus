#!/usr/bin/env python3
"""Verification script for the sections on subtori of codimension two, on the three-runner spectrum and on five and
six speeds of "Barely lonely runners".

Standard library only.  Exact integer and rational arithmetic throughout.
Each check prints PASS or raises AssertionError.

  A1  Lemma (zonotopal form): the zonotope formula for ML(U) against an independent exact
      two-dimensional maximizer, for subtori of T^4 with small coefficients.
  A2  Proposition (contact) and Lemma (three runners), end to end: for every codimension-two subtorus
      of T^4 with character matrix entries in [-2,2] (and of T^5 with entries in [-1,1]), every minimizer,
      every edge through it and every admissible Q, the triple (g, N-g, d) has the loneliness of U.
  A3  Lemma (three runners) for all (N, k, Q) with N < 90 that satisfy (a) and (b).
  A4  Corollary (arithmetic description): values of all triples with entries at most 40.
  A5  The examples of the remarks: U(A,B,C), the subtori with values 13/30 and 43/103, and N=25, k'=9, Q=7.
  C1  Theorem (three-runner spectrum): admissible pairs (N,k) by a direct search for Q against N = kH - 2ja.
  C2  Proposition (witness triples), parts (i) and (ii), for all parameters with N <= 110.
  C3  Corollary (windows): the quadruples of the proof, the finite sets of part (ii) for h <= 13.
  C4  Corollary (windows) (a), (b), (c) and the theorem against the values of all triples of distinct speeds <= 40.
  C5  The values of the remark on the level 3/7, the three named families, and the two subgroups of the remark on
      five runners.
  C6  Optional: the output file tri400.txt of three_check (values of all triples of distinct speeds <= 400).
  B1  Lemma (tight quintuples): superlevel sets of (1,2,3,4,5) and (1,3,4,5,9).
  B2  Theorem (lines of U_A and U_B).
  B3  Lemma (cells of U_C): the 120 systems.
  B4  Theorem (lines of U_C): formula against the corner lemma, criterion (i), Table, size bound,
      and the direct evaluation P >= 11 for all lines with |A|, |B| <= 45 that is used in the proof.
  B5  The sector analysis in the proof of the theorem on lines of U_C.
  B6  Proposition (values with denominator divisible by 3).
  B7  Theorems (five speeds, six speeds) against an independent exhaustive enumeration with small speeds,
      the values of the 12 + 9 sporadic sets, Schur triples, tight instances.
  B8  Lemma (flags) and Lemma (pruning) on the Korkine-Zolotarev flags of all near-tight tuples of B7.
  B9  Optional: the output files of the tree search and of the exhaustive searches, if present
      (tree4.out, tree5.out, tree6a.out, tree6b.out, brute5_300.txt, brute6_200.txt).
  B10 The number of orbits of first flag vectors within the bound of the pruning lemma at the root, and the
      comparison of the table for U_C with the four cases with k = 3 in Theorem B of Cordella (arXiv:2609.03444).
"""
import itertools, os, random, sys, time
from fractions import Fraction as F
from math import gcd, isqrt, floor, ceil

T0 = time.time()
def done(msg): print("PASS %s   [%.0f s]" % (msg, time.time() - T0)); sys.stdout.flush()

# ---------------------------------------------------------------- basic tools
def dist(z):
    z = F(z); z -= z.numerator // z.denominator
    return min(z, 1 - z)

def ml(v):
    """Exact ML of a tuple of positive integers by the corner lemma (integer arithmetic)."""
    v = sorted(set(abs(int(x)) for x in v)); assert v and v[0] > 0
    bn, bd = 0, 1; seen = set()
    for i, a in enumerate(v):
        for b in v[i:]:
            q = a + b
            if q in seen: continue
            seen.add(q)
            for m in range(1, q // 2 + 1):
                mn = q
                for x in v:
                    r = (x * m) % q
                    if q - r < r: r = q - r
                    if r < mn:
                        mn = r
                        if mn * bd <= bn * q: break
                if mn * bd > bn * q: bn, bd = mn, q
    return F(bn, bd)

def near_tight(v):
    """ML(v) < 1/n, decided exactly."""
    n = len(v)
    for i, a in enumerate(v):
        for b in v[i:]:
            q = a + b
            for m in range(1, q // 2 + 1):
                ok = True
                for x in v:
                    r = (x * m) % q
                    if q - r < r: r = q - r
                    if r * n < q: ok = False; break
                if ok: return False
    return True

def int_kernel(M):
    """Basis of {x in Z^n : M x = 0} for an integer matrix M (list of rows), by unimodular column operations."""
    n = len(M[0]); A = [list(r) for r in M]; T = [[int(i == j) for j in range(n)] for i in range(n)]
    col = 0
    for row in range(len(A)):
        while True:
            nz = [j for j in range(col, n) if A[row][j] != 0]
            if len(nz) <= 1: break
            p = min(nz, key=lambda j: abs(A[row][j]))
            for j in nz:
                if j == p: continue
                q = A[row][j] // A[row][p]
                for r in range(len(A)): A[r][j] -= q * A[r][p]
                for r in range(n): T[r][j] -= q * T[r][p]
        nz = [j for j in range(col, n) if A[row][j] != 0]
        if nz:
            p = nz[0]
            for r in range(len(A)): A[r][col], A[r][p] = A[r][p], A[r][col]
            for r in range(n): T[r][col], T[r][p] = T[r][p], T[r][col]
            col += 1
    return [[T[r][j] for r in range(n)] for j in range(col, n)]

def ml_torus2(forms):
    """Exact max over T^2 of min_i ||s_i x + r_i y||, forms = [(s_i, r_i)]: all candidate points where three signed
    branches are equal, or two proportional forms are at a common level and a third at a half integer, or two
    independent forms are at half integers.  Independent of the zonotope formula."""
    forms = [(int(s), int(r)) for s, r in forms if (s, r) != (0, 0)]
    n = len(forms)
    def val(x, y): return min(dist(s * x + r * y) for s, r in forms)
    def det3(A): return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1]) - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0]) + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))
    def solve3(A, b):
        d = det3(A); out = []
        for c in range(3):
            Mx = [list(row) for row in A]
            for i in range(3): Mx[i][c] = b[i]
            out.append(F(det3(Mx), d))
        return out
    B = [abs(s) + abs(r) + 1 for s, r in forms]
    best = F(0)
    for (i, j, m) in itertools.combinations(range(n), 3):
        for sg in itertools.product((1, -1), repeat=3):
            A = [[forms[i][0], forms[i][1], -sg[0]], [forms[j][0], forms[j][1], -sg[1]], [forms[m][0], forms[m][1], -sg[2]]]
            if det3(A) == 0: continue
            for ki in range(0, B[i] + 1):                    # a common translation by Z^2 allows k_i >= 0 ... keep the full range for the others
                for kj in range(-B[j], B[j] + 1):
                    for km in range(-B[m], B[m] + 1):
                        for kk in ((ki, kj, km), (-ki, kj, km)):
                            x, y, d = solve3(A, kk)
                            if d <= best or d > F(1, 2): continue
                            best = max(best, val(x, y))
    for (i, j) in itertools.combinations(range(n), 2):
        if forms[i][0] * forms[j][1] != forms[j][0] * forms[i][1]: continue
        for m in range(n):
            if m in (i, j): continue
            for sg in itertools.product((1, -1), repeat=2):
                A = [[forms[i][0], forms[i][1], -sg[0]], [forms[j][0], forms[j][1], -sg[1]], [forms[m][0], forms[m][1], 0]]
                if det3(A) == 0: continue
                for ki in range(-B[i], B[i] + 1):
                    for kj in range(-B[j], B[j] + 1):
                        for km in range(-B[m], B[m] + 1):
                            x, y, d = solve3(A, (ki, kj, F(2 * km + 1, 2)))
                            if d <= best or d > F(1, 2): continue
                            best = max(best, val(x, y))
    for (i, j) in itertools.combinations(range(n), 2):
        det = forms[i][0] * forms[j][1] - forms[j][0] * forms[i][1]
        if det == 0: continue
        for ki in range(-B[i], B[i] + 1):
            for kj in range(-B[j], B[j] + 1):
                bi, bj = F(2 * ki + 1, 2), F(2 * kj + 1, 2)
                x = F(bi * forms[j][1] - bj * forms[i][1], det); y = F(forms[i][0] * bj - forms[j][0] * bi, det)
                best = max(best, val(x, y))
    return best

# ---------------------------------------------------------------- Section "codimension two"
def proper(cols):
    """columns generate Z^2 and for every i the others span R^2"""
    n = len(cols); g = 0
    for i in range(n):
        for j in range(i + 1, n): g = gcd(g, cols[i][0] * cols[j][1] - cols[i][1] * cols[j][0])
    if g != 1: return False
    for i in range(n):
        if not any(cols[a][0] * cols[b][1] - cols[a][1] * cols[b][0] != 0 for a in range(n) for b in range(a + 1, n) if a != i and b != i): return False
    return True

def zonotope_ml(cols):
    """ML(U) by Lemma (zonotopal form), with all minimizers t* (up to sign) of the gauge on the coset omega + 2Z^2."""
    n = len(cols)
    sx = sum(c[0] for c in cols); sy = sum(c[1] for c in cols)
    if sx % 2 == 0 and sy % 2 == 0: return F(1, 2), []
    X = sum(abs(c[0]) for c in cols); Y = sum(abs(c[1]) for c in cols)
    Del = [sum(abs(c[0] * e[1] - c[1] * e[0]) for e in cols) for c in cols]
    best = None; arg = []
    for x in range(-X, X + 1):
        if (x - sx) % 2: continue
        for y in range(-Y, Y + 1):
            if (y - sy) % 2: continue
            g = max(F(abs(c[0] * y - c[1] * x), D) for c, D in zip(cols, Del) if D)
            if best is None or g < best: best, arg = g, [(x, y)]
            elif g == best: arg.append((x, y))
    return (1 - best) / 2, arg

def egcd(a, b):
    if b == 0: return (abs(a), (1 if a >= 0 else -1), 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y

def contact_triples(cols):
    """All triples (g, N-g, d) produced by Proposition (contact) and Lemma (three runners), over all minimizers,
    edges and admissible Q.  Returns (ML(U), list of (N, k, Q, triple))."""
    mu, mins = zonotope_ml(cols)
    out = []
    if mu == F(1, 2): return mu, out
    rho = 1 - 2 * mu
    Del = [sum(abs(c[0] * e[1] - c[1] * e[0]) for e in cols) for c in cols]
    for (x, y) in mins:
        dirs = set()
        for c, D in zip(cols, Del):
            if D == 0: continue
            if F(abs(c[0] * y - c[1] * x), D) != rho: continue
            g = gcd(abs(c[0]), abs(c[1])); u = (c[0] // g, c[1] // g)
            if u[0] < 0 or (u[0] == 0 and u[1] < 0): u = (-u[0], -u[1])
            dirs.add(u)
        for (ux, uy) in dirs:
            gg, a, b = egcd(ux, uy); assert a * ux + b * uy == 1
            # unimodular map p -> (det(p,u), a p_x + b p_y), which sends u to (0,1)
            tx = uy * x - ux * y; ty = a * x + b * y
            if tx < 0: tx, ty = -tx, -ty
            e = N = Q0 = 0
            for c in cols:
                if c == (0, 0): continue
                px = uy * c[0] - ux * c[1]; py = a * c[0] + b * c[1]
                if px == 0: e += abs(py)
                else:
                    if px < 0: px, py = -px, -py
                    N += px; Q0 += py
            k = tx
            assert F(k, N) == rho and 0 < k < N and (N - k) % 2 == 0 and abs(N * ty - k * Q0) <= k * e
            kp = (N - k) // 2
            found = False
            for Q in range(Q0 - e + 1, Q0 + e, 2):
                if abs(N * ty - k * Q) > k: continue
                found = True
                # (a) and (b)
                assert all(dist(F(j * Q, N)) < F(kp, N) for j in range(kp + 1, N - kp))
                assert dist(F(kp * Q, N)) >= F(kp, N)
                d = gcd(Q, N); assert k * d <= N
                gs = [g for g in range(1, N) if gcd(g, N) == 1 and (g * Q + d) % N == 0]
                assert gs
                out.append((N, k, Q, (gs[0], N - gs[0], d)))
            assert found
    return mu, out

def checkA1(samples=60, seed=1):
    rnd = random.Random(seed); cnt = 0
    while cnt < samples:
        cols = [(rnd.randint(-2, 2), rnd.randint(-2, 2)) for _ in range(4)]
        if not proper(cols): continue
        M = [[c[0] for c in cols], [c[1] for c in cols]]
        ker = int_kernel(M); assert len(ker) == 2
        forms = [(ker[0][i], ker[1][i]) for i in range(4)]
        assert ml_torus2(forms) == zonotope_ml(cols)[0], cols
        cnt += 1
    done("A1: zonotope formula = independent exact maximizer on %d random subtori of T^4" % cnt)

def checkA2():
    tot = half = chk = 0
    for n, K in ((4, 2), (5, 1)):
        vals = range(-K, K + 1)
        allc = [(x, y) for x in vals for y in vals if x > 0 or (x == 0 and y >= 0)]
        for cols in itertools.combinations_with_replacement(allc, n):
            if not proper(cols): continue
            tot += 1
            mu, trip = contact_triples(list(cols))
            if mu == F(1, 2): half += 1; continue
            assert trip
            for (N, k, Q, t) in trip:
                assert ml(t) == mu, (cols, N, k, Q, t)
                chk += 1
    done("A2: %d subtori of codimension two (%d with ML = 1/2), %d triples (g,N-g,d) compared" % (tot, half, chk))

def cond_ab(N, kp, Q):
    """(a) and (b) of the proposition on the contact, in integers"""
    r = (kp * Q) % N
    if min(r, N - r) < kp: return False
    for j in range(kp + 1, N - kp):
        r = (j * Q) % N
        if min(r, N - r) >= kp: return False
    return True

def checkA3(NMAX=90):
    cnt = 0
    for N in range(3, NMAX):
        for kp in range(1, (N + 1) // 2):
            k = N - 2 * kp
            if k < 1: continue
            for Q in range(N):
                if not cond_ab(N, kp, Q): continue
                d = gcd(Q, N); assert k * d <= N
                gs = [g for g in range(1, N) if gcd(g, N) == 1 and (g * Q + d) % N == 0]
                assert gs
                for g in (gs[0], gs[-1]):
                    assert ml((g, N - g, d)) == F(kp, N), (N, k, Q, g)
                cnt += 1
    done("A3: Lemma (three runners) for all %d admissible (N,k,Q) with N < %d" % (cnt, NMAX))

def arith_values(NMAX):
    S = set()
    for N in range(3, NMAX + 1):
        for kp in range(1, (N + 1) // 2):
            if N - 2 * kp < 1 or F(kp, N) in S: continue
            for Q in range(N):
                if cond_ab(N, kp, Q):
                    S.add(F(kp, N)); break
    return S

def checkA4(B=40):
    S = arith_values(2 * B + B)
    cnt = 0
    for a in range(1, B + 1):
        for b in range(a, B + 1):
            for c in range(b, B + 1):
                if gcd(gcd(a, b), c) != 1: continue
                m = ml((a, b, c)); cnt += 1
                assert m == F(1, 2) or m in S, (a, b, c, m)
    # 9/25 is not a three-runner value: (iii) fails for every N = 25 j up to the bound
    assert F(9, 25) not in S
    done("A4: the values of all %d primitive triples with entries <= %d satisfy (iii) of the corollary with N <= %d; 9/25 does not" % (cnt, B, 3 * B))

def checkA5():
    # U(A,B,C) = {A y1 + B y2 + C y3 = 0, u = H y2}, H = N/2: characters (A,B,C,0) and (0,H,0,-1)
    for (A, B, C) in ((1, 9, 2), (2, 55, 3), (1, 13, 2), (3, 12, 1), (2, 23, 3)):
        N = A + B + C; H = N // 2
        assert N % 4 == 0 and N >= 2 * (A + C) + 2
        cols = [(A, 0), (B, H), (C, 0), (0, -1)]
        mu, trip = contact_triples(cols)
        assert mu == F(1, 2) - F(1, N)
        assert any((n_, k, Q % n_) == (N, 2, H) and sorted(t) == sorted((1, N - 1, H)) for (n_, k, Q, t) in trip), trip
        assert ml((1, N - 1, H)) == mu
    # the subtorus of the remark on slicing: 4y1+21y2+5y3 = 0, u = 2y1+3y2+3y3
    cols = [(4, 2), (21, 3), (5, 3), (0, -1)]
    mu, trip = contact_triples(cols)
    assert mu == F(13, 30)
    assert any(n_ == 30 and k == 4 and Q % 30 in (8, 22) and sorted(t) == [2, 11, 19] for (n_, k, Q, t) in trip), trip
    assert ml((2, 11, 19)) == F(13, 30) and ml((1, 8, 29)) == F(13, 30)
    # the subtorus {(10X+Y, -49X-5Y, 9X, Y)}: its character lattice is the kernel of the transpose
    lam = [[10, -49, 9, 0], [1, -5, 0, 1]]
    ch = int_kernel(lam); assert len(ch) == 2
    cols = [(ch[0][i], ch[1][i]) for i in range(4)]
    mu, trip = contact_triples(cols)
    assert mu == F(43, 103)
    assert any(n_ == 103 and k == 17 and Q % 103 in (25, 78) and sorted(t) == [1, 33, 70] for (n_, k, Q, t) in trip), trip
    assert ml((1, 33, 70)) == F(43, 103) and ml((1, 102, 25)) == F(43, 103)
    # strictness in (a): N = 25, k' = 9, Q = 7
    N, kp, Q = 25, 9, 7
    assert dist(F(kp * Q, N)) >= F(kp, N)
    assert all(dist(F(j * Q, N)) <= F(kp, N) for j in range(kp + 1, N - kp))
    assert [j for j in range(kp + 1, N - kp) if dist(F(j * Q, N)) == F(kp, N)] == [12, 13]
    # remark on distinct entries
    for s in range(1, 40): assert ml((1, 2 * s, 2 * s + 2)) == F(s, 2 * s + 1) == ml((1, 2 * s))
    assert ml((1, 3, 5)) == F(1, 2)
    done("A5: the examples U(A,B,C), 13/30 = ML(2,11,19), 43/103 = ML(1,33,70), and N=25, k'=9, Q=7")


# ---------------------------------------------------------------- Section "the three-runner spectrum"
def params3(NMAX):
    """all (k, H, a, j, N) of the theorem with N = kH - 2ja <= NMAX"""
    out = []
    for k in range(1, NMAX + 1):
        for a in range(0, k):
            if gcd(a, k) != 1: continue
            for j in range(0, k // 2 + 1):
                H = max(3, a + j + 1)
                if H % 2 == 0: H += 1
                while k * H - 2 * j * a <= NMAX:
                    out.append((k, H, a, j, k * H - 2 * j * a)); H += 2
    return out

def formula_values(NMAX): return {F(N - k, 2 * N) for (k, H, a, j, N) in params3(NMAX)}

def checkC1(NM=150):
    form = {(N, k) for (k, H, a, j, N) in params3(NM)}
    pairs = adm = 0
    for N in range(2, NM + 1):
        for k in range(1, N):
            if (N - k) % 2: continue
            pairs += 1; kp = (N - k) // 2
            ok = any(cond_ab(N, kp, Q) for Q in range(N))
            assert ok == ((N, k) in form), (N, k)
            adm += ok
    assert all(N > k and (N - k) % 2 == 0 for (N, k) in form)
    done("C1: %d pairs (N,k) with N <= %d, %d admissible, equal to the pairs N = kH - 2ja" % (pairs, NM, adm))

def checkC2(NM=110):
    ci = cii = 0
    for (k, H, a, j, N) in params3(NM):
        mu = F(N - k, 2 * N); c = k - 2 * j; w = H - a
        if a >= 1 and gcd(a, H) == 1:
            assert ml((a, H - a, N - a)) == mu and N - a == k * H - (2 * j + 1) * a, (k, H, a, j); ci += 1
        d = gcd(c, w); found = None
        for al in range(-N, N + 1):
            if c != 0:
                if (al * w - d) % c: continue
                be = (al * w - d) // c
                if gcd(al * a + be * k, N) == 1: found = (al, be); break
            elif al * w == d:
                for be in range(-N, N + 1):
                    if gcd(al * a + be * k, N) == 1: found = (al, be); break
                if found: break
        assert found, (k, H, a, j)
        g = (found[0] * a + found[1] * k) % N
        assert 0 < g < N and ml((g, N - g, d)) == mu, (k, H, a, j); cii += 1
    done("C2: witness triples for all parameters with N <= %d: %d in (i), %d in (ii)" % (NM, ci, cii))

def in_family_i(x, h):
    s = h - x
    if not (0 < s < 2): return False
    for a in range(1, h - 1):
        for j in range(1, h - a):
            kk = F(2 * j * a) / s
            if kk.denominator == 1 and j * a < kk and a < kk and 2 * j <= kk and gcd(a, int(kk)) == 1: return True
    return False

def window_extra(h):
    """quadruples (H,a,j,k) of the theorem with H > h and x = H - 2ja/k in (h-2,h), and the numbers x not in family (i)"""
    quads = []; extra = {}
    for H in range(h + 2, 3 * h - 2, 2):
        for a in range(1, H):
            for j in range(1, H - a):
                for k in range(max(a + 1, 2 * j), j * a):
                    if gcd(a, k) != 1: continue
                    x = F(H) - F(2 * j * a, k)
                    if h - 2 < x < h:
                        quads.append((H, a, j, k))
                        if not in_family_i(x, h): extra.setdefault(x, []).append((H, a, j, k))
    return quads, extra

def list_b(K):
    return {F(2 * k - r, 5 * k - 2 * r) for k in range(2, K + 1) for r in (1, 2, 3, 4)
            if (r == 1 and k >= 2) or (r == 2 and k >= 3) or (r == 3 and k >= 4) or (r == 4 and k >= 5 and k % 2 == 1)}
def list_c(K):
    return {F(3 * k - r, 7 * k - 2 * r) for k in range(2, K + 1) for r in range(1, 10)
            if (r == 1 and k >= 2) or (r == 2 and k >= 3) or (r == 3 and k >= 4) or (r == 4 and k >= 5 and (k % 2 == 1 or k >= 8))
            or (r == 5 and k >= 6) or (r == 6 and k >= 7 and k % 6 != 0) or (r == 7 and k in (8, 9)) or (r == 8 and k >= 9 and k % 2 == 1)
            or (r == 9 and k >= 10 and k % 3 != 0)}

def checkC3():
    sizes = []; nq = []
    for h in (3, 5, 7, 9, 11, 13):
        quads, extra = window_extra(h); sizes.append(len(extra)); nq.append(len(quads))
        if h == 7: assert extra == {F(21, 4): [(9, 5, 3, 8)], F(49, 9): [(9, 4, 4, 9)]}
        if h == 9: assert sorted((x - 1) / (2 * x) for x in extra) == [F(37, 86), F(41, 95), F(45, 104)]
    assert sizes == [0, 0, 2, 3, 20, 36] and nq[:3] == [0, 8, 50], (sizes, nq)
    # every x in X in a window, with N <= 600, is in family (i) or in the finite set
    for h in (3, 5, 7):
        _, extra = window_extra(h)
        for (k, H, a, j, N) in params3(600):
            x = F(N, k)
            if h - 2 < x < h: assert in_family_i(x, h) or x in extra
    assert {3 * v.denominator - 7 * v.numerator for v in list_c(60)} == set(range(1, 10))
    done("C3: windows: 0, 8, 50 quadruples for h = 3, 5, 7; finite sets with 0, 0, 2, 3, 20, 36 elements for h = 3, ..., 13")

def window_lists_check(T, QMAX):
    """T: set of three-runner values; compare with the lists (a), (b), (c) for denominators <= QMAX"""
    Ta = {v for v in T if v < F(1, 3)}; Tb = {v for v in T if F(1, 3) < v < F(2, 5)}; Tc = {v for v in T if F(2, 5) < v < F(3, 7)}
    La = {F(s, 3 * s + 1) for s in range(1, 3 * QMAX)}; Lb = list_b(3 * QMAX); Lc = list_c(3 * QMAX)
    assert Ta <= La and Tb <= Lb and Tc <= Lc
    return len(Ta), len(Tb), len(Tc), La, Lb, Lc

def checkC4(B=40):
    T = set(); cnt = 0
    for a in range(1, B + 1):
        for b in range(a + 1, B + 1):
            for c in range(b + 1, B + 1):
                if gcd(gcd(a, b), c) != 1: continue
                m = ml((a, b, c)); cnt += 1
                if m < F(1, 2): T.add(m)
    assert formula_values(B) <= T <= formula_values(2 * B)
    na, nb, nc, La, Lb, Lc = window_lists_check(T, 2 * B)
    for L, lo, hi in ((La, F(0), F(1, 3)), (Lb, F(1, 3), F(2, 5)), (Lc, F(2, 5), F(3, 7))):
        assert {v for v in L if v.denominator <= B} <= T
    done("C4: %d primitive triples of distinct speeds <= %d, %d values below 1/2, all of the form of the theorem with N <= %d; lists (a), (b), (c)" % (cnt, B, len(T), 2 * B))

def checkC5():
    for t, v in (((4, 23, 29), F(21, 52)), ((2, 13, 29), F(17, 42)), ((3, 22, 27), F(20, 49)), ((1, 33, 70), F(43, 103))): assert ml(t) == v
    for k in range(2, 40): assert ml((1, 2, 3 * (k - 1))) == F(k - 1, 3 * k - 2)
    for i in range(3, 40, 2): assert ml((2, 3, 5 * i)) == F(2 * i, 5 * i + 2)
    for i in range(4, 40): assert ml((1, 4, 5 * i + 3)) == F(2 * i + 1, 5 * i + 4)
    # the cyclic group generated by (1,2,3)/14
    vals = [min(dist(F(m, 14)), dist(F(2 * m, 14)), dist(F(3 * m, 14))) for m in range(14)]
    assert max(vals) == F(3, 14) and [m for m in range(14) if vals[m] == F(3, 14)] == [3, 11]
    # Delta = <(1/8,1/8,0,1/4)> + T_(1,-3,-4,-2): all breakpoints of G on a component have denominator dividing 3360
    D = 3360; best = []
    for jj in range(2):
        off = [jj * F(1, 8), jj * F(1, 8), F(0), jj * F(1, 4)]
        best.append(max(min(dist(F(m, D) + off[0]), dist(F(-3 * m, D) + off[1]), dist(F(-4 * m, D) + off[2]), dist(F(-2 * m, D) + off[3])) for m in range(D)))
    assert best == [F(1, 5), F(3, 14)]
    t = F(1, 4); assert all(dist(x - y) == 0 for x, y in zip((t, -3 * t, -4 * t, -2 * t), (F(1, 4), F(1, 4), F(0), F(1, 2))))
    assert F(1, 5) < F(3, 14) < F(2, 9)
    done("C5: values of the remarks, the three families, and the two subgroups with largest value 3/14")

def checkC6():
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tri400.txt")
    if not os.path.exists(p): done("C6: tri400.txt not present, skipped"); return
    T = {F(int(l.split()[0]), int(l.split()[1])) for l in open(p) if l.strip()}
    F400 = formula_values(400); F800 = formula_values(800)
    assert F400 <= T <= F800
    na, nb, nc, La, Lb, Lc = window_lists_check(T, 800)
    for L in (La, Lb, Lc): assert {v for v in L if v.denominator <= 400} <= T
    done("C6: %d values of triples of distinct speeds <= 400; the %d values of the theorem with N <= 400 are among them, and all of them have the form of the theorem with N <= 800; windows: %d, %d, %d values" % (len(T), len(F400), na, nb, nc))

# ---------------------------------------------------------------- Section "five and six speeds"
VA, VB = (1, 2, 3, 4, 5), (1, 3, 4, 5, 9)

def superlevel(V, d):
    """{Y in [0,1] : ||vY|| >= d for all v in V} as a sorted list of closed intervals (points are degenerate intervals)."""
    pts = {F(0), F(1)}
    for v in V:
        for k in range(v + 1):
            for e in (k + d, k + 1 - d):
                y = F(e) / v
                if 0 <= y <= 1: pts.add(y)
    pts = sorted(pts); ok = lambda y: all(dist(v * y) >= d for v in V)
    out = []
    for a, b in zip(pts, pts[1:]):
        if ok((a + b) / 2):
            if out and out[-1][1] == a: out[-1][1] = b
            else: out.append([a, b])
    for p in pts:
        if ok(p) and not any(a <= p <= b for a, b in out): out.append([p, p])
    return sorted(map(tuple, out))

def checkB1():
    cnt = 0
    for V, thr in ((VA, F(1, 7)), (VB, F(2, 13))):
        ds = [F(1, 6)] + [thr + F(j, 997) * (F(1, 6) - thr) for j in range(1, 997, 83)] + [thr + F(1, 10**9)]
        for d in ds:
            I = (d, (1 - d) / 5)
            assert superlevel(V, d) == sorted([I, (1 - I[1], 1 - I[0])]), (V, d)
            cnt += 1
        for d in [F(1, 8), F(1, 7), F(2, 13), F(3, 20), thr]:
            I = (d, (1 - d) / 5); S = superlevel(V, d)
            assert any(a <= I[0] and I[1] <= b for a, b in S) and any(a <= 1 - I[1] and 1 - I[0] <= b for a, b in S)
            cnt += 1
        assert superlevel(V, F(1, 6) + F(1, 10**6)) == []
        assert len(superlevel(V, thr)) > 2          # the thresholds 1/7 and 2/13 are sharp
    done("B1: superlevel sets of (1,2,3,4,5) and (1,3,4,5,9) at %d levels" % cnt)

def checkB2(AMAX=150, BMAX=5):
    cnt = 0
    for V in (VA, VB):
        for b in range(1, BMAX + 1):
            for a in range(1, AMAX + 1):
                if gcd(a, b) != 1: continue
                m = ml(tuple(b * x for x in V) + (a,)); cnt += 1
                if b == 1 and a % 6 == 0:
                    s = a // 6
                    want = F(2, 13) if (V == VB and s == 1) else F(s, 6 * s + 1)
                else: want = F(1, 6)
                assert m == want, (V, a, b, m)
    assert [dist(F(6 * x, 13)) * 13 for x in (1, 3, 4, 5, 9, 6)] == [6, 5, 2, 4, 2, 3]
    done("B2: ML(bV + {a}) for V = (1,2,3,4,5), (1,3,4,5,9), a <= %d, b <= %d (%d sets)" % (AMAX, BMAX, cnt))

FORMS_C = [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]
CELLS_C = [((F(1, 6), F(1, 6)), [(-1, -1), (-1, 2), (1, -1)]),
           ((F(1, 6), F(1, 3)), [(-1, 1), (-1, 4), (1, -2)]),
           ((F(1, 3), F(1, 6)), [(-2, 5), (0, -1), (1, -1)]),
           ((F(1, 2), F(1, 6)), [(-3, 5), (0, -1), (1, -1)]),
           ((F(1, 2), F(1, 3)), [(-3, 4), (0, 1), (1, -2)]),
           ((F(2, 3), F(1, 6)), [(-1, 2), (0, -1), (2, -1)])]

def clip(poly, a, b, c):
    """keep the part of the convex polygon with a x + b y >= c"""
    out = []
    for i in range(len(poly)):
        p = poly[i]; q = poly[(i + 1) % len(poly)]
        fp = a * p[0] + b * p[1] - c; fq = a * q[0] + b * q[1] - c
        if fp >= 0: out.append(p)
        if (fp > 0 and fq < 0) or (fp < 0 and fq > 0):
            t = fp / (fp - fq); out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    res = []
    for p in out:
        if not res or res[-1] != p: res.append(p)
    if len(res) > 1 and res[0] == res[-1]: res.pop()
    return res

def polygon_C(kappa, d):
    poly = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    for (a, b), k in zip(FORMS_C, kappa):
        poly = clip(poly, F(a), F(b), k + d)
        if not poly: return []
        poly = clip(poly, F(-a), F(-b), -(k + 1 - d))
        if not poly: return []
    return poly

def checkB3():
    d0, d1 = F(1, 6), F(1, 7); eps = d0 - d1
    found = {}
    for kappa in itertools.product(range(1), range(1), range(2), range(3), range(4), range(5)):
        P1 = polygon_C(kappa, d1)
        if not P1: continue
        P0 = polygon_C(kappa, d0)
        assert len(set(P0)) == 1
        c = P0[0]
        act = []
        for (a, b), k in zip(FORMS_C, kappa):
            v = a * c[0] + b * c[1] - k
            if v == d0: act.append((a, b))
            if v == 1 - d0: act.append((-a, -b))
        assert len(act) == 3
        big = F(10**6); Q = [(-big, -big), (big, -big), (big, big), (-big, big)]
        for (a, b) in act: Q = clip(Q, F(a), F(b), F(-1))
        Q = sorted(set(Q)); assert len(Q) == 3 and all(abs(q[0]) < 100 and abs(q[1]) < 100 for q in Q)
        assert sorted(set((c[0] + eps * q[0], c[1] + eps * q[1]) for q in Q)) == sorted(set(P1))
        found[c] = [(int(q[0]), int(q[1])) for q in Q]
        assert polygon_C(kappa, d0 + F(1, 10**6)) == []
    assert len(found) == 12
    for c, Q in CELLS_C:
        assert found[c] == sorted(Q), (c, found[c])
        m = ((1 - c[0]) % 1, (1 - c[1]) % 1)
        assert found[m] == sorted((-x, -y) for x, y in Q)
    done("B3: cells of U_C: 108 of the 120 polygons are empty at d = 1/7, the other 12 are the triangles +-(c_j + eps Q_j)")

def wC(A, B): return [A, B, A + B, 2 * A + B, 3 * A + B, 3 * A + 2 * B]
CRIT_C = lambda A, B: (A - B, 2 * A - B, A - 2 * B, A - 3 * B, 2 * A - 3 * B, A - 4 * B)
TABLE_C = {(0, 1): [(4, 1), (-1, 1), (-2, -1), (-1, -1)], (1, 0): [(1, -1), (1, 2), (-5, -2), (-5, -3)],
           (1, 3): [(4, 1), (4, 3), (1, 2), (-5, -2)], (1, 4): [(5, 2), (1, 1), (-1, 0), (-5, -3)],
           (1, 5): [(4, 3), (-1, 0), (-2, -1), (-1, -2)], (2, 3): [(5, 3), (-1, 1), (-4, -1), (-4, -3)]}
BOLD_C = {(0, 1): [(-2, -1), (-1, -1)], (1, 4): [(1, 1), (-1, 0)], (1, 5): [(-1, 0), (-2, -1)]}

def P_table(A, B):
    """P(A,B) of the theorem on lines of U_C, or None if 6 divides one of the six integers of (i)."""
    if any(x % 6 == 0 for x in CRIT_C(A, B)): return None
    a, b = A, B
    if (a % 6, b % 6) not in TABLE_C: a, b = -a, -b
    return max(al * a + be * b for al, be in TABLE_C[(a % 6, b % 6)])

def eps_star(A, B):
    best = None
    for (cx, cy), Q in CELLS_C:
        ph = B * cx - A * cy
        vals = [B * qx - A * qy for qx, qy in Q]
        H, L = max(vals), -min(vals); assert H > 0 and L > 0
        rp, rm = ceil(ph) - ph, ph - floor(ph)
        if rp == 0: return F(0)
        for e in (F(rp) / H, F(rm) / L):
            if best is None or e < best: best = e
    return best

def checkB4(N=24):
    cnt = nt = 0; worst = F(0)
    for A in range(-N, N + 1):
        for B in range(-N, N + 1):
            if gcd(abs(A), abs(B)) != 1: continue
            w = [abs(x) for x in wC(A, B)]
            if 0 in w: continue
            cnt += 1
            e = eps_star(A, B); m = ml(w)
            assert m == F(1, 6) - e, (A, B)
            P = P_table(A, B)
            assert (P is None) == (e == 0) == (m == F(1, 6))
            if P is not None:
                nt += 1
                assert P >= 7 and P % 6 in (1, 5) and m == F(P - 1, 6 * P) and len(set(w)) == 6
                q = m.denominator; assert q == (P if P % 6 == 1 else 3 * P) and max(w) < 3 * q
                worst = max(worst, F(max(w), q))
    # the direct evaluation used in the proof of the theorem: P >= 11 whenever |A|, |B| <= 45
    cnt45 = 0; pmin = None
    for A in range(-45, 46):
        for B in range(-45, 46):
            if gcd(abs(A), abs(B)) != 1 or 0 in wC(A, B): continue
            P = P_table(A, B)
            if P is None: continue
            assert eps_star(A, B) == F(1, 6 * P) and P >= 11 and P % 6 in (1, 5)
            cnt45 += 1; pmin = P if pmin is None else min(pmin, P)
    assert pmin == 11
    done("B4: lines of U_C with |A|,|B| <= %d: %d lines, %d with ML < 1/6, formula = corner lemma, max of max|w|/q = %s; P >= 11 on all %d lines with ML < 1/6 and |A|,|B| <= 45" % (N, cnt, nt, worst, cnt45))

def checkB5():
    classes = [(a, b) for a in range(6) for b in range(6) if gcd(gcd(a, b), 6) == 1]
    assert len(classes) == 24
    excluded = nsec = 0; tight_rays = set()
    for (a0, b0) in classes:
        fs = []; bad = False
        for (cx, cy), Q in CELLS_C:
            ph = (b0 * cx - a0 * cy) % 1
            if ph == 0: bad = True; break
            rp, rm = int(6 * (1 - ph)), int(6 * ph)
            for (qx, qy) in Q:
                fs.append((F(-qy, rp), F(qx, rp))); fs.append((F(qy, rm), F(-qx, rm)))
        assert bad == any(x % 6 == 0 for x in CRIT_C(a0, b0))
        if bad: excluded += 1; continue
        assert len(fs) == 36
        val = lambda f, A, B: f[0] * A + f[1] * B
        if (a0, b0) in TABLE_C: row = [(F(x), F(y)) for x, y in TABLE_C[(a0, b0)]]; bold = BOLD_C.get((a0, b0), [])
        else:
            key = ((-a0) % 6, (-b0) % 6); row = [(F(-x), F(-y)) for x, y in TABLE_C[key]]; bold = [(-x, -y) for x, y in BOLD_C.get(key, [])]
        assert all(f in fs for f in row)
        for f in row:                                        # residues of the four forms on the class
            r = int(f[0] * a0 + f[1] * b0) % 6
            assert r == (5 if (int(f[0]), int(f[1])) in bold else 1)
        dirs = set()
        for f, g in itertools.combinations(fs, 2):
            da, db = f[0] - g[0], f[1] - g[1]
            if da == 0 and db == 0: continue
            l = da.denominator * db.denominator // gcd(da.denominator, db.denominator)
            x, y = int(db * l), int(-da * l); g0 = gcd(abs(x), abs(y)); x //= g0; y //= g0
            dirs.add((x, y)); dirs.add((-x, -y))
        # sort the rays by angle exactly
        def half(p): return 0 if (p[1] > 0 or (p[1] == 0 and p[0] > 0)) else 1
        import functools
        def cmp(p, q):
            if half(p) != half(q): return half(p) - half(q)
            c = p[0] * q[1] - p[1] * q[0]
            return -1 if c > 0 else (1 if c < 0 else 0)
        dl = sorted(dirs, key=functools.cmp_to_key(cmp))
        for i in range(len(dl)):
            u, v = dl[i], dl[(i + 1) % len(dl)]
            assert u[0] * v[1] - u[1] * v[0] > 0
            p = (u[0] + v[0], u[1] + v[1])
            best = max(val(f, *p) for f in fs)
            win = {f for f in fs if val(f, *p) == best}
            assert len(win) == 1 and best > 0
            f = win.pop(); assert f in row, ((a0, b0), p, f)
            for r in (u, v): assert val(f, *r) == max(val(g, *r) for g in fs)
            res = int(f[0] * a0 + f[1] * b0) % 6
            mult = 3 if res == 1 else 9                      # 3q = 3P or 9P
            for r in (u, v):
                slack = mult * val(f, *r) - max(abs(x) for x in wC(*r))
                assert slack >= 0
                if slack == 0: tight_rays.add(r); assert 0 in wC(*r)
            assert any(mult * val(f, *r) - max(abs(x) for x in wC(*r)) > 0 for r in (u, v))
            nsec += 1
    assert excluded == 12
    assert tight_rays <= {(1, 0), (-1, 0), (1, -3), (-1, 3), (2, -3), (-2, 3)}
    done("B5: sector analysis: 24 classes, 12 excluded by (i), %d sectors in the other 12, the largest form is always one of the four of the table; size bound" % nsec)

def checkB6(PMAX=250):
    cnt = 0
    for P in range(11, PMAX + 1, 6):
        v = (6, abs(P - 12), P - 6, P, P + 6, 2 * P - 6)
        assert len(set(v)) == 6 and sorted(v) == sorted(abs(x) for x in wC(-6, 12 - P))
        assert P_table(-6, 12 - P) == P
        if P <= 131: assert ml(v) == F(P - 1, 6 * P)
        j = (P + 1) // 6
        m = next(m for m in range(3 * P) if (2 * m - j) % P == 0 and m % 3 == 2)
        ds = sorted(dist(F(x * m, 3 * P)) for x in v)
        assert ds[0] == ds[1] == F(P - 1, 6 * P) and dist(F((P + 6) * m, 3 * P)) == dist(F((2 * P - 6) * m, 3 * P)) == ds[0]
        cnt += 1
    done("B6: the family (6, |P-12|, P-6, P, P+6, 2P-6) for %d values of P = 5 mod 6 up to %d" % (cnt, PMAX))

FIVE = {(1, 3, 4, 5, 9): F(1, 6), (1, 2, 3, 5, 8): F(2, 11), (1, 3, 4, 5, 18): F(2, 11), (1, 4, 5, 6, 7): F(2, 11),
        (1, 3, 4, 5, 11): F(3, 16), (1, 7, 8, 9, 15): F(3, 16), (2, 5, 7, 8, 9): F(3, 16),
        (2, 3, 5, 8, 19): F(4, 21), (3, 5, 8, 9, 13): F(4, 21), (3, 5, 8, 11, 13): F(4, 21),
        (1, 3, 4, 5, 27): F(6, 31), (1, 4, 5, 6, 27): F(6, 31)}
SIX = {(1, 2, 5, 6, 7, 8): F(2, 13), (2, 5, 6, 8, 10, 11): F(2, 13), (1, 4, 5, 6, 7, 22): F(2, 13),
       (1, 2, 3, 5, 8, 18): F(3, 19), (2, 3, 5, 6, 8, 11): F(3, 19), (2, 5, 6, 7, 8, 11): F(3, 19),
       (1, 3, 4, 5, 18, 46): F(4, 25), (1, 3, 4, 5, 7, 24): F(5, 31), (1, 4, 5, 6, 7, 33): F(6, 37)}

def predicted(n, M):
    """the sets of the classification theorems with largest element <= M, with their values"""
    pred = {}
    if n == 5:
        for s in range(1, M // 5 + 1):
            pred[tuple(sorted((1, 2, 3, 4, 5 * s)))] = F(s, 5 * s + 1)
            pred[tuple(sorted((1, 3, 4, 7, 5 * s)))] = F(s, 5 * s + 1) if s >= 2 else F(2, 11)
        for k, v in FIVE.items():
            if max(k) <= M: assert k not in pred; pred[k] = v
    else:
        for s in range(1, M // 6 + 1):
            pred[tuple(sorted((1, 2, 3, 4, 5, 6 * s)))] = F(s, 6 * s + 1)
            pred[tuple(sorted((1, 3, 4, 5, 9, 6 * s)))] = F(s, 6 * s + 1) if s >= 2 else F(2, 13)
        for A in range(-M, M + 1):
            for B in range(-M, M + 1):
                if gcd(abs(A), abs(B)) != 1: continue
                w = [abs(x) for x in wC(A, B)]
                if 0 in w or max(w) > M: continue
                P = P_table(A, B)
                if P is None: continue
                key = tuple(sorted(w)); val = F(P - 1, 6 * P)
                assert len(set(key)) == 6 and pred.get(key, val) == val
                pred[key] = val
        for k, v in SIX.items():
            if max(k) <= M: assert k not in pred; pred[k] = v
    return pred

def schur(v): s = set(v); return any(a + b in s for a, b in itertools.combinations(v, 2))

def enumerate_near_tight(n, M):
    """independent exhaustive enumeration: all primitive n-subsets of {1..M} with ML < 1/n"""
    times = [(a, q) for q in range(2, 40) for a in range(1, q // 2 + 1) if gcd(a, q) == 1]
    bad = [0] * (M + 1)                                      # bit t set: speed x is closer than 1/n to an integer at time t
    for x in range(1, M + 1):
        for t, (a, q) in enumerate(times):
            r = (x * a) % q
            if q - r < r: r = q - r
            if r * n < q: bad[x] |= 1 << t
    full = (1 << len(times)) - 1
    out = {}
    def rec(start, chosen, acc):
        if len(chosen) == n:
            if acc != full: return
            g = 0
            for x in chosen: g = gcd(g, x)
            if g == 1 and near_tight(chosen): out[tuple(chosen)] = ml(chosen)
            return
        for x in range(start, M - (n - len(chosen)) + 2):
            rec(x + 1, chosen + [x], acc | bad[x])
    rec(1, [], 0)
    return out

NEAR = {}
def checkB7(M5=34, M6=24):
    for k, v in list(FIVE.items()) + list(SIX.items()):
        g = 0
        for x in k: g = gcd(g, x)
        assert ml(k) == v and schur(k) and g == 1
    for k in FIVE:                                           # not on the two critical subtori
        assert not any(all(a * b in k for b in u) for a in k for u in ((1, 2, 3, 4), (1, 3, 4, 7)))
    onC = set()
    for A in range(-60, 61):
        for B in range(-60, 61):
            if gcd(abs(A), abs(B)) == 1: onC.add(tuple(sorted(abs(x) for x in wC(A, B))))
    for k in SIX:                                            # not on U_A, U_B, U_C
        assert not any(all(a * b in k for b in u) for a in k for u in (VA, VB)) and k not in onC
    assert tuple(sorted(wC(1, 3))) == (1, 3, 4, 5, 6, 9) and P_table(1, 3) == 13
    for n, M in ((5, M5), (6, M6)):
        got = enumerate_near_tight(n, M); want = predicted(n, M)
        assert got == want, (n, sorted(set(got) ^ set(want))[:5])
        assert all(schur(k) for k in got)
        NEAR[n] = sorted(got)
        tight = [k for k, v in got.items() if v == F(1, n + 1)]
        assert tight == ([(1, 2, 3, 4, 5), (1, 3, 4, 5, 9)] if n == 5 else [(1, 2, 3, 4, 5, 6)])
        print("      n = %d: %d near-tight primitive sets with largest element <= %d, as predicted" % (n, len(got), M))
    # no line of U_C with max|w| < 21 has P = 7 (tight instances)
    for A in range(-20, 21):
        for B in range(-20, 21):
            if gcd(abs(A), abs(B)) == 1 and 0 not in wC(A, B) and max(abs(x) for x in wC(A, B)) < 21: assert P_table(A, B) != 7
    # the counts of the searches for the Schur triple proposition
    assert len(predicted(5, 70)) == 40 and len(predicted(6, 46)) == 74
    # the two forms of the six-speed spectrum
    for j in range(1, 50): P = 6 * j + 5; s = 3 * j + 2; assert F(P - 1, 6 * P) == F(s, 6 * s + 3)
    done("B7: classification for five and six speeds against an independent enumeration; sporadic values; Schur triples; tight instances")

# ---- flags
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def kz_flag(v, H=3):
    """The first n-2 vectors of a Korkine-Zolotarev flag of the relation lattice of v, by exhaustive enumeration of the
    relations with entries in [-H, H], and the numbers m_1..m_{n-1} (the last one from the covolume |v|^2).
    The enumeration is complete for the purpose: see the assertion below."""
    n = len(v)
    rel = [h for h in itertools.product(range(-H, H + 1), repeat=n) if any(h) and dot(h, v) == 0]
    flag = []; ortho = []; ms = []
    for k in range(1, n - 1):
        best = None
        for h in rel:
            p = [F(x) for x in h]
            for g in ortho:
                c = dot(p, g) / dot(g, g); p = [x - c * y for x, y in zip(p, g)]
            m = dot(p, p)
            if m == 0: continue
            if best is None or m < best[0]: best = (m, h, p)
        assert best is not None
        m, h, p = best
        # completeness: a shortest vector of the projected lattice has a preimage of squared length at most m + sum(m_i)/4
        assert m + sum(ms, F(0)) / 4 <= H * H, "increase H"
        flag.append(h); ortho.append(p); ms.append(m)
    prod = F(1)
    for m in ms: prod *= m
    ms.append(F(dot(v, v)) / prod)                           # covol(L(v))^2 = |v|^2 = m_1 ... m_{n-1}
    return flag, ms

def checkB8():
    C = [F(0)]
    for t in range(8): C.append(1 + F(4, 3) * C[-1])
    cnt = 0
    for n in (5, 6):
        for v in NEAR[n]:
            if max(v) > (34 if n == 5 else 18): continue
            flag, ms = kz_flag(v, 4 if n == 6 else 5)
            for k in range(1, n - 1): assert 4 * ms[k] >= 3 * ms[k - 1]
            # pruning lemma at the root with the ball of centre (1/2,...,1/2) and radius 1/2 - 1/n
            rho2 = (F(1, 2) - F(1, n)) ** 2
            d = dist(F(sum(flag[0]), 2))
            assert rho2 - d * d / ms[0] < C[n - 2] / (3 * ms[0])
            cnt += 1
    done("B8: flags of %d near-tight tuples: ratio rule and pruning rule at the root" % cnt)

def checkB9():
    here = os.path.dirname(os.path.abspath(__file__)); seen = False
    def rd(name):
        p = os.path.join(here, name)
        return open(p).read().split("\n") if os.path.exists(p) else None
    exp = {4: ({(1, 2, 3, 8), (1, 3, 4, 14)}, {"U1", "U2"}),
           5: ({(1, 2, 3, 4, 5), (1, 2, 3, 4, 10), (1, 3, 4, 5, 7), (1, 3, 4, 7, 10), (1, 3, 4, 7, 15), (1, 3, 4, 7, 20), (1, 3, 4, 7, 25)} | set(FIVE), {"V1", "V2"}),
           6: ({(1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 12), (1, 3, 4, 5, 6, 9), (1, 3, 4, 5, 9, 12), (1, 3, 4, 5, 9, 18)} | set(SIX), {"UA", "UB", "UC"})}
    for n, files in ((4, ["tree4.out"]), (5, ["tree5.out"]), (6, ["tree6a.out", "tree6b.out"])):
        lines = []
        for f in files:
            L = rd(f)
            if L is None and f == "tree6a.out": L = []   # empty output; arXiv does not keep empty files
            if L is None: lines = None; break
            lines += L
        if lines is None: continue
        seen = True
        found = {tuple(map(int, l.split()[1:])) for l in lines if l.startswith("FOUND")}
        crit = {l.split()[1] for l in lines if l.startswith("CRIT")}
        assert not any(l.startswith("UNRESOLVED") for l in lines)
        assert found == exp[n][0] and crit == exp[n][1], (n, found ^ exp[n][0], crit)
        for v in found: assert near_tight(v)
        print("      tree output for n = %d: %d distinct lines found, critical leaves of types %s" % (n, len(found), sorted(crit)))
    for n, f, M in ((5, "brute5_300.txt", 300), (6, "brute6_200.txt", 200)):
        L = rd(f)
        if L is None: continue
        seen = True
        got = {}
        for l in L:
            t = l.split()
            if not t or t[0] != "NT": continue
            a, b = t[n + 2].split("/"); got[tuple(map(int, t[1:n + 1]))] = F(int(a), int(b))
        want = predicted(n, M)
        assert got == want, (n, len(got), len(want))
        print("      exhaustive search for n = %d up to %d: %d near-tight primitive sets, equal to the predicted list with the predicted values" % (n, M, len(got)))
    done("B9: output files of the tree search and of the exhaustive searches" + ("" if seen else " (no file present, skipped)"))

def checkB10():
    C = [F(0)]
    for t in range(8): C.append(1 + F(4, 3) * C[-1])
    counts = {}
    for n in (4, 5, 6):
        bound = C[n - 1] / (4 * (F(1, 2) - F(1, n)) ** 2)
        m = isqrt(int(bound)) + 1; cnt = 0
        for h in itertools.combinations_with_replacement(range(m, -1, -1), n):   # nonincreasing, nonnegative
            if sum(1 for x in h if x) < 2 or sum(x * x for x in h) >= bound: continue
            g = 0
            for x in h: g = gcd(g, x)
            if g == 1: cnt += 1
        counts[n] = cnt
    assert counts == {4: 15, 5: 26, 6: 44}, counts
    # Theorem B of Cordella: with A > 0, the denominator is divisible by 3 (P = 5 mod 6) exactly in four cases
    cnt = 0
    for A in range(1, 61):
        for B in range(-60, 61):
            if gcd(A, abs(B)) != 1 or 0 in wC(A, B): continue
            P = P_table(A, B)
            if P is None: continue
            cls = (A % 6, B % 6)
            k3 = ((cls == (0, 5) and A + 2 * B > 0) or (cls == (0, 1) and 5 * A + 2 * B < 0) or
                  (cls == (5, 1) and 5 * A + 3 * B > 0 and A - B > 0) or (cls == (5, 2) and 4 * A + B > 0 and 4 * A + 3 * B < 0))
            assert (P % 6 == 5) == k3, (A, B, P)
            cnt += 1
    # the family (18j+31, 6) of Cordella: P = 18j+43, max|w| = 3P - 24
    for j in range(0, 40):
        A, B = 18 * j + 31, 6
        assert P_table(A, B) == 18 * j + 43 and max(abs(x) for x in wC(A, B)) == 3 * (18 * j + 43) - 24
    done("B10: orbits of first flag vectors (15, 26, 44); the four cases with denominator divisible by 3 on %d near-tight lines with 0 < A <= 60, |B| <= 60" % cnt)

if __name__ == "__main__":
    checkA1(); checkA2(); checkA3(); checkA4(); checkA5()
    checkC1(); checkC2(); checkC3(); checkC4(); checkC5(); checkC6()
    checkB1(); checkB2(); checkB3(); checkB4(); checkB5(); checkB6(); checkB7(); checkB8(); checkB9(); checkB10()
    print("ALL CHECKS PASSED")
