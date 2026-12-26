#!/usr/bin/env python3
"""Exact checks for the LPI-297 Stage 2B transfers. int/Fraction only, no bare asserts.

Finite checks certify the finite statements printed, not the asymptotic theorems behind them.
"""
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb

PASSED = 0
TAMPER = 0


def ck(cond, msg):
    global PASSED
    if cond is not True:
        sys.stdout.write("FAIL " + msg + "\n")
        raise SystemExit(1)
    PASSED += 1


def reject(cond, msg):
    """A tampered claim must evaluate to exactly False."""
    global TAMPER
    if cond is not False:
        sys.stdout.write("TAMPER ACCEPTED " + msg + "\n")
        raise SystemExit(2)
    TAMPER += 1
    print("  tamper rejected:", msg)


def ceil_q(x):
    return -((-x.numerator) // x.denominator)


# ---------- exact linear algebra ----------
def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def ones(n):
    return [[1] * n for _ in range(n)]


def lin(*terms):
    n = len(terms[0][1])
    return [[sum(c * M[i][j] for c, M in terms) for j in range(n)] for i in range(n)]


def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))]


def charpoly(M):
    """Monic, highest degree first (Faddeev-LeVerrier, exact division checked)."""
    n = len(M)
    c, N = [1], eye(n)
    for k in range(1, n + 1):
        MN = mul(M, N)
        t = sum(MN[i][i] for i in range(n))
        ck(t % k == 0, "Faddeev-LeVerrier integrality")
        c.append(-t // k)
        N = lin((1, MN), (c[-1], eye(n)))
    return c


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def rank(rows):
    R = [[Q(x) for x in r] for r in rows]
    rk = 0
    for c in range(len(R[0])):
        p = next((i for i in range(rk, len(R)) if R[i][c] != 0), None)
        if p is None:
            continue
        R[rk], R[p] = R[p], R[rk]
        for i in range(rk + 1, len(R)):
            f = R[i][c] / R[rk][c]
            R[i] = [x - f * y for x, y in zip(R[i], R[rk])]
        rk += 1
    return rk


def flat(M):
    return [x for r in M for x in r]


def cycle(n):
    return [[int((i - j) % n in (1, n - 1)) for j in range(n)] for i in range(n)]


# ---------- 1. Erdos 616 ----------
EPS = Q(1, 10 ** 8)


def upstream616(r, eps=EPS):
    return ceil_q(Q(r + 2) / (5 + eps))


def ours616(r):
    """math0 PR 188: tau >= t implies 5t <= r + 4 (stated for t >= 2)."""
    return (r + 4) // 5


def sec616():
    lo, up, old = Q(3, 16), 1 / (5 + EPS), Q(1, 5)
    ck(lo < up < old, "3/16 < 1/(5+1e-8) < 1/5")
    share = (old - up) / (old - lo)
    ck(share == Q(16, 500000001), "exact share of the 1/80 gap removed")
    R = 1500000001
    ck(upstream616(R) < ours616(R), "upstream wins at R")
    # r = 5m+j, 1<=j<=5: ours is m+1; upstream <= m iff m*eps >= j+2.
    ck(min(5 * ceil_q((j + 2) / EPS) + j for j in range(1, 6)) == R, "first crossover")
    ck(all(ours616(r) <= upstream616(r) for r in range(6, 20001)), "ours no weaker, small r")
    ck(all(ours616(r) <= upstream616(r) for r in range(R - 5000, R)), "ours no weaker, below R")
    ck({r % 5 for r in range(6, 20001) if ours616(r) < upstream616(r)} == {0, 4}, "strict residues")
    # r=5t and tau>=t: upstream with t-1 needs 5t+2 > (5+eps)(t-1).
    T = 700000001
    ck(not 5 * T + 2 > (5 + EPS) * (T - 1), "r=5t excluded at T")
    ck(5 * (T - 1) + 2 > (5 + EPS) * (T - 2), "r=5t survives below T")
    print("616 gap share removed", share, "| first r where upstream beats ours", R,
          "| r=5t knife edge excluded from t =", T)
    reject(lo > up, "3/16 above the upper coefficient")
    reject(upstream616(R - 1) < ours616(R - 1), "crossover one step early")


# ---------- 2. Erdos 361 ----------
def F(N, t):
    """Largest subset of [1,N] of distinct integers with no subset sum t (exhaustive B&B)."""
    best = [0]

    def rec(x, mask, c):
        if c + x <= best[0]:
            return
        if x == 0:
            best[0] = c
            return
        m = mask | (mask << x)
        if not (m >> t) & 1:
            rec(x - 1, m, c + 1)
        rec(x - 1, mask, c)

    rec(N, 1, 0)
    return best[0]


def avoids(A, t):
    m = 1
    for x in A:
        m |= m << x
    return not (m >> t) & 1


def least_nondiv(t):
    q = 2
    while t % q == 0:
        q += 1
    return q


def modular_set(N, t):
    """Multiples of q, plus a-1 terms = 1 and q-1-a terms = -1 mod q, where a = t mod q."""
    q = least_nondiv(t)
    a = t % q
    plus = [x for x in range(1, N + 1) if x % q == 1 % q][:a - 1]
    minus = [x for x in range(1, N + 1) if x % q == q - 1 and x not in plus][:q - 1 - a]
    return list(range(q, N + 1, q)) + plus + minus, q


def interval_formula(t):
    """Upstream Theorem 1, q>k, k=2, inclusive cutoff N=t/2 (even t)."""
    return t // 2 - (t - 3) // 3


def sec361():
    row = [F(N, N if N % 2 else N + 1) for N in range(1, 17)]
    ck(row == [N // 2 if N > 1 else 0 for N in range(1, 17)], "odd target q=2 table")
    print("361 odd-target F(N,t), N=1..16", row)
    built = 0
    for t in range(3, 200):
        for N in (t // 3, t // 2, t - 1):
            A, q = modular_set(N, t)
            if N >= q * q:
                ck(len(set(A)) == N // q + q - 2 and avoids(A, t), "modular construction")
                built += 1
    print("361 floor(N/q)+q-2 attained by explicit t-avoiding sets, cases", built)
    for m in range(1, 20001):
        ck(interval_formula(2 * m) == ceil_q(Q(2 * m, 6)) + 1, "critical formula = our Q3")
    exc = [t for t in range(2, 49, 2) if F(t // 2, t) != interval_formula(t)]
    ck(exc == [2, 12, 16, 18, 22, 24, 30], "exception set equals math0 PR 187")
    print("361 critical k=2 formula = ceil(t/6)+1; exhaustive exceptions to t=48:", exc)
    # Freiman sparse 3k-3, exhaustive for l<=11
    n = 0
    from math import gcd
    for l in range(1, 12):
        for k in range(0, l):
            for mid in combinations(range(1, l), k):
                A = (0,) + mid + (l,)
                g = 0
                for x in A:
                    g = gcd(g, x)
                if g == 1 and 2 * len(A) <= l + 2:
                    ck(len({x + y for x in A for y in A}) >= 3 * len(A) - 3, "Freiman 3k-3")
                    n += 1
    print("361 sparse Freiman hypothesis, exhaustive sets with l<=11:", n)
    reject(exc == [2, 12, 16, 18, 22, 24], "exception 30 deleted")
    reject(avoids(modular_set(40, 81)[0] + [1], 81), "odd element added to the evens")
    A = (0, 2, 4, 6, 8)
    reject(len({x + y for x in A for y in A}) >= 3 * len(A) - 3, "Freiman without gcd 1")


# ---------- 3. C5 and C7 ----------
def sec_cycles():
    A, I, J = cycle(5), eye(5), ones(5)
    horn = [[1 if i == j else (-1 if (i - j) % 5 in (1, 4) else 1) for j in range(5)]
            for i in range(5)]
    edges = [{"stem", i, (i + 1) % 5} for i in range(5)]
    pent = [[len(e & f) for f in edges] for e in edges]
    seidel = [[0 if i == j else (-1 if A[i][j] else 1) for j in range(5)] for i in range(5)]
    co = lin((1, J), (-1, I), (-1, A))
    ck(lin((1, J), (-2, A)) == horn, "Horn = J-2A")
    ck(lin((1, J), (2, I), (1, A)) == pent, "pentagon Gram = J+2I+A")
    ck(lin((1, horn), (-1, I)) == seidel, "Seidel(C5) = Horn - I")
    ck(lin((1, mul(A, A)), (1, A), (-1, I)) == J, "A^2+A-I = J")
    ck(charpoly(co) == charpoly(A), "C5 cospectral with its complement")
    ck(charpoly(A) == pmul([1, -2], pmul([1, 1, -1], [1, 1, -1])), "chi(C5)")
    # NG: lambda2 = (sqrt5-1)/2 twice; sqrt5-1 <= -1+sqrt(17/2) iff 5 <= 17/2
    ck(Q(5) < Q(25, 2) - 5 + 1, "adjacency Nordhaus-Gaddum strict at C5")
    B = cycle(7)
    cubic = [1, 1, -2, -1]
    target = pmul([1, -2], pmul(cubic, cubic))
    ck(charpoly(B) == target, "chi(C7) = (x-2)(x^3+x^2-2x-1)^2")
    ck(all(sum(c * r ** (3 - i) for i, c in enumerate(cubic)) != 0 for r in (1, -1)),
       "cubic irreducible over Q")
    r5 = rank([flat(M) for M in (I, A, J, mul(A, A))])
    r7 = rank([flat(M) for M in (eye(7), B, ones(7), mul(B, B))])
    ck((r5, r7) == (3, 4), "span{I,A,J} closed for C5, not C7")
    print("C5: Horn=J-2A, pentagon=J+2I+A, Seidel=Horn-I | C7 chi", target,
          "| rank{I,A,J,A^2} C5,C7 =", (r5, r7))
    reject(lin((1, J), (-1, A)) == horn, "Horn = J-A")
    reject(charpoly(B) == pmul([1, -2], pmul(cubic, [1, 1, -2, 1])), "C7 cubic sign flipped")
    bad = [r[:] for r in pent]
    bad[0][2] = bad[2][0] = 2
    reject(lin((1, J), (2, I), (1, A)) == bad, "one pentagon entry changed")


# ---------- 4. FCC/BCC ----------
def det(M):
    c = charpoly(M)
    return c[-1] * (-1) ** len(M)


def sec_lattice():
    basis = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    G = mul(basis, [list(c) for c in zip(*basis)])
    I, J = eye(3), ones(3)
    B4 = lin((4, I), (-1, J))
    ck(G == lin((1, I), (1, J)), "FCC Gram = I+J")
    ck(mul(G, B4) == lin((4, I)), "G_FCC * 4G_FCC^* = 4I")
    ck(abs(det(basis)) == 2 and det(G) == 4 and det(B4) == 16, "determinants")
    ck(charpoly(G) == pmul([1, -4], pmul([1, -1], [1, -1])), "FCC spectrum 4,1,1")
    ck(charpoly(B4) == pmul([1, -1], pmul([1, -4], [1, -4])), "scaled BCC spectrum 1,4,4")
    print("FCC basis det 2, Gram det 4; scaled BCC Gram det 16; product 4I")
    reject(det(G) == 2, "FCC Gram determinant 2 (brief)")
    reject(mul(G, B4) == lin((2, I)), "product 2I")


# ---------- 5. H4 / Folkman ----------
def sec_h4():
    H = [[(-1) ** bin(i & j).count("1") for j in range(4)] for i in range(4)]
    Fm = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
    I = eye(4)
    axial = [[3, 1, 0, 0], [1, 3, 0, 0], [0, 0, 3, 1], [0, 0, 1, 3]]
    ck(lin((3, I), (1, Fm)) == axial, "axial 2+2 Gram = 3I+F")
    ck(mul(H, H) == lin((4, I)) and mul(Fm, Fm) == I, "H^2=4I, F^2=I")
    X = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
    P = lin((1, mul(H, X)), (2, mul(X, Fm)))
    ck(mul(H, P) == lin((2, mul(P, Fm))), "H P = 2 P F")
    ck(det(P) != 0, "P invertible, so H4 ~ 2F over Q")
    print("H4 P = 2 P F with det P =", det(P), "| 3I+F = axial Gram | H4 != 3I+F")
    reject(H == lin((3, I), (1, Fm)), "H4 equals 3I+F entrywise")


# ---------- 6. Bell-Skandera on integer PSD Grams ----------
def shadow(m, k):
    s = 0
    while m > 0 and k > 0:
        a = k
        while comb(a + 1, k) <= m:
            a += 1
        m -= comb(a, k)
        s += comb(a, k - 1)
        k -= 1
    return s


def is_f_vector(f):
    return f[0] == 1 and all(x >= 0 for x in f) and all(
        shadow(f[k], k) <= f[k - 1] for k in range(2, len(f)))


def minors(M):
    return [c * (-1) ** i for i, c in enumerate(charpoly(M))]


def sec_bell():
    J5, A5 = ones(5), cycle(5)
    grams = {"FCC": lin((1, eye(3)), (1, ones(3))),
             "BCC4": lin((4, eye(3)), (-1, ones(3))),
             "pentagon": lin((1, J5), (2, eye(5)), (1, A5)),
             "axial22": [[3, 1, 0, 0], [1, 3, 0, 0], [0, 0, 3, 1], [0, 0, 1, 3]]}
    for name, G in grams.items():
        f = minors(G)
        ck(is_f_vector(f), "Kruskal-Katona for " + name)
        print("principal-minor sums of", name, f, "satisfy Kruskal-Katona")
    reject(is_f_vector([1, 3, 3, 2]), "two triangles on three edges")


# ---------- 7. cosimple relation Gram ----------
def sec_cosimple():
    pts = [(i, j) for i in range(-3, 4) for j in range(-5, 6) if (i, j) > (0, 0)]
    ck(len(pts) == 38, "38 generators")
    g = [sum(i * i for i, _ in pts), sum(i * j for i, j in pts), sum(j * j for _, j in pts)]
    ck(g == [154, 0, 385], "relation Gram diag(154,385)")
    print("cosimple relation Gram diag(154,385) from the 3 by 5 grid, 38 columns")


for fn in (sec616, sec361, sec_cycles, sec_lattice, sec_h4, sec_bell, sec_cosimple):
    fn()
print("checks passed", PASSED, "| tampers rejected", TAMPER)
