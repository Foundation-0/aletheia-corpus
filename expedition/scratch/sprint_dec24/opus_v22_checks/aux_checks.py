"""Auxiliary exact checks for OPUS_V22_PURE_MATH_UNIFICATION.md.

Pure integer arithmetic (Python ints, fractions.Fraction); standard library only.
Sections:
  [A] kd^2/n arithmetic, rate law k = 2p (+4), MacKay-Davey permanent ceiling
  [B] Lucas return grid: 4-branch closed form for g_n(m), Smith normal form of A^n - I
  [C] Laver tables A_n: left self-distributivity and period of row 1
  [D] AG(2,7) direction colourings: Paley(49), Peisert(49), 70 choices
  [E] Permutation-array formula, DTS scope identity, Schonheim bounds, misc.
"""
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd, comb

print("[A] CSS arithmetic")
codes = [(800, 204, 20, 8, 8), (952, 242, 20, 8, 8), (608, 156, 18, 8, 8), (616, 158, 18, 8, 8),
         (456, 118, 16, 8, 8), (640, 128, 17, 7, 10), (810, 162, 17, 7, 10), (792, 88, 19, 6, 18),
         (612, 68, 18, 6, 18), (432, 48, 16, 6, 18), (720, 60, 13, 5, 24), (768, 64, 13, 5, 24)]
for n, k, d, w, N in codes:
    p = n // N
    extra = k - 2 * p
    r = Fraction(k * d * d, n)
    print(f"  [[{n},{k},{d}]] w={w} N={N} p={p} k-2p={extra} kd^2/n={float(r):.4f}")
print("  [[144,12,12]] kd^2/n =", Fraction(12 * 144, 144), "; 792 ratio / 12 =", f"{float(Fraction(88*361,792)/12):.4f}")
# MacKay-Davey: all-ones m x N protograph, (m+1)-subset of columns, each cofactor weight <= m!
for m in (2, 3, 4):
    print(f"  all-ones {m}-row protograph cofactor ceiling (m+1)*m! =", (m + 1) * len(list(permutations(range(m)))))
# thresholds
def min_d(target, k, n):
    d = 1
    while Fraction(k * d * d, n) <= target:
        d += 1
    return d
print("  w=8, p=100 (k=204,n=800): least d with kd^2/n>125 :", min_d(125, 204, 800), "; at d=24:", float(Fraction(204 * 576, 800)))
print("  w=8 asymptotic ceiling 144+288/p at p=100,119:", float(144 + Fraction(288, 100)), float(144 + Fraction(288, 119)))
print("  w=6 template k/n=1/9: least d with kd^2/n>50 :", min_d(50, 88, 792), "; cofactor ceiling d<=28 gives", float(Fraction(28 * 28, 9)))
print("  w=7 template k/n=1/5: cofactor ceiling d<=19 gives", float(Fraction(19 * 19, 5)))

print("[B] Lucas return grids, A=[[m,1],[1,0]], U_0=0,U_1=1,U_{n+1}=mU_n+U_{n-1}, V_0=2,V_1=m")
def UV(m, N):
    U, V = [0, 1], [2, m]
    for _ in range(N):
        U.append(m * U[-1] + U[-2]); V.append(m * V[-1] + V[-2])
    return U, V
def closed(m, n, U, V):
    if n % 4 == 0:
        return gcd(2, m) * abs(U[n // 2])
    if n % 4 == 2:
        return abs(V[n // 2])
    return 2 if (m % 2 and n % 3 == 0) else 1
bad = 0; cnt = 0
for m in range(-40, 41):
    U, V = UV(m, 305)
    for n in range(1, 301):
        g = gcd(U[n], U[n - 1] - 1)
        # matrix A^n - I entries: [[U_{n+1}-1, U_n],[U_n, U_{n-1}-1]]
        a, b, c, d = U[n + 1] - 1, U[n], U[n], U[n - 1] - 1
        d1 = gcd(gcd(a, b), gcd(c, d))
        det = a * d - b * c
        assert det == 1 - V[n] + (-1) ** n, (m, n)
        if d1 != g or closed(m, n, U, V) != g:
            bad += 1
        if det != 0:
            assert abs(det) % (g * g) == 0, (m, n)  # d1 | d2
        cnt += 1
print(f"  4-branch closed form and d1(A^n-I)=g_n checked on {cnt} pairs (|m|<=40, 1<=n<=300): mismatches = {bad}")
U, V = UV(1, 30)
g24 = gcd(U[24], U[23] - 1); det24 = 1 - V[24] + 1
print(f"  Fibonacci: F_24={U[24]} F_23={U[23]} g_24={g24} det(A^24-I)={det24} SNF=({g24},{abs(det24)//g24}) L_24-2-5F_12^2={V[24]-2-5*U[12]**2}")
print("  Fibonacci g_n, n=1..30:", [gcd(U[n], U[n-1]-1) for n in range(1, 31)])
# fixed points of A^n on the torus: brute force count of x in (Z/M)^2 ... equivalently |coker|
def fix_count_brute(m, n):
    U, V = UV(m, n + 2)
    a, b, c, d = U[n + 1] - 1, U[n], U[n], U[n - 1] - 1
    D = abs(a * d - b * c)
    # points x in [0,1)^2 with (A^n - I)x in Z^2  <=> x in (A^n-I)^{-1} Z^2 / Z^2 ; count lattice points
    cntp = 0
    for u in range(D):
        for v in range(D):
            # x = (u/D, v/D); need (a u + b v)/D, (c u + d v)/D integers
            if (a * u + b * v) % D == 0 and (c * u + d * v) % D == 0:
                cntp += 1
    return cntp, D
for (m, n) in [(1, 4), (1, 6), (1, 8), (2, 4), (3, 6), (1, 9)]:
    print(f"  torus Fix(A^{n}), m={m}: brute count, |det| =", fix_count_brute(m, n))

print("[C] Laver tables")
def laver(n):
    N = 1 << n
    T = [[0] * (N + 1) for _ in range(N + 1)]
    for b in range(1, N + 1):
        T[N][b] = b
    for a in range(N - 1, 0, -1):
        T[a][1] = a + 1
        for b in range(1, N):
            T[a][b + 1] = T[T[a][b]][a + 1]
    return T
periods = []
for n in range(0, 11):
    T = laver(n); N = 1 << n
    row = T[1][1:]
    per = next(q for q in range(1, N + 1) if all(row[i] == row[i % q] for i in range(N)))
    periods.append(per)
    if n <= 5:
        ok = all(T[a][T[b][c]] == T[T[a][b]][T[a][c]] for a in range(1, N + 1) for b in range(1, N + 1) for c in range(1, N + 1))
        assert ok
    if n >= 1:  # projection A_n -> A_{n-1}, x -> x mod 2^{n-1} (rep in 1..2^{n-1}) is a homomorphism
        Tp = laver(n - 1); M = N // 2
        pr = lambda x: (x - 1) % M + 1
        assert all(pr(T[a][b]) == Tp[pr(a)][pr(b)] for a in range(1, N + 1) for b in range(1, N + 1))
print("  LD identity verified n<=5; projections A_n->A_{n-1} homomorphisms verified n<=10")
print("  period of row 1 in A_n, n=0..10:", periods)

print("[D] AG(2,7) direction colourings on 49 vertices")
P = 7
def mul(x, y):  # F_49 = F_7[i], i^2=-1
    return ((x[0] * y[0] - x[1] * y[1]) % P, (x[0] * y[1] + x[1] * y[0]) % P)
def order(x):
    y, k = x, 1
    while y != (1, 0):
        y = mul(y, x); k += 1
    return k
omega = next((a, b) for a in range(P) for b in range(P) if (a, b) != (0, 0) and order((a, b)) == 48)
powers = [(1, 0)]
for _ in range(47):
    powers.append(mul(powers[-1], omega))
dlog = {x: j for j, x in enumerate(powers)}
# direction class of nonzero vector = dlog mod 8 (F_7^* = <omega^8>)
pts = [(a, b) for a in range(P) for b in range(P)]
idx = {x: i for i, x in enumerate(pts)}
def dirclass(x, y):
    return dlog[((y[0] - x[0]) % P, (y[1] - x[1]) % P)] % 8
DC = [[None if i == j else dirclass(pts[i], pts[j]) for j in range(49)] for i in range(49)]
def stats(S):
    out = []
    for colour in (S, set(range(8)) - S):
        nb = [sum(1 << j for j in range(49) if j != i and DC[i][j] in colour) for i in range(49)]
        deg = {bin(x).count("1") for x in nb}
        t3 = max(bin(nb[a] & nb[b] & nb[c]).count("1") for a, b, c in combinations(range(49), 3))
        t4 = 0
        for a, b in combinations(range(49), 2):
            ab = nb[a] & nb[b]
            for c in range(b + 1, 49):
                abc = ab & nb[c]
                if bin(abc).count("1") <= t4:
                    continue
                for d in range(c + 1, 49):
                    v = bin(abc & nb[d]).count("1")
                    if v > t4:
                        t4 = v
        out.append((deg, t3, t4))
    return out
hist = {}
paley = frozenset({0, 2, 4, 6}); peisert = frozenset({0, 1, 4, 5})
special = {}
for S in combinations(range(8), 4):
    S = frozenset(S)
    if 0 not in S:  # complement pair counted via its representative containing class 0
        continue
    st = stats(S)
    key = max(st[0][2], st[1][2])
    t3 = max(st[0][1], st[1][1])
    hist[(t3, key)] = hist.get((t3, key), 0) + 2  # S and its complement
    if S in (paley, peisert):
        special["Paley" if S == paley else "Peisert"] = st
print("  omega =", omega, "; histogram {(max triple codeg, max 4-set codeg): #ordered choices}:", hist)
print("  Paley(49) [deg,t3,t4] per colour:", special.get("Paley"))
print("  Peisert(49) [deg,t3,t4] per colour:", special.get("Peisert"))

print("[E] Misc identities")
def pa(q, r):
    return (q - 1) * (q * q - 1) + r
for q, r in [(23, 5), (19, 2), (9, 4)] + [(17, r) for r in range(2, 9)]:
    print(f"  q={q} r={r} n={q*q+r}: (q-1)(q^2-1)+r = {pa(q, r)}  (r<=q/2: {2*r <= q})")
print("  DTS(8,8) scope 392: sum_{361..392} d =", sum(range(361, 393)), "; (12048+2*174)/4 =", Fraction(12048 + 348, 4),
      "; counting floor n*k(k+1)/2 =", 8 * 36)
def schonheim(v, k, t):
    if t == 0:
        return 1
    x = schonheim(v - 1, k - 1, t - 1)
    return -((-v * x) // k)
for v, k, t in [(19, 7, 5), (20, 7, 5), (20, 8, 6), (21, 8, 6), (43, 5, 3), (44, 5, 3), (45, 5, 3), (35, 6, 4)]:
    print(f"  Schonheim L({v},{k},{t}) = {schonheim(v, k, t)}; C(v,t) = {comb(v, t)}")
print("  R(C4,C4,C4,K4)>=37 edge split 3*84+378 =", 3 * 84 + 378, "= C(36,2) =", comb(36, 2))
print("  girth-5 base: 11^3 + 11*(15+16) =", 11 ** 3 + 11 * 31, "; 1331-11*42+90 =", 1331 - 462 + 90, "; +267 =", 1331 - 462 + 90 + 267)
# symmetric 3x3 product: span of A*B over symmetric A,B is all of M_3 -> output flattening rank 9
basis = []
sym = []
for i in range(3):
    for j in range(i, 3):
        E = [[0] * 3 for _ in range(3)]; E[i][j] = 1; E[j][i] = 1; sym.append(E)
vecs = []
for A in sym:
    for B in sym:
        C = [[sum(A[i][l] * B[l][j] for l in range(3)) for j in range(3)] for i in range(3)]
        vecs.append([Fraction(C[i][j]) for i in range(3) for j in range(3)])
def rank(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
print("  symmetric 3x3 product tensor: output flattening rank over Q =", rank(vecs), "(trivial lower bound on bilinear rank)")
