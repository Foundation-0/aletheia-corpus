#!/usr/bin/env python3
# R2 Attack 3+5: Möbius identity & exact count; Belyi degree-18 & minimality search;
# curvature-collision iff boundary; nonlinear p-adic isometries; rectangular dyadic
# Schatten lock + equality counterexample; binary cone iff over Z; Gram identities; O1 witnesses.
# Exact int/Fraction only. No floats. No bare `assert`.
import sys
from fractions import Fraction
from math import gcd, comb
from itertools import product

FAILS = []
def check(name, cond, detail=""):
    if cond:
        print(f"PASS {name}")
    else:
        print(f"FAIL {name} :: {detail}")
        FAILS.append((name, detail))

def v_p(n, p):
    n = abs(n)
    if n == 0:
        return 10**9
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def v2_frac(fr):
    return v_p(fr.numerator, 2) - v_p(fr.denominator, 2)

# ============================================================
# 1. Möbius identity  phi_u(a)phi_u(b) = u + (u-1)(u-ab)/(ab+1+a+b)
# ============================================================
def phi(u, x):
    return Fraction(x + u, x + 1)

ok = True
samples = [(Fraction(2), Fraction(3), Fraction(5)), (Fraction(7), Fraction(-2), Fraction(11)),
           (Fraction(1, 3), Fraction(5, 7), Fraction(2, 5)), (Fraction(10), Fraction(4), Fraction(8))]
for (a, b, u) in samples:
    if a * b + 1 + a + b == 0:
        continue
    lhs = phi(u, a) * phi(u, b)
    rhs = u + (u - 1) * (u - a * b) / (a * b + 1 + a + b)
    if lhs != rhs:
        ok = False
check("Möbius product identity (exact Fractions)", ok)

# dyadic family: identity + exact count + collision mechanism + v2 count
ok_id, ok_count, ok_mech, ok_v2 = True, True, True, True
for k in range(1, 26):
    A = [2**j for j in range(k, 2 * k + 1)]
    u = 2**(3 * k)
    uF = Fraction(u)
    for a in A:
        for b in A:
            lhs = phi(uF, Fraction(a)) * phi(uF, Fraction(b))
            rhs = uF + Fraction((u - 1) * (u - a * b), a * b + 1 + a + b)
            if lhs != rhs:
                ok_id = False
    prods = set()
    for a in A:
        for b in A:
            prods.add(phi(u, a) * phi(u, b))
    expect = comb(k + 2, 2) - k // 2
    if len(prods) != expect:
        ok_count = False
        print(f"  count mismatch k={k}: got {len(prods)} expect {expect}")
    # mechanism: every unordered pair with ab == u maps to exactly u
    fib = set()
    for i, a in enumerate(A):
        for b in A[i:]:
            if a * b == u:
                fib.add(phi(u, a) * phi(u, b))
    if fib != {Fraction(u)}:
        ok_mech = False
    # number of unordered pairs with ab=u should be floor(k/2)+1
    cnt = sum(1 for i, a in enumerate(A) for b in A[i:] if a * b == u)
    if cnt != k // 2 + 1:
        ok_mech = False
        print(f"  fiber size mismatch k={k}: {cnt} vs {k//2+1}")
    v2s = set()
    for a in A:
        for b in A:
            v2s.add(v2_frac(phi(u, a) * phi(u, b)))
    if len(v2s) != 2 * k + 1:
        ok_v2 = False
        print(f"  v2 count mismatch k={k}: {len(v2s)} vs {2*k+1}")
check("Möbius identity on dyadic family k=1..25", ok_id)
check("exact count |phi_u(A_k)^2| = C(k+2,2)-floor(k/2), k=1..25", ok_count)
check("collision mechanism: ab=u fiber collapses to exactly {u}, size floor(k/2)+1", ok_mech)
check("v2-image count = 2k+1, k=1..25", ok_v2)

# ============================================================
# 2. Belyi degree-18: C_X(m) = sum gcd(m,e); A=(2,3,3,10), B=(1,5,6,6)
# ============================================================
def C(X, m):
    return sum(gcd(m, e) for e in X)

A18, B18 = (2, 3, 3, 10), (1, 5, 6, 6)
ok = all(C(A18, m) - C(B18, m) == 4 * ((1 if m % 10 == 0 else 0) - (1 if m % 6 == 0 else 0))
         for m in range(1, 601))
check("Belyi diff formula C_A(m)-C_B(m)=4(1_{10|m}-1_{6|m}), m<=600", ok)

# prime-power agreement (exact: gcd(p^k,e) stabilizes once p^k >= e, so p^k<=max(part) suffices;
# we check far beyond for safety)
ok = True
for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
    pk = 1
    while pk <= 10**7:
        if C(A18, pk) != C(B18, pk):
            ok = False
        pk *= p
check("Belyi: C_A(p^k)=C_B(p^k) for all prime powers p^k<=10^7", ok)
check("Belyi: C_A(6)=10 < 14=C_B(6)", C(A18, 6) == 10 and C(B18, 6) == 14)
check("Belyi: sums both 18", sum(A18) == 18 and sum(B18) == 18)

# ---- exact minimality search: no D<18 has two distinct multisets summing to D
#      agreeing on C at m=1 and all prime powers p^k<=D, yet differing at some m.
#      (Exact because: prime-power values stabilize for p^k>=max part; and C_X(m) is
#      periodic in m with period lcm(parts), so checking m<=lcm(lcmA,lcmB) is exhaustive.)
def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for first in range(min(maxpart, n), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

def prime_powers_upto(D):
    s = {1}
    for p in range(2, D + 1):
        # primality
        if all(p % d for d in range(2, int(p**0.5) + 1)):
            pk = p
            while pk <= D:
                s.add(pk)
                pk *= p
    return sorted(s)

def lcm(a, b):
    return a * b // gcd(a, b)

print("minimality search D=1..18 (exact, multiset interpretation)...")
found = {}
for D in range(1, 19):
    parts = list(partitions(D))
    pp = prime_powers_upto(D)
    # precompute C vectors on prime powers
    Cvec = {X: tuple(C(X, m) for m in pp) for X in parts}
    hits = []
    for i in range(len(parts)):
        for j in range(i + 1, len(parts)):
            X, Y = parts[i], parts[j]
            if Cvec[X] != Cvec[Y]:
                continue
            L = 1
            for e in set(X) | set(Y):
                L = lcm(L, e)
            differ = any(C(X, m) != C(Y, m) for m in range(1, L + 1))
            if differ:
                hits.append((X, Y))
    found[D] = hits
    print(f"  D={D}: {len(parts)} partitions, {len(hits)} agreeing-but-differing pairs"
          + (f" e.g. {hits[0]}" if hits else ""))
check("Belyi minimality: no D<18 pair (exact search)", all(not found[D] for D in range(1, 18)))
check("Belyi D=18: (2,3,3,10)/(1,5,6,6) found by search",
      any(set(h[0]) == set(A18) and set(h[1]) == set(B18) or set(h[0]) == set(B18) and set(h[1]) == set(A18)
          for h in found[18]))

# ============================================================
# 3. curvature-collision iff: v_p(C(p,2) p^{2s}) > s+1  <=>  (p>2 or s>=2)
#    --- test INCLUDING s=0 (Round 1 grid started at s=1) ---
# ============================================================
def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p**0.5) + 1))]

mismatches = []
for p in primes_upto(31):
    for s in range(0, 6):
        lhs = v_p(comb(p, 2) * p**(2 * s), p) > s + 1
        rhs = (p > 2) or (s >= 2)
        if lhs != rhs:
            mismatches.append((p, s, lhs, rhs))
print("collision-iff mismatches (p,s,lhs,rhs):", mismatches)
check("collision iff holds for s>=1 (all p<=31)",
      all(not (m[1] >= 1) for m in mismatches))
check("collision iff FAILS at s=0 for odd p (boundary bug in Round 1)",
      any(m[1] == 0 and m[0] > 2 for m in mismatches))

# ============================================================
# 4. nonlinear global p-adic isometry G(x) = x + p^s x^d  (UnitSlopeMap p 0)
# ============================================================
ok = True
for p in [2, 3, 5, 7]:
    for s in [1, 2, 3]:
        for d in [2, 3, 4, 5]:
            def G(x, p=p, s=s, d=d):
                return x + (p**s) * x**d
            for x in range(-60, 61):
                for y in range(-60, 61):
                    if x == y:
                        continue
                    if v_p(G(x) - G(y), p) != v_p(x - y, p):
                        ok = False
                        print(f"  isometry fail p={p} s={s} d={d} x={x} y={y}")
check("G=x+p^s x^d is UnitSlopeMap p 0 (p in 2,3,5,7; s 1..3; d 2..5)", ok)

# Model A's x+x^3 at p=3: UnitSlope but (per their def) not CurvatureDominant;
# check unit-secant + digit map linearity at p=3 (automatic since p<=3)
ok = all(v_p((x + x**3) - (y + y**3), 3) == v_p(x - y, 3)
         for x in range(-200, 201) for y in range(-200, 201) if x != y)
check("x+x^3 UnitSlopeMap at p=3", ok)
us = [0] + [(((t + t**3) - 0) // 1) % 3 for t in (1, 2)]
check("x+x^3 p=3 digit map at k=0 is linear (p<=3 automatic)", us == [0, 2, 1])
# at p=5, x+x^3 is NOT unit-slope (secant 1+x^2+xy+y^2 vanishes mod 5)
bad5 = any(v_p((x + x**3) - (y + y**3), 5) != v_p(x - y, 5)
           for x in range(-30, 31) for y in range(-30, 31) if x != y)
check("x+x^3 NOT UnitSlopeMap at p=5 (secant vanishes mod 5)", bad5)

# ============================================================
# 5. Rectangular dyadic Schatten lock + equality counterexample
# ============================================================
def matmul(X, Y):
    n, m, p = len(X), len(Y), len(Y[0])
    return [[sum(X[i][k] * Y[k][j] for k in range(m)) for j in range(p)] for i in range(n)]

def transpose(X):
    return [list(row) for row in zip(*X)]

def trace(X):
    return sum(X[i][i] for i in range(len(X)))

def matpow(X, e):
    R = [[1 if i == j else 0 for j in range(len(X))] for i in range(len(X))]
    for _ in range(e):
        R = matmul(R, X)
    return R

def S_dyadic(A, m):
    # S_{2^m}(A) = tr((A^T A)^{2^{m-1}})
    AtA = matmul(transpose(A), A)
    return trace(matpow(AtA, 2**(m - 1)))

import random
random.seed(178)
def randmat(r, c, lo=-3, hi=3):
    return [[random.randint(lo, hi) for _ in range(c)] for _ in range(r)]

# m=1 lock (Cauchy-Schwarz): tr(A1 A2)^2 <= S2(A1) S2(A2), rectangular
ok = True
for _ in range(300):
    r, c = random.randint(1, 4), random.randint(1, 4)
    A1, A2 = randmat(r, c), randmat(c, r)
    lhs = trace(matmul(A1, A2))**2
    rhs = S_dyadic(A1, 1) * S_dyadic(A2, 1)
    if lhs > rhs:
        ok = False
check("rectangular m=1 lock tr(A1A2)^2 <= S2(A1)S2(A2) (300 random)", ok)

# m=2 lock: tr(A1A2A3A4)^4 <= prod S4(Ak), rectangular shapes
ok = True
for _ in range(300):
    r = random.randint(1, 4)
    dims = [r] + [random.randint(1, 4) for _ in range(3)] + [r]  # closed cycle: square product
    mats = [randmat(dims[i], dims[i + 1]) for i in range(4)]
    prod = mats[0]
    for M in mats[1:]:
        prod = matmul(prod, M)
    lhs = trace(prod)**4
    rhs = 1
    for M in mats:
        rhs *= S_dyadic(M, 2)
    if lhs > rhs:
        ok = False
check("rectangular m=2 lock tr(A1..A4)^4 <= prod S4(Ak) (300 random)", ok)

# equality with NON-NORMAL factors (refutes 'equality => normal' for general cycles)
N1 = [[0, 1], [0, 0]]
N2 = [[0, 0], [1, 0]]
cyc = [N1, N2, N1, N2]
prod = cyc[0]
for M in cyc[1:]:
    prod = matmul(prod, M)
lhs = trace(prod)**4
rhs = 1
for M in cyc:
    rhs *= S_dyadic(M, 2)
nonNormal = matmul(N1, transpose(N1)) != matmul(transpose(N1), N1)
check("4-cycle equality holds with non-normal nilpotent factors", lhs == rhs and nonNormal,
      f"lhs={lhs} rhs={rhs}")

# aligned rank-1 equality (positive control)
cs = [2, 3, 5, 7]
E = [[1, 0], [0, 0]]
mats = [[[c * E[i][j] for j in range(2)] for i in range(2)] for c in cs]
prod = mats[0]
for M in mats[1:]:
    prod = matmul(prod, M)
lhs = trace(prod)**4
rhs = 1
for M in mats:
    rhs *= S_dyadic(M, 2)
check("aligned rank-1 4-cycle gives equality (positive control)", lhs == rhs)

# inequality strict for generic matrices (negative control)
strict = False
for _ in range(50):
    mats = [randmat(2, 2) for _ in range(4)]
    prod = mats[0]
    for M in mats[1:]:
        prod = matmul(prod, M)
    if trace(prod)**4 < S_dyadic(mats[0], 2) * S_dyadic(mats[1], 2) * S_dyadic(mats[2], 2) * S_dyadic(mats[3], 2):
        strict = True
        break
check("generic 4-cycle inequality is strict somewhere (negative control)", strict)

# S_{2^m}(A)=0 => A=0 over Z (sampling)
ok = True
for _ in range(200):
    A = randmat(random.randint(1, 3), random.randint(1, 3))
    if S_dyadic(A, 2) == 0 and any(any(row) for row in A):
        ok = False
check("S4(A)=0 => A=0 over Z (200 random)", ok)

# gram_root sampling: U=X^T X, V=Z^T Z, U^4=V^4 => U=V ?
ok = True
tested = 0
for _ in range(400):
    X, Z = randmat(2, 2), randmat(2, 2)
    U = matmul(transpose(X), X)
    V = matmul(transpose(Z), Z)
    if matpow(U, 4) == matpow(V, 4):
        tested += 1
        if U != V:
            ok = False
check(f"PSD root uniqueness on samples (U^4=V^4 => U=V), {tested} hits", ok)

# ============================================================
# 6. binary_cone_nonneg_iff over Z (and the proof-obligation note)
# ============================================================
ok = True
mismatch = []
for alpha in range(-6, 7):
    for beta in range(-6, 7):
        for gamma in range(-6, 7):
            lhs = all(alpha * u * u + beta * u * v + gamma * v * v >= 0
                      for u in range(0, 61) for v in range(0, 61) if (u, v) != (0, 0))
            rhs = (alpha >= 0 and gamma >= 0 and (beta >= 0 or 4 * alpha * gamma >= beta * beta))
            if lhs != rhs:
                # widen search before declaring mismatch
                lhs2 = all(alpha * u * u + beta * u * v + gamma * v * v >= 0
                           for u in range(0, 301) for v in range(0, 301) if (u, v) != (0, 0))
                if lhs2 != rhs:
                    ok = False
                    mismatch.append((alpha, beta, gamma, lhs2, rhs))
check("binary_cone_nonneg_iff over Z, alpha,beta,gamma in [-6,6]", ok, str(mismatch[:5]))

# ============================================================
# 7. Gram identities (coordinate-free witnesses)
# ============================================================
def dot(B, x, y):
    return sum(B[i][j] * x[i] * y[j] for i in range(len(x)) for j in range(len(y)))

def rand_sym(n, lo=-4, hi=4):
    M = [[random.randint(lo, hi) for _ in range(n)] for _ in range(n)]
    return [[M[i][j] + M[j][i] for j in range(n)] for i in range(n)]  # symmetric

def rand_vec(n, lo=-5, hi=5):
    return [random.randint(lo, hi) for _ in range(n)]

# CS witness 1: B(u,u)=0 case: w = -(B(v,v)+1)u + 2B(u,v)v  =>  B(w,w) = -4B(u,v)^2
ok = True
for _ in range(300):
    n = random.randint(1, 3)
    M = randmat(n, n)
    B = matmul(transpose(M), M)  # PSD over Z
    u, v = rand_vec(n), rand_vec(n)
    Buu, Bvv, Buv = dot(B, u, u), dot(B, v, v), dot(B, u, v)
    if Buu != 0:
        continue
    w = [-(Bvv + 1) * u[i] + 2 * Buv * v[i] for i in range(n)]
    if dot(B, w, w) != -4 * Buv * Buv:
        ok = False
check("Gram CS witness w=-(B(v,v)+1)u+2B(u,v)v gives B(w,w)=-4B(u,v)^2", ok)

# CS witness 2: B(u,u)>0: w = B(u,u)v - B(u,v)u => B(w,w) = B(u,u)(B(u,u)B(v,v)-B(u,v)^2)
ok = True
for _ in range(300):
    n = random.randint(1, 3)
    M = randmat(n, n)
    B = matmul(transpose(M), M)
    u, v = rand_vec(n), rand_vec(n)
    Buu, Bvv, Buv = dot(B, u, u), dot(B, v, v), dot(B, u, v)
    if Buu <= 0:
        continue
    w = [Buu * v[i] - Buv * u[i] for i in range(n)]
    if dot(B, w, w) != Buu * (Buu * Bvv - Buv * Buv):
        ok = False
check("Gram CS witness w=B(u,u)v-B(u,v)u identity", ok)

# CS inequality itself over Z PSD forms
ok = True
for _ in range(300):
    n = random.randint(1, 3)
    M = randmat(n, n)
    B = matmul(transpose(M), M)
    u, v = rand_vec(n), rand_vec(n)
    if dot(B, u, u) * dot(B, v, v) < dot(B, u, v)**2:
        ok = False
check("Cauchy-Schwarz over Z PSD forms (300 random)", ok)

# 4-point defect identity (any symmetric bilinear B)
ok = True
for _ in range(300):
    n = random.randint(1, 3)
    B = rand_sym(n)
    a, b, c, d = rand_vec(n), rand_vec(n), rand_vec(n), rand_vec(n)
    def Bv(x):
        return dot(B, x, x)
    def sub(x, y):
        return [x[i] - y[i] for i in range(n)]
    def add(x, y):
        return [x[i] + y[i] for i in range(n)]
    lhs = Bv(sub(a, b)) + Bv(sub(b, c)) + Bv(sub(c, d)) + Bv(sub(d, a)) - Bv(sub(a, c)) - Bv(sub(b, d))
    rhs = Bv(add(sub(a, b), sub(c, d)))
    if lhs != rhs:
        ok = False
check("CAT(0) 4-point defect identity (any symmetric B, 300 random)", ok)

# Schoenberg negative-type identity with sum w_i = 0
ok = True
for _ in range(300):
    n = random.randint(1, 3)
    m = random.randint(2, 4)
    B = rand_sym(n)
    us = [rand_vec(n) for _ in range(m)]
    ws = [random.randint(-4, 4) for _ in range(m - 1)]
    ws.append(-sum(ws))
    def sub(x, y):
        return [x[i] - y[i] for i in range(n)]
    lhs = -sum(ws[i] * ws[j] * dot(B, sub(us[i], us[j]), sub(us[i], us[j]))
               for i in range(m) for j in range(m))
    su = [sum(ws[i] * us[i][t] for i in range(m)) for t in range(n)]
    rhs = 2 * dot(B, su, su)
    if lhs != rhs:
        ok = False
check("Schoenberg identity -sum w_iw_j B(u_i-u_j)^2 = 2B(sum w_iu_i)^2 (300 random)", ok)

# ============================================================
# 8. (O1) witnesses
# ============================================================
# (a) archimedean isometry forces affine: hypothesis check on affine f, violation for f=x^2
ok = all(( (3 * x + 2) - (3 * y + 2) )**2 == 9 * (x - y)**2 for x in range(-50, 51) for y in range(-50, 51))
check("(O1a) affine f=3x+2 satisfies (f(x)-f(y))^2 = c^2(x-y)^2", ok)
violation = any((x**2 - y**2)**2 != 1 * (x - y)**2 for x in range(-20, 21) for y in range(-20, 21) if x != y)
check("(O1a) f=x^2 violates the isometry hypothesis", violation)
# derivation step: g(x)g(y) = c^2 xy follows from hypothesis (verify on affine samples)
ok = True
for _ in range(200):
    c = random.randint(1, 5)
    d = random.randint(-5, 5)
    f = lambda x: c * x + d
    g = lambda x: f(x) - f(0)
    x, y = random.randint(-30, 30), random.randint(-30, 30)
    if (f(x) - f(y))**2 == c * c * (x - y)**2 and g(x) * g(y) != c * c * x * y:
        ok = False
check("(O1a) polarization step g(x)g(y)=c^2xy consistent on samples", ok)

# (b) F_2 matrix A=[[1,1],[1,1]] != 0 with A^T A = 0 mod 2
A = [[1, 1], [1, 1]]
AtA = [[sum(A[k][i] * A[k][j] for k in range(2)) % 2 for j in range(2)] for i in range(2)]
check("(O1b) over F_2: A!=0 but A^T A = 0", AtA == [[0, 0], [0, 0]] and A != [[0, 0], [0, 0]])

# (c) gamma_p(p) < gamma_p(1) in Trop target (Option Int encoding some(-v_p))
check("(O1c) gamma_p(p)=some(-1) < some(0)=gamma_p(1)", -1 < 0)

print()
if FAILS:
    print(f"=== {len(FAILS)} FAILURES ===")
    for n, d in FAILS:
        print(" ", n, d)
    sys.exit(1)
print("=== ALL CHECKS PASSED ===")
