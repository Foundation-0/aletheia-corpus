#!/usr/bin/env python3
from fractions import Fraction
from math import pi, sqrt

print("=== E2. NTT+CRT with CONSISTENT root choice (w = -i mod p for all p) ===")
def ntt(a, g, p):
    n = len(a)
    return [sum(a[j] * pow(g, (j*k) % n, p) for j in range(n)) % p for k in range(n)]
def crt(rs, ms):
    M = 1
    for m in ms: M *= m
    x = 0
    for r, m in zip(rs, ms):
        Mi = M // m
        x = (x + r * Mi * pow(Mi, -1, m)) % M
    return x, M
n = 4
a_re = [3, -2, 7, 0]; a_im = [1, 5, -4, 2]
W = [(1,0),(0,-1),(-1,0),(0,1)]  # w = -i
X = []
for k in range(n):
    re = sum(a_re[j]*W[(j*k)%n][0] - a_im[j]*W[(j*k)%n][1] for j in range(n))
    im = sum(a_re[j]*W[(j*k)%n][1] + a_im[j]*W[(j*k)%n][0] for j in range(n))
    X.append((re, im))
primes = [5, 13, 17, 29]
res_re, res_im = [], []
for p in primes:
    i_mod = next(x for x in range(p) if x*x % p == p-1)
    g = (p - i_mod) % p   # g = -i mod p, consistent across all primes
    assert pow(g, 2, p) == p-1 and pow(g, 4, p) == 1
    res_re.append(ntt([v % p for v in a_re], g, p))
    res_im.append(ntt([v % p for v in a_im], g, p))
    print("p=%2d: i=%2d, w=-i=%2d used consistently" % (p, i_mod, g))
M = 1
for p in primes: M *= p
print("RNS product M =", M)
ok = True
for k in range(n):
    vre, _ = crt([res_re[i][k] for i in range(len(primes))], primes)
    vim, _ = crt([res_im[i][k] for i in range(len(primes))], primes)
    vre = vre - M if vre > M//2 else vre
    vim = vim - M if vim > M//2 else vim
    match = (vre, vim) == X[k]
    ok = ok and match
    print("  k=%d: CRT=(%d,%d) exact=%s match=%s" % (k, vre, vim, X[k], match))
print("CONSISTENT-root NTT+CRT == exact Q(i) DFT:", ok)

print()
print("=== B2. PC-CF even convergents == Wallis partial products (exact Fraction) ===")
def cf_convs(a0, a, b, N):
    p2, p1 = Fraction(1), Fraction(a0)
    q2, q1 = Fraction(0), Fraction(1)
    out = [p1/q1]
    for n in range(1, N+1):
        p = b[n-1]*p1 + a[n]*p2
        q = b[n-1]*q1 + a[n]*q2
        out.append(p/q)
        p2, p1 = p1, p
        q2, q1 = q1, q
    return out
N = 16
a = [Fraction(1)]*(N+2)
b = [Fraction(1, n) for n in range(1, N+2)]
convs = cf_convs(1, a, b, N)
# Wallis: W_m = prod_{k=1..m} (2k)^2/((2k-1)(2k+1))
W = Fraction(1)
wallis = [W]
for k in range(1, 9):
    W *= Fraction((2*k)**2, (2*k-1)*(2*k+1))
    wallis.append(W)
print("PC-CF convergents (n: value) vs Wallis W_m:")
for m in range(1, 9):
    even_conv = convs[2*m]
    print("  W_%d = %s = %.10f | PC-CF conv[2*%d] = %s = %.10f | equal: %s" % (
        m, wallis[m], float(wallis[m]), m, even_conv, float(even_conv), wallis[m] == even_conv))
print("pi/2 =", pi/2, " W_8 =", float(wallis[8]), " err =", float(wallis[8]) - pi/2)
# odd convergents: 2 * prod (2k-1)(2k+1)/(2k)^2 inverse-ish; check conv[2m+1] * conv[2m] relation
for m in range(1, 5):
    print("  conv[%d]=%s  conv[%d]=%s  product=%.10f (pi/2=%.10f)" % (2*m-1, convs[2*m-1], 2*m, convs[2*m], float(convs[2*m-1]*convs[2*m]), pi/2))

print()
print("=== C2. Brouncker CF fixed: 4/pi = 1 + 1^2/(2 + 2^2/(2 + 3^2/(2+...))) ===")
N = 14
a = [Fraction(1)] + [Fraction(k*k) for k in range(1, N+2)]
b = [Fraction(2)]*(N+2)
convs = cf_convs(1, a, b, N)
for i in (0, 1, 2, 3, 4, 6, 10, N):
    c = convs[i]
    print("  n=%2d: 4/pi ~ %s = %.10f (true %.10f) -> pi ~ %.10f" % (i, c, float(c), 4/pi, 4/float(c)))

print()
print("=== I. PC-CF as Mobius/matrix product (Tupu Schwarzian collision) ===")
# each CF level is a Mobius map z -> b_n + a_n/z; composition = 2x2 matrix product
# M_n = [[b_n, a_n],[1, 0]]; convergent = (M_1 M_2 ... M_N) applied to infinity
import itertools
def mobius_chain(a0, a, b, N):
    # returns the 2x2 integer matrix product and resulting convergent
    M = [[Fraction(a0), Fraction(1)], [Fraction(1), Fraction(0)]]  # leading a0 + 1/z
    for n in range(1, N+1):
        Mn = [[b[n-1], a[n]], [Fraction(1), Fraction(0)]]
        M = [[M[0][0]*Mn[0][0]+M[0][1]*Mn[1][0], M[0][0]*Mn[0][1]+M[0][1]*Mn[1][1]],
             [M[1][0]*Mn[0][0]+M[1][1]*Mn[1][0], M[1][0]*Mn[0][1]+M[1][1]*Mn[1][1]]]
    # convergent = M[0][0]/M[1][0] (value at z=infinity)
    return M, M[0][0]/M[1][0]
N = 8
a = [Fraction(1)]*(N+2)
b = [Fraction(1, n) for n in range(1, N+2)]
M, conv = mobius_chain(1, a, b, N)
print("matrix product M_1..M_%d = [[%s, %s],[%s, %s]]" % (N, M[0][0], M[0][1], M[1][0], M[1][1]))
print("convergent from matrix =", conv, "=", float(conv), " matches cf_convs:", conv == cf_convs(1, a, b, N)[N])
print("det(M) =", M[0][0]*M[1][1] - M[0][1]*M[1][0], "(product of (-a_n) = %s)" % ((-1)**N))
