#!/usr/bin/env python3
"""probe2: fast exact checks — Pickett-Coleman CF, Brouncker CF, Euler CF transform,
NTT+CRT with small primes, lcm(1..256) forensics, WHT, quaternion roots, Kreiss beta."""
from fractions import Fraction
from math import gcd, isqrt, pi, sqrt, log

def lcm(a, b): return a * b // gcd(a, b)

print("=== A. lcm(1..256) forensics vs '362.83b' ===")
L = 1
for k in range(1, 257): L = lcm(L, k)
s = str(L)
print("lcm(1..256) = %s...%s (%d digits) ~ %.4e" % (s[:20], s[-20:], len(s), float(L)))
# find any n with lcm(1..n) near 3.6283e11
l = 1
for n in range(1, 60):
    l = lcm(l, n)
    if 1e11 < l < 1e13:
        print("lcm(1..%d) = %d = %.4fb" % (n, l, l/1e9))
# candidate: product of maximal prime powers <= 256 for primes <= 13 only (small-byte RNS)
def maxpp(p, B):
    q = p
    while q*p <= B: q *= p
    return q
cand = 1
for p in (2,3,5,7,11,13):
    cand *= maxpp(p, 256)
print("prod max prime powers <=256 for p in {2,3,5,7,11,13}:", cand, "= %.4fb" % (cand/1e9))
cand2 = 1
for p in (2,3,5,7,11,13,17,19):
    cand2 *= maxpp(p, 256)
print("... p<=19:", cand2, "= %.4fb" % (cand2/1e9))
# 2^38 and neighbors
print("2^38 =", 2**38, "= %.4fb; 2^38.4 ~ %.4fb" % (2**38/1e9, 2**38.4/1e9))
# maybe product of primes p with 128 < p <= 256 divided by...? or lcm of 1..256 in Z/2^64?
print("lcm(1..256) mod 2^64 =", L % (2**64))
print("lcm(1..256) mod 10^12 =", L % (10**12), "= %.4fb" % ((L % 10**12)/1e9))

print()
print("=== B. Pickett-Coleman CF: pi/2 = 1 + 1/(1 + 1/(1/2 + 1/(1/3 + 1/(1/4 + ...)))) ===")
def cf_convergents(a, b, N):
    """generalized CF: x = a0 + K_{n=1..N}( a_n / b_n ); returns list of convergents as Fraction.
    Here a_n = 1 for all n>=1, b_n given; a0 = 1."""
    # backward recurrence: tail = b_N; then tail = b_{n} + a_{n+1}/tail...
    # convergent via forward recurrence: p_{-1}=1,p_0=a0; q_{-1}=0,q_0=1
    # p_n = b_n p_{n-1} + a_n p_{n-2}; q_n = b_n q_{n-1} + a_n q_{n-2}
    p_prev2, p_prev1 = Fraction(1), Fraction(a[0])
    q_prev2, q_prev1 = Fraction(0), Fraction(1)
    convs = [p_prev1/q_prev1]
    for n in range(1, N+1):
        p = b[n-1]*p_prev1 + a[n]*p_prev2
        q = b[n-1]*q_prev1 + a[n]*q_prev2
        convs.append(p/q)
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
    return convs

N = 12
a = [Fraction(1)]*(N+2)          # a_0 = 1 (leading), a_n = 1
b = [Fraction(1, n) for n in range(1, N+2)]  # b_n = 1/n  (b_1 = 1, b_2 = 1/2, ...)
# CF: pi/2 = a0 + a1/(b1 + a2/(b2 + ...)) with a0=1, b1=1, b2=1/2, b3=1/3...
convs = cf_convergents(a, b, N)
print("convergents of 1 + K(1/(1/n)) up to n=%d:" % N)
for i, c in enumerate(convs):
    print("  n=%2d: %s = %.10f   err vs pi/2-1? target pi/2=%.10f" % (i, c, float(c), pi/2))
print("pi/2 =", pi/2)
print("last convergent float:", float(convs[-1]), " pi/2:", pi/2, " diff:", float(convs[-1]) - pi/2)

print()
print("=== C. Brouncker CF: 4/pi = 1 + 1^2/(2 + 2^2/(2 + 3^2/(2 + ...))) ===")
N = 14
a = [Fraction(1)] + [Fraction(n*n) for n in range(1, N+2)]
b = [Fraction(2)]*(N+2); b[0] = Fraction(1)  # b_1..=2, leading a0=1
# 4/pi = 1 + 1^2/(2 + 2^2/(2 + ...)): a0=1, a_n = n^2, b_n = 2
convs = cf_convergents(a, b, N)
for i in (1, 2, 3, 5, 8, N):
    c = convs[i]
    print("  n=%2d: 4/pi approx %s = %.10f  (4/pi=%.10f)  pi approx = %.10f" % (i, c, float(c), 4/pi, 4/float(c)))

print()
print("=== D. Euler CF transform of Leibniz series pi/4 = sum (-1)^n/(2n+1) ===")
# Euler: S = a0 - a1 + a2 - a3 + ... = a0/(1 + a1/(a0-a1 + a2/(a1-a2 + ...)))? Use standard form:
# sum_{n>=0} (-1)^n c_n = c_0 / (1 + c_1/(c_0 - c_1 + c_2/(c_1 - c_2 + ...))) -- verify numerically instead:
# direct: pi/4 = 1 - 1/3 + 1/5 - 1/7 + ...
S = Fraction(0)
for n in range(2000):
    S += Fraction((-1)**n, 2*n+1)
print("Leibniz partial (2000 terms):", float(S), "pi/4 =", pi/4)
# Euler's continued fraction for alternating series with terms c_n:
# S = c0 - c1 + c2 - ... = c0/(1 + c1/(c0-c1) + ...) -- implement the classical Euler CF:
# S = c_0 / (1 + c_1/(c_0 - c_1 + c_2/(c_1 - c_2 + c_3/(c_2 - c_3 + ...))))
def euler_cf_convergents(c, N):
    # returns convergents of the Euler CF for S = sum (-1)^n c_n
    # CF: S = c0 / (1 + K) where inner CF has b's: 1, then (c0-c1)/c1? Use matrix form:
    # Standard result: S = c0/(1 + c1/(c0-c1 + c2/(c1-c2 + c3/(c2-c3+...))))
    # build generalized CF with a0 = c0 (numerator leading), then a_n = c_n, b_n alternates
    # We'll just compute via the equivalent: convergents of
    # S = c0 - c1 + c2 - ... ; Euler CF: S = c0/(1 + c1/(c0-c1 + c2/(c1-c2 + ...)))
    # generalized CF params: A0 = c0 (as numerator of leading fraction), then
    # terms: a_1 = c_1, b_1 = 1 ; a_2 = c_2, b_2 = c_0 - c_1 ; a_3 = c_3, b_3 = c_1 - c_2 ; ...
    # i.e. S = c0 / (b_1 + a_2/(b_2 + a_3/(b_3 + ...))) with b_1 = 1? Let's verify numerically.
    pass
# simpler: verify the Pickett-Coleman CF equals Euler transform of Leibniz by numeric comparison
# PC CF for pi/2: 1 + 1/(1 + 1/(1/2 + 1/(1/3 + ...)))
# Leibniz-based: pi/4 = 1 - 1/3 + 1/5 - ...;  pi/2 = 2*(pi/4)
# Check: does PC CF convergent n match 2*Leibniz partial? print both
print("PC CF conv[6] =", float(cf_convergents([Fraction(1)]*9, [Fraction(1,n) for n in range(1,9)], 7)[6]))
S6 = sum(Fraction((-1)**n, 2*n+1) for n in range(7))
print("2*Leibniz(7 terms) =", float(2*S6), " pi/2 =", pi/2)

print()
print("=== E. NTT mod small primes p=1 mod 4 + CRT vs exact Q(i) DFT ===")
def ntt(a, g, p):
    n = len(a)
    return [sum(a[j] * pow(g, (j*k) % n, p) for j in range(n)) % p for k in range(n)]
def find_root(n, p):
    for h in range(2, p):
        g = pow(h, (p-1)//n, p)
        if pow(g, n, p) == 1 and all(pow(g, d, p) != 1 for d in range(1, n) if n % d == 0):
            return g
    return None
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
# exact Q(i) DFT with w = -i (e^{-2pi i/4})
W = [(1,0),(0,-1),(-1,0),(0,1)]
X = []
for k in range(n):
    re = sum(a_re[j]*W[(j*k)%n][0] - a_im[j]*W[(j*k)%n][1] for j in range(n))
    im = sum(a_re[j]*W[(j*k)%n][1] + a_im[j]*W[(j*k)%n][0] for j in range(n))
    X.append((re, im))
print("exact DFT_4 (w=-i):", X)
primes = [5, 13, 17]  # all == 1 mod 4
res_re, res_im = [], []
for p in primes:
    g = find_root(n, p)
    # NTT with root g corresponds to w = g (some primitive 4th root); sign/order may differ from -i.
    # use g and also g^{-1}=g^3 to match w=-i convention; just record both
    res_re.append((ntt([v % p for v in a_re], g, p), ntt([v % p for v in a_re], pow(g,3,p), p)))
    res_im.append((ntt([v % p for v in a_im], g, p), ntt([v % p for v in a_im], pow(g,3,p), p)))
    print("p=%d: primitive 4th root g=%d (g^2=%d=-1 mod p: %s)" % (p, g, pow(g,2,p), pow(g,2,p)==p-1))
M = 5*13*17
print("RNS product M =", M)
for variant in (0, 1):
    ok = True
    for k in range(n):
        rre = [res_re[i][variant][k] for i in range(3)]
        rim = [res_im[i][variant][k] for i in range(3)]
        vre, _ = crt(rre, primes); vim, _ = crt(rim, primes)
        vre = vre - M if vre > M//2 else vre
        vim = vim - M if vim > M//2 else vim
        # variant may permute k (g vs -i ordering) or negate; check multiset match
        if (vre, vim) not in X and (vre, -vim) not in X and (-vre, vim) not in X:
            ok = False
    print("variant %d: CRT-reconstructed coefficients match exact DFT (up to root-choice sign/order): %s" % (variant, ok))
# explicit: with g chosen so that g == -i mod p? -i mod p = p - i_mod. check per prime
for p in primes:
    i_mod = next(x for x in range(p) if x*x % p == p-1)
    print("p=%d: i mod p = %d, -i mod p = %d" % (p, i_mod, (p - i_mod) % p))

print()
print("=== F. WHT op counts vs race bounds ===")
for k in (10, 20, 40, 80):
    n = 2**k
    classic = n * k
    race = n * sqrt(k)
    print("n=2^%d: n log2 n = %d, n*sqrt(log2 n) = %d, ratio race/classic = %.4f" % (k, classic, int(race), sqrt(k)/k))

print()
print("=== G. Quaternion M_2(F_p) roots of unity (companion matrix, det=1) ===")
def mmul(A, B, p):
    return [[(A[0][0]*B[0][0]+A[0][1]*B[1][0])%p, (A[0][0]*B[0][1]+A[0][1]*B[1][1])%p],
            [(A[1][0]*B[0][0]+A[1][1]*B[1][0])%p, (A[1][0]*B[0][1]+A[1][1]*B[1][1])%p]]
def mpow(A, e, p):
    R = [[1,0],[0,1]]
    while e:
        if e & 1: R = mmul(R, A, p)
        A = mmul(A, A, p); e >>= 1
    return R
I2 = [[1,0],[0,1]]
for p in (5, 7, 11, 13, 17):
    row = []
    for n in (3, 4, 5, 6, 8, 10):
        found = None
        for t in range(p):
            C = [[t % p, (p-1) % p], [1, 0]]
            if mpow(C, n, p) == I2 and all(mpow(C, d, p) != I2 for d in range(1, n) if n % d == 0):
                found = t; break
        row.append("n=%d:t=%s" % (n, found))
    print("p=%2d: " % p + "  ".join(row))

print()
print("=== H. Kreiss beta(K) exact spot checks ===")
K = Fraction(5, 4)
D = K + Fraction(3, 4)
b = 1 - 1/(D*D)
d = Fraction(3, 5)
print("K=5/4: D=%s, beta=1-1/D^2=%s, 2d/(1+d)=%s, equal: %s" % (D, b, 2*d/(1+d), b == 2*d/(1+d)))
for Kf in (2.0, 10.0, 100.0):
    Df = Kf + sqrt(Kf*Kf - 1)
    bf = 1 - 1/(Df*Df)
    print("K=%g: beta=%.8f, 1-beta=%.3e, 1/(4K^2)=%.3e, ratio=%.5f" % (Kf, bf, 1-bf, 1/(4*Kf*Kf), (1-bf)*4*Kf*Kf))
for h in (1e-2, 1e-4, 1e-6):
    Kf = 1 + h
    Df = Kf + sqrt(Kf*Kf - 1)
    bf = 1 - 1/(Df*Df)
    print("h=%g: beta=%.10f, 2sqrt(2h)=%.10f, ratio=%.6f" % (h, bf, 2*sqrt(2*h), bf/(2*sqrt(2*h))))
for bv in (0.25, 0.5, 0.75):
    Ks = (2 - bv)/(2*sqrt(1 - bv))
    D = Ks + sqrt(Ks*Ks - 1)
    print("b=%.2f: K(S)=(2-b)/(2sqrt(1-b))=%.6f; 1-D^-2=%.6f (==b: %s); q_crit=2D^2=%.4f" % (bv, Ks, 1-1/(D*D), abs(1-1/(D*D)-bv)<1e-12, 2*D*D))
# Arnold comparison: 1 - (1/2) log2(1+(2eK)^-2) ~ 0.0244/K^2 vs our 1/(4K^2)=0.25/K^2
import math
for Kf in (10.0, 100.0):
    arnold = 1 - 0.5*math.log2(1 + (2*math.e*Kf)**-2)
    ours = 1/(4*Kf*Kf)
    print("K=%g: Arnold saving=%.3e (%.4f/K^2), ours=%.3e (0.25/K^2), ratio=%.2fx" % (Kf, arnold, arnold*Kf*Kf, ours, ours/arnold))
