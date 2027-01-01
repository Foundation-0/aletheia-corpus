#!/usr/bin/env python3
"""M1 spectral-kreiss-dft probe: exact DFT / RNS / roots of unity, int+Fraction only."""
from fractions import Fraction
from math import gcd, isqrt
from itertools import combinations

def lcm(a, b): return a * b // gcd(a, b)

print("=== 1. RNS modulus candidates vs 'lcm(1..256)=362.83b' claim ===")
L = 1
for k in range(1, 257): L = lcm(L, k)
print("lcm(1..256) exact digits:", len(str(L)), "~ 10^%.1f" % (len(str(L))-1))
# candidate: product of maximal prime powers <= 255 (single byte), pairwise coprime
def max_pp_le(p, bound):
    q = p
    while q * p <= bound: q *= p
    return q
primes = [p for p in range(2, 256) if all(p % d for d in range(2, isqrt(p)+1))]
prod_byte = 1
for p in primes: prod_byte *= max_pp_le(p, 255)
print("prod of maximal prime powers <=255 (single-byte coprime moduli):", prod_byte, "= %.4fb" % (prod_byte/1e9))
# candidate: lcm(1..n) for small n
for n in (22, 23, 24, 25, 26, 27, 28):
    l = 1
    for k in range(1, n+1): l = lcm(l, k)
    print("lcm(1..%d) = %d (%.4fb)" % (n, l, l/1e9))
# candidate: product of primes in (128,256]
pp = 1
for p in primes:
    if 128 < p <= 256: pp *= p
print("prod primes (128,256]:", pp, "= %.4fb" % (pp/1e9))
# Chebyshev psi(256) check: lcm(1..256) = e^psi(256)
print("Chebyshev psi(256) = log lcm(1..256) =", len(str(L)), "digits; psi(x)~x so ~e^256")

print()
print("=== 2. Exact DFT over Q(i) (Fraction) vs NTT mod p + CRT ===")
def dft_exact_qi(x):
    """Exact DFT over Gaussian rationals Q(i): X_k = sum_j x_j * w^(jk), w = e^{-2pi i/n}.
    For n=4: w=-i exact. For n=8 we need sqrt(2)/2 -- not in Q(i); use n=4 and n=2^k via Walsh."""
    n = len(x)
    assert n == 4, "probe uses n=4 (w=-i in Q(i))"
    w = [Fraction(1), Fraction(0,1), Fraction(-1), Fraction(0,1)]  # placeholder
    # w = -i: powers: 1, -i, -1, i
    W = [(Fraction(1),Fraction(0)), (Fraction(0),Fraction(-1)), (Fraction(-1),Fraction(0)), (Fraction(0),Fraction(1))]
    X = []
    for k in range(n):
        acc = (Fraction(0), Fraction(0))
        for j in range(n):
            p = W[(j*k) % n]
            xj = x[j]
            acc = (acc[0] + xj[0]*p[0] - xj[1]*p[1], acc[1] + xj[0]*p[1] + xj[1]*p[0])
        X.append(acc)
    return X

x = [(Fraction(3), Fraction(1)), (Fraction(-2), Fraction(5)), (Fraction(7), Fraction(-4)), (Fraction(0), Fraction(2))]
X = dft_exact_qi(x)
print("exact DFT_4 over Q(i) of", x)
for k, v in enumerate(X): print("  X[%d] = %s + %s*i" % (k, v[0], v[1]))
# inverse check: x_j = (1/n) sum_k X_k w^{-jk}
W = [(Fraction(1),Fraction(0)), (Fraction(0),Fraction(1)), (Fraction(-1),Fraction(0)), (Fraction(0),Fraction(-1))]  # w^{+1}=i
xr = []
for j in range(4):
    acc = (Fraction(0), Fraction(0))
    for k in range(4):
        p = W[(j*k) % 4]
        acc = (acc[0] + X[k][0]*p[0] - X[k][1]*p[1], acc[1] + X[k][0]*p[1] + X[k][1]*p[0])
    xr.append((acc[0]/4, acc[1]/4))
print("roundtrip exact:", xr == x, xr)

print()
print("=== 3. NTT mod primes p = 1 (mod n) + CRT reconstruction (RNS collision) ===")
def find_prime_root(n, lo=10**6):
    """find prime p ≡ 1 mod n and primitive n-th root g mod p"""
    p = lo + (n - lo % n) % n
    while True:
        if p % n == 1 and all(p % d for d in range(2, isqrt(p)+1)):
            # find primitive n-th root: g = h^((p-1)/n) for h primitive root-ish; just search
            for h in range(2, p):
                g = pow(h, (p-1)//n, p)
                if pow(g, n, p) == 1 and all(pow(g, d, p) != 1 for d in range(1, n) if n % d == 0):
                    return p, g
        p += n

def ntt(a, g, p):
    n = len(a)
    A = [0]*n
    for k in range(n):
        s = 0
        for j in range(n):
            s = (s + a[j] * pow(g, (j*k) % n, p)) % p
        A[k] = s
    return A

def crt(residues, moduli):
    """exact CRT for pairwise coprime moduli"""
    M = 1
    for m in moduli: M *= m
    x = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        x = (x + r * Mi * pow(Mi, -1, m)) % M
    return x, M

n = 4
# integer input vector (Gaussian ints as pairs); do real part only for clarity, imag separately
a_re = [3, -2, 7, 0]
a_im = [1, 5, -4, 2]
primes_used = []
res_re, res_im = [], []
p = 10**6
count = 0
while count < 3:
    p0, g = find_prime_root(n, p)
    if p0 in primes_used: p = p0 + n; continue
    primes_used.append(p0)
    res_re.append(ntt([v % p0 for v in a_re], g, p0))
    res_im.append(ntt([v % p0 for v in a_im], g, p0))
    p = p0 + n
    count += 1
print("primes p≡1 mod 4 used:", primes_used)
M = 1
for q in primes_used: M *= q
print("RNS product M =", M)
# CRT reconstruct each coefficient (centered)
def centered(x, M):
    return x - M if x > M // 2 else x
ok = True
for k in range(n):
    rre = [res_re[i][k] for i in range(3)]
    rim = [res_im[i][k] for i in range(3)]
    vre, _ = crt(rre, primes_used)
    vim, _ = crt(rim, primes_used)
    vre, vim = centered(vre, M), centered(vim, M)
    match = (Fraction(vre), Fraction(vim)) == X[k]
    ok = ok and match
    print("  k=%d: CRT=(%d,%d) exact Q(i)=(%s,%s) match=%s" % (k, vre, vim, X[k][0], X[k][1], match))
print("NTT+CRT == exact Q(i) DFT for all k:", ok)

print()
print("=== 4. Walsh-Hadamard = DFT at n=2^k over any ring with 2 invertible (the race's binary kernel) ===")
def wht(a):
    """in-place iterative Walsh-Hadamard, exact int arithmetic; H_{2n} = [[H,H],[H,-H]]"""
    a = list(a)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h*2):
            for j in range(i, i+h):
                x, y = a[j], a[j+h]
                a[j] = x + y
                a[j+h] = x - y
        h *= 2
    return a
v = [1, 2, 3, 4, 5, 6, 7, 8]
W8 = wht(v)
print("WHT_8([1..8]) =", W8)
# DFT_8 with w = e^{-2pi i/8} needs sqrt2; but over F_p with p≡1 mod 8, w exists. Check WHT = DFT_{2^k} up to bit-reversal & twiddle: for n=2, DFT_2 = WHT_2 exactly.
print("DFT_2 == WHT_2:", wht([5, 9]) == [14, -4], "(X0=a+b, X1=a-b)")
# op count: WHT n=2^k costs n log2 n add/sub; race won at n*sqrt(log n) via shared-factor Walsh constructions
for k in (10, 20, 30):
    n = 2**k
    print("n=2^%d: classic n log2 n = %d ops; race bound n*sqrt(log2 n) = %d (ratio %.3f)" % (
        k, n*k, int(n*(k**0.5)), (k**0.5)/k))

print()
print("=== 5. Roots of unity in Z[i]/(p) and quaternion M_2(F_p) (Buckmaster residue_product collision) ===")
# Gaussian integers mod p: i exists iff p ≡ 1 mod 4 (or p=2). 4th root of unity = i.
for p in (5, 13, 17, 29, 37, 41):
    # find i: x^2 = -1 mod p
    i_mod = next((x for x in range(p) if (x*x) % p == p-1), None)
    print("p=%d (p mod 4 = %d): i mod p = %s -> 4th root of unity in Z[i]/(p)" % (p, p % 4, i_mod))
# 8th root needs p ≡ 1 mod 8: w = a+bi with w^4 = -1
for p in (17, 41, 73, 89, 97):
    found = None
    for a in range(p):
        for b in range(p):
            if a == 0 and b == 0: continue
            # (a+bi)^2 = a^2-b^2 + 2abi; ^4 = ((a^2-b^2)^2 - 4a^2b^2) + ...
            re2 = (a*a - b*b) % p; im2 = (2*a*b) % p
            re4 = (re2*re2 - im2*im2) % p; im4 = (2*re2*im2) % p
            if re4 == p-1 and im4 == 0:
                found = (a, b); break
        if found: break
    print("p=%d (p mod 8 = %d): primitive 8th root in Z[i]/(p): %s" % (p, p % 8, found))
# Quaternion algebra M_2(F_p): quaternions (a,b,c,d) -> [[a+bi, c+di],[-c+di, a-bi]] with i^2=-1 mod p
# A root of unity of order n in M_2(F_p): companion matrix C of x^2 - t x + 1 has order n iff t = 2cos(2pi/n) in F_p
def mat_mul(A, B, p):
    return [[(A[0][0]*B[0][0]+A[0][1]*B[1][0])%p, (A[0][0]*B[0][1]+A[0][1]*B[1][1])%p],
            [(A[1][0]*B[0][0]+A[1][1]*B[1][0])%p, (A[1][0]*B[0][1]+A[1][1]*B[1][1])%p]]
def mat_pow(A, e, p):
    R = [[1,0],[0,1]]
    while e:
        if e & 1: R = mat_mul(R, A, p)
        A = mat_mul(A, A, p); e >>= 1
    return R
print("quaternion M_2(F_p) roots of unity via companion matrix of x^2 - t x + 1:")
for p in (5, 7, 11, 13):
    for n in (3, 4, 5, 6, 8):
        # need t in F_p with t = w + w^{-1}, w primitive n-th root in some extension; search t such that C has exact order n
        for t in range(p):
            C = [[t % p, (p-1) % p], [1, 0]]  # companion of x^2 - t x + 1
            if mat_pow(C, n, p) == [[1,0],[0,1]] and all(mat_pow(C, d, p) != [[1,0],[0,1]] for d in range(1, n) if n % d == 0):
                print("  p=%d: order-%d element in M_2(F_p) with trace t=%d (det=1)" % (p, n, t))
                break

print()
print("=== 6. Kreiss beta(K) spot-check vs verify.py claims (exact Fraction) ===")
def beta(K):
    # beta = 1 - 1/(K+sqrt(K^2-1))^2 ; use Fraction where possible via d = sqrt(1-K^-2)
    # exact for K = 5/4: K^2-1 = 9/16, sqrt = 3/4, D = 5/4+3/4 = 2, beta = 1 - 1/4 = 3/4
    return None
K = Fraction(5, 4)
D = K + Fraction(3, 4)  # sqrt(K^2-1) = 3/4 exactly
b = 1 - 1/(D*D)
print("K=5/4: D =", D, "beta = 1 - 1/D^2 =", b, "= 2d/(1+d) with d=3/5:", 2*Fraction(3,5)/(1+Fraction(3,5)))
# large-K asymptotic: 1-beta ~ 1/(4K^2)
for Kf in (10.0, 100.0):
    import math
    Df = Kf + math.sqrt(Kf*Kf - 1)
    bf = 1 - 1/(Df*Df)
    print("K=%g: 1-beta = %.10f, 1/(4K^2) = %.10f, ratio = %.6f" % (Kf, 1-bf, 1/(4*Kf*Kf), (1-bf)*4*Kf*Kf))
# near K=1: beta(1+h) ~ 2 sqrt(2h)
for h in (1e-2, 1e-4):
    Kf = 1 + h
    Df = Kf + math.sqrt(Kf*Kf - 1)
    bf = 1 - 1/(Df*Df)
    print("h=%g: beta = %.8f, 2*sqrt(2h) = %.8f, ratio = %.6f" % (h, bf, 2*math.sqrt(2*h), bf/(2*math.sqrt(2*h))))
# exact weighted-shift Kreiss constant: K(S) = (2-b)/(2 sqrt(1-b)); invert: b = 1 - D^-2
import math
for bf_ in (0.25, 0.5, 0.75):
    Ks = (2 - bf_)/(2*math.sqrt(1 - bf_))
    D = Ks + math.sqrt(Ks*Ks - 1)
    print("b=%.2f: K(S)=(2-b)/(2sqrt(1-b))=%.6f, check 1-D^-2 = %.6f (should equal b)" % (bf_, Ks, 1 - 1/(D*D)))
print("q_crit = 2 D^2: for K=5/4, D=2, q_crit =", 2*4)
