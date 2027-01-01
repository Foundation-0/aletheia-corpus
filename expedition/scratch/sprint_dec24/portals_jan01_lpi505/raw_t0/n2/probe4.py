#!/usr/bin/env python3
"""probe4: Gaussian-integer NTT in Z[i]/(p) + CRT (Buckmaster residue_product collision), fixed."""
from fractions import Fraction

print("=== E3. NTT over Gaussian integers Z[i]/(p), componentwise Gaussian arithmetic + CRT ===")
def gadd(x, y, p): return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)
def gmul(x, y, p): return ((x[0]*y[0]-x[1]*y[1]) % p, (x[0]*y[1]+x[1]*y[0]) % p)
def gpow(x, e, p):
    r = (1, 0)
    while e:
        if e & 1: r = gmul(r, x, p)
        x = gmul(x, x, p); e >>= 1
    return r
def gntt(a, w, p):
    """a: list of Gaussian pairs; w: primitive n-th root as Gaussian pair mod p"""
    n = len(a)
    out = []
    for k in range(n):
        acc = (0, 0)
        for j in range(n):
            acc = gadd(acc, gmul(a[j], gpow(w, (j*k) % n, p), p), p)
        out.append(acc)
    return out
def crt(rs, ms):
    M = 1
    for m in ms: M *= m
    x = 0
    for r, m in zip(rs, ms):
        Mi = M // m
        x = (x + r * Mi * pow(Mi, -1, m)) % M
    return x, M

n = 4
x = [(3, 1), (-2, 5), (7, -4), (0, 2)]   # Gaussian integer input
# exact DFT over Q(i) with w = -i
W = [(1,0),(0,-1),(-1,0),(0,1)]
X = []
for k in range(n):
    acc = (0, 0)
    for j in range(n):
        p_ = W[(j*k) % n]
        acc = (acc[0] + x[j][0]*p_[0] - x[j][1]*p_[1], acc[1] + x[j][0]*p_[1] + x[j][1]*p_[0])
    X.append(acc)
print("exact DFT_4 over Z[i] (w=-i):", X)

primes = [5, 13, 17, 29]  # all p == 1 mod 4 -> i exists mod p; Z[i]/(p) ~ F_p x F_p
resA, resB = [], []
for p in primes:
    i_mod = next(t for t in range(p) if t*t % p == p-1)
    w = (0, p - 1)  # w = -i as Gaussian pair (0,-1) mod p
    assert gpow(w, 4, p) == (1, 0) and gpow(w, 2, p) == (p-1, 0)
    Xp = gntt([(a % p, b % p) for (a, b) in x], w, p)
    resA.append([c[0] for c in Xp]); resB.append([c[1] for c in Xp])
    print("p=%2d: i_mod=%2d, w=(0,%2d)=-i; NTT mod p:" % (p, i_mod, w[1]), Xp)
M = 1
for p in primes: M *= p
print("RNS product M =", M)
ok = True
for k in range(n):
    A, _ = crt([resA[i][k] for i in range(len(primes))], primes)
    B, _ = crt([resB[i][k] for i in range(len(primes))], primes)
    A = A - M if A > M//2 else A
    B = B - M if B > M//2 else B
    match = (A, B) == X[k]
    ok = ok and match
    print("  k=%d: CRT Gaussian=(%d,%d) exact=%s match=%s" % (k, A, B, X[k], match))
print("Gaussian-NTT(Z[i]/(p)) + CRT == exact DFT over Z[i]:", ok)
print()
print("Note: p==3 mod 4 gives Z[i]/(p) = F_{p^2} (field); p==1 mod 4 gives F_p x F_p (split).")
for p in (7, 11, 19, 23):
    i_mod = next((t for t in range(p) if t*t % p == p-1), None)
    print("  p=%d (p mod 4 = %d): i mod p exists: %s -> Z[i]/(p) is %s" % (
        p, p % 4, i_mod, "F_{p^2} (inert)" if i_mod is None else "F_p x F_p (split)"))
