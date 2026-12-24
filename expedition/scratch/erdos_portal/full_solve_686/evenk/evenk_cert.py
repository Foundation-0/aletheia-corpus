#!/usr/bin/env python3
"""Certificate generator (implementation A) for: N=t^2 is NOT k-representable, k=2h even,
outside a finite range of n.  Exact rational arithmetic only (fractions.Fraction), no floats.

Notation: F_k(a)=(a+1)...(a+k).  X=2m+k+1, Y=2n+k+1 (odd).  2^k F_k(a)=H(X)=prod_{j odd<k}(X^2-j^2).
Equation F_k(m)=t^2 F_k(n)  <=>  H(X)=t^2 H(Y).   m>=n+k <=> X>=Y+2k.
G = polynomial part of sqrt(H) (monic, deg h), R = G^2-H (deg e<=h-1, R!=0), D*G(odd)∈Z.
Certified (Taylor-shift nonnegativity at a point Y0 => positivity for all real Y>=Y0):
  A1  D*G(Z)>0                      A2  sigma*R(Z)>0  (sigma=sign lead(R))
  A3  (sigma<0 only) H(Z)+100R(Z)>0  A4  199^2 H(Z) - (100 t D)^2 R(Z)^2 > 0
  B0  beta^2 Z^2-(k-1)^2>0          B1  (beta^2 Z^2-(k-1)^2)^h - t^2 Z^{2h} > 0
  B2  t^2|r_e|Z^e - t^2 sum_{i<e}|r_i|Z^i - sum_i |r_i| beta^i Z^i > 0
Consequence (see PROOF.md, Theorem C): no solution with Y>=Y0, so only n <= n_high need search.
"""
import sys, json
from fractions import Fraction as Fr
from math import comb, lcm

def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r

def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def peval(a, x):
    s = Fr(0)
    for c in reversed(a):
        s = s * x + c
    return s

def taylor_shift(a, s):
    r = [Fr(0)] * len(a)
    for i, c in enumerate(a):
        if c:
            for j in range(i + 1):
                r[j] += c * comb(i, j) * Fr(s) ** (i - j)
    return r

def shift_ok(P, y):
    s = taylor_shift(P, y)
    return all(c >= 0 for c in s) and s[0] > 0

def min_cert_point(P, start):
    """Smallest integer y>=start with shift_ok(P,y) (property is monotone in y)."""
    if shift_ok(P, start):
        return start
    lo, hi = start, max(2 * start, 2)
    while not shift_ok(P, hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if shift_ok(P, mid):
            hi = mid
        else:
            lo = mid
    return hi

def setup(k):
    if k % 2 or k < 2:
        raise ValueError("k must be even >= 2")
    h = k // 2
    H = [Fr(1)]
    A = [Fr(1)]
    for j in range(1, k, 2):
        H = pmul(H, [Fr(-j * j), Fr(0), Fr(1)])
        A = pmul(A, [Fr(1), Fr(-j * j)])
    M = h // 2 + 1
    a = [Fr(1)]
    for i in range(1, M):
        s = sum((a[l] * a[i - l] for l in range(1, i)), Fr(0))
        Ai = A[i] if i < len(A) else Fr(0)
        a.append((Ai - s) / 2)
    G = [Fr(0)] * (h + 1)
    for i in range(M):
        G[h - 2 * i] = a[i]
    R = trim(padd(pmul(G, G), [-c for c in H]))
    vals = [peval(G, 2 * w + 1) for w in range(h + 1)]
    D, cur = 1, vals
    for _ in range(h + 1):
        D = lcm(D, cur[0].denominator)
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    return h, H, G, R, D

def choose_beta(t, h, e, S=10**6):
    # smallest p/S with (p/S)^(2h) > t^2 ; binary search
    lo, hi = 0, S * (t + 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Fr(mid, S) ** (2 * h) > t * t:
            hi = mid
        else:
            lo = mid
    beta = Fr(hi, S)
    if not (beta ** (2 * h) > t * t and (e == 0 or beta ** e < t * t)):
        raise RuntimeError("beta selection failed")
    return beta

def certificate(k, t):
    h, H, G, R, D = setup(k)
    e = len(R) - 1
    if R == [0]:
        raise RuntimeError("R==0 impossible")
    sigma = 1 if R[-1] > 0 else -1
    certs = {}
    certs["A1"] = [D * c for c in G]
    certs["A2"] = [sigma * c for c in R] if e > 0 else None
    certs["A3"] = padd(H, [100 * c for c in R]) if sigma < 0 else None
    certs["A4"] = trim(padd([199 ** 2 * c for c in H], [-(100 * t * D) ** 2 * c for c in pmul(R, R)]))
    beta = choose_beta(t, h, e)
    certs["B0"] = [Fr(-(k - 1) ** 2), Fr(0), beta ** 2]
    b = [Fr(1)]
    for _ in range(h):
        b = pmul(b, [Fr(-(k - 1) ** 2), Fr(0), beta ** 2])
    certs["B1"] = trim(padd(b, [Fr(0)] * (2 * h) + [Fr(-t * t)]))
    rho = [abs(c) for c in R]
    certs["B2"] = [-t * t * rho[i] - rho[i] * beta ** i for i in range(e)] + [t * t * rho[e] - rho[e] * beta ** e]
    pts = {}
    for name, P in certs.items():
        if P is None:
            continue
        pts[name] = min_cert_point(P, k + 1)
    Y0 = max(list(pts.values()) + [k + 1])
    if Y0 % 2 == 0:
        Y0 += 1
    # search all n with Y=2n+k+1 < Y0
    n_high = (Y0 - k - 1) // 2 - 1 if Y0 > k + 1 else -1
    # lower bound: need (n+2k)^k <= t^2 (n+k)^k
    n_low = 0
    while (n_low + 2 * k) ** k > t * t * (n_low + k) ** k:
        n_low += 1
    enc = lambda P: [str(c) for c in P]
    return {
        "k": k, "t": t, "N": t * t, "h": h, "D": D, "degR": e, "sigma": sigma,
        "beta": str(beta), "G": enc(G), "R": enc(R),
        "cert_points": pts, "Y0": Y0, "n_low": n_low, "n_high": n_high,
    }

if __name__ == "__main__":
    t = int(sys.argv[1])
    ks = [int(x) for x in sys.argv[2].split(",")]
    out = []
    for k in ks:
        c = certificate(k, t)
        out.append(c)
        print(json.dumps({x: c[x] for x in ("k", "N", "D", "degR", "sigma", "beta", "cert_points", "Y0", "n_low", "n_high")}), flush=True)
    if len(sys.argv) > 3:
        json.dump(out, open(sys.argv[3], "w"), indent=1)
