#!/usr/bin/env python3
"""Test divisor ceiling claims for mu(m^3+1, 2, 3) < m^2 attack."""
from math import gcd
from itertools import product

def cnorm(x, n):
    r = x % n
    return r if r <= n - r else n - r

def has_witness_r2(n, t):
    """Check if there exists (a,b,c) with all j in {1..t-1} having max cnorm >= t.
    Returns witness tuple or None."""
    half = n // 2
    # Precompute cover masks: for each a, which j in {1..t-1} have cnorm(j*a,n) >= t
    cover = {}
    for a in range(1, half + 1):
        mask = 0
        for j in range(1, t):
            if cnorm(j * a, n) >= t:
                mask |= 1 << (j - 1)
        cover[a] = mask
    
    all_mask = (1 << (t - 1)) - 1
    
    # Try triples (1, a, b) — first coordinate fixed to 1 (unit)
    for a in range(1, half + 1):
        need = all_mask & ~cover[a]
        if need == 0:
            return (1, a, a)
        for b in range(a, half + 1):
            if (cover[b] & need) == need:
                return (1, a, b)
    
    # Try non-unit first coordinate
    for g in range(2, half + 1):
        if gcd(g, n) == 1:
            continue
        if n % g != 0:
            continue
        # g is a proper divisor; try (g, a, b)
        cg = 0
        for j in range(1, t):
            if cnorm(j * g, n) >= t:
                cg |= 1 << (j - 1)
        need = all_mask & ~cg
        if need == 0:
            return (g, g, g)
        for a in range(1, half + 1):
            if (cover[a] & need) == need:
                return (g, a, a)
            for b in range(a, half + 1):
                if (cover[a] | cover[b]) & need == need:
                    return (g, a, b)
    return None

def exact_mu_r2(n, max_t=None):
    """Find the largest t for which a witness exists."""
    if max_t is None:
        max_t = n // 2
    for t in range(max_t, 0, -1):
        w = has_witness_r2(n, t)
        if w is not None:
            return t, w
    return 0, None

print("=== Testing mu(n,2,3) for small n ===")
print()

# First, verify known values
print("Known values from REPORT_PEELING.md:")
known = {9:3, 28:8, 65:14, 126:23, 217:32, 344:47, 513:61, 730:78, 1001:97, 1332:117, 1729:139, 2198:166, 2745:189, 3376:219}
for m in range(2, 16):
    n = m**3 + 1
    mu, w = exact_mu_r2(n, m*m)
    status = "OK" if mu == known[n] else f"MISMATCH (expected {known[n]})"
    print(f"  m={m:2d} n={n:5d} mu={mu:3d} m^2={m*m:3d} gap={m*m-mu:2d} witness={w} {status}")

print()
print("=== Testing Claim B: mu(m^2-m+1, 2, 3) <= m-1 ===")
print("(If true, divisor ceiling with d=m^2-m+1 gives mu(m^3+1) <= (m+1)(m-1) = m^2-1 < m^2)")
print()
for m in range(2, 16):
    d = m*m - m + 1
    mu_d, w_d = exact_mu_r2(d, d//2)
    bound = m - 1
    ok = "PASS" if mu_d <= bound else "FAIL"
    print(f"  m={m:2d} d=m^2-m+1={d:5d} mu(d)={mu_d:3d} bound=m-1={bound:3d} {ok}")

print()
print("=== Testing Claim A: mu(m+1, 2, 3) small ===")
for m in range(2, 16):
    d = m + 1
    mu_d, w_d = exact_mu_r2(d, d//2)
    # For divisor ceiling with d=m+1: need (m^2-m+1)*mu(m+1) < m^2
    # i.e., mu(m+1) < m^2/(m^2-m+1)
    threshold = (m*m - 1) // (m*m - m + 1)  # floor of (m^2-1)/(m^2-m+1)
    ok = "PASS" if mu_d <= threshold else "FAIL"
    print(f"  m={m:2d} d=m+1={d:3d} mu(d)={mu_d:3d} threshold={threshold:3d} {ok}")

print()
print("=== Divisor ceiling verification ===")
print("mu(n) <= (n/d) * mu(d) for d|n:")
for m in range(2, 10):
    n = m**3 + 1
    mu_n, _ = exact_mu_r2(n, m*m)
    for d in [m+1, m*m-m+1]:
        if n % d == 0:
            mu_d, _ = exact_mu_r2(d, d//2)
            ceiling = (n // d) * mu_d
            ok = "PASS" if mu_n <= ceiling else "FAIL"
            print(f"  m={m} n={n} d={d} mu(n)={mu_n} (n/d)*mu(d)={ceiling} {ok}")

print()
print("=== CRT / gcd structure ===")
for m in range(2, 16):
    d1, d2 = m+1, m*m-m+1
    g = gcd(d1, d2)
    print(f"  m={m:2d} d1={d1:3d} d2={d2:5d} gcd={g} n={d1*d2:5d}")
