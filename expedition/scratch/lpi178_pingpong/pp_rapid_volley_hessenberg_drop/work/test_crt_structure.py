#!/usr/bin/env python3
"""Test CRT product structure for mu(d1*d2) vs mu(d1), mu(d2)."""
from math import gcd

def cnorm(x, n):
    r = x % n
    return r if r <= n - r else n - r

def min_norm_of_generator(c, n):
    best = n
    for j in range(1, n):
        nrm = max(cnorm(j * c[i], n) for i in range(len(c)))
        if nrm < best:
            best = nrm
    return best

def exact_mu_brute(n, max_coord=20):
    best = 0
    best_c = None
    half = n // 2
    for a in range(1, min(half + 1, max_coord)):
        for b in range(1, min(half + 1, max_coord)):
            for c in range(1, min(half + 1, max_coord)):
                if gcd(gcd(a, b), gcd(c, n)) != 1:
                    continue
                mn = min_norm_of_generator((a, b, c), n)
                if mn > best:
                    best = mn
                    best_c = (a, b, c)
    return best, best_c

print("=== CRT structure: mu(d1*d2) vs mu(d1), mu(d2) ===")
print()

for m in range(2, 10):
    n = m**3 + 1
    d1, d2 = m+1, m*m-m+1
    g = gcd(d1, d2)
    
    mu_n, c_n = exact_mu_brute(n, max_coord=12)
    mu_d1, c_d1 = exact_mu_brute(d1, max_coord=8)
    mu_d2, c_d2 = exact_mu_brute(d2, max_coord=12)
    
    print(f"m={m}: n={n}={d1}*{d2} (gcd={g})")
    print(f"  mu(n)={mu_n} (gen={c_n})")
    print(f"  mu(d1)={mu_d1} (gen={c_d1}), mu(d2)={mu_d2} (gen={c_d2})")
    print(f"  (n/d1)*mu(d1)={(n//d1)*mu_d1}, (n/d2)*mu(d2)={(n//d2)*mu_d2}")
    print(f"  mu(d1)*mu(d2)={mu_d1*mu_d2}")
    
    # Check if mu(n) <= mu(d1) * something + mu(d2) * something
    # CRT idea: a generator mod n projects to generators mod d1 and mod d2
    # The min-norm mod n is at most min over j of max(cnorm mod d1, cnorm mod d2 scaled)
    print()

print("=== Gap analysis: m^2 - mu(m^3+1) ===")
print()
# Use reference values
ref_mu = {2:3, 3:8, 4:14, 5:23, 6:32, 7:47, 8:61, 9:78, 10:97, 11:117, 12:139, 13:166, 14:189, 15:219}
for m in range(2, 16):
    n = m**3 + 1
    mu = ref_mu[m]
    gap = m*m - mu
    d1, d2 = m+1, m*m-m+1
    g = gcd(d1, d2)
    # Factor n
    factors = []
    t = n
    d = 2
    while d * d <= t:
        while t % d == 0:
            factors.append(d)
            t //= d
        d += 1
    if t > 1:
        factors.append(t)
    print(f"m={m:2d}: n={n:5d}={d1}*{d2} (gcd={g}), mu={mu:3d}, gap={gap:2d}, factors={factors}")
