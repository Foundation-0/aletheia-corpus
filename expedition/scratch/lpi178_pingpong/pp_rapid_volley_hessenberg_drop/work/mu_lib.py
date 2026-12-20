#!/usr/bin/env python3
"""Exact mu(n,2,3) threshold decision, independent brute cross-check, 0 floats."""
from math import gcd

def cnorm(x,n):
    r=x%n
    return r if r<=n-r else n-r

def has_mu_ge_r2(n, t, trace=False):
    """Exact decision: exists primitive c in (Z/n)^3 with min_{j!=0} max_i cnorm(j c_i,n) >= t."""
    half = n//2
    # handle t-1 possibly >= n? cap
    if t <= 1:
        return (1,1,1) if n>1 else None
    if t > half:
        return None
    span = min(t-1, n-1)  # bits for j=1..span (unit-coordinate case uses t-1)
    all_mask = (1 << (t-1)) - 1
    cover = [0]*(half+1)
    for a in range(0, half+1):
        m = 0
        for j in range(1, t):
            if cnorm(j*a, n) >= t:
                m |= 1 << (j-1)
        cover[a] = m
    # unit coordinate normalized to 1; other coords a<=b in 0..half
    for a in range(0, half+1):
        need = all_mask ^ cover[a]
        if need == 0:
            return (1, a, 0)
        for b in range(a, half+1):
            if (cover[b] & need) == need:
                return (1, a, b)
    # No unit coordinate case: all coordinates non-units (gcd >1) or zero.
    # Enumerate divisor g as first coordinate (g|n, 2<=g<=n; g=n means coordinate 0)
    divs = [d for d in range(2, n+1) if n % d == 0]
    non_units = [x for x in range(0, half+1) if gcd(x, n) > 1 or x == 0]
    for g in divs:
        # j (up to half) where coordinate g is bad: cnorm(j*g,n) < t
        bad_j = [j for j in range(1, half+1) if cnorm(j*g, n) < t]
        k = len(bad_j)
        if k == 0:
            # g alone covers all j in 1..half; need primitive triple with g non-unit? g could n
            # pick two coordinates coprime jointly
            # test pairs for primitiveness
            for x1 in non_units:
                for x2 in non_units:
                    if gcd(gcd(g, x1), gcd(x2, n)) == 1:
                        return (g, x1, x2)
            continue
        full = (1 << k) - 1
        # group non_units by (mask, gcd class), keeping one representative
        by_mask = {}
        for x in non_units:
            m = 0
            for idx_j, j in enumerate(bad_j):
                if cnorm(j*x, n) >= t:
                    m |= 1 << idx_j
            gx = gcd(x, n)
            d = by_mask.setdefault(m, {})
            if gx not in d:
                d[gx] = x
        items = [(m, list(gdict.values())) for m, gdict in by_mask.items()]
        for i, (m1, xs1) in enumerate(items):
            need = full ^ m1
            for m2, xs2 in items[i:]:
                if (m2 & need) == need:
                    for x1 in xs1:
                        for x2 in xs2:
                            if gcd(gcd(g, x1), gcd(x2, n)) == 1:
                                return (g, x1, x2)
                elif need == 0:
                    continue
    return None

def direct_min_norm(c, n):
    best = n
    for j in range(1, n):
        v = max(cnorm(j*x, n) for x in c)
        if v < best:
            best = v
            if best <= 1: break
    return best

def brute_mu(n):
    half = n//2
    best = 0; bc = None
    for a in range(0, half+1):
        for b in range(a, half+1):
            for c in range(b, half+1):
                if gcd(gcd(a,b), gcd(c,n)) != 1:
                    continue
                mn = direct_min_norm((a,b,c), n)
                if mn > best:
                    best = mn; bc = (a,b,c)
    return best, bc

def exact_mu_r2(n, start_t=None):
    if start_t is None:
        start_t = n//2
    t = min(start_t, n//2)
    while t >= 1:
        w = has_mu_ge_r2(n, t)
        if w is not None:
            return t, w
        t -= 1
    return 0, None
