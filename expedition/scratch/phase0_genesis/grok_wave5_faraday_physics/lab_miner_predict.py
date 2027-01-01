#!/usr/bin/env python3
"""Exact checks: cyclotomic cycle product vs mix reduced det; kink time law.
Holdout sizes are computed after the prediction is printed."""

from __future__ import annotations

import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(msg)


def poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return poly_trim(out)


def poly_sub(a, b):
    return poly_add(a, [-x for x in b])


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y:
                out[i + j] += x * y
    return poly_trim(out)


def poly_mod(a, mod):
    a = poly_trim(a[:])
    mod = poly_trim(mod[:])
    if mod == [0]:
        raise SystemExit("zero mod")
    inv = mod[-1]
    check(abs(inv) == 1, "mod not monic unit")
    lead = inv
    while len(a) >= len(mod):
        coef = a[-1] // lead
        if a[-1] % lead != 0:
            raise SystemExit(f"nonexact {a[-1]} / {lead}")
        shift = len(a) - len(mod)
        for i, c in enumerate(mod):
            a[shift + i] -= coef * c
        poly_trim(a)
    return a


def poly_pow_mod(base, exp, mod):
    result = [1]
    b = poly_mod(base, mod)
    e = exp
    while e:
        if e & 1:
            result = poly_mod(poly_mul(result, b), mod)
        b = poly_mod(poly_mul(b, b), mod)
        e >>= 1
    return result


def mobius(n):
    if n == 1:
        return 1
    m = 1
    p = 2
    x = n
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            m = -m
        p += 1 if p == 2 else 2
    if x > 1:
        m = -m
    return m


def cyclotomic(n):
    # Phi_n(x) = prod_{d|n} (x^{n/d} - 1)^{mu(d)}
    # Build via integer formula: Phi_n = prod_{d|n} (x^d - 1)^{mu(n/d)}
    acc = [1]
    d = 1
    while d * d <= n:
        if n % d == 0:
            for div in {d, n // d}:
                pass
        d += 1
    divs = [d for d in range(1, n + 1) if n % d == 0]
    # Use successive multiplication of (x^d - 1)^{mu(n/d)}
    # Start from 1. Negative exponents mean we must divide.
    # Safer: compute prod_{d|n} (x^{n/d}-1)^{mu(d)} by splitting num and den.
    num = [1]
    den = [1]
    for d in divs:
        mu = mobius(d)
        factor = [-1] + [0] * (n // d - 1) + [1]  # x^{n/d} - 1
        if mu > 0:
            for _ in range(mu):
                num = poly_mul(num, factor)
        elif mu < 0:
            for _ in range(-mu):
                den = poly_mul(den, factor)
    # exact division num / den
    q = poly_divmod(num, den)
    return q


def poly_divmod(a, b):
    a = poly_trim(a[:])
    b = poly_trim(b[:])
    if b == [1] or (len(b) == 1 and b[0] == 1):
        return a
    check(b[-1] == 1 or b[-1] == -1, "divisor lead")
    out = [0] * max(1, len(a) - len(b) + 1)
    lead = b[-1]
    while len(a) >= len(b) and a != [0]:
        coef = a[-1] // lead
        check(a[-1] % lead == 0, "divmod")
        shift = len(a) - len(b)
        out[shift] = coef
        for i, c in enumerate(b):
            a[shift + i] -= coef * c
        poly_trim(a)
        if len(a) == 0:
            a = [0]
    check(a == [0] or a == [], f"remainder {a}")
    return poly_trim(out)


def bareiss_det(A):
    n = len(A)
    if n == 0:
        return 1
    M = [row[:] for row in A]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pivv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[i][j] * pivv - M[i][k] * M[k][j]
                if num % prev != 0:
                    raise SystemExit("bareiss")
                M[i][j] = num // prev
            M[i][k] = 0
        prev = pivv
    return sign * M[-1][-1]


def mix_reduced_det(n):
    # top-left (n-1) block of (Lu)_i = u_i - u_{2i} + u_{i+1} - u_{i-1}
    m = n - 1
    A = [[0] * m for _ in range(m)]
    for i in range(m):
        # contributions into columns < n-1
        def add(col, val):
            col %= n
            if col < m:
                A[i][col] += val
            # if col == n-1, that basis vector is not in the reduced matrix
        add(i, 1)
        add(2 * i, -1)
        add(i + 1, 1)
        add(i - 1, -1)
    return bareiss_det(A)


def doubling_cycles(n):
    seen = [False] * n
    cycles = []
    for s in range(n):
        if seen[s]:
            continue
        cyc = []
        x = s
        while not seen[x]:
            seen[x] = True
            cyc.append(x)
            x = (2 * x) % n
        cycles.append(cyc)
    return cycles


def cycle_product(n):
    """Product over nonzero doubling cycles of (prod_{k in C} (1+ζ^k-ζ^{-k}) - 1) in Z[ζ]."""
    phi = cyclotomic(n)
    acc = [1]
    for cyc in doubling_cycles(n):
        if cyc == [0]:
            continue
        block = [1]
        for k in cyc:
            # 1 + ζ^k - ζ^{-k}
            elem = [0] * (len(phi))  # will be reduced anyway
            # build as polynomial 1 + x^k - x^{(-k) mod n}, then reduce mod Phi
            raw = [0] * n
            raw[0] += 1
            raw[k % n] += 1
            raw[(-k) % n] -= 1
            elem = poly_mod(raw, phi)
            block = poly_mod(poly_mul(block, elem), phi)
        block = poly_sub(block, [1])
        acc = poly_mod(poly_mul(acc, block), phi)
    return poly_trim(acc), phi


def as_integer(poly):
    p = poly_trim(poly)
    if len(p) == 1:
        return p[0]
    if p == [0]:
        return 0
    return None


def kink_step(a, b):
    return b, abs(2 * a - b)


def v2(x):
    x = abs(x)
    if x == 0:
        return 10**9
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


def kink_check(box, cap, grow):
    bad_mass = []
    bad_time = []
    kinds = {"condense": 0, "escape": 0, "cycle": 0, "unknown": 0}
    for a0 in range(box + 1):
        for b0 in range(box + 1):
            a, b = a0, b0
            seen = {}
            fate = None
            mass = None
            steps = None
            for t in range(cap):
                if a == b:
                    fate, mass, steps = "condense", a, t
                    break
                if max(a, b) > grow:
                    fate = "escape"
                    break
                if (a, b) in seen:
                    fate = "cycle"
                    break
                seen[(a, b)] = t
                a, b = kink_step(a, b)
            if fate is None:
                fate = "unknown"
            kinds[fate] += 1
            if fate != "condense":
                continue
            g = math.gcd(a0, b0)
            if g == 0:
                if mass != 0:
                    bad_mass.append((a0, b0, mass))
                continue
            q = mass // g
            if mass % g != 0 or q < 0 or (q & (q - 1)) != 0:
                bad_mass.append((a0, b0, mass, g))
            pred_steps = v2(mass) - v2(g) + 1
            if steps != pred_steps:
                bad_time.append((a0, b0, steps, pred_steps, mass, g))
    return kinds, bad_mass, bad_time


def main():
    print("=== cyclotomic product vs reduced det, training odd n<=29 ===", flush=True)
    train = [n for n in range(1, 31) if n % 2 == 1]
    for n in train:
        prod, phi = cycle_product(n)
        integer = as_integer(prod)
        rd = mix_reduced_det(n)
        print(f"n={n:3} prod={integer} rd={rd} match={integer == rd} deg_phi={len(phi)-1}", flush=True)
        if integer is None:
            print("  non-integer poly", prod[:8], "len", len(prod), flush=True)

    print("=== HOLDOUT prediction before det: n=49,51 ===", flush=True)
    preds = {}
    for n in (49, 51):
        prod, phi = cycle_product(n)
        integer = as_integer(prod)
        preds[n] = integer
        print(f"PREDICT n={n} torsion={integer} phi_deg={len(phi)-1}", flush=True)
    for n in (49, 51):
        rd = mix_reduced_det(n)
        print(f"HOLDOUT n={n} rd={rd} pred={preds[n]} match={rd == preds[n]}", flush=True)

    print("=== KINK training box 18 ===", flush=True)
    kinds, bad_m, bad_t = kink_check(18, 80, 10**6)
    print(f"kinds={kinds} mass_bad={len(bad_m)} time_bad={len(bad_t)}", flush=True)
    print(" time sample", bad_t[:8], flush=True)
    print("=== KINK HOLDOUT box 40 (unseen) ===", flush=True)
    kinds, bad_m, bad_t = kink_check(40, 120, 10**7)
    print(f"kinds={kinds} mass_bad={len(bad_m)} time_bad={len(bad_t)}", flush=True)
    print(" time sample", bad_t[:12], flush=True)


if __name__ == "__main__":
    main()
