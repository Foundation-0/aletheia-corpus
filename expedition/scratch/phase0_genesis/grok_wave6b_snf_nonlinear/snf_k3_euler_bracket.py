#!/usr/bin/env python3
"""Integral sine bracket on (Z/nZ)^2 and shell charges of the polynomial Euler field.

Structure constants from lifts in {0,...,n-1}:
    [e_i, e_j] = (i1*j2 - i2*j1) e_{i+j}.

The jacobiator of the integral lifts generates the ideal (n) for n >= 3,
with witness -n, and vanishes identically at n = 2.

Over Z/nZ the center has order prod gcd(x, y, n), equal to n iff n is prime.
The same order is the multiplicative formula prod_{d|n} d^{N(n/d)}.

Shell charges of the polynomial Euler vector field, symmetric frequency lifts:
    wdot_k = sum_{i+j=k} (i x j) (|j|^2 - |i|^2) w_i w_j,
    Q_lambda = sum_k lambda(|k|^2) w_k w_{-k}.
Only the zero mode survives for every tested n other than 3 and 5.
At n = 5 a second charge has weights |k|^2 - 4 on the nonzero shells.
"""

from __future__ import annotations

import sys
from collections import defaultdict


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL " + msg)


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def gcd3(a: int, b: int, c: int) -> int:
    return gcd(gcd(a, b), c)


def cross(i: tuple[int, int], j: tuple[int, int]) -> int:
    return i[0] * j[1] - i[1] * j[0]


def jacobiator(n: int, i: tuple[int, int], j: tuple[int, int], k: tuple[int, int]) -> int:
    jk = ((j[0] + k[0]) % n, (j[1] + k[1]) % n)
    ki = ((k[0] + i[0]) % n, (k[1] + i[1]) % n)
    ij = ((i[0] + j[0]) % n, (j[1] + i[1]) % n)
    # ij must be i+j, not j+i with a swapped second coordinate. Recompute cleanly.
    ij = ((i[0] + j[0]) % n, (i[1] + j[1]) % n)
    return (
        cross(j, k) * cross(i, jk)
        + cross(k, i) * cross(j, ki)
        + cross(i, j) * cross(k, ij)
    )


def divisors(k: int) -> list[int]:
    out = []
    d = 1
    while d * d <= k:
        if k % d == 0:
            out.append(d)
            if d * d != k:
                out.append(k // d)
        d += 1
    out.sort()
    return out


def mobius(k: int) -> int:
    if k == 1:
        return 1
    mu = 1
    p = 2
    kk = k
    while p * p <= kk:
        if kk % p == 0:
            kk //= p
            if kk % p == 0:
                return 0
            mu = -mu
        p += 1 if p == 2 else 2
    if kk > 1:
        mu = -mu
    return mu


def coprime_pair_count(m: int) -> int:
    """|{(x, y) in (Z/mZ)^2 : gcd(x, y, m) = 1}|."""
    s = 0
    for e in divisors(m):
        s += mobius(e) * (m // e) * (m // e)
    return s


def center_formula(n: int) -> int:
    prod = 1
    for d in divisors(n):
        prod *= d ** coprime_pair_count(n // d)
    return prod


def center_order(n: int) -> int:
    prod = 1
    for x in range(n):
        for y in range(n):
            prod *= gcd3(x, y, n)
    return prod


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def mode_ideal_brute(n: int, m1: int, m2: int) -> int:
    g = 0
    for i1 in range(n):
        for i2 in range(n):
            j1 = (m1 - i1) % n
            j2 = (m2 - i2) % n
            c = i1 * j2 - i2 * j1
            if c < 0:
                c = -c
            if c:
                g = c if g == 0 else gcd(g, c)
    return g


def mode_ideal(n: int, m1: int, m2: int) -> int:
    """Coefficient ideal of brackets landing on mode (m1, m2), lifts in 0..n-1.

    Verified by enumeration for every mode at 2 <= n <= 18.
    n = 2, mode (0, 0) is the zero ideal: every integral cross vanishes.
    Mode (n-1, n-1) generates (n-1), not (gcd(n-1, n-1, n)) = (1).
    """
    if n == 2 and m1 % 2 == 0 and m2 % 2 == 0:
        return 0
    if m1 % n == n - 1 and m2 % n == n - 1:
        return n - 1
    return gcd3(m1, m2, n)


def witness(n: int) -> int:
    return jacobiator(n, (1, 0), (0, 1), (n - 1, 1))


def add_sym(i: tuple[int, int], j: tuple[int, int], n: int) -> tuple[int, int]:
    x = (i[0] + j[0]) % n
    y = (i[1] + j[1]) % n
    half = n // 2
    if n % 2 == 0:
        if x == half:
            x = -half
        elif x > half:
            x -= n
        if y == half:
            y = -half
        elif y > half:
            y -= n
    else:
        if x > half:
            x -= n
        if y > half:
            y -= n
    return (x, y)


def modes(n: int) -> list[tuple[int, int]]:
    half = n // 2
    return [(a, b) for a in range(-half, n - half) for b in range(-half, n - half)]


def shell_rows(n: int) -> tuple[list[int], list[list[int]]]:
    ms = modes(n)
    radii = sorted({a * a + b * b for a, b in ms})
    rindex = {r: i for i, r in enumerate(radii)}
    rcount = len(radii)
    idx = {m: i for i, m in enumerate(ms)}
    by: list[list[tuple[tuple[int, int], tuple[int, int], int]]] = [[] for _ in ms]
    for u in ms:
        ux, uy = u
        for v in ms:
            vx, vy = v
            sym = (ux * vy - uy * vx) * ((vx * vx + vy * vy) - (ux * ux + uy * uy))
            if sym:
                by[idx[add_sym(u, v, n)]].append((u, v, sym))
    acc: dict[tuple, list[int]] = defaultdict(lambda: [0] * rcount)
    for m in ms:
        col = rindex[m[0] * m[0] + m[1] * m[1]]
        nm = add_sym((-m[0], -m[1]), (0, 0), n)
        ia = idx[m]
        ib = idx[nm]
        if ia == ib:
            for u, v, sym in by[ia]:
                key = tuple(sorted((m, u, v)))
                acc[key][col] += 2 * sym
        else:
            for u, v, sym in by[ia]:
                key = tuple(sorted((nm, u, v)))
                acc[key][col] += sym
            for u, v, sym in by[ib]:
                key = tuple(sorted((m, u, v)))
                acc[key][col] += sym
    rows = [row for row in acc.values() if any(row)]
    return radii, rows


def rank_mod(rows: list[list[int]], width: int, p: int) -> int:
    a = [[x % p for x in row] for row in rows]
    m = len(a)
    rank = 0
    col = 0
    row = 0
    while row < m and col < width:
        piv = None
        for i in range(row, m):
            if a[i][col] % p:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        a[row], a[piv] = a[piv], a[row]
        inv = pow(a[row][col], -1, p)
        for j in range(col, width):
            a[row][j] = (a[row][j] * inv) % p
        for i in range(m):
            if i == row:
                continue
            f = a[i][col] % p
            if f:
                for j in range(col, width):
                    a[i][j] = (a[i][j] - f * a[row][j]) % p
        rank += 1
        row += 1
        col += 1
    return rank


def dot_zero(rows: list[list[int]], vec: list[int]) -> bool:
    for row in rows:
        s = 0
        for a, b in zip(row, vec):
            if a and b:
                s += a * b
        if s != 0:
            return False
    return True


def shell_audit(n: int) -> tuple[list[int], int]:
    radii, rows = shell_rows(n)
    width = len(radii)
    # Zero mode is always a shell charge: its column is the first radius 0.
    e0 = [0] * width
    e0[0] = 1
    check(dot_zero(rows, e0), "zero shell n=%d" % n)
    ker_mod = []
    for p in (10007, 10009):
        rk = rank_mod(rows, width, p)
        ker_mod.append(width - rk)
    return radii, ker_mod[0] if ker_mod[0] == ker_mod[1] else -1


def enstrophy_defect(n: int) -> int:
    """d/dt of sum_k w_k^2 at w_k = k1^2 + 7*k2 + k1*k2. Nonzero means not conserved."""
    ms = modes(n)
    w = {m: m[0] * m[0] + 7 * m[1] + m[0] * m[1] for m in ms}
    deriv = 0
    for i in ms:
        for j in ms:
            sym = cross(i, j) * ((j[0] * j[0] + j[1] * j[1]) - (i[0] * i[0] + i[1] * i[1]))
            if sym == 0:
                continue
            k = add_sym(i, j, n)
            deriv += 2 * w[k] * sym * w[i] * w[j]
    return deriv


def main() -> None:
    # Jacobi: exact closure at n=2, ideal (n) for n>=3.
    any_nz = False
    for i1 in range(2):
        for i2 in range(2):
            for j1 in range(2):
                for j2 in range(2):
                    for k1 in range(2):
                        for k2 in range(2):
                            if jacobiator(2, (i1, i2), (j1, j2), (k1, k2)) != 0:
                                any_nz = True
    check(not any_nz, "n=2 jacobiator")
    for n in range(3, 46):
        w = witness(n)
        check(w == -n, "witness n=%d J=%d" % (n, w))

    for n in range(2, 19):
        for m1 in range(n):
            for m2 in range(n):
                got = mode_ideal_brute(n, m1, m2)
                pred = mode_ideal(n, m1, m2)
                check(got == pred, "ideal n=%d m=%d,%d got %d pred %d" % (n, m1, m2, got, pred))

    # Seed jacobiators are multiples of n and generate (n).
    for n in range(3, 16):
        g = 0
        seeds = []
        for t in range(n):
            seeds.append((t, 0))
            seeds.append((0, t))
            seeds.append((t, t))
            seeds.append((t, (2 * t) % n))
        uniq = list(dict.fromkeys(seeds))
        for i in uniq:
            for j in uniq:
                for k in uniq:
                    val = jacobiator(n, i, j, k)
                    if val < 0:
                        val = -val
                    if val:
                        check(val % n == 0, "defect n=%d" % n)
                        g = val if g == 0 else gcd(g, val)
        check(g == n, "seed gcd n=%d g=%d" % (n, g))

    print("K3_CENTER n prime |Z| formula_match")
    for n in range(2, 41):
        z = center_order(n)
        fml = center_formula(n)
        check(z == fml, "center formula n=%d %d %d" % (n, z, fml))
        if is_prime(n):
            check(z == n, "prime center")
        else:
            check(z > n, "composite center")
        if n <= 16 or n == 25:
            shown = str(z)
        else:
            shown = "bits=%d" % z.bit_length()
        if n <= 16 or n in (25, 27, 32, 36):
            print("  %d %d %s" % (n, 1 if is_prime(n) else 0, shown))

    # Held-out center orders by the closed formula, cross-checked by the product.
    print("K3_CENTER_HELDOUT")
    for n in (48, 60):
        z = center_order(n)
        check(z == center_formula(n), "held center %d" % n)
        check(z > n, "held composite")
        print("  n=%d bits=%d" % (n, z.bit_length()))

    # Shell charges.
    radii5, ker5 = None, None
    print("K3_SHELL n radii ker")
    for n in (3, 4, 5, 6, 7, 8, 9, 12, 17, 25):
        radii, rows = shell_rows(n)
        width = len(radii)
        e0 = [0] * width
        e0[0] = 1
        check(dot_zero(rows, e0), "e0 n=%d" % n)
        ks = []
        for p in (10007, 10009):
            ks.append(width - rank_mod(rows, width, p))
        check(ks[0] == ks[1], "shell prime mismatch n=%d %s" % (n, ks))
        ker = ks[0]
        if n == 3:
            check(ker == 3 and width == 3, "n=3 full shells")
            check(rows == [], "n=3 no shell conditions")
        elif n == 5:
            check(ker == 2, "n=5 ker")
            # weights on radii [0, 1, 2, 4, 5, 8]: zero mode, and |k|^2 - 4 off zero.
            check(radii == [0, 1, 2, 4, 5, 8], "n=5 radii")
            weights = [0, -3, -2, 0, 1, 4]
            check(dot_zero(rows, weights), "n=5 weights")
            # Saturated: gcd of the nonzero weights is 1, and the zero mode is a separate unit vector.
            g = 0
            for x in weights:
                g = gcd(g, abs(x))
            check(g == 1, "n=5 primitive")
            radii5 = radii
            ker5 = ker
        else:
            check(ker == 1, "shell only zero n=%d ker=%d" % (n, ker))
        print("  %d %d %d" % (n, width, ker))

    defect = enstrophy_defect(5)
    check(defect != 0, "enstrophy unexpectedly conserved")
    print("K3_ENSTROPHY_DEFECT_n5 %d" % defect)
    print("K3_N5_WEIGHTS radii=%s lambda=%s" % (radii5, [0, -3, -2, 0, 1, 4]))
    print("K3_OK")


if __name__ == "__main__":
    try:
        main()
    except SystemExit as exc:
        if exc.code not in (0, None):
            sys.stderr.write(str(exc) + "\n")
        raise
