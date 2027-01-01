#!/usr/bin/env python3
"""Exact miner sweep. Integers only. No asserts. Prints receipts."""

from __future__ import annotations

import math
from collections import Counter


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(msg)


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
                    raise SystemExit(f"bareiss div {num} {prev}")
                M[i][j] = num // prev
            M[i][k] = 0
        prev = pivv
    return sign * M[-1][-1]


def rank_mod_p(A, p):
    n = len(A)
    M = [[x % p for x in row] for row in A]
    rank = 0
    col = 0
    row = 0
    while row < n and col < n:
        piv = None
        for i in range(row, n):
            if M[i][col] % p != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = pow(int(M[row][col]), -1, p)
        for j in range(col, n):
            M[row][j] = (M[row][j] * inv) % p
        for i in range(n):
            if i != row and M[i][col] % p != 0:
                f = M[i][col]
                for j in range(col, n):
                    M[i][j] = (M[i][j] - f * M[row][j]) % p
        rank += 1
        row += 1
        col += 1
    return rank


def mix_matrix(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def doubling_lengths(t):
    seen = [False] * t
    lens = []
    for s in range(t):
        if seen[s]:
            continue
        x = s
        L = 0
        while not seen[x]:
            seen[x] = True
            x = (2 * x) % t
            L += 1
        lens.append(L)
    return lens


def gcd_max_minors(A, limit_pairs=None):
    """gcd of (n-1) minors. Early exit at 1. Deterministic row/col order."""
    n = len(A)
    g = 0
    tried = 0
    for i in range(n):
        for j in range(n):
            minor = [row[:j] + row[j + 1 :] for r, row in enumerate(A) if r != i]
            d = bareiss_det(minor)
            g = math.gcd(g, d)
            tried += 1
            if g == 1:
                return 1, tried
            if limit_pairs is not None and tried >= limit_pairs:
                return abs(g), tried
    return abs(g), tried


def factor_int(x):
    x = abs(x)
    out = []
    p = 2
    while p * p <= x:
        while x % p == 0:
            out.append(p)
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.append(x)
    return out


def sweep_mix(ns, primes):
    print("=== MIX shear+dilation ===", flush=True)
    for n in ns:
        A = mix_matrix(n)
        det = bareiss_det(A)
        ranks = {p: rank_mod_p(A, p) for p in primes if p > 0}
        nulls = {p: n - ranks[p] for p in ranks}
        # torsion candidate: gcd of minors, only when det==0 and n small
        tor = None
        tried = None
        if det == 0 and n <= 17:
            tor, tried = gcd_max_minors(A)
        lens = doubling_lengths(n if n % 2 == 1 else n)
        print(
            f"n={n:3} det={det} null={nulls} tor={tor} tried={tried} "
            f"fac={factor_int(tor) if tor else None} C={doubling_lengths(n)}",
            flush=True,
        )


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


def oddpart(x):
    x = abs(x)
    if x == 0:
        return 0
    while x % 2 == 0:
        x //= 2
    return x


def sweep_kink(box, cap, grow):
    print("=== KINK ===", flush=True)
    kinds = Counter()
    # feature agreement
    mass_pow = 0
    mass_not = []
    odd_lock = 0
    odd_not = []
    samples = []
    for a in range(box + 1):
        for b in range(box + 1):
            x, y = a, b
            kind = "unknown"
            mass = None
            steps = None
            mx = max(x, y)
            seen = {}
            for t in range(cap):
                if x == y:
                    kind, mass, steps = "condense", x, t
                    break
                if max(x, y) > grow:
                    kind = "escape"
                    steps = t
                    break
                if (x, y) in seen:
                    kind = "cycle"
                    steps = t - seen[(x, y)]
                    break
                seen[(x, y)] = t
                x, y = kink_step(x, y)
                mx = max(mx, x, y)
            kinds[kind] += 1
            if kind == "condense":
                g = math.gcd(a, b)
                if g == 0:
                    ratio = mass
                else:
                    if mass % g != 0:
                        mass_not.append((a, b, mass, g, "notdiv"))
                        continue
                    ratio = mass // g
                if ratio == 0 or (ratio & (ratio - 1)) == 0:
                    mass_pow += 1
                else:
                    mass_not.append((a, b, mass, g, ratio))
                # odd parts of seed vs mass
                oa, ob = oddpart(a), oddpart(b)
                om = oddpart(mass)
                if om == 0 or oa == om or ob == om or oa == ob:
                    odd_lock += 1
                else:
                    odd_not.append((a, b, mass, oa, ob, om))
                if len(samples) < 12 and a != b:
                    samples.append((a, b, steps, mass, oa, ob))
    print(
        f"box={box} cap={cap} kinds={dict(kinds)} mass_pow2={mass_pow} "
        f"mass_bad={len(mass_not)} odd_lock={odd_lock} odd_bad={len(odd_not)}",
        flush=True,
    )
    print(" mass_bad", mass_not[:8], flush=True)
    print(" odd_bad", odd_not[:8], flush=True)
    print(" samples", samples, flush=True)


def sweep_kink_invariant(seeds, cap):
    print("=== KINK invariant probe ===", flush=True)
    for a, b in seeds:
        x, y = a, b
        trail = [(x, y, 2 * x + y, x + y, oddpart(x), oddpart(y), math.gcd(x, y))]
        for _ in range(cap):
            if x == y or max(x, y) > 10**7:
                break
            x, y = kink_step(x, y)
            trail.append((x, y, 2 * x + y, x + y, oddpart(x), oddpart(y), math.gcd(x, y)))
        print(f" seed {(a, b)} len={len(trail)} last={trail[-1]}", flush=True)
        # print a short prefix and whether 2x+y only increases on folds
        folds = []
        x, y = a, b
        I = 2 * a + b
        for t in range(min(cap, 30)):
            if x == y:
                break
            folded = 2 * x < y
            nx, ny = kink_step(x, y)
            nI = 2 * nx + ny
            if folded or nI != I:
                folds.append((t, x, y, nx, ny, I, nI))
            x, y, I = nx, ny, nI
        print("  fold_events", folds[:8], "nfolds", len(folds), flush=True)


def shell_step(s):
    L = len(s)
    v = [0] * L
    v[0] = s[0] + s[1] // 2
    for k in range(1, L - 1):
        v[k] = (s[k] - s[k] // 2) + (s[k + 1] // 2)
    v[L - 1] = s[L - 1] - s[L - 1] // 2
    return v


def sweep_shell(L, H):
    print("=== SHELL ===", flush=True)
    # conserved candidates on all states: total mod 2, odd-part vector, sum of odds
    bad_sum_mod = 0
    tau0 = 0
    leak_hist = Counter()
    oddsum_preserved = 0
    total = H ** L
    for k in range(total):
        s = []
        x = k
        for _ in range(L):
            s.append(x % H)
            x //= H
        v = shell_step(s)
        if sum(v) % 2 != sum(s) % 2:
            bad_sum_mod += 1
        # odd parts of entries
        if sum(oddpart(a) for a in s) == sum(oddpart(a) for a in v):
            oddsum_preserved += 1
        leak_hist[sum(s) - sum(v)] += 1
        if all(t == 0 for t in s[1:]):
            tau0 += 1
    print(
        f"L={L} H={H} states={total} sum_mod2_bad={bad_sum_mod} "
        f"oddsum_same={oddsum_preserved} tau0={tau0} leak={dict(sorted(leak_hist.items()))}",
        flush=True,
    )


def trop_scale(u):
    n = len(u)
    return [max(u[(2 * i) % n], u[(i + 1) % n]) - max(u[(i - 1) % n], u[i]) for i in range(n)]


def shape(u):
    m = min(u)
    return tuple(x - m for x in u)


def sweep_trop(n, M, cap=40):
    print("=== TROP scale ===", flush=True)
    hist = Counter()
    blew = 0
    # which shapes are period 1
    fixed_shapes = Counter()
    total = M ** n
    for k in range(total):
        u = []
        x = k
        for _ in range(n):
            u.append(x % M)
            x //= M
        seen = {}
        blew_this = False
        period = None
        for t in range(cap):
            sh = shape(u)
            if sh in seen:
                period = t - seen[sh]
                if period == 1:
                    fixed_shapes[sh] += 1
                break
            seen[sh] = t
            u = trop_scale(u)
            if max(u) - min(u) > 40:
                blew_this = True
                break
        if blew_this or period is None:
            blew += 1
        else:
            hist[period] += 1
    print(f"n={n} M={M} hist={dict(sorted(hist.items()))} blew={blew} fixed_shapes={len(fixed_shapes)}", flush=True)
    # show fixed shapes with small support
    shown = 0
    for sh, c in sorted(fixed_shapes.items(), key=lambda kv: (-kv[1], kv[0])):
        if shown >= 8:
            break
        print(f"  fixed {sh} count={c}", flush=True)
        shown += 1


def main():
    sweep_mix([3, 5, 7, 9, 11, 13, 15, 17, 21, 4, 6, 8, 10, 12, 14, 16], [2, 3, 5, 7, 11, 13])
    sweep_kink(20, 60, 10**6)
    sweep_kink_invariant([(1, 6), (2, 1), (3, 5), (1, 1), (4, 6), (5, 8), (7, 1), (9, 6)], 40)
    sweep_shell(3, 6)
    sweep_shell(4, 4)
    sweep_trop(5, 3)
    sweep_trop(7, 2)


if __name__ == "__main__":
    main()
