#!/usr/bin/env python3
"""Zero-shot checks. Training facts are hardcoded from earlier sweeps."""

from __future__ import annotations

import math
import sys
from collections import deque
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import lab_miner_predict as P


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


def forward_stats(a0, b0, cap=10000):
    a, b = a0, b0
    for t in range(cap):
        if a == b:
            return t, a
        a, b = kink_step(a, b)
    return None, None


def check_known_rd():
    # rd measured by lab_miner_formula.py before any cyclotomic product existed
    known = {
        33: 171072,
        35: 517664,
        45: 46819200,
    }
    print("=== predict cyclotomic product = n * known_rd, then compute product ===", flush=True)
    for n, rd in known.items():
        pred = n * rd
        prod, _phi = P.cycle_product(n)
        got = P.as_integer(prod)
        print(f"n={n} pred_prod={pred} got={got} match={got == pred}", flush=True)


def fresh_n(n):
    print(f"=== fresh n={n}: product first, then det ===", flush=True)
    prod, phi = P.cycle_product(n)
    got = P.as_integer(prod)
    if got is None or got % n != 0:
        print(f"n={n} product={got} NOT divisible prediction fail", flush=True)
        return
    pred_rd = got // n
    print(f"n={n} PREDICT rd={pred_rd} phi_deg={len(phi)-1}", flush=True)
    rd = P.mix_reduced_det(n)
    print(f"n={n} MEASURED rd={rd} match={rd == pred_rd}", flush=True)


def kink_tree(max_r, max_coord):
    """Inverse tree of (2^r, 2^r). Every node must condense to 2^r with the time law."""
    print("=== kink inverse tree holdout ===", flush=True)
    bad = []
    seen_n = 0
    for r in range(0, max_r + 1):
        m = 1 << r
        q = deque([(m, m)])
        seen = {(m, m)}
        while q:
            x, y = q.popleft()
            if x <= max_coord and y <= max_coord:
                seen_n += 1
                steps, mass = forward_stats(x, y)
                g = math.gcd(x, y)
                if steps is None or mass != m:
                    bad.append(("fate", x, y, steps, mass, m))
                else:
                    if x == y:
                        pred = 0
                    else:
                        pred = v2(mass) - v2(g) + 1
                    if steps != pred or (g != 0 and (mass // g) != (1 << (v2(mass) - v2(g)))):
                        bad.append(("law", x, y, steps, pred, mass, g))
            if (x + y) % 2:
                continue
            for nx in ((x + y) // 2, (x - y) // 2):
                ny = x
                if nx < 0 or ny < 0:
                    continue
                if nx > max_coord * 4 or ny > max_coord * 4:
                    continue
                if (nx, ny) in seen:
                    continue
                seen.add((nx, ny))
                q.append((nx, ny))
        if len(bad) > 20:
            break
    print(f"checked_in_box={seen_n} bad={len(bad)} sample={bad[:6]}", flush=True)


def shell_step(s):
    L = len(s)
    v = [0] * L
    if L == 1:
        return s[:]
    v[0] = s[0] + s[1] // 2
    for k in range(1, L - 1):
        v[k] = (s[k] - s[k] // 2) + (s[k + 1] // 2)
    v[L - 1] = s[L - 1] - s[L - 1] // 2
    return v


def shell_probe():
    print("=== shell eventual tail ===", flush=True)
    for L, H in ((3, 8), (4, 5)):
        bad_mass = 0
        eq_shapes = {}
        total = H ** L
        for k in range(total):
            s = []
            x = k
            for _ in range(L):
                s.append(x % H)
                x //= H
            mass = sum(s)
            u = s[:]
            for _ in range(64):
                nxt = shell_step(u)
                if nxt == u:
                    break
                u = nxt
            if sum(u) != mass:
                bad_mass += 1
            eq_shapes[tuple(u[1:])] = eq_shapes.get(tuple(u[1:]), 0) + 1
        print(f"L={L} H={H} mass_bad={bad_mass} tail_equilibria={eq_shapes}", flush=True)


def main():
    check_known_rd()
    fresh_n(55)
    kink_tree(10, 80)
    shell_probe()


if __name__ == "__main__":
    main()
