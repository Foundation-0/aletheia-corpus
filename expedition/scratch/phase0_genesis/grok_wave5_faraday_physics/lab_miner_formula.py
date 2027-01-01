#!/usr/bin/env python3
"""Hunt closed forms for mix torsion and kink condensation. Integers only."""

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
                    raise SystemExit(f"bareiss {num}/{prev}")
                M[i][j] = num // prev
            M[i][k] = 0
        prev = pivv
    return sign * M[-1][-1]


def mix_matrix(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def shear_matrix(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def dil_matrix(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
    return M


def reduced_det(M):
    n = len(M)
    A = [row[: n - 1] for row in M[: n - 1]]
    return bareiss_det(A)


def factor_int(x):
    x = abs(int(x))
    out = []
    if x <= 1:
        return out
    p = 2
    while p * p <= x:
        while x % p == 0:
            out.append(p)
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out.append(x)
    return out


def v2(x):
    x = abs(int(x))
    if x == 0:
        return -1
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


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


def kink_step(a, b):
    return b, abs(2 * a - b)


def kink_fate(a, b, cap, grow):
    x, y = a, b
    seen = {}
    for t in range(cap):
        if x == y:
            return "condense", t, x
        if max(x, y) > grow:
            return "escape", t, None
        if (x, y) in seen:
            return "cycle", t - seen[(x, y)], None
        seen[(x, y)] = t
        x, y = kink_step(x, y)
    return "unknown", cap, None


def hunt_mix(ns):
    print("=== reduced det vs cycle data ===", flush=True)
    rows = []
    for n in ns:
        M = mix_matrix(n)
        # constants in kernel
        ones = [sum(M[i]) for i in range(n)]
        check(all(v == 0 for v in ones), f"ones {n}")
        rd = reduced_det(M)
        cycles = doubling_cycles(n)
        lens = sorted(len(c) for c in cycles)
        # sum of cycle elements, product of nonzero residues mod n
        cyc_info = []
        for c in cycles:
            if c == [0]:
                continue
            s = sum(c)
            pr = 1
            for z in c:
                pr = (pr * z) % n
            cyc_info.append((len(c), s % n, pr, min(c)))
        print(
            f"n={n:3} rd={rd} fac={factor_int(rd)} v2={v2(rd)} C={lens} info={cyc_info}",
            flush=True,
        )
        rows.append((n, rd))
    return rows


def divisibility_table(rows):
    print("=== divisibility of |rd| ===", flush=True)
    by = {n: abs(rd) for n, rd in rows}
    for n, rd in rows:
        divs = [d for d in range(1, n) if n % d == 0]
        bits = []
        for d in divs:
            if d % 2 == 0:
                continue
            if d not in by:
                continue
            if by[d] != 0 and abs(rd) % by[d] == 0:
                bits.append(f"{d}:{abs(rd)//by[d]}")
        print(f"n={n} |rd|={abs(rd)} quotients_by_odd_divisors {bits}", flush=True)


def candidate_products(rows):
    print("=== candidate product checks ===", flush=True)
    by = {n: abs(rd) for n, rd in rows}

    def ord_mul(mod, a):
        if mod == 1:
            return 1
        x = 1
        for k in range(1, mod + 2):
            x = (x * a) % mod
            if x == 1:
                return k
        return None

    for n, rd in rows:
        if n % 2 == 0 or rd == 0:
            continue
        target = abs(rd)
        # candidate: prod_{k=1}^{n-1} gcd(2^k - 1, n) or similar small
        # candidate built from multiplicative order
        # Try: n^{c-1} where c = number of cycles? 
        cycles = doubling_cycles(n)
        c = len(cycles)
        guesses = {
            "n-1": n - 1,
            "2^{c-1}": 2 ** (c - 1),
            "(n-1)/2 * 2^{c-2}" if c >= 2 else "skip": ((n - 1) // 2) * (2 ** (c - 2)) if c >= 2 else -1,
        }
        # product over k=1..n-1 of (2 - 2*cos) is not integer-friendly here
        # exact: prod_{k=1}^{n-1} (zeta^k - zeta^{-k}) = prod (zeta^{-k})(zeta^{2k}-1)
        # skip floats
        hit = [name for name, g in guesses.items() if g == target]
        # another: product of (len(cycle)) over cycles except 0, times something
        lens = [len(c) for c in cycles if c != [0]]
        prodL = 1
        for L in lens:
            prodL *= L
        if prodL == target:
            hit.append("prod L")
        # prod (2^L - 2)
        p2 = 1
        for L in lens:
            p2 *= (2 ** L - 2)
        if p2 == target:
            hit.append("prod(2^L-2)")
        # prod (2^{L-1})
        p3 = 1
        for L in lens:
            p3 *= 2 ** (L - 1)
        # too big usually
        print(f"n={n} target={target} hits={hit} prodL={prodL} ord2={ord_mul(n, 2)}", flush=True)


def kink_predicate_hunt(train_box, cap, grow):
    print("=== KINK predicate hunt ===", flush=True)
    data = []
    for a in range(train_box + 1):
        for b in range(a, train_box + 1):  # symmetry? check later; map is not symmetric
            kind, steps, mass = kink_fate(a, b, cap, grow)
            data.append((a, b, kind, steps, mass))
    # also full square, not triangle
    data = []
    for a in range(train_box + 1):
        for b in range(train_box + 1):
            kind, steps, mass = kink_fate(a, b, cap, grow)
            data.append((a, b, kind, steps, mass))
    kinds = Counter(k for _, _, k, _, _ in data)
    print("kinds", dict(kinds), flush=True)
    decided = [t for t in data if t[2] in ("condense", "escape")]
    unk = [t for t in data if t[2] == "unknown"]
    print("unknown sample", unk[:10], "n", len(unk), flush=True)

    def features(a, b):
        g = math.gcd(a, b)
        return {
            "v2_diff": v2(a - b) if a != b else 99,
            "v2_sum": v2(a + b),
            "v2_I": v2(2 * a + b),
            "v2_J": v2(a + 2 * b),
            "v2_a": v2(a) if a else 99,
            "v2_b": v2(b) if b else 99,
            "I_mod3": (2 * a + b) % 3,
            "I_mod4": (2 * a + b) % 4,
            "I_mod8": (2 * a + b) % 8,
            "ab_mod2": (a % 2, b % 2),
            "ab_mod4": (a % 4, b % 4),
            "g_odd": (g // (1 << v2(g))) if g else 0,
        }

    # single-feature purity on decided points
    # For tuple features, group
    keys = ["v2_diff", "v2_sum", "v2_I", "v2_J", "v2_a", "v2_b", "I_mod3", "I_mod4", "I_mod8", "ab_mod2", "ab_mod4"]
    for key in keys:
        buckets = {}
        for a, b, kind, steps, mass in decided:
            val = features(a, b)[key]
            buckets.setdefault(val, Counter())[kind] += 1
        pure = []
        mixed = []
        for val, cnt in sorted(buckets.items(), key=lambda kv: str(kv[0])):
            if len(cnt) == 1:
                pure.append((val, dict(cnt)))
            else:
                mixed.append((val, dict(cnt)))
        print(f"feat {key} pure={len(pure)} mixed={len(mixed)} mixed_sample={mixed[:6]}", flush=True)

    # list primitive condensers
    prim = []
    for a, b, kind, steps, mass in data:
        if kind == "condense" and math.gcd(a, b) == 1 and a != b:
            prim.append((a, b, steps, mass))
    print("primitive condensers", prim, flush=True)

    # mass law on condensers
    bad = []
    for a, b, kind, steps, mass in data:
        if kind != "condense":
            continue
        g = math.gcd(a, b)
        if g == 0:
            if mass != 0:
                bad.append((a, b, mass))
            continue
        if mass % g != 0 or ((mass // g) & (mass // g - 1)) != 0:
            bad.append((a, b, mass, g))
    print("mass law bad", bad, flush=True)


def holdout_mass(box, cap, grow):
    print("=== KINK mass holdout ===", flush=True)
    bad = 0
    kinds = Counter()
    shown = 0
    for a in range(box + 1):
        for b in range(box + 1):
            kind, steps, mass = kink_fate(a, b, cap, grow)
            kinds[kind] += 1
            if kind != "condense":
                continue
            g = math.gcd(a, b)
            if g == 0:
                ok = mass == 0
            else:
                q = mass // g
                ok = mass % g == 0 and (q & (q - 1)) == 0
            if not ok:
                bad += 1
                if shown < 8:
                    print(" BAD", a, b, mass, g, flush=True)
                    shown += 1
    print(f"box={box} kinds={dict(kinds)} mass_bad={bad}", flush=True)


def main():
    odd = [n for n in range(1, 47) if n % 2 == 1]
    rows = hunt_mix(odd)
    divisibility_table(rows)
    candidate_products(rows)
    kink_predicate_hunt(16, 80, 10**6)
    # holdout box not equal to training 16: use 24..30 edge and a sparse larger set
    holdout_mass(28, 100, 10**7)


if __name__ == "__main__":
    main()
