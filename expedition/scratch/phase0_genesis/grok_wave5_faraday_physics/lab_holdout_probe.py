#!/usr/bin/env python3
"""Hold-out probes and invariant hunts. Training observations are NOT re-fit here;
this file checks predictions and searches for a Lyapunov / torsion formula.
"""

from __future__ import annotations

import math
from collections import Counter, deque


def median3(a: int, b: int, c: int) -> int:
    if a > b:
        a, b = b, a
    if b > c:
        b, c = c, b
    if a > b:
        a, b = b, a
    return b


def step_med(u):
    n = len(u)
    return [median3(u[i], u[(2 * i) % n], u[(i + 1) % n]) for i in range(n)]


def encode(u, mod):
    k = 0
    p = 1
    for x in u:
        k += x * p
        p *= mod
    return k


def med_spectrum(n: int, mod: int) -> dict:
    total = mod ** n
    succ = [0] * total
    for k in range(total):
        u = []
        x = k
        for _ in range(n):
            u.append(x % mod)
            x //= mod
        v = step_med(u)
        succ[k] = encode(v, mod)
    # cycle lengths via functional graph
    color = [0] * total  # 0 unseen, 1 in stack, 2 done
    hist = Counter()
    max_trans = 0
    # Kosaraju-like simple: follow and detect
    seen = [0] * total
    for start in range(total):
        if seen[start]:
            continue
        trail = []
        pos = {}
        k = start
        while k not in pos and not seen[k]:
            pos[k] = len(trail)
            trail.append(k)
            k = succ[k]
        if not seen[k]:
            c0 = pos[k]
            hist[len(trail) - c0] += 1
            for t in trail[c0:]:
                seen[t] = 2
            for t in trail[:c0]:
                seen[t] = 1
        else:
            for t in trail:
                seen[t] = 1
    rev = [[] for _ in range(total)]
    for k in range(total):
        rev[succ[k]].append(k)
    dist = [-1] * total
    q = deque()
    for k in range(total):
        if seen[k] == 2:
            dist[k] = 0
            q.append(k)
    while q:
        x = q.popleft()
        for y in rev[x]:
            if dist[y] < 0:
                dist[y] = dist[x] + 1
                if dist[y] > max_trans:
                    max_trans = dist[y]
                q.append(y)
    return {
        "states": total,
        "hist": dict(hist),
        "max_transient": max_trans,
        "only_fixed": list(hist.keys()) == [1],
    }


def doubling_cycles(n):
    seen = [False] * n
    cycles = []
    for i in range(n):
        if seen[i]:
            continue
        c = []
        j = i
        while not seen[j]:
            seen[j] = True
            c.append(j)
            j = (2 * j) % n
        cycles.append(c)
    return cycles


def egcd(a, b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def smith_normal_form(M):
    A = [row[:] for row in M]
    m = len(A)
    n = len(A[0])
    facts = []
    k = 0
    while k < min(m, n):
        piv = None
        best = None
        for i in range(k, m):
            for j in range(k, n):
                if A[i][j] != 0 and (best is None or abs(A[i][j]) < best):
                    best = abs(A[i][j])
                    piv = (i, j)
        if piv is None:
            break
        i0, j0 = piv
        if i0 != k:
            A[k], A[i0] = A[i0], A[k]
        if j0 != k:
            for row in A:
                row[k], row[j0] = row[j0], row[k]
        for _guard in range(80):
            if A[k][k] < 0:
                for j in range(n):
                    A[k][j] = -A[k][j]
            pivv = A[k][k]
            if pivv == 0:
                break
            for i in range(k + 1, m):
                if A[i][k] % pivv != 0:
                    g, s, t = egcd(pivv, A[i][k])
                    rk, ri = A[k][:], A[i][:]
                    b2, a2 = A[i][k] // g, pivv // g
                    A[k] = [s * rk[j] + t * ri[j] for j in range(n)]
                    A[i] = [-b2 * rk[j] + a2 * ri[j] for j in range(n)]
                    if A[k][k] < 0:
                        for j in range(n):
                            A[k][j] = -A[k][j]
                    pivv = A[k][k]
                q = A[i][k] // pivv
                if q:
                    for j in range(n):
                        A[i][j] -= q * A[k][j]
            pivv = A[k][k]
            for j in range(k + 1, n):
                if A[k][j] % pivv != 0:
                    g, s, t = egcd(pivv, A[k][j])
                    ck = [A[r][k] for r in range(m)]
                    cj = [A[r][j] for r in range(m)]
                    b2, a2 = A[k][j] // g, pivv // g
                    for r in range(m):
                        A[r][k] = s * ck[r] + t * cj[r]
                        A[r][j] = -b2 * ck[r] + a2 * cj[r]
                    if A[k][k] < 0:
                        for j2 in range(n):
                            A[k][j2] = -A[k][j2]
                    pivv = A[k][k]
                q = A[k][j] // pivv
                if q:
                    for r in range(m):
                        A[r][j] -= q * A[r][k]
            pivv = abs(A[k][k])
            bad = False
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % pivv != 0:
                        for j2 in range(n):
                            A[k][j2] += A[i][j2]
                        bad = True
                        break
                if bad:
                    break
            if not bad:
                break
        facts.append(abs(A[k][k]))
        k += 1
    facts = [d for d in facts if d]
    changed = True
    while changed:
        changed = False
        for i in range(len(facts) - 1):
            if facts[i + 1] % facts[i] != 0:
                g = math.gcd(facts[i], facts[i + 1])
                facts[i + 1] = facts[i] // g * facts[i + 1]
                facts[i] = g
                changed = True
    return facts


def mat_signed(n, signs):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = 1
        M[i][(2 * i) % n] -= signs[i]
    return M


def mat_mix(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def mat_adj(n):
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][(2 * i + 1) % n] += 1
        M[i][(2 * i - 1) % n] -= 1
    return M


def factor_int(x: int) -> dict[int, int]:
    x = abs(x)
    f = {}
    d = 2
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def step_kink(a, b):
    return b, abs(2 * a - b)


def kink_fate(a, b, cap=200, grow=10**6):
    seen = {}
    for t in range(cap):
        if a == b or a == 0 or b == 0:
            return "condense", t
        if (a, b) in seen:
            return "cycle", t - seen[(a, b)]
        if max(a, b) > grow:
            return "escape", t
        seen[(a, b)] = t
        a, b = step_kink(a, b)
    return "unresolved", cap


def main():
    print("=== MEDIAN holdouts (prediction: only period 1) ===", flush=True)
    # training was n in {3,5,7,9,11} and small m. Hold out new pairs.
    jobs = [
        (13, 2),
        (15, 2),
        (9, 3),
        (7, 4),
        (5, 6),
        (5, 7),
        (17, 2),
        (4, 3),   # EVEN n boundary — not in the odd-ring training law
        (6, 2),
        (8, 2),
        (9, 4),
    ]
    tau = {}
    for n, mod in jobs:
        if mod ** n > 400_000:
            print(f"  skip n={n} m={mod}", flush=True)
            continue
        info = med_spectrum(n, mod)
        tau[(n, mod)] = info["max_transient"]
        print(
            f"  n={n} m={mod} only_fixed={info['only_fixed']} hist={info['hist']} "
            f"tmax={info['max_transient']} states={info['states']}",
            flush=True,
        )

    print("\n=== MIX torsion factors (training n plus holdout even/larger) ===", flush=True)
    for n in [3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33]:
        facts = smith_normal_form(mat_mix(n))
        prod = math.prod(facts) if facts else 0
        null = n - len(facts)
        print(f"  n={n:3} null={null} snf_nz={facts} prod={prod} fac={factor_int(prod)}", flush=True)

    print("\n=== ADJ SNF even and odd ===", flush=True)
    for n in range(1, 22):
        facts = smith_normal_form(mat_adj(n))
        null = n - len(facts)
        tors = [d for d in facts if d > 1]
        print(f"  n={n:3} null={null} torsion={tors} snf_len={len(facts)}", flush=True)

    print("\n=== signed doubling spot checks: predicted SNF ===", flush=True)
    # prediction: 1 repeated (n-C) times, then 2 repeated Nneg, nullity Npos
    for n in (9, 15, 21, 25, 27):
        cycles = doubling_cycles(n)
        C = len(cycles)
        # flip first vertex of first k cycles
        for kneg in range(0, C + 1):
            signs = [1] * n
            for ci in range(kneg):
                signs[cycles[ci][0]] = -1
            facts = smith_normal_form(mat_signed(n, signs))
            pred_ones = n - C
            pred = [1] * pred_ones + [2] * kneg
            # drop leading 1s for comparison of non-1? compare full normalized
            ok = facts == [d for d in pred if d] or facts == pred
            # smith returns all nonzero including 1s
            print(f"  n={n} Nneg={kneg} snf_tail={ [d for d in facts if d>1] } len={len(facts)} null={n-len(facts)} match={facts==pred}", flush=True)

    print("\n=== KINK condense vs escape, norm mod small ===", flush=True)
    box = 40
    cond = []
    esc = []
    for a in range(box + 1):
        for b in range(a + 1, box + 1):  # b > a > 0 to avoid trivial diagonal / order
            if a == 0:
                continue
            fate, t = kink_fate(a, b)
            (cond if fate == "condense" else esc).append((a, b, fate, t))
    print(f"  strict upper seeds cond={sum(1 for x in cond if x[2]=='condense')} esc={len(esc)} other={sum(1 for x in cond if x[2]!='condense')}", flush=True)
    # Actually cond list mixed because I appended cond only if fate cond else esc. Rewrite print.
    print(f"  cond {len(cond)} esc {len(esc)}", flush=True)
    # Search modulus where ALL condensing seeds share a residue of (b^2-2a^2) or (a,b)
    def norm(a, b):
        return b * b - 2 * a * a

    for m in range(2, 18):
        rc = Counter(norm(a, b) % m for a, b, _, _ in cond)
        re = Counter(norm(a, b) % m for a, b, _, _ in esc)
        only_c = [r for r in range(m) if rc[r] and not re[r]]
        only_e = [r for r in range(m) if re[r] and not rc[r]]
        if only_c or only_e:
            print(f"  norm mod {m}: only_condense_res {only_c} only_escape_res {only_e} rc={dict(rc)} re={dict(re)}", flush=True)

    # print a sample of condensing non-trivial
    print("  sample condense:", cond[:25], flush=True)
    print("  sample escape:", esc[:15], flush=True)

    # Does condense iff some integer combination hits a square class?
    # Check v2 of norm
    cv = Counter()
    ev = Counter()
    for a, b, _, _ in cond:
        N = abs(norm(a, b))
        v = 0
        while N % 2 == 0 and N:
            N //= 2
            v += 1
        cv[v] += 1
    for a, b, _, _ in esc:
        N = abs(norm(a, b))
        v = 0
        while N and N % 2 == 0:
            N //= 2
            v += 1
        ev[v] += 1
    print("  v2(|norm|) condense", dict(sorted(cv.items())), "escape", dict(sorted(ev.items())), flush=True)


if __name__ == "__main__":
    main()
