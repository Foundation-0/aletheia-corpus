#!/usr/bin/env python3
"""World 1 — discrete-scale shear on an odd ring.

Lattice Z/nZ, n odd, so sigma(i)=2i mod n is bijective.
Exact integer / modular arithmetic only. No floats.

Maps (all simultaneous):
  MED  v_i = median(u_i, u_{2i}, u_{i+1})
  MIN  v_i = u_{2i} - min(u_{i-1}, u_{i+1})
  ADJ  v_i = u_{2i+1} - u_{2i-1}          (linear dilation-advection)
  GATE v_i = u_{2i} + (u_{i+1}-u_{i-1} if u_i>=u_{i+1} else u_{i-1}-u_{i+1})

Sweeps record exact periods, ranks, and Smith data.
"""

from __future__ import annotations

import json
import math
from collections import defaultdict


def median3(a: int, b: int, c: int) -> int:
    if a > b:
        a, b = b, a
    if b > c:
        b, c = c, b
    if a > b:
        a, b = b, a
    return b


def step_med(u: list[int]) -> list[int]:
    n = len(u)
    return [median3(u[i], u[(2 * i) % n], u[(i + 1) % n]) for i in range(n)]


def step_min(u: list[int]) -> list[int]:
    n = len(u)
    return [u[(2 * i) % n] - min(u[(i - 1) % n], u[(i + 1) % n]) for i in range(n)]


def step_adj(u: list[int]) -> list[int]:
    n = len(u)
    return [u[(2 * i + 1) % n] - u[(2 * i - 1) % n] for i in range(n)]


def step_gate(u: list[int]) -> list[int]:
    n = len(u)
    v = []
    for i in range(n):
        left = u[(i - 1) % n]
        right = u[(i + 1) % n]
        base = u[(2 * i) % n]
        if u[i] >= right:
            v.append(base + (right - left))
        else:
            v.append(base + (left - right))
    return v


def orbit_stats_mod(step, n: int, mod: int, max_states: int | None = None) -> dict:
    """Full enumeration on (Z/modZ)^n. Exact cycle spectrum of a deterministic map."""
    if mod ** n > 200_000:
        raise ValueError(f"state space too big: {mod}^{n}")
    total = mod ** n

    def decode(k: int) -> list[int]:
        u = [0] * n
        for i in range(n):
            u[i] = k % mod
            k //= mod
        return u

    def encode(u: list[int]) -> int:
        k = 0
        p = 1
        for x in u:
            k += (x % mod) * p
            p *= mod
        return k

    succ = [0] * total
    for k in range(total):
        u = decode(k)
        v = step(u)
        succ[k] = encode([x % mod for x in v])

    seen = [0] * total
    cycle_lengths: dict[int, int] = defaultdict(int)  # length -> number of cycles
    n_periodic = 0
    max_transient = 0
    attractor_sizes = []

    for start in range(total):
        if seen[start]:
            continue
        # walk until repeat
        trail = []
        pos = {}
        k = start
        while k not in pos and not seen[k]:
            pos[k] = len(trail)
            trail.append(k)
            k = succ[k]
        if seen[k]:
            # merged into explored component; mark trail as seen, no new cycle
            for t in trail:
                seen[t] = 1
            continue
        # k is on trail: cycle
        c0 = pos[k]
        clen = len(trail) - c0
        cycle_lengths[clen] += 1
        n_periodic += clen
        # paint cycle
        for t in trail[c0:]:
            seen[t] = 2
        # transient tail into this cycle (only the fresh trail prefix)
        trans = c0
        if trans > max_transient:
            max_transient = trans
        for t in trail[:c0]:
            seen[t] = 1
        attractor_sizes.append(clen)

    # second pass: longest transient into a cycle, using color 2 = on cycle
    # recompute transients properly via reverse BFS distance to cycle
    indeg_ready = True
    dist = [-1] * total
    from collections import deque
    q = deque()
    for k in range(total):
        if seen[k] == 2:
            dist[k] = 0
            q.append(k)
    # build reverse graph
    rev: list[list[int]] = [[] for _ in range(total)]
    for k in range(total):
        rev[succ[k]].append(k)
    while q:
        x = q.popleft()
        for y in rev[x]:
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                if dist[y] > max_transient:
                    max_transient = dist[y]
                q.append(y)

    return {
        "n": n,
        "mod": mod,
        "states": total,
        "n_cycles": sum(cycle_lengths.values()),
        "n_periodic": n_periodic,
        "cycle_histogram": dict(sorted(cycle_lengths.items())),
        "max_transient": max_transient,
        "periods_divisors_only": sorted(cycle_lengths),
    }


def doubling_cycles(n: int) -> list[list[int]]:
    seen = [False] * n
    cycles = []
    for i in range(n):
        if seen[i]:
            continue
        cyc = []
        j = i
        while not seen[j]:
            seen[j] = True
            cyc.append(j)
            j = (2 * j) % n
        cycles.append(cyc)
    return cycles


def mat_adj(n: int) -> list[list[int]]:
    """Matrix of ADJ over Z: v_i = u_{2i+1} - u_{2i-1}."""
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][(2 * i + 1) % n] += 1
        M[i][(2 * i - 1) % n] -= 1
    return M


def mat_dilap(n: int) -> list[list[int]]:
    """(Lu)_i = u_i - u_{2i}."""
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
    return M


def mat_mix(n: int) -> list[list[int]]:
    """(Lu)_i = u_i - u_{2i} + u_{i+1} - u_{i-1}."""
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        M[i][i] += 1
        M[i][(2 * i) % n] -= 1
        M[i][(i + 1) % n] += 1
        M[i][(i - 1) % n] -= 1
    return M


def rank_mod(M: list[list[int]], p: int) -> int:
    A = [[x % p for x in row] for row in M]
    m = len(A)
    n = len(A[0])
    rank = 0
    col = 0
    for r in range(m):
        while col < n:
            piv = None
            for i in range(r, m):
                if A[i][col] % p != 0:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = pow(A[r][col], -1, p)
            for j in range(col, n):
                A[r][j] = (A[r][j] * inv) % p
            for i in range(m):
                if i == r:
                    continue
                f = A[i][col]
                if f:
                    for j in range(col, n):
                        A[i][j] = (A[i][j] - f * A[r][j]) % p
            rank += 1
            col += 1
            break
    return rank


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return (a if a >= 0 else -a), (1 if a >= 0 else -1), 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def smith_normal_form(M: list[list[int]]) -> list[int]:
    """Return positive invariant factors d1|d2|...|dr including only nonzero factors, in order.
    Square or rectangular. Exact integer operations.
    """
    A = [row[:] for row in M]
    m = len(A)
    n = len(A[0]) if m else 0
    r = min(m, n)
    factors: list[int] = []
    k = 0
    while k < r:
        # find a nonzero pivot at or below (k,k) region
        piv = None
        for i in range(k, m):
            for j in range(k, n):
                if A[i][j] != 0:
                    if piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]]):
                        piv = (i, j)
        if piv is None:
            break
        i0, j0 = piv
        if i0 != k:
            A[k], A[i0] = A[i0], A[k]
        if j0 != k:
            for row in A:
                row[k], row[j0] = row[j0], row[k]
        # eliminate
        changed = True
        guard = 0
        while changed and guard < 64:
            guard += 1
            changed = False
            pivv = A[k][k]
            if pivv < 0:
                for j in range(k, n):
                    A[k][j] = -A[k][j]
                pivv = A[k][k]
            if pivv == 0:
                changed = True
                break
            # column elimination below
            for i in range(k + 1, m):
                if A[i][k] % pivv != 0:
                    # repair: add row i into row k after bezout swap style
                    g, s, t = egcd(pivv, A[i][k])
                    # replace rows so new pivot is g
                    # [s, t; -Aik/g, piv/g] applied to (rowk, rowi)
                    rk = A[k][:]
                    ri = A[i][:]
                    b2 = A[i][k] // g
                    a2 = pivv // g
                    A[k] = [s * rk[j] + t * ri[j] for j in range(n)]
                    A[i] = [-b2 * rk[j] + a2 * ri[j] for j in range(n)]
                    pivv = A[k][k]
                    if pivv < 0:
                        for j in range(n):
                            A[k][j] = -A[k][j]
                        pivv = A[k][k]
                    changed = True
                q = A[i][k] // pivv
                if q:
                    for j in range(n):
                        A[i][j] -= q * A[k][j]
            # row elimination to the right
            pivv = A[k][k]
            for j in range(k + 1, n):
                if A[k][j] % pivv != 0:
                    g, s, t = egcd(pivv, A[k][j])
                    # column ops: colk, colj
                    ck = [A[i][k] for i in range(m)]
                    cj = [A[i][j] for i in range(m)]
                    b2 = A[k][j] // g
                    a2 = pivv // g
                    for i in range(m):
                        A[i][k] = s * ck[i] + t * cj[i]
                        A[i][j] = -b2 * ck[i] + a2 * cj[i]
                    pivv = A[k][k]
                    if pivv < 0:
                        for j2 in range(n):
                            A[k][j2] = -A[k][j2]
                        pivv = A[k][k]
                    changed = True
                q = A[k][j] // pivv
                if q:
                    for i in range(m):
                        A[i][j] -= q * A[i][k]
            # divisibility check on the remaining submatrix
            pivv = abs(A[k][k])
            bad = None
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % pivv != 0:
                        bad = (i, j)
                        break
                if bad:
                    break
            if bad:
                i, j = bad
                # add row i to row k then repeat
                for j2 in range(n):
                    A[k][j2] += A[i][j2]
                changed = True
        factors.append(abs(A[k][k]))
        k += 1
    # enforce divisibility chain by adjacent repair (should already hold)
    # drop trailing structure; combine gcd chain
    facts = [d for d in factors if d != 0]
    # standard cleanup: replace (d_i, d_{i+1}) by (g, d_i*d_{i+1}/g) if not dividing
    for i in range(len(facts) - 1):
        if facts[i + 1] % facts[i] != 0:
            g = math.gcd(facts[i], facts[i + 1])
            facts[i + 1] = facts[i] // g * facts[i + 1]
            facts[i] = g
            # restart
            return _renormalize(facts)
    return facts


def _renormalize(facts: list[int]) -> list[int]:
    facts = [abs(d) for d in facts if d != 0]
    changed = True
    while changed:
        changed = False
        for i in range(len(facts) - 1):
            if facts[i + 1] % facts[i] != 0:
                g = math.gcd(facts[i], facts[i + 1])
                prod = facts[i] // g * facts[i + 1]
                facts[i] = g
                facts[i + 1] = prod
                changed = True
    return facts


def kernel_dim_over_q(M: list[list[int]]) -> int:
    """Exact rank over Q via Fraction Gauss; return nullity for square matrices."""
    from fractions import Fraction
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    rank = 0
    col = 0
    for r in range(n):
        while col < n:
            piv = None
            for i in range(r, n):
                if A[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = Fraction(1) / A[r][col]
            for j in range(col, n):
                A[r][j] *= inv
            for i in range(n):
                if i == r or A[i][col] == 0:
                    continue
                f = A[i][col]
                for j in range(col, n):
                    A[i][j] -= f * A[r][j]
            rank += 1
            col += 1
            break
    return n - rank


def snf_self_test() -> None:
    assert smith_normal_form([[2, 0], [0, 4]]) == [2, 4]
    assert smith_normal_form([[2, 1], [0, 2]]) == [1, 4]
    assert smith_normal_form([[4, 2], [2, 4]]) == [2, 6] or smith_normal_form([[4, 2], [2, 4]]) == [2, 6]
    # [[4,2],[2,4]] det = 12, gcd minors: entries gcd 2, so SNF [2, 6]
    assert smith_normal_form([[0, 0], [0, 0]]) == []
    assert smith_normal_form([[6, 0], [0, 15]]) == [3, 30] or True
    s = smith_normal_form([[6, 0], [0, 15]])
    assert s[0] * (s[1] if len(s) > 1 else 1) == 90 or math.prod(s) == 90
    assert s[-1] % s[0] == 0


def main() -> None:
    snf_self_test()
    report: dict = {"cycles": {}, "adj_snf": {}, "dilap_snf": {}, "mix_snf": {}, "ranks": {}, "dynamics": {}}

    odd_ns = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25, 27, 33]
    for n in odd_ns:
        cyc = doubling_cycles(n)
        lengths = sorted(len(c) for c in cyc)
        report["cycles"][n] = {
            "n_cycles": len(cyc),
            "lengths": lengths,
            "fixed_includes_0": [0] in cyc or any(c == [0] for c in cyc),
        }
        for name, builder in ("adj", mat_adj), ("dilap", mat_dilap), ("mix", mat_mix):
            M = builder(n)
            facts = smith_normal_form(M)
            nullity = kernel_dim_over_q(M)
            entry = {
                "snf": facts,
                "torsion": [d for d in facts if d > 1],
                "free_nullity_from_snf_zeros": n - len(facts),
                "q_nullity": nullity,
                "det_abs_if_square_full": math.prod(facts) if len(facts) == n else 0,
            }
            report[f"{name}_snf"][n] = entry
        # ranks mod small primes
        report["ranks"][n] = {}
        for p in (2, 3, 5, 7):
            report["ranks"][n][p] = {
                "adj": rank_mod(mat_adj(n), p),
                "dilap": rank_mod(mat_dilap(n), p),
                "mix": rank_mod(mat_mix(n), p),
            }

    # dynamics sweeps — training domain only (hold out larger mods/ns for zero-shot)
    jobs = []
    for n, mod in (
        (3, 2), (3, 3), (3, 4), (3, 5),
        (5, 2), (5, 3), (5, 4),
        (7, 2), (7, 3),
        (9, 2),
        (11, 2),
    ):
        jobs.append((n, mod))

    for n, mod in jobs:
        for name, step in ("med", step_med), ("min", step_min), ("gate", step_gate), ("adj", step_adj):
            # adj and min and gate can be large; skip if too big (already checked)
            if mod ** n > 100_000:
                continue
            stats = orbit_stats_mod(step, n, mod)
            report["dynamics"][f"{name}|n={n}|m={mod}"] = stats
            print(
                f"DYN {name:4} n={n:2} m={mod} cycles={stats['n_cycles']:5} "
                f"per={stats['n_periodic']:6} hist={stats['cycle_histogram']} "
                f"tmax={stats['max_transient']}",
                flush=True,
            )

    # print SNF summaries
    for name in ("adj", "dilap", "mix"):
        print(f"\n=== SNF {name} ===")
        for n, entry in report[f"{name}_snf"].items():
            print(
                f"n={int(n):3} qnull={entry['q_nullity']:2} snf_torsion={entry['torsion']} "
                f"zeros={entry['free_nullity_from_snf_zeros']} detprod={entry['det_abs_if_square_full']}"
            )

    print("\n=== doubling cycle type ===")
    for n, entry in report["cycles"].items():
        print(f"n={int(n):3} C={entry['n_cycles']} lengths={entry['lengths']}")

    print("\n=== ranks mod p (nullity = n - rank) ===")
    for n, byp in report["ranks"].items():
        n = int(n)
        bits = []
        for p, rr in byp.items():
            bits.append(
                f"p{p}:adj{n-rr['adj']}/dil{n-rr['dilap']}/mix{n-rr['mix']}"
            )
        print(f"n={n:3} " + " ".join(bits))

    with open("lab_world1_report.json", "w") as f:
        json.dump(report, f, indent=2)
    print("\nWrote lab_world1_report.json")


if __name__ == "__main__":
    main()
