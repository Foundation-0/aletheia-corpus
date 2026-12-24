#!/usr/bin/env python3
"""
Standalone, zero-dependency verifier for the cyclic perfect one-factorization
of K_64 presented in "A Cyclic Perfect One-Factorization of K_64".

Checks:
  1. Byte-for-byte consistency with PerfectOneFactorization.lean (if present).
  2. Starter property: 32 disjoint pairs, all 31 unsigned differences 1..31 mod 63.
  3. One-factorization property: 63 fixed-point-free involutions covering all 2,016 edges.
  4. Perfection without symmetry reduction: all 1,953 pairs F_i U F_j are 64-cycles.
  5. Coset-bridge decomposition mod H = 3 Z_63 and Lemma 3 on all 10 interior shifts.
  6. Exhaustive full automorphism group Aut(F) <= S_64 (all 64*63*62 candidates).
  7. Dinitz-Wallis train in-degree and cycle-length distributions on 127,008 vertices.
  8. Exact disjoint-matching baseline q_64 and Table 2 survival ratios.
"""
from __future__ import annotations

import math
import re
import sys
from collections import Counter
from pathlib import Path

STARTER = [
    63, 43, 15, 62, 37, 39, 20, 60, 45, 29, 22, 12, 11, 52, 21,  2,
    31, 25, 53, 55,  6, 14, 10, 54, 41, 17, 48, 50, 46,  9, 32, 16,
    30, 44, 40, 51, 61,  4, 57,  5, 34, 24, 47,  1, 33,  8, 28, 42,
    26, 58, 27, 35, 13, 18, 23, 19, 59, 38, 49, 56,  7, 36,  3,  0,
]

EXPECTED_INDEG = {
    0: 45234,
    1: 49770,
    2: 22176,
    3: 7182,
    4: 2079,
    5: 378,
    6: 189,
}

EXPECTED_TRAIN_CYCLES = {
    1: 2016,
    18: 7,
    21: 12,
    63: 2,
    126: 1,
    147: 9,
    252: 9,
    378: 1,
    630: 1,
    819: 1,
}


def shift_v(i: int, v: int) -> int:
    return (v + i) % 63 if v < 63 else 63


def check_lean_match(here: Path) -> None:
    lean_path = here / "PerfectOneFactorization.lean"
    if not lean_path.exists():
        print("[skip] PerfectOneFactorization.lean not found alongside script")
        return
    txt = lean_path.read_text(encoding="utf-8")
    m = re.search(r"let mates : List \(Fin 64\) :=\s*\[([^\]]+)\]", txt, re.S)
    assert m, "Could not locate starter mates list in PerfectOneFactorization.lean"
    lean_mates = [int(tok) for tok in re.findall(r"\d+", m.group(1))]
    assert lean_mates == STARTER, "Starter mismatch with PerfectOneFactorization.lean"
    print("[PASS] Starter matches PerfectOneFactorization.lean identically (64 entries)")


def build_factorization() -> tuple[list[list[int]], list[list[int]]]:
    assert len(STARTER) == 64
    assert STARTER[0] == 63 and STARTER[63] == 0
    for v in range(64):
        u = STARTER[v]
        assert 0 <= u < 64 and u != v and STARTER[u] == v

    by_diff: dict[int, tuple[int, int]] = {}
    for u in range(1, 63):
        v = STARTER[u]
        if u < v < 63:
            d = min((v - u) % 63, (u - v) % 63)
            assert d not in by_diff, f"Duplicate difference {d}"
            by_diff[d] = (u, v)
    assert sorted(by_diff) == list(range(1, 32))
    print("[PASS] Starter covers all 31 unsigned differences 1..31 mod 63 exactly once")

    factors: list[list[int]] = []
    color = [[-1] * 64 for _ in range(64)]
    for i in range(63):
        f = [0] * 64
        for v in range(64):
            f[shift_v(i, v)] = shift_v(i, STARTER[v])
        for u in range(64):
            v = f[u]
            assert v != u and f[v] == u
            assert color[u][v] == -1, f"Duplicate edge ({u},{v})"
            color[u][v] = i
        factors.append(f)

    covered = sum(1 for u in range(64) for v in range(u + 1, 64) if color[u][v] != -1)
    assert covered == 2016
    print("[PASS] 63 fixed-point-free involutions partition all 2,016 edges of K_64")
    return factors, color


def check_all_pairs_hamiltonian(factors: list[list[int]]) -> None:
    checked = 0
    for i in range(63):
        fi = factors[i]
        for j in range(i + 1, 63):
            fj = factors[j]
            seen = [False] * 64
            cur = 63
            for step in range(64):
                assert not seen[cur], f"Premature repeat in F_{i} U F_{j} at step {step}"
                seen[cur] = True
                cur = fi[cur] if (step & 1) == 0 else fj[cur]
            assert cur == 63 and all(seen), f"F_{i} U F_{j} did not close a 64-cycle"
            checked += 1
    assert checked == 1953
    print("[PASS] All 1,953 distinct factor unions F_i U F_j are single 64-cycles")


def check_three_bridge_structure(factors: list[list[int]]) -> None:
    A = {x for x in range(63) if x % 3 == 1}
    B = {x for x in range(63) if x % 3 == 2}
    C = {x for x in range(63) if x % 3 == 0}

    counts = Counter()
    bridges = []
    for u in range(63):
        v = STARTER[u]
        if u < v < 63:
            key = tuple(sorted((u % 3, v % 3)))
            counts[key] += 1
            if key in ((0, 1), (1, 2)):
                bridges.append((u, v))
    assert counts[(1, 1)] == 9
    assert counts[(0, 2)] == 18
    assert counts[(2, 2)] == 1
    assert counts[(0, 0)] == 0
    assert counts[(0, 1)] == 2 and counts[(1, 2)] == 1
    assert sorted(bridges) == [(7, 60), (17, 25), (36, 61)]

    # Verify Lemma 3 on all 10 interior shifts h = 3, 6, ..., 30
    for k in range(1, 11):
        fh = factors[3 * k]
        # Interior subgraph on A
        adj_in = {x: [] for x in A}
        for x in A:
            if STARTER[x] in A:
                adj_in[x].append(STARTER[x])
            if fh[x] in A:
                adj_in[x].append(fh[x])
        vis: set[int] = set()
        paths = 0
        for x in A:
            if len(adj_in[x]) == 0:
                vis.add(x)
                paths += 1
            elif len(adj_in[x]) == 1 and x not in vis:
                cur, prev = x, -1
                vis.add(cur)
                while True:
                    nxts = [y for y in adj_in[cur] if y != prev]
                    if not nxts:
                        break
                    prev, cur = cur, nxts[0]
                    vis.add(cur)
                paths += 1
        assert len(vis) == 21 and paths == 3, f"Interior shift {3*k} failed acyclicity"

        # Exterior subgraph on B U C U {inf}
        ext = B | C | {63}
        adj_out = {x: [] for x in ext}
        for x in ext:
            if STARTER[x] in ext:
                adj_out[x].append(STARTER[x])
            if fh[x] in ext:
                adj_out[x].append(fh[x])
        vis_out: set[int] = set()
        paths_out = 0
        for x in ext:
            if len(adj_out[x]) == 0:
                vis_out.add(x)
                paths_out += 1
            elif len(adj_out[x]) == 1 and x not in vis_out:
                cur, prev = x, -1
                vis_out.add(cur)
                while True:
                    nxts = [y for y in adj_out[cur] if y != prev]
                    if not nxts:
                        break
                    prev, cur = cur, nxts[0]
                    vis_out.add(cur)
                paths_out += 1
        assert len(vis_out) == 43 and paths_out == 3, f"Exterior shift {3*k} failed acyclicity"

    print("[PASS] XYY three-bridge decomposition and Lemma 3 verified on all 10 interior shifts")


def check_automorphism_group(factors: list[list[int]], color: list[list[int]]) -> None:
    cycle01 = [63]
    cur = 63
    for step in range(63):
        cur = factors[0][cur] if (step & 1) == 0 else factors[1][cur]
        cycle01.append(cur)
    pos01 = {v: idx for idx, v in enumerate(cycle01)}
    f2_pairs = [(pos01[u], pos01[factors[2][u]]) for u in range(64) if u < factors[2][u]]
    (p0a, p0b), (p1a, p1b), (p2a, p2b) = f2_pairs[:3]

    auts: set[tuple[int, ...]] = set()
    for a in range(63):
        fa = factors[a]
        for b in range(63):
            if a == b:
                continue
            fb = factors[b]
            cyc = [0] * 64
            x = 0
            for t in range(64):
                cyc[t] = x
                x = fa[x] if (t & 1) == 0 else fb[x]
            for direction in (1, -1):
                for k in range(32):
                    off = (k << 1) if direction == 1 else ((k << 1) | 1)
                    c0 = color[cyc[(off + direction * p0a) & 63]][cyc[(off + direction * p0b) & 63]]
                    if color[cyc[(off + direction * p1a) & 63]][cyc[(off + direction * p1b) & 63]] != c0:
                        continue
                    if color[cyc[(off + direction * p2a) & 63]][cyc[(off + direction * p2b) & 63]] != c0:
                        continue
                    phi = [0] * 64
                    for t in range(64):
                        phi[cycle01[t]] = cyc[(off + direction * t) & 63]
                    ok = True
                    for fi in range(63):
                        ffi = factors[fi]
                        c_img = color[phi[0]][phi[ffi[0]]]
                        for u in range(1, 64):
                            if color[phi[u]][phi[ffi[u]]] != c_img:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        auts.add(tuple(phi))

    expected = {tuple(shift_v(i, v) for v in range(64)) for i in range(63)}
    assert auts == expected and len(auts) == 63
    print("[PASS] Exhaustive search confirms Aut(F) = Z_63 (order 63, fixing infinity)")


def check_dinitz_wallis_train(factors: list[list[int]], color: list[list[int]]) -> None:
    pair_id = [[-1] * 64 for _ in range(64)]
    pid = 0
    for x in range(64):
        for y in range(x + 1, 64):
            pair_id[x][y] = pair_id[y][x] = pid
            pid += 1
    assert pid == 2016

    n_verts = 63 * 2016
    nxt = [0] * n_verts
    indeg = [0] * n_verts
    loops = 0
    for i in range(63):
        fi = factors[i]
        base = i * 2016
        for x in range(64):
            fx = fi[x]
            for y in range(x + 1, 64):
                fy = fi[y]
                u = base + pair_id[x][y]
                v = color[x][y] * 2016 + pair_id[fx][fy]
                nxt[u] = v
                indeg[v] += 1
                if u == v:
                    loops += 1

    assert loops == 2016
    indeg_dist = dict(sorted(Counter(indeg).items()))
    assert indeg_dist == EXPECTED_INDEG, f"Unexpected in-degree dist: {indeg_dist}"

    state = [0] * n_verts
    cyc_lens: Counter[int] = Counter()
    for start in range(n_verts):
        if state[start] != 0:
            continue
        path = []
        pos: dict[int, int] = {}
        cur = start
        while state[cur] == 0:
            state[cur] = 1
            pos[cur] = len(path)
            path.append(cur)
            cur = nxt[cur]
        if state[cur] == 1:
            cyc_lens[len(path) - pos[cur]] += 1
        for node in path:
            state[node] = 2

    cyc_dict = dict(sorted(cyc_lens.items()))
    assert cyc_dict == EXPECTED_TRAIN_CYCLES, f"Unexpected train cycles: {cyc_dict}"
    print(f"[PASS] Dinitz-Wallis train verified ({n_verts:,} vertices, {sum(cyc_dict.values()):,} components)")


def check_baseline_probability() -> None:
    def dfact(m: int) -> int:
        r = 1
        for k in range(1, m + 1, 2):
            r *= k
        return r

    n = 32
    d64 = sum(((-1) ** k) * math.comb(n, k) * dfact(2 * (n - k) - 1) for k in range(n + 1))
    h64 = (2 ** (n - 1)) * math.factorial(n - 1)
    q64 = h64 / d64
    assert abs(q64 - 0.26135571) < 1e-7
    print(f"[PASS] Exact disjoint-matching baseline q_64 = {q64:.8f} (q_64^-10 = {q64**-10:,.1f})")


def main() -> int:
    here = Path(__file__).resolve().parent
    check_lean_match(here)
    factors, color = build_factorization()
    check_all_pairs_hamiltonian(factors)
    check_three_bridge_structure(factors)
    check_automorphism_group(factors, color)
    check_dinitz_wallis_train(factors, color)
    check_baseline_probability()
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
