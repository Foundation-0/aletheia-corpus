#!/usr/bin/env python3
"""Probe 2 (SOP-27): P=127 pair-deleted [[1270,254,25..32]] code.

Rebuilds the exact instance from deliverable/src/rectangle.py, regenerates the
weight-32 logical witness, analyzes its block/Z_127 structure, and runs a
time-boxed (default 60s) targeted search for a logical of weight < 32
(especially <= 27, which would falsify Break-150 at n=1270; d >= 28 would
certify kd^2/n >= 156.8 > 150).

All words are Python ints (bit q = qubit q). Z-sector logicals live in
ker H_X; toggling H_Z rows preserves both the kernel and the coset.
"""
import sys
import time
import random
from itertools import combinations, permutations

SHIFTS = [
    [87, 80, 116, 121, 46, 109, 115, 3],
    [106, 43, 51, 57, 5, 69, 92, 107],
    [15, 84, 115, 11, 102, 56, 101, 104],
    [121, 104, 49, 40, 70, 115, 21, 78],
]
PHASE = [81, 63, 125, 67, 87]
PERIOD = 127
N = 10 * PERIOD


def expand():
    x, z = [], []
    for i, shifts in enumerate(SHIFTS):
        blocks = [j for j in range(10) if j // 2 != i]
        for r in range(PERIOD):
            x.append([j * PERIOD + (r + a) % PERIOD for j, a in zip(blocks, shifts)])
            z.append(sorted((j ^ 1) * PERIOD + (r + PHASE[j // 2] - a) % PERIOD
                            for j, a in zip(blocks, shifts)))
    return x, z


def minors():
    matrix = [dict(zip([j for j in range(10) if j // 2 != i], row))
              for i, row in enumerate(SHIFTS)]
    for columns in combinations(range(10), 5):
        word = 0
        for j in columns:
            for other in permutations(c for c in columns if c != j):
                if all(c in r for r, c in zip(matrix, other)):
                    shift = -sum(r[c] for r, c in zip(matrix, other))
                    word ^= 1 << (j * PERIOD + shift % PERIOD)
        yield columns, word


def pack(row):
    v = 0
    for q in row:
        v |= 1 << q
    return v


def eliminate(rows):
    pivots = {}
    for value in rows:
        while value:
            q = value.bit_length() - 1
            if q not in pivots:
                pivots[q] = value
                break
            value ^= pivots[q]
    return pivots


def syndrome_masks(rows, n):
    inc = [0] * n
    for ri, row in enumerate(rows):
        b = 1 << ri
        for q in row:
            inc[q] |= b
    return inc


def syndrome(v, inc):
    s = 0
    while v:
        b = v & -v
        s ^= inc[b.bit_length() - 1]
        v ^= b
    return s


def block_hist(v):
    h = {}
    while v:
        b = v & -v
        q = b.bit_length() - 1
        h[q // PERIOD] = h.get(q // PERIOD, 0) + 1
        v ^= b
    return h


def block_offsets(v):
    out = {}
    while v:
        b = v & -v
        q = b.bit_length() - 1
        out.setdefault(q // PERIOD, []).append(q % PERIOD)
        v ^= b
    return {j: sorted(o) for j, o in out.items()}


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 60.0
    t0 = time.time()
    random.seed(20261228)

    xrows, zrows = expand()
    X = [pack(r) for r in xrows]
    Z = [pack(r) for r in zrows]
    assert len(X) == len(Z) == 508
    incX = syndrome_masks(xrows, N)   # qubit -> X-row mask (for Z-logical syndrome)
    incZ = syndrome_masks(zrows, N)

    # commutation spot check
    for r in X[:50]:
        assert syndrome(r, incZ) == 0
    rankX = len(eliminate(X))
    rankZ = len(eliminate(Z))
    print(f"instance: n={N} rankX={rankX} rankZ={rankZ} k={N-rankX-rankZ}", flush=True)

    # ---- regenerate cofactor pool and the weight-32 witness ----
    pool = []
    for cols, w in minors():
        pool.append((cols, w))
    print(f"cofactors: {len(pool)} five-block words, weights "
          f"min={min(w.bit_count() for _, w in pool)} "
          f"max={max(w.bit_count() for _, w in pool)}", flush=True)

    # documented path: cofactor on blocks {0,1,2,3,5}, toggle Z rows 13,429,244,388
    documented = None
    for cols, w in pool:
        if cols == (0, 1, 2, 3, 5):
            documented = w
            seq = [w.bit_count()]
            v = w
            for ri in (13, 429, 244, 388):
                v ^= Z[ri]
                seq.append(v.bit_count())
            print(f"documented path blocks={cols} start_w={seq[0]} "
                  f"toggle_weights={seq} final_blocks={sorted(block_hist(v))}", flush=True)
            documented = v
            break

    # beam search identical in spirit to rectangle.shorten()
    def beam(start_pool, rounds=5, width=1500, deadline=None):
        pool = {w: None for _, w in start_pool}
        best = None
        for _ in range(rounds):
            future = {}
            for v in pool:
                wc = v.bit_count()
                if best is None or wc < best.bit_count():
                    if syndrome(v, incX) == 0:
                        best = v
                if wc <= 32:
                    continue
                for row in Z:
                    if (v & row).bit_count() >= 2:
                        u = v ^ row
                        if u not in future:
                            future[u] = None
                if deadline and time.time() > deadline:
                    return best, pool
            pool = dict(sorted(future.items(), key=lambda kv: kv[0].bit_count())[:width])
            if not pool:
                break
        return best, pool

    best, _ = beam(pool, deadline=t0 + budget * 0.25)
    if best is None:
        best = documented
    print(f"beam witness weight={best.bit_count()} blocks={sorted(block_hist(best))}", flush=True)

    witness = best if best.bit_count() <= (documented.bit_count() if documented else 10**9) else documented
    w = witness
    print(f"witness: weight={w.bit_count()} syndrome_X={syndrome(w, incX)}", flush=True)
    piv = eliminate(Z)
    aug = eliminate(Z + [w])
    print(f"witness rank test: rankZ={len(piv)} rankZ+w={len(aug)} "
          f"logical={len(aug) > len(piv)}", flush=True)
    hist = block_hist(w)
    offs = block_offsets(w)
    print(f"witness block histogram: {dict(sorted(hist.items()))}", flush=True)
    for j in sorted(offs):
        o = offs[j]
        diffs = sorted({(b - a) % PERIOD for a in o for b in o if a < b})
        print(f"  block {j}: {len(o)} offsets {o}", flush=True)
        print(f"    pairwise diffs mod 127 ({len(diffs)}): {diffs[:40]}", flush=True)

    # ---- time-boxed search for weight < 32 ----
    deadline = t0 + budget
    bestv = w
    bestwt = w.bit_count()
    nodes = 0

    def consider(v):
        nonlocal bestv, bestwt, nodes
        nodes += 1
        wc = v.bit_count()
        if wc < bestwt and syndrome(v, incX) == 0:
            # confirm non-stabilizer before accepting
            if len(eliminate(Z + [v])) > rankZ:
                bestv, bestwt = v, wc
                print(f"  NEW BEST weight={wc} blocks={sorted(block_hist(v))} "
                      f"t={time.time()-t0:.1f}s", flush=True)
                return True
        return False

    # 1. greedy single-row descent + pair moves from the witness
    def descent(v, rng):
        improved = True
        while improved and time.time() < deadline:
            improved = False
            # best single row
            cand = None
            for row in Z:
                ov = (v & row).bit_count()
                if 2 * ov > 8:
                    u = v ^ row
                    if cand is None or u.bit_count() < cand.bit_count():
                        cand = u
            if cand is not None and cand.bit_count() < v.bit_count():
                v = cand
                improved = True
                consider(v)
                continue
            # pair moves: |v^r1^r2| via inclusion-exclusion
            bestpair = None
            rows = Z
            for a in range(len(rows)):
                ra = rows[a]
                ova = (v & ra).bit_count()
                for b in range(a + 1, len(rows)):
                    rb = rows[b]
                    ovb = (v & rb).bit_count()
                    both = (v & ra & rb).bit_count()
                    rab = (ra & rb).bit_count()
                    nw = v.bit_count() + 16 - 2 * (ova + ovb) - 2 * rab + 4 * both
                    if nw < v.bit_count():
                        u = v ^ ra ^ rb
                        if bestpair is None or nw < bestpair[0]:
                            bestpair = (nw, u)
                if time.time() > deadline:
                    break
            if bestpair and bestpair[0] < v.bit_count():
                v = bestpair[1]
                improved = True
                consider(v)
        return v

    v = descent(w, random)
    print(f"after descent+pair moves: weight={v.bit_count()} t={time.time()-t0:.1f}s", flush=True)

    # 2. randomized restarts: cofactor starts + random coset walks with annealing
    starts = [w for _, w in pool if w.bit_count() <= 44]
    random.shuffle(starts)
    si = 0
    while time.time() < deadline:
        if si < len(starts):
            v = starts[si]
            si += 1
        else:
            v = bestv
            # random perturbation: toggle k random rows with overlap >= 2
            for _ in range(random.randint(1, 4)):
                row = random.choice(Z)
                if (v & row).bit_count() >= 2:
                    v ^= row
        # annealed random walk in the coset
        cur = v
        T = 2.0
        steps = 0
        while time.time() < deadline and steps < 4000:
            steps += 1
            row = random.choice(Z)
            ov = (cur & row).bit_count()
            if ov < 2:
                continue
            u = cur ^ row
            du = u.bit_count() - cur.bit_count()
            if du <= 0 or random.random() < pow(2.718281828, -du / T):
                cur = u
                consider(cur)
            T *= 0.999
        v = descent(cur, random)
        consider(v)

    # 3. final wide beam from all cofactors, remaining time
    if time.time() < deadline:
        b2, _ = beam(pool, rounds=8, width=3000, deadline=deadline)
        if b2 is not None:
            consider(b2)
            v = descent(b2, random)
            consider(v)

    dt = time.time() - t0
    print(f"SEARCH DONE: best_weight={bestwt} (start 32) nodes={nodes} "
          f"seconds={dt:.1f} found_below_32={bestwt < 32} found_le_27={bestwt <= 27}", flush=True)
    print(f"best blocks: {dict(sorted(block_hist(bestv).items()))}", flush=True)

    # ---- cost model for certifying d >= 28 (exclusion through 27) ----
    import math
    raw = 1.0
    for wt in range(24, 27):
        raw *= (N - wt) / (wt + 1)
    print(f"cost model: raw subset growth C(1270,27)/C(1270,24) = {raw:.3e}; "
          f"excl-24 visited 6.02e9 nodes -> excl-27 estimate "
          f"{6.02e9 * raw:.2e} (raw) to {6.02e9 * raw * 0.01:.2e} (with pruning) nodes",
          flush=True)


if __name__ == "__main__":
    main()
