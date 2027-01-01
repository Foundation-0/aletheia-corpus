#!/usr/bin/env python3
"""probe1_p3_cliques.py — M6-FLASH audit, Task 1a core:
Exhaustive exact determination of the M=1 multilinear polarization ceiling
at p=3 over F_3 and F_9 (max size of a multiset of vectors v_i in K^3 with
perm(v_i,v_j,v_k) = 1 on all distinct-index triples), plus the stabilizer
of the permanent form T (used for search normalization), plus independent
brute-force cross-verification over F_3.

M_K(3,a) = 1  iff  such a clique of size a exists over K.
Neon claims: max = 6 = 3*2 over F_3, failing at a = 7.
Mission: does the ceiling hold over F_9 / F_27 (extension fields)?

All checks exact; 0 bare asserts (check() raises).
"""

import sys, os, time
from itertools import combinations, combinations_with_replacement
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m6flash_dp_lib import (GF, make_F3, make_F9, make_F27, check, CheckFailure,
                            vec_index, dot, cross3, perm3, T3, CliqueSearch)

OUT = []


def log(s):
    print(s, flush=True)
    OUT.append(s)


# ---------------------------------------------------------------------------
# Part 0: the permanent form T on K^3 and its stabilizer over F_3
# ---------------------------------------------------------------------------

def mat_mul_vec(K, g, v):
    """g: 3x3 matrix (list of rows) over K; v: tuple of 3."""
    return tuple(K.add(K.add(K.mul(g[i][0], v[0]), K.mul(g[i][1], v[1])),
                       K.mul(g[i][2], v[2])) for i in range(3))


def det3(K, g):
    return K.sub(K.add(K.mul(g[0][0], K.sub(K.mul(g[1][1], g[2][2]), K.mul(g[1][2], g[2][1]))),
                       K.mul(g[0][1], K.sub(K.mul(g[1][0], g[2][2]), K.mul(g[1][2], g[2][0])))),
                 K.mul(g[0][2], K.sub(K.mul(g[1][0], g[2][1]), K.mul(g[1][1], g[2][0]))))


def stabilizer_T(K):
    """Brute-force Stab(T) = {g in GL_3(K) : T(gu,gv,gw) = T(u,v,w) for all
    u,v,w} and the similitude character chi(g) with T(g.) = chi(g) T(.).
    Tested on all basis triples (i<=j<=k) plus random vectors."""
    import random
    rnd = random.Random(12345)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    triples = [(i, j, k) for i in range(3) for j in range(i, 3) for k in range(j, 3)]
    Tbas = {}
    for (i, j, k) in triples:
        Tbas[(i, j, k)] = T3(K, basis[i], basis[j], basis[k])
    stab = []
    simils = {}
    elems = list(range(K.q))
    cnt = 0
    for a in elems:
        for b in elems:
            for c in elems:
                for d in elems:
                    for e in elems:
                        for f in elems:
                            for g_ in elems:
                                for h in elems:
                                    for i_ in elems:
                                        M = [[a, b, c], [d, e, f], [g_, h, i_]]
                                        if det3(K, M) == 0:
                                            continue
                                        cnt += 1
                                        # chi from the (0,1,2) triple
                                        imgs = [mat_mul_vec(K, M, basis[t]) for t in range(3)]
                                        chi = None
                                        ok = True
                                        for (i, j, k) in triples:
                                            t = T3(K, imgs[i], imgs[j], imgs[k])
                                            tb = Tbas[(i, j, k)]
                                            if tb == 0:
                                                if t != 0:
                                                    ok = False
                                                    break
                                            else:
                                                # tb = 1 (only (0,1,2))
                                                if chi is None:
                                                    chi = t
                                                elif t != chi:
                                                    ok = False
                                                    break
                                        if not ok:
                                            continue
                                        # random vector check
                                        for _ in range(20):
                                            u = tuple(rnd.choice(elems) for _ in range(3))
                                            v = tuple(rnd.choice(elems) for _ in range(3))
                                            w = tuple(rnd.choice(elems) for _ in range(3))
                                            lhs = T3(K, mat_mul_vec(K, M, u), mat_mul_vec(K, M, v), mat_mul_vec(K, M, w))
                                            rhs = K.mul(chi, T3(K, u, v, w))
                                            if lhs != rhs:
                                                ok = False
                                                break
                                        if not ok:
                                            continue
                                        simils[chi] = simils.get(chi, 0) + 1
                                        if chi == 1:
                                            stab.append(M)
    return stab, simils, cnt


def orbits_of_group(K, group, vectors):
    """Orbits of a matrix group (list of 3x3 matrices over the prime subfield)
    acting on the given list of vectors (tuples over K)."""
    seen = set()
    orbits = []
    for v in vectors:
        if v in seen:
            continue
        orb = set()
        stack = [v]
        while stack:
            x = stack.pop()
            if x in orb:
                continue
            orb.add(x)
            for g in group:
                y = mat_mul_vec(K, g, x)
                if y not in orb:
                    stack.append(y)
        seen |= orb
        orbits.append(sorted(orb))
    return orbits


# ---------------------------------------------------------------------------
# Part 1: F_3 exhaustive
# ---------------------------------------------------------------------------

def probe_F3():
    log("=== PART 1: F_3 exhaustive M=1 clique ceiling (p=3) ===")
    K = make_F3()
    t0 = time.time()
    cs = CliqueSearch(K, 3, lambda u, v: cross3(K, u, v))
    log(f"  vectors in F_3^3: {cs.N} (nonzero {len(cs.nonzero)})")
    best, nodes = cs.search()
    log(f"  DFS max clique size over F_3: {len(best)}  (nodes={nodes}, {time.time()-t0:.1f}s)")
    log(f"  witness (vector indices): {best}")
    log(f"  witness vectors: {[cs.vecs[i] for i in best]}")
    cs.verify_clique(best)
    log("  witness verified exactly (all C(6,3) triples have perm = 1)")

    # Neon's witness from probe_weaver_jordan_rank_sieve.py
    neon = [(0, 1, 1), (0, 1, 1), (2, 0, 1), (2, 0, 1), (2, 1, 0), (2, 1, 0)]
    nidx = [cs.idx[v] for v in neon]
    cs.verify_clique(nidx)
    log("  Neon's published witness [(0,1,1)x2,(2,0,1)x2,(2,1,0)x2] verified exactly")

    # Independent brute-force cross-check: NO multiset of size 7 (values may
    # repeat at most twice) is a clique.  Enumerate all multisets of size 7
    # from the 26 nonzero vectors with multiplicity <= 2 via
    # combinations_with_replacement on the 26 vectors choose 7, then filter.
    t0 = time.time()
    nz = cs.nonzero
    vecs = cs.vecs
    # precompute pair -> bitset of valid third vectors
    Q = {}
    for a in nz:
        for b in nz:
            Q[(a, b)] = cs.Q(a, b)
    full7 = (1 << cs.N) - 1
    checked = 0
    found7 = None
    # multisets of size 7 with mult <= 2: choose which values are doubled
    # iterate combinations_with_replacement over 26 values taken 7 at a time
    # is C(32,7)=3.4M; filter mult<=2 quickly.
    for combo in combinations_with_replacement(range(len(nz)), 7):
        cnt = Counter(combo)
        if max(cnt.values()) > 2:
            continue
        checked += 1
        idxs = [nz[i] for i in combo]
        bits = 0
        for i in idxs:
            bits |= (1 << i)
        ok = True
        for x, y in combinations(idxs, 2):
            if bits & ~Q[(x, y)]:
                ok = False
                break
        if ok:
            # also need pairs (x,x) for doubled values
            for x in set(idxs):
                if idxs.count(x) == 2:
                    if bits & ~Q[(x, x)]:
                        ok = False
                        break
        if ok:
            found7 = idxs
            break
    log(f"  brute-force cross-check: {checked} multisets of size 7 (mult<=2) examined, "
        f"clique of size 7 found: {found7 is not None}  ({time.time()-t0:.1f}s)")
    check(found7 is None, "F_3 brute force found a 7-clique but DFS did not!")
    check(len(best) == 6, f"expected DFS max 6 over F_3, got {len(best)}")
    log("  RESULT F_3: max M=1 clique = 6 = 3*(3-1) exactly; NO 7-clique over F_3.")
    log("  => M_{F_3}(3,7) >= 2 (exact, exhaustive).")
    return cs, best


# ---------------------------------------------------------------------------
# Part 2: stabilizer of T over F_3 and orbits (normalization for F_9 search)
# ---------------------------------------------------------------------------

def probe_stab():
    log("=== PART 2: stabilizer/similitude group of the permanent form T over F_3 ===")
    K = make_F3()
    t0 = time.time()
    stab, simils, glcount = stabilizer_T(K)
    log(f"  |GL_3(F_3)| = {glcount}; similitude character counts chi -> #g: {simils}")
    log(f"  |Stab(T)| = {len(stab)}  ({time.time()-t0:.1f}s)")
    # orbits on nonzero vectors of F_3^3
    vecs, idx = vec_index(K, 3)
    nzvecs = [v for v in vecs if any(x != 0 for x in v)]
    orbs = orbits_of_group(K, stab, nzvecs)
    log(f"  orbits of Stab(T) on F_3^3\\0: {len(orbs)} orbits, sizes {sorted(len(o) for o in orbs)}")
    for o in orbs:
        log(f"    rep {o[0]}  (size {len(o)})")
    return stab, orbs


# ---------------------------------------------------------------------------
# Part 3: F_9 exhaustive with Stab-normalization
# ---------------------------------------------------------------------------

def _f9_worker(args):
    rep, stab_mats = args
    K = make_F9()
    vecs, idx = vec_index(K, 3)
    zero = tuple([0, 0, 0])
    # custom order: rep first, then all other nonzero in default order, zero last
    order = [rep] + [v for v in vecs if v != rep and v != zero] + [zero]
    cs = CliqueSearch(K, 3, lambda u, v: cross3(K, u, v), order=order)
    best, nodes = cs.search(first_choices=[0])
    return (rep, len(best), best, nodes, [cs.vecs[i] for i in best])


def probe_F9(stab):
    log("=== PART 3: F_9 exhaustive M=1 clique ceiling (p=3) ===")
    K = make_F9()
    vecs, idx = vec_index(K, 3)
    nzvecs = [v for v in vecs if any(x != 0 for x in v)]
    log(f"  nonzero vectors in F_9^3: {len(nzvecs)}")
    t0 = time.time()
    orbs = orbits_of_group(K, stab, nzvecs)
    log(f"  orbits of Stab(T) (F_3 matrices) on F_9^3\\0: {len(orbs)} "
        f"(sizes {sorted(len(o) for o in orbs)})  [{time.time()-t0:.1f}s]")
    reps = [o[0] for o in orbs]
    log(f"  running normalized DFS from {len(reps)} orbit representatives...")
    t0 = time.time()
    import multiprocessing as mp
    ctx = mp.get_context("fork")
    results = []
    with ctx.Pool(min(16, len(reps))) as pool:
        for res in pool.imap_unordered(_f9_worker, [(r, stab) for r in reps]):
            results.append(res)
            log(f"    rep {res[0]}: max clique containing rep = {res[1]} (nodes={res[3]})")
    gmax = max(r[1] for r in results)
    log(f"  GLOBAL max M=1 clique over F_9: {gmax}  ({time.time()-t0:.1f}s)")
    for r in results:
        if r[1] == gmax:
            log(f"  max witness via rep {r[0]}: {r[4]}")
            # verify exactly in a fresh search object
            cs = CliqueSearch(K, 3, lambda u, v: cross3(K, u, v))
            idxs = [cs.idx[v] for v in r[4]]
            cs.verify_clique(idxs)
            log("    witness verified exactly (all triples perm = 1)")
            break
    if gmax >= 7:
        log("  *** MAJOR: M=1 clique of size >= 7 EXISTS over F_9 — Neon's F_3 ceiling does NOT extend!")
    else:
        log("  RESULT F_9: max M=1 clique = %d; no 7-clique over F_9 (exhaustive, Stab-normalized)." % gmax)
        log("  => M_{F_9}(3,7) >= 2 (exact, exhaustive over F_9).")
    return gmax


# ---------------------------------------------------------------------------

def main():
    log("M6-FLASH probe1: p=3 M=1 polarization ceiling over F_3 / F_9")
    log(f"python {sys.version}")
    cs3, best3 = probe_F3()
    stab, orbs = probe_stab()
    gmax9 = probe_F9(stab)
    log("=== probe1 DONE ===")
    log(f"SUMMARY: max M=1 clique F_3 = {len(best3)}; F_9 = {gmax9}")


if __name__ == "__main__":
    main()
