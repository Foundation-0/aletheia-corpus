#!/usr/bin/env python3
"""Pair-based exact DD vertex enumeration (standard double description).

Q = {y : <y, C[i]> <= 2}, C integer vectors in Z^8.
New vertices arise on edges (kept u, removed v) with S = A_u cap A_v rank 7;
we enumerate pairs (u, v) via constraint indexing, then 7-subsets of the
(intersection) with span dedup. Checkpointing for chunked runs.
"""
import sys
import time
import json
import os
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def dot_int(X, w):
    s = 0
    for a, b in zip(X, w):
        s += a * b
    return s


def solve_system(rows, rhs):
    n = len(rows)
    M = [[F(c) for c in row] + [F(b)] for row, b in zip(rows, rhs)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col] / pv
                M[r] = [a - factor * b for a, b in zip(M[r], M[col])]
    x = []
    for i in range(n):
        if M[i][i] == 0:
            return None
        x.append(M[i][n] / M[i][i])
    D = 1
    for v in x:
        d = v.denominator
        D = D * d // gcd(D, d)
    X = tuple(int(v * D) for v in x)
    g = 0
    for c in X:
        g = gcd(g, abs(c))
    g = gcd(g, D)
    if g > 1:
        X = tuple(c // g for c in X)
        D //= g
    if D < 0:
        X = tuple(-c for c in X)
        D = -D
    return (X, D)


def rank_int(rows):
    M = [[F(c) for c in row] for row in rows]
    n = len(M)
    if n == 0:
        return 0
    m = len(M[0])
    rank = 0
    for col in range(m):
        piv = None
        for r in range(rank, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        for r in range(n):
            if r != rank and M[r][col] != 0:
                factor = M[r][col] / pv
                M[r] = [a - factor * b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == n:
            break
    return rank


def span_sig(rows):
    M = [list(r) for r in rows]
    n = len(M)
    m = len(M[0])
    rank = 0
    for col in range(m):
        piv = None
        for r in range(rank, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        for r in range(n):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a * pv - f * b for a, b in zip(M[r], M[rank])]
        g = 0
        for c in M[rank]:
            g = gcd(g, abs(c))
        if g > 1:
            M[rank] = [c // g for c in M[rank]]
        if M[rank][col] < 0:
            M[rank] = [-c for c in M[rank]]
        rank += 1
        if rank == n:
            break
    return tuple(tuple(r) for r in M[:rank])


def dd_run(C, init_upto, init_verts, checkpoint=None, cp_every=10, tlog=None):
    verts = dict(init_verts)
    total = len(C)
    t0 = time.time()
    for k in range(init_upto, total):
        w = C[k]
        kept = {}
        removed = []
        for key, A in verts.items():
            X, D = key
            val = dot_int(X, w) - 2 * D
            if val > 0:
                removed.append((key, A))
            else:
                if val == 0:
                    A = A | {k}
                kept[key] = A
        # index kept vertices by constraint (only constraints appearing in
        # removed active sets are needed)
        needed = set()
        for key, A in removed:
            needed |= A
        kept_at = {i: [] for i in needed}
        for key, A in kept.items():
            for i in (A & needed):
                kept_at[i].append(key)
        cands = {}
        nsolve = 0
        npairs = 0
        seen_subsets = set()
        seen_spans = set()
        sig_cache = {}
        for vkey, Av in removed:
            partners = set()
            for i in Av:
                partners.update(kept_at.get(i, ()))
            for ukey in partners:
                Au = kept[ukey]
                inter = Au & Av
                if len(inter) < 7:
                    continue
                npairs += 1
                inter_l = sorted(inter)
                if rank_int([C[i] for i in inter_l]) < 7:
                    continue
                for S in combinations(inter_l, 7):
                    if k in S:
                        continue
                    if S in seen_subsets:
                        continue
                    seen_subsets.add(S)
                    sig = sig_cache.get(S)
                    if sig is None:
                        sig = span_sig([C[i] for i in S])
                        sig_cache[S] = sig
                    if sig in seen_spans:
                        continue
                    seen_spans.add(sig)
                    sol = solve_system([C[i] for i in S] + [w], [2] * 8)
                    nsolve += 1
                    if sol is None:
                        continue
                    Xn, Dn = sol
                    ok = True
                    for j in range(k + 1):
                        if dot_int(Xn, C[j]) > 2 * Dn:
                            ok = False
                            break
                    if not ok:
                        continue
                    A_x = frozenset(j for j in range(k + 1)
                                    if dot_int(Xn, C[j]) == 2 * Dn)
                    if len(A_x) < 8:
                        continue
                    if rank_int([C[j] for j in A_x]) < 8:
                        continue
                    if (Xn, Dn) in cands:
                        cands[(Xn, Dn)] = cands[(Xn, Dn)] | A_x
                    else:
                        cands[(Xn, Dn)] = A_x
        for key, A in cands.items():
            if key in kept:
                kept[key] = kept[key] | A
            else:
                kept[key] = A
        verts = kept
        if tlog is not None and (k % 10 == 0 or k == total - 1):
            tlog.write("k=%d/%d V=%d rem=%d new=%d pairs=%d solves=%d t=%.1f\n"
                       % (k + 1, total, len(verts), len(removed), len(cands),
                          npairs, nsolve, time.time() - t0))
            tlog.flush()
        if checkpoint and (k % cp_every == 0 or k == total - 1):
            save_checkpoint(checkpoint, C, k + 1, verts)
    return verts


def save_checkpoint(path, C, k, verts):
    data = {
        "k": k,
        "C": [list(c) for c in C],
        "verts": [[list(X), D, sorted(A)] for (X, D), A in verts.items()],
    }
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f)
    os.replace(tmp, path)


def load_checkpoint(path):
    with open(path) as f:
        data = json.load(f)
    C = [tuple(c) for c in data["C"]]
    verts = {}
    for X, D, A in data["verts"]:
        verts[(tuple(X), D)] = frozenset(A)
    return C, data["k"], verts


def units_coxeter(a=1):
    LINES = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]

    def transpose(i):
        return {0: a, a: 0}.get(i, i)
    planes = set()
    for t in LINES:
        m = 0
        for i in (0,) + t:
            m |= 1 << transpose(i)
        planes.add(m)
    code = set(planes) | {255 - x for x in planes} | {0, 255}
    S = {tuple((m >> i) & 1 for i in range(8)) for m in code}
    W = []
    for i in range(8):
        for s in (1, -1):
            p = [0] * 8
            p[i] = 2 * s
            if tuple(v % 2 for v in p) in S:
                W.append(tuple(p))
    for quad in combinations(range(8), 4):
        for signs in product((1, -1), repeat=4):
            p = [0] * 8
            for c, s in zip(quad, signs):
                p[c] = s
            if tuple(v % 2 for v in p) in S:
                W.append(tuple(p))
    return sorted(set(W))


def cube_init(C, box_idx):
    verts = {}
    for signs in product((1, -1), repeat=8):
        X = tuple(signs)
        A = frozenset(i for i in box_idx if dot_int(X, C[i]) == 2)
        verts[(X, 1)] = A
    return verts


def find_box(C):
    box = []
    for i, w in enumerate(C):
        nz = [(j, c) for j, c in enumerate(w) if c != 0]
        if len(nz) == 1 and abs(nz[0][1]) == 2:
            box.append(i)
    return box


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "run"
    ckpt = sys.argv[2] if len(sys.argv) > 2 else "hull_ckpt.json"
    if mode == "run":
        W = units_coxeter(1)
        C0 = sorted(W)
        box = find_box(C0)
        box_set = set(box)
        rest = [i for i in range(len(C0)) if i not in box_set]
        order = box + rest
        C = [C0[i] for i in order]
        box2 = list(range(len(box)))
        if os.path.exists(ckpt):
            Ck, k, verts = load_checkpoint(ckpt)
            if Ck == C and k < len(C):
                print("resuming from k=%d with %d vertices" % (k, len(verts)))
                with open("hull_run.log", "a") as tlog:
                    dd_run(C, k, verts, checkpoint=ckpt, tlog=tlog)
                Ck, k, verts = load_checkpoint(ckpt)
                print("FINAL vertices: %d (k=%d)" % (len(verts), k))
                return
        init = cube_init(C, box2)
        with open("hull_run.log", "w") as tlog:
            dd_run(C, len(box2), init, checkpoint=ckpt, tlog=tlog)
        Ck, k, verts = load_checkpoint(ckpt)
        print("FINAL vertices: %d (k=%d)" % (len(verts), k))
    elif mode == "final":
        C, k, verts = load_checkpoint(ckpt)
        print("checkpoint k=%d vertices=%d" % (k, len(verts)))


if __name__ == "__main__":
    main()
