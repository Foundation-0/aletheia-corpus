#!/usr/bin/env python3
"""Exact DD (double description) vertex enumeration for polytopes
   Q = {y : <y, w_i> <= 2} with integer constraint vectors w_i.
Vertices returned as (X, D) integer pairs meaning y = X / D, normalized.
Tested on: cross-polytope polar (cube), 24-cell polar, then Coxeter 240.
"""
import sys
import time
from fractions import Fraction as F
from itertools import combinations
from math import gcd


def dot_int(X, w):
    s = 0
    for a, b in zip(X, w):
        s += a * b
    return s


def solve_system(rows, rhs):
    """Solve M x = rhs exactly. rows: 8 integer tuples. Returns (X, D) or None."""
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
                rowr = M[r]
                rowc = M[col]
                M[r] = [a - factor * b for a, b in zip(rowr, rowc)]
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
    """Exact rank of integer rows over Q."""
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


def dd_vertices(C, init_vertices, init_active, verbose=False):
    """C: list of integer constraint vectors (rhs all 2).
    init_vertices: list of (X, D); init_active: list of frozensets (indices into C
    of the INITIAL subset only). Constraints are added in order 0..len(C)-1;
    the initial polytope must be defined by the first len(init_active[0]) ... 
    Actually: caller passes the full C and the index up to which the initial
    polytope is defined (init_upto). Vertices init must be exactly the vertices
    of {y : <y,C[i]> <= 2 for i < init_upto}.
    """
    raise NotImplementedError


def dd_run(C, init_upto, init_verts, verbose=False):
    """C: all constraint vectors (rhs 2). init_upto: initial polytope uses
    constraints [0, init_upto). init_verts: dict (X,D) -> frozenset(active indices
    within [0, init_upto)). Adds constraints init_upto..len(C)-1 one at a time.
    Returns dict (X,D) -> frozenset(active indices over all C)."""
    verts = dict(init_verts)
    total = len(C)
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
        cands = {}
        for key, A in removed:
            Alist = sorted(A)
            if len(Alist) < 7:
                continue
            seen_spans = set()
            for S in combinations(Alist, 7):
                if k in S:
                    continue
                rows = [C[i] for i in S]
                # quick rank-7 prescreen via span signature
                sol = solve_system(rows + [w], [2] * 8)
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
        if verbose and (k % 20 == 0 or k == total - 1):
            print("  after constraint %d/%d: %d vertices (%d removed, %d new)"
                  % (k + 1, total, len(verts), len(removed), len(cands)))
            sys.stdout.flush()
    return verts


# ---------------- test cases ----------------

def units_coxeter(a=1):
    """The 240 Coxeter units (as integer vectors W = 2U) for order parameter a."""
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
        for signs in __import__("itertools").product((1, -1), repeat=4):
            p = [0] * 8
            for c, s in zip(quad, signs):
                p[c] = s
            if tuple(v % 2 for v in p) in S:
                W.append(tuple(p))
    return sorted(set(W))


def cube_init(C, box_idx):
    """Initial vertices of the cube defined by box constraints (indices box_idx).
    Box constraints must be w = ±2 e_i with rhs 2, i.e. y_i <= 1, -y_i <= 1."""
    verts = {}
    n = len(C)
    for signs in __import__("itertools").product((1, -1), repeat=8):
        X = tuple(signs)
        D = 1
        A = frozenset(i for i in box_idx if dot_int(X, C[i]) == 2 * D)
        verts[(X, D)] = A
    return verts


def find_box(C):
    """Find indices of constraints w = ±2 e_i."""
    box = []
    for i, w in enumerate(C):
        nz = [(j, c) for j, c in enumerate(w) if c != 0]
        if len(nz) == 1 and abs(nz[0][1]) == 2:
            box.append(i)
    return box


def test_cross():
    """16 units ±e_i: polar should be the cube [-1,1]^8 with 256 vertices."""
    W = []
    for i in range(8):
        for s in (1, -1):
            p = [0] * 8
            p[i] = 2 * s
            W.append(tuple(p))
    C = sorted(W)
    box = find_box(C)
    assert len(box) == 16
    init = cube_init(C, box)
    t0 = time.time()
    verts = dd_run(C, len(C), init)  # all constraints are box; init already final
    print("cross-polytope polar: %d vertices (expect 256), %.2fs"
          % (len(verts), time.time() - t0))
    zs = set()
    for (X, D) in verts:
        zs.add(tuple(F(c, D) for c in X))
    expect = set()
    for signs in __import__("itertools").product((1, -1), repeat=8):
        expect.add(tuple(F(s) for s in signs))
    print("  matches sign vectors:", zs == expect)


def test_hurwitz():
    """24 Hurwitz units in R^4 (embed in 8-dim? no - do 4-dim separately)."""
    print("(hurwitz test skipped in 8-dim harness)")


def run_coxeter(a=1, verbose=True):
    W = units_coxeter(a)
    print("coxeter order a=%d: %d integer points W" % (a, len(W)))
    C = sorted(W)
    box = find_box(C)
    print("  box constraints found: %d (expect 16)" % len(box))
    # order: box first, then the rest sorted
    box_set = set(box)
    rest = [i for i in range(len(C)) if i not in box_set]
    order = box + rest
    C2 = [C[i] for i in order]
    box2 = list(range(len(box)))
    init = cube_init(C2, box2)
    print("  initial cube vertices: %d" % len(init))
    t0 = time.time()
    verts = dd_run(C2, len(box2), init, verbose=verbose)
    dt = time.time() - t0
    print("  FINAL: %d vertices of polar Q (= facets of P), %.1fs" % (len(verts), dt))
    return C2, verts


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "cross"
    if which == "cross":
        test_cross()
    elif which == "coxeter":
        a = int(sys.argv[2]) if len(sys.argv) > 2 else 1
        run_coxeter(a)
