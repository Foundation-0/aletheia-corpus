#!/usr/bin/env python3
"""
M4 FLASH-QGK-GDN · Probe 3 — lean-ski #273 X2-split universality & minimum copy counts,
and MITNC 1-bit rational 3D chirality orientation witness + exact degenerate boundary.

INDEPENDENT zero-shared-code. Pure Python 3 (fractions/int/decimal). No bare asserts.

SF calculus (re-derived from the rule statements in SFReify.lean / the N5+M2 maps):
  terms: 'S' | 'F' | (f, a)   [left-associative application]
  S-rule:      ((((S,x),y),z))  -> ((x,z),(y,z))
  F-atomic:    ((((F,a),y),z))  -> y            if a in {'S','F'}
  F-compound:  ((((F,(u,v)),y),z)) -> ((z,u),v)  if gate(u,v) passes
  gates: 'full' (u atomic or u=(w,x) with w atomic — head-exposed arity<=2),
         'X' (first arg exactly X=('S','F')), 'all', 'none', 'full_no_X'
  strategy: deterministic leftmost-outermost (root, then left, then right) + full BFS.

Claims tested (ASTRA_ULTRA_QGK_SPIN6_GDN_GAP.md C1/C2/C5 + astra_n5_receipt.json):
  - eF2 = A B B (A=X X, B=A X) -> F in 7 steps; eS2 -> S in 23 (full gate)
  - X-only short witnesses: B(BB)X -> S in 10 steps (10 leaves), B(B(B(XB))) -> F in 15 (13 leaves)
  - census full n<=10 and X-only n<=13 (Catalan tree counts, NF_S/NF_F counts, max steps)
  - minimum copies: full SF first S at 10 (2 witnesses), first F at 8 (2 witnesses);
    X-only first S at 10 (1 witness), first F at 13 (1 witness)
  - confluence broken under unrestricted splitting (gate 'all') on F(F S S F) F F
  - gate theorem only-if: with X not in gate, no X-tree reaches S
  - chirality: integral witness 0,e1,2e2,3e3 (dists 1,4,9,5,10,13; vol 6 -> -6);
    own exact rational 12-point cloud; 1-bit necessity/sufficiency at affine rank 3;
    EXACT BOUNDARY: bit needed iff affine rank == 3; rank <= 2 -> mirror properly
    congruent (0 bits), all oriented volumes vanish identically;
    Pauli/Bargmann identity 4 tr(A(u)A(v)A(w)) = 1+u.v+v.w+w.u + i det[u,v,w]
"""
import json
import math
import sys
import time
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import comb

RESULTS = []


def check(name, cond, detail=""):
    ok = bool(cond)
    RESULTS.append({"name": name, "pass": ok, "detail": str(detail)})
    print(("PASS " if ok else "FAIL ") + name + ((" | " + str(detail)) if detail else ""), flush=True)
    return ok


S, F = "S", "F"
X = (S, F)  # X2 = S * F


def app(t, *xs):
    for x in xs:
        t = (t, x)
    return t


def leaves(t):
    if type(t) is str:
        return 1
    return leaves(t[0]) + leaves(t[1])


def xleaves(t):
    """Count X leaves (term == X)."""
    if t == X:
        return 1
    if type(t) is str:
        return 0
    return xleaves(t[0]) + xleaves(t[1])


# ----------------------------------------------------------------------------
# reducer
# ----------------------------------------------------------------------------
def make_reducer(gate):
    def gate_ok(a):
        """a = (u,v) first argument of F-compound rule."""
        u, v = a
        if gate == "all":
            return True
        if gate == "none":
            return False
        if gate == "X":
            return a == X
        exposed = type(u) is str or (type(u) is tuple and type(u[0]) is str)
        if gate == "full":
            return exposed
        if gate == "full_no_X":
            return exposed and a != X
        raise ValueError(gate)

    @lru_cache(maxsize=1 << 21)
    def step(t):
        if type(t) is str:
            return None
        p, z = t
        if type(p) is tuple and type(p[0]) is tuple:
            (head, a), y = p
            if head == S:
                return ((a, z), (y, z))
            if head == F:
                if type(a) is str:
                    return y
                if gate_ok(a):
                    u, v = a
                    return ((z, u), v)
        left = step(p)
        if left is not None:
            return (left, z)
        right = step(z)
        return None if right is None else (p, right)

    def all_reducts(t):
        """All one-step reducts (BFS branching)."""
        out = []
        if type(t) is str:
            return out
        p, z = t
        if type(p) is tuple and type(p[0]) is tuple:
            (head, a), y = p
            if head == S:
                out.append(((a, z), (y, z)))
            elif head == F:
                if type(a) is str:
                    out.append(y)
                elif gate_ok(a):
                    u, v = a
                    out.append(((z, u), v))
        for r in all_reducts(p):
            out.append((r, z))
        for r in all_reducts(z):
            out.append((p, r))
        return out

    def normalize(t, cap=600):
        count = 0
        while True:
            u = step(t)
            if u is None:
                return t, count
            t = u
            count += 1
            if count > cap:
                return None, count

    def bfs_shortest(t, target, max_depth=40):
        """Shortest reduction length t ->* target (BFS over all reducts)."""
        if t == target:
            return 0
        seen = {t}
        frontier = [t]
        for d in range(1, max_depth + 1):
            nxt = []
            for u in frontier:
                for r in all_reducts(u):
                    if r == target:
                        return d
                    if r not in seen:
                        seen.add(r)
                        nxt.append(r)
            frontier = nxt
            if not frontier:
                return None
        return None

    return step, all_reducts, normalize, bfs_shortest


@lru_cache(None)
def trees(n):
    if n == 1:
        return (X,)
    return tuple((l, r) for j in range(1, n) for l in trees(j) for r in trees(n - j))


# ----------------------------------------------------------------------------
# part 1: witnesses
# ----------------------------------------------------------------------------
def probe_witnesses():
    print("=== SKI-1. X2 basis witnesses (full gate + X-only gate) ===", flush=True)
    out = {}
    step_f, red_f, norm_f, bfs_f = make_reducer("full")
    step_x, red_x, norm_x, bfs_x = make_reducer("X")

    A = (X, X)
    B = (A, X)
    eF2 = app(A, B, B)                      # A * B * B  (8 X-leaves)
    eS2 = app(eF2, X, eF2, (eF2, eF2))      # eF2 * X * eF2 * (eF2 * eF2)
    check("SKI-1 eF2 has 8 X-leaves", xleaves(eF2) == 8, xleaves(eF2))
    nf, m = norm_f(eF2)
    check("SKI-1 eF2 ->* F in exactly 7 steps (full gate, LO strategy)", nf == F and m == 7,
          "nf=%s steps=%d" % (nf, m))
    d = bfs_f(eF2, F, max_depth=12)
    check("SKI-1 BFS shortest eF2 ->* F == 7", d == 7, "bfs depth=%s" % d)
    nf, m = norm_f(eS2)
    check("SKI-1 eS2 ->* S in exactly 23 steps (full gate, LO strategy)", nf == S and m == 23,
          "nf=%s steps=%d" % (nf, m))
    out["eF2_steps"] = 7
    out["eS2_steps"] = 23

    # X-only short witnesses
    short_s = app(B, (B, B), X)             # B (B B) X — 10 X-leaves
    short_f = (B, (B, (B, (X, B))))         # B (B (B (X B))) — 13 X-leaves
    check("SKI-2 short_s has 10 X-leaves", xleaves(short_s) == 10, xleaves(short_s))
    check("SKI-2 short_f has 13 X-leaves", xleaves(short_f) == 13, xleaves(short_f))
    nf, m = norm_x(short_s)
    check("SKI-2 X-only: B(BB)X ->* S in exactly 10 primitive steps", nf == S and m == 10,
          "nf=%s steps=%d" % (nf, m))
    nf, m = norm_x(short_f)
    check("SKI-2 X-only: B(B(B(XB))) ->* F in exactly 15 primitive steps", nf == F and m == 15,
          "nf=%s steps=%d" % (nf, m))
    out["short_s_steps"] = 10
    out["short_f_steps"] = 15

    # macro B t => t S F in exactly 2 primitive steps (X-only gate).
    # (t S F itself may still contain redexes inside t — the macro claim is only
    # about reaching t S F in 2 steps, not about normality.)
    ok = True
    details = []
    for t in ((B, B), B, S, X):
        bt = (B, t)
        # expected intermediate: F X A t ; expected final: t S F
        inter = app(app(app(F, X), A), t)
        final = app(t, S, F)
        u1 = step_x(bt)
        u2 = step_x(u1) if u1 is not None else None
        if not (u1 == inter and u2 == final):
            ok = False
            details.append((str(t)[:40], str(u1)[:60], str(u2)[:60]))
    check("SKI-3 macro B*t -> F X A t -> t S F in exactly 2 steps (X-only), 4 test args",
          ok, details)
    # replay the doc's macro-level derivation of B(BB)X ->* S: check the primitive
    # step sequence passes through the macro-level terms at the right positions
    seq = [short_s]
    t = short_s
    for _ in range(10):
        t = step_x(t)
        seq.append(t)
    macro_terms = [app(B, (B, B), X), app(app(B, B), S, F, X) if False else None]
    # expected macro-level chain: B(BB)X, B B S F X, B S F S F X, S S F F S F X, ...
    expected_macro = [
        app(B, (B, B), X),
        app(app(B, B), S, F, X),
        app(app(B, S), F, S, F, X) if False else app(B, S, F, S, F, X),
        app(S, S, F, F, S, F, X),
    ]
    # positions 0, 2, 4, 6 in the primitive sequence should be the macro terms
    pos_ok = (seq[0] == expected_macro[0] and seq[2] == expected_macro[1]
              and seq[4] == expected_macro[2] and seq[6] == expected_macro[3])
    check("SKI-3 primitive 10-step sequence passes through doc's macro-level terms "
          "at positions 0,2,4,6", pos_ok and seq[10] == S,
          "seq len %d, final %s" % (len(seq) - 1, seq[-1]))
    out["macro_replay_ok"] = bool(pos_ok and seq[10] == S)

    # congruence: app(e1,e2) ->* app(t1,t2)
    nf, m = norm_x((short_s, short_f))
    check("SKI-4 congruence: (short_s, short_f) ->* (S,F) = X under X-only gate",
          nf == X, "nf=%s steps=%d" % (nf, m))
    nf, m = norm_f((eF2, eF2))
    check("SKI-4 congruence: (eF2,eF2) ->* (F,F) under full gate", nf == (F, F),
          "nf=%s steps=%d" % (nf, m))
    return out


# ----------------------------------------------------------------------------
# part 2: census
# ----------------------------------------------------------------------------
CENSUS_CLAIM_FULL = [
    [1, 1, 0, 0, 0], [2, 1, 0, 0, 0], [3, 2, 0, 0, 1], [4, 5, 0, 0, 3],
    [5, 14, 0, 0, 4], [6, 42, 0, 0, 7], [7, 132, 0, 0, 11], [8, 429, 0, 2, 15],
    [9, 1430, 0, 7, 23], [10, 4862, 2, 33, 35],
]
CENSUS_CLAIM_XONLY = [
    [1, 1, 0, 0, 0], [2, 1, 0, 0, 0], [3, 2, 0, 0, 1], [4, 5, 0, 0, 3],
    [5, 14, 0, 0, 4], [6, 42, 0, 0, 7], [7, 132, 0, 0, 11], [8, 429, 0, 0, 15],
    [9, 1430, 0, 0, 23], [10, 4862, 1, 0, 35], [11, 16796, 4, 0, 47],
    [12, 58786, 15, 0, 71], [13, 208012, 59, 1, 107],
]


def run_census(gate, stop, claim, label):
    step, red, norm, bfs = make_reducer(gate)
    rows = []
    t0 = time.time()
    for n in range(1, stop + 1):
        ts = trees(n)
        catalan_ok = len(ts) == comb(2 * n - 2, n - 1) // n
        s = f = longest = 0
        divergent = 0
        for t in ts:
            nf, m = norm(t)
            if nf is None:
                divergent += 1
                continue
            if nf == S:
                s += 1
            if nf == F:
                f += 1
            if m > longest:
                longest = m
        rows.append([n, len(ts), s, f, longest])
        print("   %s n=%2d trees=%7d NF_S=%3d NF_F=%3d max_steps=%3d divergent=%d (%.1fs)"
              % (label, n, len(ts), s, f, longest, divergent, time.time() - t0), flush=True)
        if not catalan_ok:
            check("%s n=%d Catalan count" % (label, n), False, len(ts))
    ok = rows == claim
    check("%s census table == claim (all %d rows: trees/NF_S/NF_F/max_steps)"
          % (label, len(claim)), ok,
          "" if ok else "got %s" % rows)
    # minimum copies + witness counts
    first_s = next((r for r in rows if r[2] > 0), None)
    first_f = next((r for r in rows if r[3] > 0), None)
    return rows, first_s, first_f


def probe_census(max_n_xonly=13):
    print("=== SKI-5. census: full gate n<=10, X-only n<=%d ===" % max_n_xonly, flush=True)
    out = {}
    rows_f, fs_f, ff_f = run_census("full", 10, CENSUS_CLAIM_FULL, "full")
    check("SKI-5 full gate: first S at 10 copies with 2 witnesses",
          fs_f is not None and fs_f[0] == 10 and fs_f[2] == 2, fs_f)
    check("SKI-5 full gate: first F at 8 copies with 2 witnesses",
          ff_f is not None and ff_f[0] == 8 and ff_f[3] == 2, ff_f)
    out["full"] = rows_f
    rows_x, fs_x, ff_x = run_census("X", max_n_xonly,
                                     CENSUS_CLAIM_XONLY[:max_n_xonly], "X_only")
    if max_n_xonly >= 13:
        check("SKI-5 X-only: first S at 10 copies with 1 witness",
              fs_x is not None and fs_x[0] == 10 and fs_x[2] == 1, fs_x)
        check("SKI-5 X-only: first F at 13 copies with 1 witness",
              ff_x is not None and ff_x[0] == 13 and ff_x[3] == 1, ff_x)
    out["X_only"] = rows_x
    out["first_S_full"] = fs_f
    out["first_F_full"] = ff_f
    out["first_S_Xonly"] = fs_x
    out["first_F_Xonly"] = ff_x
    return out


# ----------------------------------------------------------------------------
# part 3: confluence + gate theorem directions
# ----------------------------------------------------------------------------
def probe_gates():
    print("=== SKI-6. confluence under splitting + gate theorem directions ===", flush=True)
    out = {}
    # C2 counterexample: bad = F (F S S F) F F
    a = app(F, S, S, F)
    bad = app(F, a, F, F)
    for gate in ("all", "full", "X"):
        step, red, norm, bfs = make_reducer(gate)
        reducts = red(bad)
        nfs = set()
        for r in reducts:
            nf, m = norm(r)
            nfs.add(nf)
        nf_self, m_self = norm(bad)
        nfs.add(nf_self)
        out[gate] = {"n_reducts": len(reducts), "distinct_NFs": sorted(str(x) for x in nfs)}
        print("   gate=%s: %d one-step reducts, distinct NFs: %s"
              % (gate, len(reducts), out[gate]["distinct_NFs"]), flush=True)
    check("SKI-6 gate 'all': confluence BROKEN on F(F S S F) F F (>=2 distinct NFs)",
          len(out["all"]["distinct_NFs"]) >= 2, out["all"])
    check("SKI-6 gate 'full': unique NF == F on same term",
          out["full"]["distinct_NFs"] == ["F"], out["full"])
    check("SKI-6 gate 'X': unique NF == F on same term",
          out["X"]["distinct_NFs"] == ["F"], out["X"])
    # gate theorem only-if: X not in gate => no X-tree reaches S
    step, red, norm, bfs = make_reducer("full_no_X")
    bad_trees = []
    for n in range(1, 10):
        for t in trees(n):
            nf, m = norm(t)
            if nf == S:
                bad_trees.append((n, t))
    check("SKI-7 only-if direction: gate full\\{X} — no X-tree with n<=9 leaves reaches S "
          "(conservation law holds)", not bad_trees, "violations: %d" % len(bad_trees))
    out["full_no_X_S_violations"] = len(bad_trees)
    # also gate 'none': the F-compound rule never fires (S-rule and F-atomic are
    # gate-independent and still fire); verify no X-tree reaches S or F for n<=8
    step, red, norm, bfs = make_reducer("none")
    reached = []
    for n in range(1, 9):
        for t in trees(n):
            nf, m = norm(t)
            if nf in (S, F):
                reached.append((n, nf))
    check("SKI-7 gate 'none': no X-tree with n<=8 leaves reaches S or F "
          "(F-compound split is necessary)", not reached, "violations: %d" % len(reached))
    # if direction: X in gate => S and F reachable (already shown by witnesses);
    # plus every small closed term reachable from some X-tree via congruence:
    # verify app(short_s, short_f) -> X etc. done in probe_witnesses (SKI-4).
    return out


# ----------------------------------------------------------------------------
# part 4: chirality
# ----------------------------------------------------------------------------
def sub3(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot3(a, b):
    return sum(x * y for x, y in zip(a, b))


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def dist2(p, q):
    return sum((x - y) ** 2 for x, y in zip(p, q))


def all_dist2(pts):
    return [dist2(p, q) for p, q in combinations(pts, 2)]


def affine_rank(pts):
    """Exact affine rank of a point cloud (rank of edge vectors from pts[0])."""
    base = pts[0]
    edges = [sub3(p, base) for p in pts[1:]]
    if not edges:
        return 0
    M = [[Fr(c) for c in e] for e in edges]
    # rank via fraction elimination
    M = [row[:] for row in M]
    nrows, ncols = len(M), 3
    rank = 0
    for col in range(ncols):
        piv = next((r for r in range(rank, nrows) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(nrows):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[rank])]
        rank += 1
    return rank


def oriented_vol(pts, i, j, k, l):
    """det[p_j-p_i, p_k-p_i, p_l-p_i] exact."""
    pi = pts[i]
    return det3([sub3(pts[j], pi), sub3(pts[k], pi), sub3(pts[l], pi)])


def lex_first_independent_triple(pts):
    """Lexicographically first ordered triple of edges (from pts[0]) with positive
    Gram minor — i.e. first affinely independent quadruple (0,j,k,l)."""
    n = len(pts)
    for j, k, l in combinations(range(1, n), 3):
        v = oriented_vol(pts, 0, j, k, l)
        if v != 0:
            return (0, j, k, l), v
    return None, Fr(0)


def gram_from_distances(pts):
    """Edge Gram matrix from squared distances via polarization (exact)."""
    n = len(pts)
    d2 = {}
    for i, j in combinations(range(n), 2):
        d2[(i, j)] = dist2(pts[i], pts[j])
    base = 0
    G = {}
    for i in range(1, n):
        for j in range(1, n):
            dij = d2[(min(i, j), max(i, j))] if i != j else Fr(0)
            G[(i, j)] = (d2[(0, i)] + d2[(0, j)] - dij) / 2 if i != j else d2[(0, i)]
    return G


def probe_chirality():
    print("=== CHIRAL. 1-bit orientation witness + exact boundary ===", flush=True)
    out = {}
    # --- integral witness ---
    pts = [(Fr(0), Fr(0), Fr(0)), (Fr(1), Fr(0), Fr(0)),
           (Fr(0), Fr(2), Fr(0)), (Fr(0), Fr(0), Fr(3))]
    mirror = [tuple(-x for x in p) for p in pts]
    d_orig = all_dist2(pts)
    d_mirr = all_dist2(mirror)
    check("CH1 integral witness: squared distances == [1,4,9,5,10,13] (lex pair order)",
          d_orig == [Fr(1), Fr(4), Fr(9), Fr(5), Fr(10), Fr(13)], d_orig)
    check("CH1 mirror has IDENTICAL distances (PSE numerator all zero => PSE_v1=0, PS_v1=1)",
          d_orig == d_mirr)
    v_orig = oriented_vol(pts, 0, 1, 2, 3)
    v_mirr = oriented_vol(mirror, 0, 1, 2, 3)
    check("CH1 oriented volume 6 -> -6 under mirror", v_orig == 6 and v_mirr == -6,
          (v_orig, v_mirr))
    # all edge lengths distinct => distance-preserving relabeling fixes every vertex
    sigs = []
    for i in range(4):
        sig = sorted(dist2(pts[i], pts[j]) for j in range(4) if j != i)
        sigs.append(sig)
    check("CH1 all four vertex distance-signatures distinct (unlabeled congruence also fails)",
          len(set(map(tuple, sigs))) == 4, sigs)
    out["integral"] = {"dists": [str(x) for x in d_orig], "vol": str(v_orig)}

    # --- own exact rational 12-point cloud (pure-Python LCG -> dyadic rationals) ---
    state = 2027

    def lcg():
        nonlocal state
        state = (1103515245 * state + 12345) % (2 ** 31)
        return state

    cloud = []
    for _ in range(12):
        p = tuple(Fr(lcg() % (2 ** 20), 2 ** 20) - Fr(1, 2) for _ in range(3))
        cloud.append(p)
    mirror = [tuple(-x for x in p) for p in cloud]
    d_orig = all_dist2(cloud)
    d_mirr = all_dist2(mirror)
    check("CH2 own rational 12-pt cloud: 66 squared distances all distinct",
          len(set(d_orig)) == 66, len(set(d_orig)))
    check("CH2 mirror: distances identical (PSE_v1 = 0 exactly, PS_v1 = 1)",
          d_orig == d_mirr)
    # formal-v1 PSE with alpha=1: mean |d_M - d_F|/(d_M+eps) = 0 exactly
    pse = sum(abs(a - b) for a, b in zip(d_orig, d_mirr)) / len(d_orig)
    check("CH2 formal-v1 PSE_v1 == 0 exactly (mean of zero numerators)", pse == 0, pse)
    trip, vol = lex_first_independent_triple(cloud)
    trip_m, vol_m = lex_first_independent_triple(mirror)
    check("CH2 cloud has affine rank 3 (independent quadruple exists)",
          trip is not None and vol != 0, "vol=%s" % vol)
    check("CH2 mirror negates the oriented volume exactly", vol_m == -vol and vol != 0,
          "vol=%s vol_m=%s" % (vol, vol_m))
    out["cloud"] = {"vol": str(vol), "vol_mirror": str(vol_m), "triple": trip,
                    "n_distinct_dists": len(set(d_orig))}

    # --- 1-bit necessity at rank 3: unique edge map Q has det -1 ---
    base = cloud[0]
    E = [[Fr(c) for c in sub3(cloud[i], base)] for i in (1, 2, 3)]   # 3x3 edge matrix
    # mirror edges
    Em = [[Fr(c) for c in sub3(mirror[i], mirror[0])] for i in (1, 2, 3)]
    # Q = Em * E^{-1} (exact): solve Q E = Em
    def mat_inv3(M):
        d = det3(M)
        if d == 0:
            return None
        # adjugate
        (a, b, c), (d_, e, f), (g, h, i) = M
        adj = [[e * i - f * h, c * h - b * i, b * f - c * e],
               [f * g - d_ * i, a * i - c * g, c * d_ - a * f],
               [d_ * h - e * g, b * g - a * h, a * e - b * d_]]
        return [[x / d for x in row] for row in adj]

    Einv = mat_inv3(E)
    Q = [[sum(Em[i][k] * Einv[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    # Q orthogonal?
    QtQ = [[sum(Q[k][i] * Q[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    is_orth = all(QtQ[i][j] == (Fr(1) if i == j else Fr(0)) for i in range(3) for j in range(3))
    detQ = det3(Q)
    check("CH3 rank-3: unique edge map Q (X -> mirror) is orthogonal with det Q == -1 EXACTLY",
          is_orth and detQ == -1, "detQ=%s orth=%s" % (detQ, is_orth))
    # Q maps centered cloud to centered mirror exactly
    c = tuple(sum(p[i] for p in cloud) / 12 for i in range(3))
    cm = tuple(-x for x in c)
    ok = True
    for p, pm in zip(cloud, mirror):
        y = sub3(p, c)
        qy = tuple(sum(Q[i][j] * y[j] for j in range(3)) for i in range(3))
        if qy != sub3(pm, cm):
            ok = False
    check("CH3 Q maps centered cloud to centered mirror exactly (labeled)", ok)
    out["rank3_detQ"] = str(detQ)

    # --- 1-bit sufficiency: equal distances + equal sign => proper congruence ---
    # proper rotation R (rational, det +1) + translation applied to cloud
    R = [[Fr(0), Fr(-1), Fr(0)], [Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(0), Fr(1)]]  # rot 90 deg about z
    check("CH4 test rotation det == +1", det3(R) == 1)
    t = (Fr(1, 3), Fr(-2, 7), Fr(5, 11))
    Y = [tuple(sum(R[i][j] * p[j] for j in range(3)) + t[i] for i in range(3)) for p in cloud]
    check("CH4 rotated+translated copy has identical distances", all_dist2(Y) == d_orig)
    tripY, volY = lex_first_independent_triple(Y)
    check("CH4 proper copy preserves orientation sign (volY == vol)", volY == vol,
          "%s vs %s" % (volY, vol))
    # reconstruct Q' from edge maps and verify det +1 and exact mapping
    EY = [[Fr(c) for c in sub3(Y[i], Y[0])] for i in (1, 2, 3)]
    EYinv = mat_inv3(EY)
    Qp = [[sum(E[i][k] * EYinv[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    # Qp maps Y-edges to X-edges; det should be +1
    detQp = det3(Qp)
    check("CH4 sufficiency: edge map between equal-distance equal-sign clouds has det == +1",
          detQp == 1, detQp)
    # mirror pair: signs differ -> correctly rejected by the bit
    check("CH4 mirror pair: signs differ (bit separates) — vol_m == -vol != vol",
          vol_m == -vol and vol_m != vol)

    # --- EXACT BOUNDARY: affine rank <= 2 => mirror properly congruent (0 bits) ---
    boundary = {}
    # rank 2, plane z=0
    plane_pts = [(Fr(1), Fr(2), Fr(0)), (Fr(3), Fr(-1), Fr(0)),
                 (Fr(-2), Fr(5), Fr(0)), (Fr(0), Fr(0), Fr(0)), (Fr(7), Fr(3), Fr(0))]
    # rank 2, plane x=y
    plane2_pts = [(Fr(a), Fr(a), Fr(c)) for a, c in
                  ((1, 2), (3, -1), (-2, 5), (0, 0), (7, 3))]
    # rank 1, line along x-axis
    line_pts = [(Fr(a), Fr(0), Fr(0)) for a in (1, 3, -2, 0, 7)]
    # rank 1, line along (1,1,0)
    line2_pts = [(Fr(a), Fr(a), Fr(0)) for a in (1, 3, -2, 0, 7)]
    # rank 0
    point_pts = [(Fr(2), Fr(3), Fr(5))] * 4
    # rank 3 random
    rank3_pts = cloud[:5]

    cases = [
        ("rank2_z0", plane_pts, [[Fr(-1), Fr(0), Fr(0)], [Fr(0), Fr(-1), Fr(0)], [Fr(0), Fr(0), Fr(1)]]),
        ("rank2_xeqy", plane2_pts, [[Fr(0), Fr(-1), Fr(0)], [Fr(-1), Fr(0), Fr(0)], [Fr(0), Fr(0), Fr(-1)]]),
        ("rank1_xaxis", line_pts, [[Fr(-1), Fr(0), Fr(0)], [Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(-1)]]),
        ("rank1_diag", line2_pts, [[Fr(-1), Fr(0), Fr(0)], [Fr(0), Fr(-1), Fr(0)], [Fr(0), Fr(0), Fr(1)]]),
        ("rank0_point", point_pts, [[Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1)]]),
    ]
    for name, pts_c, Rm in cases:
        r = affine_rank(pts_c)
        mir = [tuple(-x for x in p) for p in pts_c]
        d_eq = all_dist2(pts_c) == all_dist2(mir)
        detR = det3(Rm)
        # R acts as -I on the cloud (after centering): R(p - c) = -(p - c)
        cc = tuple(sum(p[i] for p in pts_c) / len(pts_c) for i in range(3))
        acts = all(
            tuple(sum(Rm[i][j] * (p[j] - cc[j]) for j in range(3)) for i in range(3))
            == tuple(-(p[i] - cc[i]) for i in range(3))
            for p in pts_c)
        # all oriented volumes vanish
        vols = [oriented_vol(pts_c, 0, j, k, l)
                for j, k, l in combinations(range(1, len(pts_c)), 3)]
        all_vol_zero = all(v == 0 for v in vols)
        boundary[name] = {"affine_rank": r, "detR": str(detR), "dist_eq": d_eq,
                          "R_acts_as_minus_I": acts, "all_vols_zero": all_vol_zero}
        check("CH5 %s: affine rank %d, det R == +1, R acts as -I on cloud, distances equal, "
              "all oriented volumes == 0 => mirror PROPERLY congruent (0 bits needed)"
              % (name, r),
              detR == 1 and acts and d_eq and all_vol_zero,
              boundary[name])
    # rank-3 contrast: no proper R exists (det of unique edge map is -1, shown in CH3)
    r3 = affine_rank(rank3_pts)
    vols3 = [oriented_vol(rank3_pts, 0, j, k, l)
             for j, k, l in combinations(range(1, len(rank3_pts)), 3)]
    check("CH5 rank-3 cloud: affine rank 3 and some oriented volume nonzero (bit well-defined "
          "and necessary)", r3 == 3 and any(v != 0 for v in vols3),
          "rank=%d nonzero vols=%d" % (r3, sum(1 for v in vols3 if v != 0)))
    out["boundary"] = boundary

    # degenerate-triple failure mode at rank 3: picking a coplanar quadruple gives sign 0
    # (silent bit loss). Construct a genuinely coplanar 4th point: p3 = p1 + p2 - p0
    # (so p3 - p0 = (p1-p0) + (p2-p0) lies in span(p1-p0, p2-p0)).
    degen = [cloud[0], cloud[1], cloud[2],
             tuple(cloud[1][i] + cloud[2][i] - cloud[0][i] for i in range(3))]
    v_deg = oriented_vol(degen, 0, 1, 2, 3)
    check("CH6 degenerate triple at rank-3 cloud: coplanar quadruple gives volume == 0 "
          "(naive bit = sign(0) silently drops orientation)", v_deg == 0, v_deg)
    out["degenerate_triple_vol"] = str(v_deg)

    # --- Pauli/Bargmann identity (exact complex rational arithmetic) ---
    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    SX = [[(Fr(0), Fr(0)), (Fr(1), Fr(0))], [(Fr(1), Fr(0)), (Fr(0), Fr(0))]]
    SY = [[(Fr(0), Fr(0)), (Fr(0), Fr(-1))], [(Fr(0), Fr(1)), (Fr(0), Fr(0))]]
    SZ = [[(Fr(1), Fr(0)), (Fr(0), Fr(0))], [(Fr(0), Fr(0)), (Fr(-1), Fr(0))]]
    I2 = [[(Fr(1), Fr(0)), (Fr(0), Fr(0))], [(Fr(0), Fr(0)), (Fr(1), Fr(0))]]

    def encode(u):
        # A(u) = (I + u.sigma)/2
        M = [[cadd(I2[i][j], cadd(cmul((u[0], Fr(0)), SX[i][j]),
                                   cadd(cmul((u[1], Fr(0)), SY[i][j]),
                                        cmul((u[2], Fr(0)), SZ[i][j])))) for j in range(2)]
             for i in range(2)]
        return [[cmul(x, (Fr(1, 2), Fr(0))) for x in row] for row in M]

    def mmul(A, B):
        return [[cadd(cmul(A[i][0], B[0][j]), cmul(A[i][1], B[1][j])) for j in range(2)]
                for i in range(2)]

    def mtr(A):
        return cadd(A[0][0], A[1][1])

    import random
    rng = random.Random(60660)
    ok_identity = True
    ok_pairwise = True
    ok_conj = True
    for _ in range(8):
        u = tuple(Fr(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(3))
        v = tuple(Fr(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(3))
        w = tuple(Fr(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(3))
        Au, Av, Aw = encode(u), encode(v), encode(w)
        tr = mtr(mmul(mmul(Au, Av), Aw))
        lhs = cmul((Fr(4), Fr(0)), tr)
        d = det3([list(u), list(v), list(w)])
        rhs_re = 1 + dot3(u, v) + dot3(v, w) + dot3(w, u)
        rhs = (rhs_re, d)
        if lhs != rhs:
            ok_identity = False
        # pairwise trace real: tr(A(u)A(v)) == (1+u.v)/2
        tp = mtr(mmul(Au, Av))
        if tp != ((1 + dot3(u, v)) / 2, Fr(0)):
            ok_pairwise = False
        # conjugation u -> (ux,-uy,uz) preserves pairwise, flips triple imag
        uc = (u[0], -u[1], u[2])
        vc = (v[0], -v[1], v[2])
        wc = (w[0], -w[1], w[2])
        tp_c = mtr(mmul(encode(uc), encode(vc)))
        tr_c = mtr(mmul(mmul(encode(uc), encode(vc)), encode(wc)))
        if tp_c != tp:
            ok_conj = False
        if cmul((Fr(4), Fr(0)), tr_c) != (rhs_re, -d):
            ok_conj = False
    check("CH7 Pauli identity: 4 tr(A(u)A(v)A(w)) == 1+u.v+v.w+w.u + i det[u,v,w] (8 random rational triples)",
          ok_identity)
    check("CH7 pairwise tr(A(u)A(v)) == (1+u.v)/2 real (QGK pair overlap)", ok_pairwise)
    check("CH7 complex conjugation (reflection) preserves pairwise overlaps and negates "
          "the imaginary triple trace (orientation bit invisible to pairwise fidelities)",
          ok_conj)
    out["pauli"] = {"identity": ok_identity, "pairwise_real": ok_pairwise, "conj": ok_conj}
    return out


# ----------------------------------------------------------------------------
def main():
    max_n = 13
    if len(sys.argv) > 1:
        max_n = int(sys.argv[1])
    t0 = time.time()
    W = probe_witnesses()
    C = probe_census(max_n)
    G = probe_gates()
    CH = probe_chirality()
    n_pass = sum(1 for r in RESULTS if r["pass"])
    n_fail = sum(1 for r in RESULTS if not r["pass"])
    summary = {
        "probe": "m4_probe3_ski_chirality",
        "checks_pass": n_pass, "checks_fail": n_fail,
        "elapsed_s": round(time.time() - t0, 1),
        "witnesses": W, "census": C, "gates": G, "chirality": CH,
        "results": RESULTS,
    }
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi506/m4_flash_qgk_gdn/m4_probe3_results.json", "w") as f:
        json.dump(summary, f, indent=2, default=str)
    print("\n==== probe3: %d PASS, %d FAIL (%.1fs) ====" % (n_pass, n_fail, time.time() - t0))
    if n_fail:
        sys.exit(1)


if __name__ == "__main__":
    main()
