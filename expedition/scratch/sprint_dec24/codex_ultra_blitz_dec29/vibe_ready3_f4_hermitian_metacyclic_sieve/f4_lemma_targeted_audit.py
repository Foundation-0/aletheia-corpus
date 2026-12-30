#!/usr/bin/env python3
"""FIXED targeted audit of the F4 Hermitian extension-license lemma (v2).

WHY v1 FAILED ("AUDIT_FAILURE: no non-extendable odd-d code found"):
  v1 sampled 60000 RANDOM systematic codes (n<=12, k<=4).  Non-extendability at
  odd d requires the min-weight messages to block EVERY hyperplane of
  PG(k-1,4) (a blocking set) without containing a full projective line (a full
  line forces a 2-dim subcode with all 15 nonzero words of weight d, and
  15d = 12n' forces 4|d).  Random codes almost never have that many min-weight
  words; for k=2 it is mathematically IMPOSSIBLE at odd d; the exhaustive
  universe n<=6,k<=3 (79431 codes) also contains NONE.  The v1 generator
  searched the wrong space -- the phenomenon is rare, not the check broken.

WHAT v2 DOES (zero floats, explicit require()):
  A. Re-runs the exhaustive small universes (n<=6,k<=3 complete; [n,2] n<=7
     complete): zero non-extendable odd-d codes; cross-validates is_extendable
     against an independent full-enumeration extension search.
  B. Constructs GENUINE non-extendable odd-d codes at pinned-table license
     cells: the F4 Hamming code [21,18,3] and shortenings [20,17,3], [19,16,3],
     [18,15,3], [17,14,3] (license: d_U(n+1,k)=3 <= d=3).  For each: min dist
     verified exactly (column-dependency), license verified against the pinned
     CSV, lemma conclusion verified directly (orthonormal pair of weight-3
     words; Hermitian rank >= 3 as the proof in part F predicts), cut
     soundness verified exactly (N_even/N_odd via MacWilliams from the
     simplex/punctured-simplex dual; MacWilliams cross-validated by brute
     force on random small codes).
  C. Conditionality counterexamples: hexacode [6,3,4], [5,2,4], rank-1 [4,2,1]
     and rank-1 [7,2,3] violate the raw m=1/m=2 cut bounds; the m>=2 license
     is inapplicable/fails at their cells.  => m>=2 cuts are NOT unconditional.
  D. m=1 case-split unconditionality on constructed + random codes:
     has-odd-word => m=1 bounds hold; all-even => 2k<=n (Witt bound).
  E. Rank-1/rank-2 census: rank-1 forms force N_odd = 3M/4 (violates B1(2));
     rank-1 odd-d codes exist (d=1..9 found) but only OUTSIDE license cells.
  F. PROOF (with computational verification of every step) that the m=2
     extension license is SOUND:
       License (pinned table): no [n+1,k,>=d+1]_4 code exists, d odd.
       (1) min dist >= d+1 would zero-column-extend to [n+1,k,>=d+1]
           => every code with min dist >= d has min dist EXACTLY d.
       (2) EXTENSION LEMMA: if C (min dist >= d) has a codim-1 subcode C0
           with min dist >= d+1, then for any v not in C0,
           C' = {(c0 + a*v | a) : c0 in C0, a in F4} is an [n+1,k,>=d+1]
           code -- contradiction.  Verified computationally on a rank-1
           [7,2,3] code (extension is [8,2,>=4]).
       (3) rank 0 => form identically 0 => all words even => min dist even
           != d.  Excluded.
       (4) rank 1 => <x,y> = lambda*phi(x)*conj(phi(y)) and p(x)=<x,x> in
           {0,1} with odd words existing forces lambda=1, so p(x)=[phi(x)!=0];
           C0 = ker phi is all-even, codim 1, min dist >= d+1 (even words
           weigh >= d, d odd) => excluded by (2).
       (5) rank 2 => radical R (dim k-2) is all-even.  If an even word w
           outside R exists, R+<w> is all-even codim 1 with min dist >= d+1
           => excluded by (2).  Otherwise every word outside R is odd, so
           N_odd = M - 4^(k-2) = 15M/16; but rank >= 2 makes the coset-split
           m=2 bounds valid (audited exhaustively), giving
           N_odd <= 5M/8-4 < 15M/16 -- contradiction.  Excluded.
       (6) Hence rank >= 3 >= 2, so a nondegenerate 2-dim Hermitian U exists
           inside C and the coset-split bounds B0(2)=5M/8-1, B1(2)=5M/8-4
           hold.  QED -- the m=2 cut is sound UNDER THE LICENSE, and in fact
           the license alone forces rank >= 3.
     Part F verifies each step computationally on constructed examples and
     checks the proof's conclusion (rank >= 3) on the genuine license-cell
     codes of part B.

Output: deterministic JSON on stdout.
"""
import csv
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from f4_math_audit import (F4, f4_add, f4_mul, f4_conj, herm, wt, codewords_of,
                           codewords_with_msgs, rank_hermitian, is_extendable,
                           find_orthonormal_tuple, cut_bounds, systematic_codes,
                           require)
from math import comb

Q = 4


# --------------------------------------------------------------- table
def load_table():
    D = {}
    with open(os.path.join(HERE, "pinned_gf4_grassl.csv")) as f:
        for row in list(csv.reader(f))[1:]:
            D[(int(row[0]), int(row[1]))] = (int(row[2]), int(row[3]))
    return D


# --------------------------------------------------------------- Krawtchouk / MacWilliams (exact)
_KC = {}


def kraw_row(n, j):
    key = (n, j)
    if key in _KC:
        return _KC[key]
    row = [sum((-1) ** i * 3 ** (j - i) * comb(x, i) * comb(n - x, j - i)
               for i in range(0, j + 1) if i <= x and j - i <= n - x)
           for x in range(n + 1)]
    _KC[key] = row
    return row


def macwilliams_dist(n, dual_dist):
    """A_w(C) = (1/|C^perp|) sum_j A'_j K_w(j); dual_dist: {j: count}."""
    tot = sum(dual_dist.values())
    out = {}
    for w in range(n + 1):
        s = sum(cnt * kraw_row(n, w)[j] for j, cnt in dual_dist.items())
        require(s % tot == 0, f"MacWilliams non-integer at w={w}")
        out[w] = s // tot
    return out


def enum_dist(G):
    d = {}
    for w in codewords_of(G):
        d[wt(w)] = d.get(wt(w), 0) + 1
    return d


def rank_f4(vecs):
    rows = [list(v) for v in vecs]
    r = 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        p = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = next(x for x in (1, 2, 3) if f4_mul(rows[r][c], x) == 1)
        rows[r] = [f4_mul(inv, v) for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [f4_add(a, f4_mul(f, b)) for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def dual_of(G):
    """Euclidean dual basis of rowspace(G) over F4."""
    k = len(G)
    n = len(G[0])
    rows = [list(r) for r in G]
    piv = []
    r = 0
    for c in range(n):
        p = None
        for i in range(r, k):
            if rows[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = next(x for x in (1, 2, 3) if f4_mul(rows[r][c], x) == 1)
        rows[r] = [f4_mul(inv, v) for v in rows[r]]
        for i in range(k):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [f4_add(a, f4_mul(f, b)) for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
        if r == k:
            break
    free = [c for c in range(n) if c not in piv]
    H = []
    for fc in free:
        row = [0] * n
        row[fc] = 1
        for i, pc in enumerate(piv):
            row[pc] = rows[i][fc]
        H.append(tuple(row))
    return H


# --------------------------------------------------------------- Hamming code
def pg_points(m):
    pts = []
    for v in itertools.product(F4, repeat=m):
        if not any(v):
            continue
        i = next(i for i, c in enumerate(v) if c)
        inv = next(x for x in (1, 2, 3) if f4_mul(v[i], x) == 1)
        pts.append(tuple(f4_mul(inv, c) for c in v))
    return sorted(set(pts))


def hamming_parity_check(r):
    pts = pg_points(r)
    n = len(pts)
    H = [[pts[c][i] for c in range(n)] for i in range(r)]
    return H, pts


def kernel_basis(H):
    r = len(H)
    n = len(H[0])
    rows = [list(row) for row in H]
    piv = []
    rr = 0
    for c in range(n):
        p = None
        for i in range(rr, r):
            if rows[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        rows[rr], rows[p] = rows[p], rows[rr]
        inv = next(x for x in (1, 2, 3) if f4_mul(rows[rr][c], x) == 1)
        rows[rr] = [f4_mul(inv, v) for v in rows[rr]]
        for i in range(r):
            if i != rr and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [f4_add(a, f4_mul(f, b)) for a, b in zip(rows[i], rows[rr])]
        piv.append(c)
        rr += 1
        if rr == r:
            break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = rows[i][fc]
        basis.append(tuple(v))
    return basis


def min_dist_via_columns(H, keep):
    """Min dist of ker(H) on kept columns = smallest dependent column subset."""
    cols = [tuple(H[i][c] for i in range(len(H))) for c in keep]
    m = len(cols)
    for s in range(1, m + 1):
        for idxs in itertools.combinations(range(m), s):
            if rank_f4([cols[i] for i in idxs]) < s:
                return s
    return m + 1


def weight_d_words_of_ker(H, d):
    """All weight-d words of ker(H) via dependent d-subsets of columns."""
    n = len(H[0])
    cols = [tuple(H[i][c] for i in range(len(H))) for c in range(n)]
    words = []
    for idxs in itertools.combinations(range(n), d):
        sub = [cols[i] for i in idxs]
        if rank_f4(sub) >= d:
            continue
        sol = None
        for rest in itertools.product(F4, repeat=d - 1):
            a = (1,) + rest
            acc = [0] * len(H)
            for ai, ci in zip(a, idxs):
                if ai:
                    col = cols[ci]
                    for t in range(len(H)):
                        acc[t] = f4_add(acc[t], f4_mul(ai, col[t]))
            if not any(acc):
                sol = a
                break
        require(sol is not None, "dependent subset without solution")
        require(all(x != 0 for x in sol), "solution with zero coordinate")
        for scale in (1, 2, 3):
            w = [0] * n
            for ai, ci in zip(sol, idxs):
                w[ci] = f4_mul(scale, ai)
            words.append(tuple(w))
    return words


# --------------------------------------------------------------- Part A
def part_a(D):
    out = {}
    cnt = nonext_odd = 0
    for n in range(1, 7):
        for k in range(1, min(3, n) + 1):
            for G in systematic_codes(n, k):
                cnt += 1
                mw = codewords_with_msgs(G)
                nz = [w for _, w in mw if any(w)]
                if not nz:
                    continue
                d = min(wt(w) for w in nz)
                if d % 2 == 0:
                    continue
                if not is_extendable(mw, d):
                    nonext_odd += 1
    out["exhaustive_n_le_6_k_le_3"] = {"codes": cnt, "nonextendable_odd_d": nonext_odd}
    require(nonext_odd == 0, "unexpected non-extendable odd-d code in n<=6,k<=3")

    cnt2 = nonext2 = constw = 0
    for n in range(2, 8):
        for G in systematic_codes(n, 2):
            cnt2 += 1
            mw = codewords_with_msgs(G)
            nz = [w for _, w in mw if any(w)]
            d = min(wt(w) for w in nz)
            if len(set(wt(w) for w in nz)) == 1:
                require(d % 4 == 0, f"k=2 constant-weight code d={d} not 4|d")
                constw += 1
            if d % 2 == 1 and not is_extendable(mw, d):
                nonext2 += 1
    out["exhaustive_k2_n_le_7"] = {"codes": cnt2, "nonextendable_odd_d": nonext2,
                                   "constant_weight_codes_all_4divd": constw}
    require(nonext2 == 0, "k=2 non-extendable odd-d found (theory: impossible)")

    rng = random.Random(31337)
    checked = 0
    for _ in range(1500):
        n = rng.randint(3, 8)
        k = rng.randint(1, min(3, n - 1))
        G = [tuple(rng.choice(F4) for _ in range(n)) for _ in range(k)]
        if rank_f4(G) < k:
            continue
        mw = codewords_with_msgs(G)
        nz = [w for _, w in mw if any(w)]
        d = min(wt(w) for w in nz)
        fast = is_extendable(mw, d)
        slow = False
        for g in itertools.product(F4, repeat=k):
            G2 = [tuple(list(row) + [g[i]]) for i, row in enumerate(G)]
            nz2 = [w for w in codewords_of(G2) if any(w)]
            if min(wt(w) for w in nz2) >= d + 1:
                slow = True
                break
        require(fast == slow, f"is_extendable mismatch n={n} k={k} d={d}")
        checked += 1
    out["is_extendable_crossvalidation"] = {"codes_checked": checked, "agree": True}
    return out


# --------------------------------------------------------------- Part B
def part_b(D):
    out = {"license_cells": [], "codes": []}
    H, pts = hamming_parity_check(3)
    require(len(pts) == 21, "PG(2,4) must have 21 points")
    require(rank_f4(H) == 3, "Hamming parity check rank != 3")
    for a, b in itertools.combinations(range(21), 2):
        ca = tuple(H[i][a] for i in range(3))
        cb = tuple(H[i][b] for i in range(3))
        require(rank_f4([ca, cb]) == 2, "two Hamming columns dependent")
    require(min_dist_via_columns(H, list(range(21))) == 3, "Hamming d != 3")

    # MacWilliams cross-validation on random small codes (brute force both sides)
    rng = random.Random(999)
    mw_checked = 0
    for _ in range(60):
        n = rng.randint(4, 8)
        k = rng.randint(1, min(3, n - 1))
        G = [tuple(rng.choice(F4) for _ in range(n)) for _ in range(k)]
        if rank_f4(G) < k:
            continue
        dist_c = enum_dist(G)
        dist_dual = enum_dist(dual_of(G))
        mw = {w: c for w, c in macwilliams_dist(n, dist_dual).items() if c}
        dc = {w: c for w, c in dist_c.items() if c}
        require(mw == dc, f"MacWilliams mismatch n={n} k={k}")
        mw_checked += 1
    out["macwilliams_crossvalidation"] = {"codes_checked": mw_checked, "agree": True}

    # dual of Hamming C=ker(H) is rowspace(H) = simplex [21,3,16]
    dist_dual_full = enum_dist([tuple(row) for row in H])
    require(dist_dual_full.get(16, 0) == 63 and sum(dist_dual_full.values()) == 64,
            "simplex dual distribution wrong")

    targets = [(21, 18), (20, 17), (19, 16), (18, 15), (17, 14)]
    for (n, k) in targets:
        s = 21 - n
        keep = list(range(s, 21))
        lic = D.get((n + 1, k))
        require(lic is not None and lic[1] <= 3,
                f"license fails at ({n},{k}): d_U({n+1},{k})={lic and lic[1]} > 3")
        require(D.get((n, k)) is not None and D[(n, k)][0] <= 3 <= D[(n, k)][1],
                f"table cell ({n},{k}) does not bracket d=3")
        Hs = [[row[c] for c in keep] for row in H]
        require(min_dist_via_columns(Hs, list(range(len(keep)))) == 3,
                f"shortened ({n},{k}) d != 3")
        # dual of shortened code = punctured dual = punctured rowspace(H)
        Gp = [tuple(row[c] for c in keep) for row in H]
        dist_dual_s = enum_dist(Gp)
        require(sum(dist_dual_s.values()) == 64, "punctured dual size wrong")
        dist_s = macwilliams_dist(n, dist_dual_s)
        require(sum(dist_s.values()) == 4 ** k, f"({n},{k}) dist sum != 4^{k}")
        require(min(w for w in dist_s if w > 0 and dist_s[w] > 0) == 3,
                f"({n},{k}) d != 3")
        M = 4 ** k
        Neven = sum(c for w, c in dist_s.items() if w % 2 == 0 and w > 0)
        Nodd = sum(c for w, c in dist_s.items() if w % 2 == 1)
        # lemma conclusion, verified directly on the weight-3 words
        w3 = weight_d_words_of_ker(Hs, 3)
        require(len(w3) == dist_s[3],
                f"({n},{k}): {len(w3)} enumerated weight-3 words vs A_3={dist_s[3]}")
        pair = find_orthonormal_tuple(w3, 3, 2)
        require(pair is not None, f"({n},{k}): no orthonormal weight-3 pair")
        Gs = kernel_basis(Hs)
        require(len(Gs) == k, f"({n},{k}): kernel dim != {k}")
        rank = rank_hermitian(Gs)
        require(rank >= 3, f"({n},{k}): rank {rank} < 3 -- part F proof predicts >= 3")
        B0_1, B1_1 = cut_bounds(1, M)
        B0_2, B1_2 = cut_bounds(2, M)
        B0_3, B1_3 = cut_bounds(3, M)
        require(Neven <= B0_1 and Nodd <= B1_1, f"({n},{k}): m=1 cut violated")
        require(Neven <= B0_2 and Nodd <= B1_2, f"({n},{k}): m=2 cut violated")
        require(Neven <= B0_3 and Nodd <= B1_3, f"({n},{k}): m=3 cut violated")
        out["codes"].append({
            "n": n, "k": k, "d": 3, "M": M,
            "license_cell": [n + 1, k], "license_table_hi": lic[1],
            "nonextendable": "table-certified: d_U(n+1,k)=3 <= d=3, so any "
                             "extension would be a forbidden [n+1,k,>=4]_4",
            "A_3": dist_s[3], "hermitian_rank": rank,
            "orthonormal_weight3_pair": True,
            "N_even": Neven, "N_odd": Nodd,
            "B0_m1": B0_1, "B1_m1": B1_1, "B0_m2": B0_2, "B1_m2": B1_2,
            "B0_m3": B0_3, "B1_m3": B1_3,
            "m1_cut_holds": True, "m2_cut_holds": True, "m3_cut_holds": True,
        })
        out["license_cells"].append([n, k, 3, n + 1, k, lic[1]])
    return out


# --------------------------------------------------------------- Part C
def part_c(D):
    """Raw cut bounds are violated WITHOUT a license => m>=2 cuts are strictly
    conditional, not unconditional."""
    out = []

    def record(name, G, n, k):
        words = codewords_of(G)
        nz = [w for w in words if any(w)]
        d = min(wt(w) for w in nz)
        rank = rank_hermitian(G)
        Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
        Nodd = sum(1 for w in words if wt(w) % 2 == 1)
        M = 4 ** k
        B0_1, B1_1 = cut_bounds(1, M)
        B0_2, B1_2 = cut_bounds(2, M)
        lic_applicable = (d % 2 == 1 and k >= 2 and (n + 1, k) in D
                          and D[(n + 1, k)][1] <= d)
        out.append({"code": name, "n": n, "k": k, "d": d, "rank": rank,
                    "N_even": Neven, "N_odd": Nodd, "M": M,
                    "B0_m1": B0_1, "B1_m1": B1_1, "B0_m2": B0_2, "B1_m2": B1_2,
                    "violates_m1": Neven > B0_1 or Nodd > B1_1,
                    "violates_m2": Neven > B0_2 or Nodd > B1_2,
                    "m2_license_applicable": lic_applicable})
        return out[-1]

    r = record("hexacode[6,3,4]",
               [(1, 0, 0, 1, 2, 2), (0, 1, 0, 2, 1, 2), (0, 0, 1, 2, 2, 1)], 6, 3)
    require(r["d"] == 4 and r["violates_m1"] and r["violates_m2"]
            and not r["m2_license_applicable"], "hexacode counterexample wrong")
    found = None
    for G in systematic_codes(5, 2):
        if min(wt(w) for w in codewords_of(G) if any(w)) == 4:
            found = G
            break
    require(found is not None, "no [5,2,4] found")
    r = record("[5,2,4]", found, 5, 2)
    require(r["violates_m1"] and r["violates_m2"] and not r["m2_license_applicable"],
            "[5,2,4] counterexample wrong")
    r = record("rank1[4,2,1]", [(1, 1, 0, 0), (0, 0, 1, 0)], 4, 2)
    require(r["d"] == 1 and r["rank"] == 1 and r["N_odd"] == 12
            and r["violates_m2"] and not r["violates_m1"]
            and not r["m2_license_applicable"], "rank-1 [4,2,1] counterexample wrong")
    r = record("rank1[7,2,3]", [(1, 1, 1, 1, 0, 0, 0), (0, 0, 0, 0, 1, 1, 1)], 7, 2)
    require(r["d"] == 3 and r["rank"] == 1 and r["N_odd"] == 12
            and r["violates_m2"] and not r["m2_license_applicable"],
            "rank-1 [7,2,3] counterexample wrong")
    return out


# --------------------------------------------------------------- Part D
def part_d():
    rng = random.Random(2026)
    stats = {"codes": 0, "odd_word_bounds_hold": 0, "all_even_2k_le_n": 0}
    hexG = [(1, 0, 0, 1, 2, 2), (0, 1, 0, 2, 1, 2), (0, 0, 1, 2, 2, 1)]
    cases = [("hexacode[6,3,4]", hexG, 6, 3),
             ("rank1[7,2,3]", [(1, 1, 1, 1, 0, 0, 0), (0, 0, 0, 0, 1, 1, 1)], 7, 2)]
    for _ in range(3000):
        n = rng.randint(3, 12)
        k = rng.randint(1, min(5, n - 1))
        G = [tuple([1 if c == r else 0 for c in range(k)] +
                   [rng.choice(F4) for _ in range(n - k)]) for r in range(k)]
        cases.append((f"rand[{n},{k}]", G, n, k))
    for name, G, n, k in cases:
        words = codewords_of(G)
        M = 4 ** k
        Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
        Nodd = sum(1 for w in words if wt(w) % 2 == 1)
        stats["codes"] += 1
        if Nodd > 0:
            B0, B1 = cut_bounds(1, M)
            require(Neven <= B0 and Nodd <= B1,
                    f"m=1 bounds violated on {name}: Neven={Neven}>{B0} Nodd={Nodd}>{B1}")
            stats["odd_word_bounds_hold"] += 1
        else:
            require(2 * k <= n, f"all-even code with 2k>n: {name}")
            stats["all_even_2k_le_n"] += 1
    return stats


# --------------------------------------------------------------- Part E
def part_e(D):
    hits = json.load(open(os.path.join(HERE, "f4_hermitian_full_hits.json")))
    rows = []
    for h in hits["hits"]:
        for e in h["exclusions"]:
            if e["class"] == "STRICT_HERMITIAN_WIN" and "extension-licensed" in e["mode"]:
                n, k, d = h["n"], h["k"], e["d"]
                km1 = D.get((n, k - 1))
                rows.append({"n": n, "k": k, "d": d,
                             "d_U(n,k-1)": list(km1) if km1 else None,
                             "unconditional_m1": e.get("unconditional_m1")})
    census = None
    p = os.path.join(HERE, "rank1_search_out.json")
    if os.path.exists(p):
        census = json.load(open(p))
        if census:
            census = {kk: vv for kk, vv in census.items()
                      if kk not in ("examples_all", "examples_ge3")}
    return {"strict_win_cells": rows, "rank1_search_census": census,
            "note": "rank-1 odd-d codes exist (d=1..9 found) but the part F "
                    "proof shows they cannot occur at m=2 license cells: the "
                    "extension lemma would build a forbidden [n+1,k,>=d+1]."}


# --------------------------------------------------------------- Part F
def part_f(D):
    """Computational verification of every step of the m=2 soundness proof."""
    out = {}

    # Step 2 (extension lemma) on the rank-1 [7,2,3] code:
    # C = span{u=(1,1,1,1,0,0,0), v=(0,0,0,0,1,1,1)}, radical C0 = <u>.
    u = (1, 1, 1, 1, 0, 0, 0)
    v = (0, 0, 0, 0, 1, 1, 1)
    G = [u, v]
    words = codewords_of(G)
    d = min(wt(w) for w in words if any(w))
    require(d == 3 and rank_hermitian(G) == 1, "rank-1 [7,2,3] setup wrong")
    radical = [w for w in words if all(herm(w, c) == 0 for c in words)]
    require(set(radical) == {tuple(f4_mul(a, x) for x in u) for a in F4},
            "radical != <u>")
    require(all(wt(w) % 2 == 0 for w in radical), "radical not all-even")
    require(min(wt(w) for w in radical if any(w)) >= d + 1, "radical min dist < d+1")
    # build C' = {(c0 + a*v | a)} and verify it is [8,2,>=4]
    ext = []
    for c0 in radical:
        for a in F4:
            ext.append(tuple(f4_add(c0[i], f4_mul(a, v[i])) for i in range(7)) + (a,))
    require(len(set(ext)) == 16, "extension not 16 words")
    d_ext = min(wt(w) for w in ext if any(w))
    require(d_ext >= d + 1, f"extension lemma failed: d_ext={d_ext} < {d+1}")
    # consistency: license at (7,2,3) would forbid [8,2,>=4]; table must allow it
    require(D[(8, 2)][1] >= d_ext, "table contradicts constructed extension")
    out["step2_extension_lemma"] = {
        "example": "rank-1 [7,2,3] span{(1,1,1,1,0,0,0),(0,0,0,0,1,1,1)}",
        "radical_all_even": True, "radical_min_dist": min(wt(w) for w in radical if any(w)),
        "extended_code": "[8,2]", "extended_min_dist": d_ext,
        "table_d_U(8,2)": D[(8, 2)][1],
        "license_at_(7,2,3)_would_forbid_this": D[(8, 2)][1] <= 3,
        "consistent": True}

    # Step 4 (rank-1 structure): p(x) = [phi(x) != 0] on rank-1 codes found
    rng = random.Random(777)
    checked = 0
    for _ in range(4000):
        n = rng.randint(3, 10)
        k = rng.randint(1, min(4, n - 1))
        G = [tuple(rng.choice(F4) for _ in range(n)) for _ in range(k)]
        if rank_f4(G) < k:
            continue
        if rank_hermitian(G) != 1:
            continue
        words = codewords_of(G)
        nz = [w for w in words if any(w)]
        dd = min(wt(w) for w in nz)
        if dd % 2 == 0:
            continue
        M = 4 ** k
        Nodd = sum(1 for w in words if wt(w) % 2 == 1)
        require(Nodd == 3 * M // 4, f"rank-1 N_odd {Nodd} != 3M/4 (n={n},k={k})")
        # even words form a subcode (ker phi) of size M/4
        evens = [w for w in words if wt(w) % 2 == 0]
        require(len(evens) == M // 4, "rank-1 even count != M/4")
        require(all(wt(x) % 2 == 0 for x in evens), "even set not all-even")
        checked += 1
        if checked >= 60:
            break
    require(checked > 0, "no rank-1 odd-d codes found for step 4 check")
    out["step4_rank1_structure"] = {"rank1_odd_d_codes_checked": checked,
                                    "N_odd_equals_3M/4": True,
                                    "even_words_form_subcode_of_size_M/4": True}

    # Step 5 (rank-2 dichotomy) on random rank-2 odd-d codes:
    # either an even word outside the radical exists (case A), or
    # N_odd = M - |R| violates B1(2) (case B).
    checked2 = 0
    caseA = caseB = 0
    for _ in range(6000):
        n = rng.randint(4, 11)
        k = rng.randint(2, min(5, n - 1))
        G = [tuple(rng.choice(F4) for _ in range(n)) for _ in range(k)]
        if rank_f4(G) < k:
            continue
        if rank_hermitian(G) != 2:
            continue
        words = codewords_of(G)
        nz = [w for w in words if any(w)]
        dd = min(wt(w) for w in nz)
        if dd % 2 == 0:
            continue
        M = 4 ** k
        radical = [w for w in words if all(herm(w, c) == 0 for c in words)]
        require(len(radical) == 4 ** (k - 2), "radical size != 4^(k-2)")
        outside = [w for w in words if w not in set(radical)]
        even_outside = [w for w in outside if wt(w) % 2 == 0]
        Nodd = sum(1 for w in words if wt(w) % 2 == 1)
        B0_2, B1_2 = cut_bounds(2, M)
        if even_outside:
            caseA += 1
            # case A: R+<w> all-even codim-1 with min dist >= d+1
            w0 = even_outside[0]
            sub = set()
            for r in radical:
                for a in F4:
                    sub.add(tuple(f4_add(r[i], f4_mul(a, w0[i])) for i in range(n)))
            require(len(sub) == M // 4, "case-A subcode size wrong")
            require(all(wt(x) % 2 == 0 for x in sub), "case-A subcode not all-even")
            require(min(wt(x) for x in sub if any(x)) >= dd + 1,
                    "case-A subcode min dist < d+1")
        else:
            caseB += 1
            require(Nodd == M - len(radical), "case-B N_odd != M - |R|")
            require(Nodd > B1_2, "case-B N_odd does not violate B1(2)")
        # rank >= 2 => m=2 cut bounds must hold (coset theorem)
        Neven = sum(1 for w in words if wt(w) % 2 == 0 and any(w))
        require(Neven <= B0_2 and Nodd <= B1_2,
                f"rank-2 code violates m=2 bounds (n={n},k={k}) -- coset theorem broken?")
        checked2 += 1
        if checked2 >= 60:
            break
    out["step5_rank2_dichotomy"] = {"rank2_odd_d_codes_checked": checked2,
                                    "caseA_even_word_outside_radical": caseA,
                                    "caseB_all_outside_odd_Nodd_violates_B1(2)": caseB,
                                    "m2_bounds_hold_at_rank2": True}

    # Step 6 conclusion on the genuine license-cell codes is checked in part B
    # (rank >= 3 required there).  Re-verify quickly here for the record:
    H, pts = hamming_parity_check(3)
    Gs = kernel_basis(H)
    rank = rank_hermitian(Gs)
    require(rank >= 3, f"Hamming [21,18,3] rank {rank} < 3 -- proof conclusion fails")
    out["step6_conclusion_on_hamming"] = {"code": "[21,18,3]", "hermitian_rank": rank,
                                          "rank_ge_3": True}
    out["proof"] = ("License (no [n+1,k,>=d+1]_4, d odd) => min dist exactly d "
                    "(zero-column extension) and rank >= 3 (steps 3-5) => m=2 "
                    "coset-split cut bounds hold. Sound UNDER THE LICENSE.")
    return out


# --------------------------------------------------------------- main
def main():
    D = load_table()
    report = {"check": "f4_lemma_targeted_audit_v2", "status": "PASS"}
    report["part_A_exhaustive_negative"] = part_a(D)
    report["part_B_genuine_nonextendable_odd_d"] = part_b(D)
    report["part_C_conditionality_counterexamples"] = part_c(D)
    report["part_D_m1_case_split"] = part_d()
    report["part_E_rank_census"] = part_e(D)
    report["part_F_m2_license_soundness_proof"] = part_f(D)
    report["conclusion"] = {
        "m1_cut_with_case_split": "UNCONDITIONAL (odd-word coset bound; all-even => "
                                  "2k<=n by the Witt-index bound for q(c)=wt(c) mod 2 "
                                  "on F4^n ~= F2^{2n})",
        "m2_cut": "SOUND UNDER EXTENSION LICENSE (proved in part F: license => min "
                  "dist exactly d and Hermitian rank >= 3 => coset bounds hold); "
                  "NOT unconditional (part C counterexamples violate the raw bounds)",
        "v1_failure_cause": "random systematic codes almost never have blocking-set "
                            "min-weight configurations; k=2 odd-d non-extendable is "
                            "impossible (15d=12n' => 4|d); exhaustive n<=6,k<=3 has none",
    }
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=1) + "\n")


main()
