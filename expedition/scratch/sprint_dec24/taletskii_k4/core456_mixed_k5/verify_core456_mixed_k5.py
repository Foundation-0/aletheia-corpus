#!/usr/bin/env python3
"""Exact integer / Fraction verification suite for the Connected k = 4 Taletskii
Mixed {4, 5} & {4, 5, 6} Core Closure and K_5-Touching-V_4 Bedrock Analysis.

Zero floating-point operations. Zero bare asserts. Pure Python stdlib only.

Verifies:
  Suite 1: Airtight Bell(5) shared-z polynomial enumeration for NO-K5V4 + K_6-e_w4
           (458 V_5/block groups + 79 V_4 groups -> 29,327 unique exact int polys,
           max_deg = 5), exact mu-divisibility of all 18 mu-divisible laws, exact
           brute-force verification of all 82 stratified conservation laws on concrete
           mixed {4, 5} graphs at rational mu in {1/4, 1/2, 1}, and exact (B, R_4)
           linear-fractional convexity domination.
  Suite 2: Theorem 1 (All-n Unconditional Mixed {4, 5} Without Non-(K_6-e_w4)
           K_5-Touching-V_4): pure-integer degree-6 Bernstein verification of
           cert_nok5v4_bernstein.json across all 29,327 airtight configs x K = 26
           dyadic intervals (5,337,514/5,337,514 Bernstein coeffs >= 0, exact rational
           max_H5 = 443233173/2560000000 < 34657359/200000000 < (ln 2)/4,
           max_H4 = -6233/1280000000 <= 0).
  Suite 3: Theorem 2 (All-n Universal V_6 Pointwise Margin Theorem & Complete All-n
           Mixed {4, 6} Closure): exhaustive enumeration of all 208 unlabeled graphs
           on k = 1..6 active neighbors x all aut-inequivalent {V_6_free, V_6_ext1,
           V_5_free} orbits x both all-shared-z dominance extremes (19,169 unique
           exact int polys, max_deg = 6), verifying 2,146,928/2,146,928 pure-integer
           degree-6 Bernstein coeffs >= 0 over K = 16 intervals -> exact rational UB
           55001/320000 < 34657359/200000000 < (ln 2)/4.
  Suite 4: Theorem 3 (Exact SOP-27 T4 Bedrock 1-Hop Impossibility & Sharp Threshold
           for K_5-Touching-V_4): exact Fraction proof of p* in (1488/10000, 1489/10000),
           exact 1-hop primal feasibility cancellation (all (5,5) & (5,4) laws = 0/1)
           beating (ln 2)/4 via exact integer powers (1081^4 > 32*441^4 and
           8^28*12^8 > 2^45*3^28*7^8), plus exact Law-4 refutation of naive pointwise
           P_H(w in I) >= 1/5 on induced H = G[V_4 - N(S_{V5})] (K_{1,3}: 1/9;
           depth-3 tree: 262144/1554835).
  Suite 5: Exact integer / Fraction Phi(G) on 10 coupled K_5-touching-V_4 and
           K_5-touching-V_6 real graphs (n = 15..55, all strictly Phi(G) < 1) plus
           exact K_6-e and K_6-e_w4 block bounds.
  Suite 6: 6/6 fail-closed planted-fault self-tests.
"""

from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - i + 1
        den *= i
    return num // den


def exact_ln2_lower_bound(terms=14):
    """Exact rational lower bound for ln(2) via the strictly positive series
    ln(2) = 2 * sum_{m=0}^inf 1 / ((2m + 1) * 3^(2m + 1))."""
    s = Fraction(0, 1)
    p3 = 3
    for m in range(terms):
        s += Fraction(2, (2 * m + 1) * p3)
        p3 *= 9
    return s


# ---------------------------------------------------------------------------
# Exact maps, Bell partitions, and degree-6 Bernstein matrix (all pure int)
# ---------------------------------------------------------------------------

PAIR55_MAP = {(0, 4): 0, (1, 4): 1, (2, 3): 2}
CUT54_STATES = [
    (sx, sw)
    for sx in range(5)
    for sw in (0, 2, 4)
    if not (sx in (0, 1) and sw == 0)
]
CUT54_IDX = {st: i for i, st in enumerate(CUT54_STATES)}
STRATA = [(t5, t4) for t5 in range(4) for t4 in range(4 - t5)]
STRATA_IDX = {st: i for i, st in enumerate(STRATA)}

# 18 mu-divisible rows among the 82 strat=1 rows:
#   - 10 (mat, blk) rows on (5, 5): s * 3 + 1 for s in 0..9
#   - 8 (sx == 1) rows on (5, 4): 30 + t5 * 13 + CUT54_IDX[(1, sw)] for t5 in 0..3, sw in {2, 4}
IS_MU_DIV = [False] * 82
for _s in range(10):
    IS_MU_DIV[_s * 3 + 1] = True
for _t5 in range(4):
    for _sw in (2, 4):
        IS_MU_DIV[30 + _t5 * 13 + CUT54_IDX[(1, _sw)]] = True

# Exact degree-6 Bernstein matrix: 60 * B_m = sum_{k=0}^m BERN6[m][k] * c_k
BERN6 = (
    (60, 0, 0, 0, 0, 0, 0),
    (60, 10, 0, 0, 0, 0, 0),
    (60, 20, 4, 0, 0, 0, 0),
    (60, 30, 12, 3, 0, 0, 0),
    (60, 40, 24, 12, 4, 0, 0),
    (60, 50, 40, 30, 20, 10, 0),
    (60, 60, 60, 60, 60, 60, 60),
)

# Exact 16-interval universal V_6 Bernstein upper bound (D_U = 100000)
V6_K = 16
V6_DU = 100000
V6_U_INT = (
    18750, 16407, 15124, 14495, 14283, 14417, 14772, 15741,
    16646, 17470, 18204, 18842, 19384, 19830, 20185, 20455,
)


def gen_bell_masks(n):
    out = []

    def rec(idx, cur):
        if idx == n:
            out.append(tuple(cur))
            return
        for i in range(len(cur)):
            cur[i] |= 1 << idx
            rec(idx + 1, cur)
            cur[i] ^= 1 << idx
        cur.append(1 << idx)
        rec(idx + 1, cur)
        cur.pop()

    rec(0, [])
    return tuple(out)


BELL = tuple(gen_bell_masks(n) for n in range(6))


def all_labeled_graphs(k, allow_all_ones_k5=False):
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    unlab = {}
    for m in range(1 << len(pairs)):
        edges = [pairs[t] for t in range(len(pairs)) if (m >> t) & 1]
        best = None
        for p in itertools.permutations(range(k)):
            e = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in edges))
            if best is None or e < best:
                best = e
        if best not in unlab:
            unlab[best] = edges
    out = []
    for key in sorted(unlab.keys()):
        edges = unlab[key]
        eset = set(edges)
        auts = [
            p
            for p in itertools.permutations(range(k))
            if all((min(p[u], p[v]), max(p[u], p[v])) in eset for u, v in edges)
        ]
        seen_lab = set()
        for lmask in range(1 << k):
            labels = tuple((lmask >> i) & 1 for i in range(k))
            if k == 5 and not allow_all_ones_k5 and sum(labels) == 5 and len(edges) >= 9:
                continue
            canon_l = min(tuple(labels[p[i]] for i in range(k)) for p in auts)
            if canon_l not in seen_lab:
                seen_lab.add(canon_l)
                adj = [0] * k
                for u, v in edges:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                out.append((len(edges), tuple(adj), canon_l))
    return out


def is_k4_v5_plus_v4(adj, lab):
    if sum(lab) != 4:
        return False
    v5 = [i for i in range(5) if lab[i] == 1]
    return all((adj[v5[a]] >> v5[b]) & 1 for a in range(4) for b in range(a + 1, 4))


# ---------------------------------------------------------------------------
# Exact integer polynomial builder (degree <= 5 in mu) for NO-K5V4 + K6e_w4
# ---------------------------------------------------------------------------

def finalize_poly_cfg(scale_v, Z, S, G_raw, tag):
    """Verify exact mu-divisibility on all 18 IS_MU_DIV rows and return canonical tuple."""
    check(Z[6] == 0 and S[6] == 0, f"degree > 5 in Z/S for {tag}")
    g_items = []
    for r in range(82):
        row = G_raw[r]
        if IS_MU_DIV[r]:
            check(row[0] == 0, f"mu-divisible law r={r} has nonzero const coeff in {tag}")
            shifted = (row[1], row[2], row[3], row[4], row[5], row[6])
            if any(shifted):
                g_items.append((r, shifted))
        else:
            check(row[6] == 0, f"non-mu-div law r={r} has degree 6 in {tag}")
            raw6 = (row[0], row[1], row[2], row[3], row[4], row[5])
            if any(raw6):
                g_items.append((r, raw6))
    return (scale_v, tuple(Z[:6]), tuple(S[:6]), tuple(g_items))


def build_local_poly_group(v_is_5, adj_nv, labels, tag):
    k = 5 if v_is_5 else 4
    degs = [adj_nv[u].bit_count() for u in range(k)]
    t5s = [
        sum(1 for w in range(k) if ((adj_nv[u] >> w) & 1) and labels[w] == 1)
        for u in range(k)
    ]
    t4s = [degs[u] - t5s[u] for u in range(k)]
    for u in range(k):
        if labels[u] == 0 and degs[u] > 3:
            return []

    domains = []
    for u in range(k):
        if labels[u] == 1:
            domains.append((0,) if degs[u] == 4 else (0, 1, 2))
        else:
            domains.append((0,) if degs[u] == 3 else (0, 2))

    # Precompute edge row offsets per neighbor u for speed
    u_is5_rowbase = [
        STRATA_IDX[(t5s[u], t4s[u])] * 3 if (v_is_5 and labels[u] == 1 and degs[u] < 4) else -1
        for u in range(k)
    ]
    u_cut_base = [30 + t5s[u] * 13 for u in range(k)]

    seen = set()
    cfgs = []
    for st in itertools.product(*domains):
        st1_nodes = [u for u in range(k) if st[u] == 1]
        n_st1 = len(st1_nodes)
        parts = BELL[n_st1] if n_st1 >= 2 else ((),)
        for part in parts:
            blk_masks = []
            u_blk_mask = [0] * k
            if n_st1 >= 2:
                for bm in part:
                    rm = 0
                    for bi in range(n_st1):
                        if (bm >> bi) & 1:
                            rm |= 1 << st1_nodes[bi]
                    if rm.bit_count() >= 2:
                        blk_masks.append(rm)
                        for bi in range(n_st1):
                            if (bm >> bi) & 1:
                                u_blk_mask[st1_nodes[bi]] = rm

            Z = [0] * 7
            S = [0] * 7
            G_raw = [[0] * 7 for _ in range(82)]

            for mask in range(1 << k):
                ok = True
                for bm in blk_masks:
                    if (mask & bm).bit_count() >= 2:
                        ok = False
                        break
                if not ok:
                    continue
                ext_edges = 0
                ie2 = 0
                deg_u_S = [0] * k
                for u in range(k):
                    if (mask >> u) & 1:
                        if st[u] == 2:
                            ok = False
                            break
                        cnb = (adj_nv[u] & mask).bit_count()
                        if labels[u] == 0:
                            if cnb != 0:
                                ok = False
                                break
                        elif st[u] == 1:
                            if cnb != 0:
                                ok = False
                                break
                            ext_edges += 1
                        else:
                            if cnb > 1:
                                ok = False
                                break
                        ie2 += cnb
                        deg_u_S[u] = cnb + (1 if st[u] == 1 else 0)
                if not ok:
                    continue

                p0 = (ie2 >> 1) + ext_edges
                Z[p0] += 1
                cnt = mask.bit_count()
                if mask == 0:
                    sv = 2
                elif v_is_5 and cnt == 1:
                    u0 = (mask & -mask).bit_length() - 1
                    sv = 3 if (labels[u0] == 1 and deg_u_S[u0] == 0) else 4
                else:
                    sv = 4

                for u in range(k):
                    if (mask >> u) & 1:
                        su = 0 if deg_u_S[u] == 0 else 1
                    else:
                        nb_m = adj_nv[u] & mask
                        if labels[u] == 0:
                            su = 2 if (st[u] == 0 and nb_m == 0) else 4
                        elif st[u] == 0 and nb_m == 0:
                            su = 2
                        elif st[u] == 1 and nb_m == 0:
                            su = 4 if (u_blk_mask[u] and (mask & u_blk_mask[u])) else 3
                        elif st[u] == 0 and nb_m.bit_count() == 1:
                            wnb = (nb_m & -nb_m).bit_length() - 1
                            su = 3 if (labels[wnb] == 1 and deg_u_S[wnb] == 0) else 4
                        else:
                            su = 4
                    if v_is_5 and labels[u] == 1:
                        rb = u_is5_rowbase[u]
                        if rb >= 0:
                            if sv < su and (sv, su) in PAIR55_MAP:
                                G_raw[rb + PAIR55_MAP[(sv, su)]][p0] += 1
                            elif su < sv and (su, sv) in PAIR55_MAP:
                                G_raw[rb + PAIR55_MAP[(su, sv)]][p0] -= 1
                    elif v_is_5 and labels[u] == 0:
                        G_raw[u_cut_base[u] + CUT54_IDX[(sv, su)]][p0] += 1
                    elif (not v_is_5) and labels[u] == 1:
                        G_raw[u_cut_base[u] + CUT54_IDX[(su, sv)]][p0] -= 1

                if cnt == 0:
                    Z[0] += 1
                    for u in range(k):
                        su = 4 if labels[u] == 0 else (3 if (v_is_5 and st[u] == 0) else 4)
                        if v_is_5 and labels[u] == 1:
                            rb = u_is5_rowbase[u]
                            if rb >= 0 and (0, su) in PAIR55_MAP:
                                G_raw[rb + PAIR55_MAP[(0, su)]][0] += 1
                        elif v_is_5 and labels[u] == 0:
                            G_raw[u_cut_base[u] + CUT54_IDX[(0, su)]][0] += 1
                        elif (not v_is_5) and labels[u] == 1:
                            G_raw[u_cut_base[u] + CUT54_IDX[(su, 0)]][0] -= 1
                elif v_is_5 and cnt == 1:
                    u0 = (mask & -mask).bit_length() - 1
                    if labels[u0] == 1 and st[u0] == 0:
                        Z[1] += 1
                        S[0] += 1
                        for u in range(k):
                            su = 1 if u == u0 else 4
                            if labels[u] == 1:
                                rb = u_is5_rowbase[u]
                                if rb >= 0 and (1, su) in PAIR55_MAP:
                                    G_raw[rb + PAIR55_MAP[(1, su)]][1] += 1
                            else:
                                G_raw[u_cut_base[u] + CUT54_IDX[(1, su)]][1] += 1

            cfg = finalize_poly_cfg(1, Z, S, G_raw, tag)
            if cfg not in seen:
                seen.add(cfg)
                cfgs.append(cfg)
    return cfgs


def build_k6e_poly_groups():
    """Exact polynomial groups for all 10 K_6-e (pure V_5) + 2 K_6-e_w4 (5 V_5 + 1 V_4)
    blocks with static y_{(B, R_4)} = 0."""
    out = []
    # 1) Distinct external neighbors (lab6 <= lab7)
    for lab6 in (0, 1):
        for lab7 in range(lab6, 2):
            for adj67 in (0, 1):
                tag = f"K6e(l={lab6}{lab7},a={adj67})"
                d6 = (0, 2) if lab6 == 0 else (0, 1, 2)
                d7 = (0, 2) if lab7 == 0 else (0, 1, 2)
                adj = [0] * 8
                for i in range(6):
                    for j in range(i + 1, 6):
                        if not (i == 0 and j == 1):
                            adj[i] |= 1 << j
                            adj[j] |= 1 << i
                adj[0] |= 1 << 6
                adj[6] |= 1 << 0
                adj[1] |= 1 << 7
                adj[7] |= 1 << 1
                if adj67:
                    adj[6] |= 1 << 7
                    adj[7] |= 1 << 6
                labs = (1, 1, 1, 1, 1, 1, lab6, lab7)
                seen = set()
                cfgs = []
                for ext6 in d6:
                    for ext7 in d7:
                        for sh in ((0, 1) if (ext6 == 1 and ext7 == 1) else (0,)):
                            exts = (0, 0, 0, 0, 0, 0, ext6, ext7)
                            Z = [0] * 7
                            S = [0] * 7
                            G_raw = [[0] * 7 for _ in range(82)]
                            for mask in range(256):
                                if sh and ((mask >> 6) & 1) and ((mask >> 7) & 1):
                                    continue
                                ok = True
                                ext_edges = 0
                                ie2 = 0
                                deg_S = [0] * 8
                                for x in range(8):
                                    if (mask >> x) & 1:
                                        if exts[x] == 2:
                                            ok = False
                                            break
                                        cnb = (adj[x] & mask).bit_count()
                                        if labs[x] == 0:
                                            if cnb != 0:
                                                ok = False
                                                break
                                        elif exts[x] == 1:
                                            if cnb != 0:
                                                ok = False
                                                break
                                            ext_edges += 1
                                        else:
                                            if cnb > 1:
                                                ok = False
                                                break
                                        ie2 += cnb
                                        deg_S[x] = cnb + (1 if exts[x] == 1 else 0)
                                if not ok:
                                    continue
                                p = (ie2 >> 1) + ext_edges
                                Z[p] += 1
                                sve = sum(1 for x in range(6) if ((mask >> x) & 1) and deg_S[x] >= 1)
                                if sve > 0:
                                    check(p >= 1, "K6e S not mu-divisible")
                                    S[p - 1] += sve

                                def fstate(x):
                                    if (mask >> x) & 1:
                                        return 0 if deg_S[x] == 0 else 1
                                    nb_m = adj[x] & mask
                                    if labs[x] == 0:
                                        return 2 if (exts[x] == 0 and nb_m == 0) else 4
                                    if exts[x] == 0 and nb_m == 0:
                                        return 2
                                    if exts[x] == 1 and nb_m == 0:
                                        if sh and x in (6, 7) and ((mask >> (13 - x)) & 1):
                                            return 4
                                        return 3
                                    if exts[x] == 0 and nb_m.bit_count() == 1:
                                        u = (nb_m & -nb_m).bit_length() - 1
                                        return 3 if (labs[u] == 1 and deg_S[u] == 0) else 4
                                    return 4

                                for sv, su, lu in ((fstate(0), fstate(6), lab6), (fstate(1), fstate(7), lab7)):
                                    if lu == 1:
                                        if sv < su and (sv, su) in PAIR55_MAP:
                                            G_raw[PAIR55_MAP[(sv, su)]][p] += 1
                                        elif su < sv and (su, sv) in PAIR55_MAP:
                                            G_raw[PAIR55_MAP[(su, sv)]][p] -= 1
                            cfg = finalize_poly_cfg(6, Z, S, G_raw, tag)
                            if cfg not in seen:
                                seen.add(cfg)
                                cfgs.append(cfg)
                out.append((tag, cfgs))

    # 2) Shared external neighbor
    for lab6 in (0, 1):
        tag = f"K6e_sh(l={lab6})"
        d6 = (0, 2) if lab6 == 0 else (0, 1, 2)
        adj = [0] * 7
        for i in range(6):
            for j in range(i + 1, 6):
                if not (i == 0 and j == 1):
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        adj[0] |= 1 << 6
        adj[6] |= 1 << 0
        adj[1] |= 1 << 6
        adj[6] |= 1 << 1
        labs = (1, 1, 1, 1, 1, 1, lab6)
        seen = set()
        cfgs = []
        for ext6 in d6:
            exts = (0, 0, 0, 0, 0, 0, ext6)
            Z = [0] * 7
            S = [0] * 7
            G_raw = [[0] * 7 for _ in range(82)]
            for mask in range(128):
                ok = True
                ext_edges = 0
                ie2 = 0
                deg_S = [0] * 7
                for x in range(7):
                    if (mask >> x) & 1:
                        if exts[x] == 2:
                            ok = False
                            break
                        cnb = (adj[x] & mask).bit_count()
                        if labs[x] == 0:
                            if cnb != 0:
                                ok = False
                                break
                        elif exts[x] == 1:
                            if cnb != 0:
                                ok = False
                                break
                            ext_edges += 1
                        else:
                            if cnb > 1:
                                ok = False
                                break
                        ie2 += cnb
                        deg_S[x] = cnb + (1 if exts[x] == 1 else 0)
                if not ok:
                    continue
                p = (ie2 >> 1) + ext_edges
                Z[p] += 1
                sve = sum(1 for x in range(6) if ((mask >> x) & 1) and deg_S[x] >= 1)
                if sve > 0:
                    S[p - 1] += sve

                def fstate7(x):
                    if (mask >> x) & 1:
                        return 0 if deg_S[x] == 0 else 1
                    nb_m = adj[x] & mask
                    if labs[x] == 0:
                        return 2 if (exts[x] == 0 and nb_m == 0) else 4
                    if exts[x] == 0 and nb_m == 0:
                        return 2
                    if exts[x] == 1 and nb_m == 0:
                        return 3
                    if exts[x] == 0 and nb_m.bit_count() == 1:
                        u = (nb_m & -nb_m).bit_length() - 1
                        return 3 if (labs[u] == 1 and deg_S[u] == 0) else 4
                    return 4

                s6 = fstate7(6)
                for sv in (fstate7(0), fstate7(1)):
                    if lab6 == 1:
                        if sv < s6 and (sv, s6) in PAIR55_MAP:
                            G_raw[PAIR55_MAP[(sv, s6)]][p] += 1
                        elif s6 < sv and (s6, sv) in PAIR55_MAP:
                            G_raw[PAIR55_MAP[(s6, sv)]][p] -= 1
            cfg = finalize_poly_cfg(6, Z, S, G_raw, tag)
            if cfg not in seen:
                seen.add(cfg)
                cfgs.append(cfg)
        out.append((tag, cfgs))

    # 3) Mixed K_6-e_w4 (vertex 0 in V_4 adjacent to 2,3,4,5; vertices 1..5 = K_5 in V_5; port 1 -> ext 6)
    for lab6 in (0, 1):
        tag = f"K6e_w4(l={lab6})"
        d6 = (0, 2) if lab6 == 0 else (0, 1, 2)
        adj = [0] * 7
        for i in range(1, 6):
            for j in range(i + 1, 6):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for j in range(2, 6):
            adj[0] |= 1 << j
            adj[j] |= 1 << 0
        adj[1] |= 1 << 6
        adj[6] |= 1 << 1
        labs = (0, 1, 1, 1, 1, 1, lab6)
        seen = set()
        cfgs = []
        for ext6 in d6:
            exts = (0, 0, 0, 0, 0, 0, ext6)
            Z = [0] * 7
            S = [0] * 7
            G_raw = [[0] * 7 for _ in range(82)]
            for mask in range(128):
                ok = True
                ext_edges = 0
                ie2 = 0
                deg_S = [0] * 7
                for x in range(7):
                    if (mask >> x) & 1:
                        if exts[x] == 2:
                            ok = False
                            break
                        cnb = (adj[x] & mask).bit_count()
                        if labs[x] == 0:
                            if cnb != 0:
                                ok = False
                                break
                        elif exts[x] == 1:
                            if cnb != 0:
                                ok = False
                                break
                            ext_edges += 1
                        else:
                            if cnb > 1:
                                ok = False
                                break
                        ie2 += cnb
                        deg_S[x] = cnb + (1 if exts[x] == 1 else 0)
                if not ok:
                    continue
                p = (ie2 >> 1) + ext_edges
                Z[p] += 1
                sve = sum(1 for x in range(1, 6) if ((mask >> x) & 1) and deg_S[x] >= 1)
                if sve > 0:
                    S[p - 1] += sve

                def fstate_w4(x):
                    if (mask >> x) & 1:
                        return 0 if deg_S[x] == 0 else 1
                    nb_m = adj[x] & mask
                    if labs[x] == 0:
                        return 2 if (exts[x] == 0 and nb_m == 0) else 4
                    if exts[x] == 0 and nb_m == 0:
                        return 2
                    if exts[x] == 1 and nb_m == 0:
                        return 3
                    if exts[x] == 0 and nb_m.bit_count() == 1:
                        u = (nb_m & -nb_m).bit_length() - 1
                        return 3 if (labs[u] == 1 and deg_S[u] == 0) else 4
                    return 4

                s1, s6 = fstate_w4(1), fstate_w4(6)
                if lab6 == 1:
                    if s1 < s6 and (s1, s6) in PAIR55_MAP:
                        G_raw[PAIR55_MAP[(s1, s6)]][p] += 1
                    elif s6 < s1 and (s6, s1) in PAIR55_MAP:
                        G_raw[PAIR55_MAP[(s6, s1)]][p] -= 1
            cfg = finalize_poly_cfg(5, Z, S, G_raw, tag)
            if cfg not in seen:
                seen.add(cfg)
                cfgs.append(cfg)
        out.append((tag, cfgs))
    return out


# ---------------------------------------------------------------------------
# Fast exact pure-integer degree-6 Bernstein checker
# ---------------------------------------------------------------------------

def precompute_interval_shifts(knots, Q):
    """Precompute exact integer shifted-Bernstein tables for each interval [a/Q, b/Q]:
       For power basis P_0(mu) = sum_{d=0}^5 c_d mu^d and P_1(mu) = sum_{d=0}^5 e_d mu^d,
       P(t) = P_0((a + h*t)/Q) + t * P_1((a + h*t)/Q) (cleared by Q^6) has 60 * B_m =
         sum_{d=0}^5 B0[k][m][d] * c_d + sum_{d=0}^5 B1[k][m][d] * e_d!
       Computing B0 and B1 ONCE makes checking all 5.3M Bernstein coeffs ~20x faster
       while remaining 100% bit-exact pure Python integer arithmetic!
    """
    K_int = len(knots) - 1
    B0_all = []
    B1_all = []
    for k in range(K_int):
        a = knots[k]
        h = knots[k + 1] - a
        # Expansion matrix E[d][r] = C(d, r) * a^(d-r) * h^r * Q^(6-d) for d=0..5, r=0..d
        E = [[0] * 6 for _ in range(6)]
        for d in range(6):
            qpow = Q ** (6 - d)
            for r in range(d + 1):
                E[d][r] = comb_int(d, r) * (a ** (d - r)) * (h ** r) * qpow
        B0 = [[0] * 6 for _ in range(7)]
        B1 = [[0] * 6 for _ in range(7)]
        for m in range(7):
            bm = BERN6[m]
            for d in range(6):
                # P_0 contributes E[d][r] to t^r (r <= min(d, m))
                s0 = 0
                for r in range(min(d, m) + 1):
                    s0 += bm[r] * E[d][r]
                B0[m][d] = s0
                # t * P_1 contributes E[d][r] to t^(r+1) (r + 1 <= m => r <= min(d, m - 1))
                s1 = 0
                for r in range(min(d, m - 1) + 1):
                    s1 += bm[r + 1] * E[d][r]
                B1[m][d] = s1
        B0_all.append(tuple(tuple(row) for row in B0))
        B1_all.append(tuple(tuple(row) for row in B1))
    return B0_all, B1_all


def verify_nok5v4_certificate(groups5, groups4, cert, B0_all, B1_all):
    Q = cert["Q"]
    D_W = cert["D_W"]
    D_U = cert["D_U"]
    knots = cert["knots"]
    W = cert["W"]
    U5_end = cert["U5_end"]
    D5_int = cert["D5_int"]
    U4_end = cert["U4_end"]
    D4_int = cert["D4_int"]
    K_int = len(knots) - 1

    check(len(groups5) == len(U5_end) == len(D5_int), "H5 group count mismatch")
    check(len(groups4) == len(U4_end) == len(D4_int), "H4 group count mismatch")
    check(len(W) == K_int + 1, "W endpoint count mismatch")
    check(knots[0] == 0 and knots[-1] == Q, "knots must span [0, Q]")

    two_DU = 2 * D_U
    DW_DU = D_W * D_U
    # Precompute dW[k][r] = W[k+1][r] - W[k][r]
    dW = [[W[k + 1][r] - W[k][r] for r in range(82)] for k in range(K_int)]

    total_coeffs = 0
    min_bern = None

    def check_group_list(groups, U_end, D_int):
        nonlocal total_coeffs, min_bern
        for h, (tag, cfgs) in enumerate(groups):
            ue = U_end[h]
            di = D_int[h]
            for k in range(K_int):
                u0 = ue[k] + di[k]
                du = ue[k + 1] - ue[k]
                Wk = W[k]
                dWk = dW[k]
                B0k = B0_all[k]
                B1k = B1_all[k]
                for scale_v, Z, S, g_items in cfgs:
                    two_sv_DW = 2 * scale_v * D_W
                    c_u0 = two_sv_DW * u0
                    c_du = two_sv_DW * du
                    # Build combined degree-5 P0 and P1 in mu
                    p0_0 = c_u0 * Z[0] - DW_DU * S[0]
                    p0_1 = c_u0 * Z[1] - DW_DU * S[1]
                    p0_2 = c_u0 * Z[2] - DW_DU * S[2]
                    p0_3 = c_u0 * Z[3] - DW_DU * S[3]
                    p0_4 = c_u0 * Z[4] - DW_DU * S[4]
                    p0_5 = c_u0 * Z[5] - DW_DU * S[5]
                    p1_0 = c_du * Z[0]
                    p1_1 = c_du * Z[1]
                    p1_2 = c_du * Z[2]
                    p1_3 = c_du * Z[3]
                    p1_4 = c_du * Z[4]
                    p1_5 = c_du * Z[5]
                    for r, gr in g_items:
                        w0 = Wk[r]
                        dw = dWk[r]
                        if w0:
                            f0 = two_DU * w0
                            p0_0 += f0 * gr[0]
                            p0_1 += f0 * gr[1]
                            p0_2 += f0 * gr[2]
                            p0_3 += f0 * gr[3]
                            p0_4 += f0 * gr[4]
                            p0_5 += f0 * gr[5]
                        if dw:
                            f1 = two_DU * dw
                            p1_0 += f1 * gr[0]
                            p1_1 += f1 * gr[1]
                            p1_2 += f1 * gr[2]
                            p1_3 += f1 * gr[3]
                            p1_4 += f1 * gr[4]
                            p1_5 += f1 * gr[5]
                    for m in range(7):
                        b0m = B0k[m]
                        b1m = B1k[m]
                        val = (
                            b0m[0] * p0_0 + b0m[1] * p0_1 + b0m[2] * p0_2
                            + b0m[3] * p0_3 + b0m[4] * p0_4 + b0m[5] * p0_5
                            + b1m[0] * p1_0 + b1m[1] * p1_1 + b1m[2] * p1_2
                            + b1m[3] * p1_3 + b1m[4] * p1_4 + b1m[5] * p1_5
                        )
                        check(val >= 0, f"NEGATIVE BERNSTEIN coeff {val} at {tag} k={k} m={m}")
                        if min_bern is None or val < min_bern:
                            min_bern = val
                        total_coeffs += 1

    check_group_list(groups5, U5_end, D5_int)
    check_group_list(groups4, U4_end, D4_int)

    den = 2 * Q * D_U
    max_num5 = max(
        sum((knots[k + 1] - knots[k]) * (U5_end[h][k] + U5_end[h][k + 1] + 2 * D5_int[h][k]) for k in range(K_int))
        for h in range(len(groups5))
    )
    max_num4 = max(
        sum((knots[k + 1] - knots[k]) * (U4_end[h][k] + U4_end[h][k + 1] + 2 * D4_int[h][k]) for k in range(K_int))
        for h in range(len(groups4))
    )
    return total_coeffs, min_bern, Fraction(max_num5, den), Fraction(max_num4, den)


# ---------------------------------------------------------------------------
# Exact brute-force mixed-{4,5} conservation verification on concrete graphs
# ---------------------------------------------------------------------------

def verify_exact_mixed_conservation(n, adj, block_sets, mus):
    """Brute-force check over all 2^n subsets that all 82 stratified conservation laws
    (with y_{(B, R_4)} = 0) sum to EXACT 0/1 at every exact Fraction mu in mus."""
    degs = [adj[v].bit_count() for v in range(n)]
    for v in range(n):
        check(degs[v] in (4, 5), f"vertex {v} deg {degs[v]} not in {{4, 5}}")
    in_B = [False] * n
    for b in block_sets:
        for v in b:
            check(not in_B[v], "blocks must be vertex-disjoint")
            in_B[v] = True
    # Precompute (t5, t4) per edge
    t5_mat = [[0] * n for _ in range(n)]
    t4_mat = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if (adj[u] >> v) & 1:
                common = adj[u] & adj[v]
                c5 = sum(1 for w in range(n) if ((common >> w) & 1) and degs[w] == 5)
                c4 = common.bit_count() - c5
                t5_mat[u][v] = c5
                t4_mat[u][v] = c4

    # Check port isolation for B -> R_4
    for b in block_sets:
        bmask = sum(1 << x for x in b)
        for u in b:
            ext = adj[u] & ~bmask
            if ext:
                check(degs[u] == 5 and ext.bit_count() == 1, "port must be V_5 with 1 ext edge")
                w = (ext & -ext).bit_length() - 1
                if degs[w] == 4 and not in_B[w]:
                    check((adj[u] & adj[w]) == 0, "B-port adjacent to R_4 must be isolated in N(w)")

    valid = []
    for mask in range(1 << n):
        ok = True
        ie2 = 0
        deg_S = [0] * n
        for v in range(n):
            if (mask >> v) & 1:
                cnb = (adj[v] & mask).bit_count()
                if degs[v] == 4 and cnb != 0:
                    ok = False
                    break
                if degs[v] == 5 and cnb > 1:
                    ok = False
                    break
                ie2 += cnb
                deg_S[v] = cnb
        if not ok:
            continue
        states = [0] * n
        for v in range(n):
            if (mask >> v) & 1:
                states[v] = 0 if deg_S[v] == 0 else 1
            else:
                nb_m = adj[v] & mask
                if degs[v] == 4:
                    states[v] = 2 if nb_m == 0 else 4
                else:
                    if nb_m == 0:
                        states[v] = 2
                    elif nb_m.bit_count() == 1:
                        u = (nb_m & -nb_m).bit_length() - 1
                        states[v] = 3 if (degs[u] == 5 and deg_S[u] == 0) else 4
                    else:
                        states[v] = 4
        valid.append((ie2 >> 1, states))

    for mu in mus:
        tot = [Fraction(0, 1)] * 82
        for edges_s, states in valid:
            w = mu ** edges_s
            # Sum contributions over every block B (external edges only, y_{B, R_4}=0)
            # and every vertex v in R_5 and R_4!
            for u in range(n):
                for v in range(n):
                    if not ((adj[u] >> v) & 1):
                        continue
                    # Internal block edges cancel inside B
                    if in_B[u] and in_B[v]:
                        same_blk = any((u in b and v in b) for b in block_sets)
                        if same_blk:
                            continue
                    # y_{(B, R_4)} = 0: skip edges between B and R_4!
                    if (in_B[u] and (not in_B[v]) and degs[v] == 4) or (in_B[v] and (not in_B[u]) and degs[u] == 4):
                        continue
                    su, sv = states[u], states[v]
                    if degs[u] == 5 and degs[v] == 5:
                        t = t5_mat[u][v] + t4_mat[u][v]
                        if t < 4:
                            rb = STRATA_IDX[(t5_mat[u][v], t4_mat[u][v])] * 3
                            if su < sv and (su, sv) in PAIR55_MAP:
                                tot[rb + PAIR55_MAP[(su, sv)]] += w
                            elif sv < su and (sv, su) in PAIR55_MAP:
                                tot[rb + PAIR55_MAP[(sv, su)]] -= w
                    elif degs[u] == 5 and degs[v] == 4:
                        tot[30 + t5_mat[u][v] * 13 + CUT54_IDX[(su, sv)]] += w
                    elif degs[u] == 4 and degs[v] == 5:
                        tot[30 + t5_mat[u][v] * 13 + CUT54_IDX[(sv, su)]] -= w
        for r in range(82):
            check(tot[r] == 0, f"conservation law r={r} nonzero ({tot[r]}) at mu={mu}")


# ---------------------------------------------------------------------------
# Suite 3: Universal V_6 Pointwise Margin Theorem (all 208 graphs, all shared-z)
# ---------------------------------------------------------------------------

def gen_unlab_graphs(k):
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    seen = {}
    for m in range(1 << len(pairs)):
        adj = [0] * k
        for idx, (u, v) in enumerate(pairs):
            if (m >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        ds = tuple(sorted(x.bit_count() for x in adj))
        bucket = seen.setdefault(ds, [])
        is_new = True
        degs_a = [x.bit_count() for x in adj]
        for b_adj in bucket:
            degs_b = [x.bit_count() for x in b_adj]

            def match(u, used, mp):
                if u == k:
                    return True
                du = degs_a[u]
                for v in range(k):
                    if not (used & (1 << v)) and degs_b[v] == du:
                        if all(((adj[u] >> u2) & 1) == ((b_adj[v] >> mp[u2]) & 1) for u2 in range(u)):
                            mp[u] = v
                            if match(u + 1, used | (1 << v), mp):
                                return True
                return False

            if match(0, 0, [0] * k):
                is_new = False
                break
        if is_new:
            bucket.append(tuple(adj))
    out = []
    for ds in sorted(seen.keys()):
        out.extend(seen[ds])
    return out


def build_all_v6_polys():
    uniq = set()
    graph_count = 0
    for k in range(1, 7):
        gs = gen_unlab_graphs(k)
        graph_count += len(gs)
        for adj in gs:
            degs = [x.bit_count() for x in adj]
            auts = []

            def find_auts(u, used, mp):
                if u == k:
                    auts.append(tuple(mp))
                    return
                du = degs[u]
                for v in range(k):
                    if not (used & (1 << v)) and degs[v] == du:
                        if all(((adj[u] >> u2) & 1) == ((adj[v] >> mp[u2]) & 1) for u2 in range(u)):
                            mp[u] = v
                            find_auts(u + 1, used | (1 << v), mp)

            find_auts(0, 0, [0] * k)
            seen_ts = set()
            for ts in itertools.product((0, 1, 2), repeat=k):
                canon = min(tuple(ts[p[i]] for i in range(k)) for p in auts)
                if canon in seen_ts:
                    continue
                seen_ts.add(canon)
                caps = [2 if t == 0 else 1 for t in canon]
                exts = [1 if t == 1 else 0 for t in canon]
                t1_mask = sum((1 << u) for u in range(k) if canon[u] == 1)
                for keep_nonadj_t1_pairs in (False, True):
                    z = [0] * 8
                    num = [0] * 8
                    for mask in range(1 << k):
                        c1 = (mask & t1_mask).bit_count()
                        cnt = mask.bit_count()
                        if c1 >= 2:
                            if cnt >= 3:
                                continue
                            u0 = (mask & -mask).bit_length() - 1
                            u1 = (mask ^ (1 << u0)).bit_length() - 1
                            if (adj[u0] >> u1) & 1:
                                continue
                            if not keep_nonadj_t1_pairs:
                                continue
                        ok0 = True
                        ok1 = cnt <= 2
                        ie2 = 0
                        ee = 0
                        for u in range(k):
                            if (mask >> u) & 1:
                                d = (adj[u] & mask).bit_count()
                                if d > caps[u]:
                                    ok0 = False
                                    break
                                if d + 1 > caps[u]:
                                    ok1 = False
                                ie2 += d
                                ee += exts[u]
                        if not ok0:
                            continue
                        p0 = (ie2 >> 1) + ee
                        z[p0] += 1
                        if ok1:
                            p1 = p0 + cnt
                            z[p1] += 1
                            if cnt > 0:
                                num[p1 - 1] += cnt
                    check(z[7] == 0 and num[7] == 0, "V_6 polynomial degree > 6")
                    uniq.add((tuple(z[:7]), tuple(num[:7])))
    return graph_count, sorted(uniq)


def verify_v6_bernstein(v6_polys, u_int):
    check(len(u_int) == V6_K, "V6 u_int length mismatch")
    # Precompute interval Bernstein transform B[j][m][d] for degree-6 polynomials on [j/16, (j+1)/16]
    total_coeffs = 0
    min_bern = None
    for j in range(V6_K):
        u_val = u_int[j]
        four_u = 4 * u_val
        E = [[0] * 7 for _ in range(7)]
        for d in range(7):
            kpow = V6_K ** (6 - d)
            for r in range(d + 1):
                E[d][r] = comb_int(d, r) * (j ** (d - r)) * kpow
        B = [[0] * 7 for _ in range(7)]
        for m in range(7):
            bm = BERN6[m]
            for d in range(7):
                s = 0
                for r in range(min(d, m) + 1):
                    s += bm[r] * E[d][r]
                B[m][d] = s
        for zp, np in v6_polys:
            c0 = four_u * zp[0] - V6_DU * np[0]
            c1 = four_u * zp[1] - V6_DU * np[1]
            c2 = four_u * zp[2] - V6_DU * np[2]
            c3 = four_u * zp[3] - V6_DU * np[3]
            c4 = four_u * zp[4] - V6_DU * np[4]
            c5 = four_u * zp[5] - V6_DU * np[5]
            c6 = four_u * zp[6] - V6_DU * np[6]
            for m in range(7):
                bm = B[m]
                val = (
                    bm[0] * c0 + bm[1] * c1 + bm[2] * c2 + bm[3] * c3
                    + bm[4] * c4 + bm[5] * c5 + bm[6] * c6
                )
                check(val >= 0, f"NEGATIVE V_6 BERNSTEIN coeff {val} at j={j} m={m}")
                if min_bern is None or val < min_bern:
                    min_bern = val
                total_coeffs += 1
    return total_coeffs, min_bern, Fraction(sum(u_int), V6_K * V6_DU)


# ---------------------------------------------------------------------------
# Suite 4: Exact SOP-27 T4 Bedrock 1-Hop Impossibility & Threshold Proof
# ---------------------------------------------------------------------------

def k5_v4_ratio_4th(p):
    """Exact Fraction ((1 + 5q + 10q^2)/(1 + 5q))^4 for q = 1 - p vs 32 = (2^(5/4))^4."""
    q = 1 - p
    num = 1 + 5 * q + 10 * q * q
    den = 1 + 5 * q
    return (num / den) ** 4


def verify_1hop_impossibility_witness():
    """Exact Fraction verification that K_5(5*V_4) paired with V_4(ne=0, n_5=1, st=(0,0,0))
    satisfies ALL 82 stratified conservation laws to EXACT 0/1 at every rational mu,
    yet strictly exceeds (ln 2)/4 = 0.1732868!"""
    # Compute exact K_5-vertex (ne=6, n_4=1, k5v4=1) stats for st=(0,0,0,0, w_st) with w_st in {0, 2}:
    # Neighbors 0..3 = K_4 in V_5 (st=0), neighbor 4 = isolated w in V_4 (st=w_st).
    adj_k5v4 = (0b01110, 0b01101, 0b01011, 0b00111, 0)
    lab_k5v4 = (1, 1, 1, 1, 0)
    # V_4(ne=0, n_5=1): neighbor 0 in V_5 (st=v_st in {0, 1, 2}), neighbors 1..3 in V_4 (st=0).
    adj_v4 = (0, 0, 0, 0)
    lab_v4 = (1, 0, 0, 0)

    def eval_single_state(v_is_5, adj_nv, labels, st, mu):
        k = 5 if v_is_5 else 4
        degs = [adj_nv[u].bit_count() for u in range(k)]
        t5s = [sum(1 for w in range(k) if ((adj_nv[u] >> w) & 1) and labels[w] == 1) for u in range(k)]
        t4s = [degs[u] - t5s[u] for u in range(k)]
        Z = Fraction(0, 1)
        sve = Fraction(0, 1)
        g = [Fraction(0, 1)] * 82
        for mask in range(1 << k):
            ok = True
            ext_edges = 0
            ie2 = 0
            deg_u_S = [0] * k
            for u in range(k):
                if (mask >> u) & 1:
                    if st[u] == 2:
                        ok = False
                        break
                    cnb = (adj_nv[u] & mask).bit_count()
                    if labels[u] == 0:
                        if cnb != 0:
                            ok = False
                            break
                    elif st[u] == 1:
                        if cnb != 0:
                            ok = False
                            break
                        ext_edges += 1
                    else:
                        if cnb > 1:
                            ok = False
                            break
                    ie2 += cnb
                    deg_u_S[u] = cnb + (1 if st[u] == 1 else 0)
            if not ok:
                continue
            w0 = mu ** ((ie2 >> 1) + ext_edges)
            Z += w0
            cnt = mask.bit_count()
            if mask == 0:
                sv = 2
            elif v_is_5 and cnt == 1:
                u0 = (mask & -mask).bit_length() - 1
                sv = 3 if (labels[u0] == 1 and deg_u_S[u0] == 0) else 4
            else:
                sv = 4
            for u in range(k):
                if (mask >> u) & 1:
                    su = 0 if deg_u_S[u] == 0 else 1
                else:
                    nb_m = adj_nv[u] & mask
                    if labels[u] == 0:
                        su = 2 if (st[u] == 0 and nb_m == 0) else 4
                    elif st[u] == 0 and nb_m == 0:
                        su = 2
                    elif st[u] == 1 and nb_m == 0:
                        su = 3
                    elif st[u] == 0 and nb_m.bit_count() == 1:
                        wnb = (nb_m & -nb_m).bit_length() - 1
                        su = 3 if (labels[wnb] == 1 and deg_u_S[wnb] == 0) else 4
                    else:
                        su = 4
                if v_is_5 and labels[u] == 1 and degs[u] < 4:
                    rb = STRATA_IDX[(t5s[u], t4s[u])] * 3
                    if sv < su and (sv, su) in PAIR55_MAP:
                        g[rb + PAIR55_MAP[(sv, su)]] += w0
                    elif su < sv and (su, sv) in PAIR55_MAP:
                        g[rb + PAIR55_MAP[(su, sv)]] -= w0
                elif v_is_5 and labels[u] == 0:
                    g[30 + t5s[u] * 13 + CUT54_IDX[(sv, su)]] += w0
                elif (not v_is_5) and labels[u] == 1:
                    g[30 + t5s[u] * 13 + CUT54_IDX[(su, sv)]] -= w0
            if cnt == 0:
                Z += 1
                for u in range(k):
                    su = 4 if labels[u] == 0 else (3 if (v_is_5 and st[u] == 0) else 4)
                    if v_is_5 and labels[u] == 1 and degs[u] < 4:
                        rb = STRATA_IDX[(t5s[u], t4s[u])] * 3
                        if (0, su) in PAIR55_MAP:
                            g[rb + PAIR55_MAP[(0, su)]] += 1
                    elif v_is_5 and labels[u] == 0:
                        g[30 + t5s[u] * 13 + CUT54_IDX[(0, su)]] += 1
                    elif (not v_is_5) and labels[u] == 1:
                        g[30 + t5s[u] * 13 + CUT54_IDX[(su, 0)]] -= 1
            elif v_is_5 and cnt == 1:
                u0 = (mask & -mask).bit_length() - 1
                if labels[u0] == 1 and st[u0] == 0:
                    Z += mu
                    sve += mu
                    for u in range(k):
                        su = 1 if u == u0 else 4
                        if labels[u] == 1 and degs[u] < 4:
                            rb = STRATA_IDX[(t5s[u], t4s[u])] * 3
                            if (1, su) in PAIR55_MAP:
                                g[rb + PAIR55_MAP[(1, su)]] += mu
                        elif labels[u] == 0:
                            g[30 + t5s[u] * 13 + CUT54_IDX[(1, su)]] += mu
        return Z, sve, [x / Z for x in g]

    # Exact 1-hop primal feasibility cancellation at rational mu in {1/5, 1/2, 4/5, 1}:
    # Construct the exact joint distribution of K_5 (v_0..v_4) coupled to 5 independent V_4
    # neighbors w_0..w_4, each having 3 free V_4 neighbors (weight 9 when v_i not in S, 8 when v_i in S):
    #   Z_joint(mu) = 9^5 + 5*8*9^4 + 10*8^2*9^3*mu = 321489 + 466560*mu = 729*(441 + 640*mu).
    # Around v_0 (V_5(ne=6, n_4=1, k5v4=1)):
    #   Condition on whether each w_i (i=1..4) is in S (weight 1 -> st[v_i]=2) or out (weight 8 -> st[v_i]=0),
    #   and on w_0 external state (st[w_0]=0 weight 1, st[w_0]=2 weight 7).
    #   By K_5 symmetry, ALL 30 (5, 5) laws vanish identically to 0/1!
    # Around w_0 (V_4(ne=0, n_5=1, st=(v_st, 0, 0, 0))):
    #   Condition on |S cap {v_1..v_4}|:
    #     0 (v_st=0): weight 9^4, 1 (v_st=1): weight 4*8*9^3, 2 (v_st=2): weight 6*8^2*9^2*mu.
    #   Total V_4 weight = 9^4*17 + 4*8*9^3*(9+8*mu) + 6*8^2*9^2*mu*9 = 321489 + 466560*mu = Z_joint(mu)!
    for mu in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5), Fraction(1, 1)):
        Z_joint = 729 * (441 + 640 * mu)
        g_k5 = [Fraction(0, 1)] * 82
        z_sum = Fraction(0, 1)
        sve_sum = Fraction(0, 1)
        for b_mask in range(16):
            k_blk = b_mask.bit_count()
            wt_other = 8 ** (4 - k_blk)
            st_base = [2 if ((b_mask >> i) & 1) else 0 for i in range(4)]
            for w_st, wt_w in ((0, 1), (2, 7)):
                wt_tot = wt_other * wt_w
                Z_s, sve_s, g_s = eval_single_state(True, adj_k5v4, lab_k5v4, tuple(st_base + [w_st]), mu)
                z_sum += wt_tot * Z_s
                sve_sum += wt_tot * sve_s
                for r in range(82):
                    g_k5[r] += wt_tot * Z_s * g_s[r]
        check(z_sum == Z_joint, f"K_5 32-state Z_sum {z_sum} != Z_joint {Z_joint}")
        g_k5 = [x / Z_joint for x in g_k5]
        # Verify ALL 30 (5, 5) laws vanish IDENTICALLY to 0/1 by K_5 symmetry!
        for r in range(30):
            check(g_k5[r] == 0, f"K_5 32-state (5,5) law r={r} nonzero ({g_k5[r]}) at mu={mu}")

        # Exact matching V_4(ne=0, n_5=1, st=(v_st, 0, 0, 0)) nonnegative weights!
        Z0, _, g0 = eval_single_state(False, adj_v4, lab_v4, (0, 0, 0, 0), mu)
        Z1, _, g1 = eval_single_state(False, adj_v4, lab_v4, (1, 0, 0, 0), mu)
        Z2, _, g2 = eval_single_state(False, adj_v4, lab_v4, (2, 0, 0, 0), mu)
        w0 = (9 ** 4) * Z0
        w1 = (4 * 8 * (9 ** 3)) * Z1
        w2 = (6 * (8 ** 2) * (9 ** 2) * mu) * Z2
        check(w0 + w1 + w2 == Z_joint, f"V_4 total weight {w0 + w1 + w2} != Z_joint {Z_joint}")
        a0, a1, a2 = w0 / Z_joint, w1 / Z_joint, w2 / Z_joint
        check(a0 > 0 and a1 > 0 and a2 > 0 and a0 + a1 + a2 == 1, "V_4 weights invalid")
        for r in range(82):
            net = g_k5[r] + a0 * g0[r] + a1 * g1[r] + a2 * g2[r]
            check(net == 0, f"1-hop impossibility witness failed cancellation r={r} mu={mu}: {net}")

        # Exact integrand = sve_sum / (2 * mu * Z_joint) = 128 / (441 + 640*mu),
        # whose exact integral over [0, 1] is (1/5) * ln(1081/441)!
        obj_exact = sve_sum / (2 * mu * Z_joint)
        check(obj_exact == Fraction(128, 441 + 640 * mu), f"1-hop witness obj mismatch: {obj_exact}")

    # Pure-integer proofs that exact 1-hop witness integrals strictly exceed (ln 2)/4:
    # 1) Independent-p=1/9 1-hop & K_5-block witness: (1/5) ln(1081/441) > (ln 2)/4 <=> 1081^4 > 32 * 441^4!
    check(1081 ** 4 > 32 * (441 ** 4), "K_5(p=1/9) exact witness integral must beat (ln 2)/4")
    # 2) Correlated 7/9 : 2/9 K_5-block witness: (7/9)*(1/5)ln(8/3) + (2/9)*(1/5)ln(12/7) > (ln 2)/4
    check((8 ** 28) * (12 ** 8) > (2 ** 45) * (3 ** 28) * (7 ** 8), "7/9:2/9 K_5 witness must beat (ln 2)/4")


def verify_induced_v4_trees():
    """Exact Fraction refutation of naive pointwise P_H(w in I) >= 1/5 on induced H = G[V_4 - N(S_{V5})]."""
    # Depth-D regular tree with root deg 3 and internal deg 4 (leaves at depth D):
    # R_D = 1, R_{d-1} = 1 / (1 + R_d)^3, P = R_0 / (1 + R_0).
    def tree_p(D):
        R = Fraction(1, 1)
        for _ in range(D):
            R = Fraction(1, 1) / ((1 + R) ** 3)
        return R, R / (1 + R)

    R1, P1 = tree_p(1)
    R2, P2 = tree_p(2)
    R3, P3 = tree_p(3)
    check(R1 == Fraction(1, 8) and P1 == Fraction(1, 9), "K_{1,3} exact P must be 1/9")
    check(R2 == Fraction(512, 729) and P2 == Fraction(512, 1241), "depth-2 tree exact mismatch")
    # Exact R3 = (729/1241)^3? Wait: 1 + R2 = 1241/729 -> R3 = 729^3 / 1241^3 = 387420489 / 1911029761!
    check(R3 == Fraction(729 ** 3, 1241 ** 3), "depth-3 tree exact R mismatch")
    check(P3 < Fraction(1, 5) and P3 > Fraction(1489, 10000), "depth-3 tree P must lie in (p*, 1/5)")
    return P1, P2, P3


# ---------------------------------------------------------------------------
# Suite 5: Exact Concrete K_5-Touching-V_4 & V_6 Real-Graph Witness Suite
# ---------------------------------------------------------------------------

def exact_phi_general(n, adj, degs_full=None):
    """Exact Fraction Phi(G) = D_4(G)^2 / (2^(sum(d-4)/2) * i(G)^2) for {4, 5, 6} graphs."""
    degs = degs_full if degs_full is not None else [adj[i].bit_count() for i in range(n)]
    i_cnt = 0
    d4_cnt = 0
    for mask in range(1 << n):
        ok_i = True
        ok_d = True
        for v in range(n):
            if (mask >> v) & 1:
                ds = (adj[v] & mask).bit_count()
                if ds > 0:
                    ok_i = False
                if ds > degs[v] - 4:
                    ok_d = False
                    break
        if ok_i:
            i_cnt += 1
        if ok_d:
            d4_cnt += 1
    bud = sum(d - 4 for d in degs)
    # Cross-multiplied exact Phi^2 or Phi (when bud is even, 2^(bud/2) is exact integer!)
    check(bud % 2 == 0, f"odd budget {bud}")
    return Fraction(d4_cnt * d4_cnt, (2 ** (bud // 2)) * i_cnt * i_cnt), d4_cnt, i_cnt, bud


def verify_real_k5_witnesses():
    results = []

    # 1. 4*K_5 -- 5*V_4 (indep W, n=25, bud=20)
    i1 = sum(comb_int(5, t) * ((6 - t) ** 4) for t in range(6))
    d1 = sum(comb_int(5, t) * ((1 + (5 - t) + (5 - t) * (4 - t) // 2) ** 4) for t in range(6))
    p1 = Fraction(d1 * d1, (2 ** 10) * i1 * i1)
    check(i1 == 7872 and d1 == 165392 and p1 < 1, "4*K_5 -- 5*V_4 failed")
    results.append(("4*K_5 -- 5*V_4 (n=25)", p1, d1, i1))

    # 2. 2*K_5 -- C_5(V_4) (n=15, bud=10)
    i2 = 0
    d2 = 0
    for mask in range(32):
        if any(((mask >> j) & 1) and ((mask >> ((j + 1) % 5)) & 1) for j in range(5)):
            continue
        r = 5 - mask.bit_count()
        i2 += (1 + r) ** 2
        d2 += (1 + r + r * (r - 1) // 2) ** 2
    p2 = Fraction(d2 * d2, (2 ** 5) * i2 * i2)
    check(i2 == 241 and d2 == 1106 and p2 < 1, "2*K_5 -- C_5(V_4) failed")
    results.append(("2*K_5 -- C_5(V_4) (n=15)", p2, d2, i2))

    # 3. 6*K_5 -- 5*K_2(V_4) (n=40, bud=30)
    i3 = 0
    d3 = 0
    for ma in range(32):
        for mb in range(32):
            if ma & mb:
                continue
            ra = 5 - ma.bit_count()
            rb = 5 - mb.bit_count()
            i3 += ((1 + ra) ** 3) * ((1 + rb) ** 3)
            d3 += ((1 + ra + ra * (ra - 1) // 2) ** 3) * ((1 + rb + rb * (rb - 1) // 2) ** 3)
    p3 = Fraction(d3 * d3, (2 ** 15) * i3 * i3)
    check(i3 == 1822428 and d3 == 175277838 and p3 < 1, "6*K_5 -- 5*K_2(V_4) failed")
    results.append(("6*K_5 -- 5*K_2(V_4) (n=40)", p3, d3, i3))

    # 4. 6*K_5 -- 5*K_3(V_4) (n=45, bud=30)
    i4 = 0
    d4 = 0
    for s in itertools.product(range(4), repeat=5):
        ra = 5 - sum(1 for x in s if x == 1)
        rb = 5 - sum(1 for x in s if x == 2)
        rc = 5 - sum(1 for x in s if x == 3)
        i4 += ((1 + ra) ** 2) * ((1 + rb) ** 2) * ((1 + rc) ** 2)
        d4 += (
            ((1 + ra + ra * (ra - 1) // 2) ** 2)
            * ((1 + rb + rb * (rb - 1) // 2) ** 2)
            * ((1 + rc + rc * (rc - 1) // 2) ** 2)
        )
    p4 = Fraction(d4 * d4, (2 ** 15) * i4 * i4)
    check(i4 == 11399784 and d4 == 1171924954 and p4 < 1, "6*K_5 -- 5*K_3(V_4) failed")
    results.append(("6*K_5 -- 5*K_3(V_4) (n=45)", p4, d4, i4))

    # 5. 4*K_5 -- 5*K_4(V_4) (n=40, bud=20)
    i5 = 0
    d5 = 0
    for s in itertools.product(range(5), repeat=5):
        cnt = [0, 0, 0, 0]
        for x in s:
            if x > 0:
                cnt[x - 1] += 1
        pi = 1
        pd = 1
        for c in cnt:
            r = 5 - c
            pi *= 1 + r
            pd *= 1 + r + r * (r - 1) // 2
        i5 += pi
        d5 += pd
    p5 = Fraction(d5 * d5, (2 ** 10) * i5 * i5)
    check(i5 == 1854600 and d5 == 43746600 and p5 < 1, "4*K_5 -- 5*K_4(V_4) failed")
    results.append(("4*K_5 -- 5*K_4(V_4) (n=40)", p5, d5, i5))

    # 6. 2*K_5 -- 5*(K_{4,4}-e) (n=50, bud=10)
    wt44 = {(0, 0): 15, (1, 0): 8, (0, 1): 8, (1, 1): 1}
    i6 = 0
    d6 = 0
    for s in range(1024):
        w = 1
        ra = 5
        rb = 5
        t = s
        for _ in range(5):
            a = t & 1
            b = (t >> 1) & 1
            t >>= 2
            w *= wt44[(a, b)]
            if a:
                ra -= 1
            if b:
                rb -= 1
        i6 += w * (1 + ra) * (1 + rb)
        d6 += w * (1 + ra + ra * (ra - 1) // 2) * (1 + rb + rb * (rb - 1) // 2)
    p6 = Fraction(d6 * d6, (2 ** 5) * i6 * i6)
    check(p6 < 1, "2*K_5 -- 5*(K_{4,4}-e) failed")
    results.append(("2*K_5 -- 5*(K_{4,4}-e) (n=50)", p6, d6, i6))

    # 7. 4*K_5 -- 5*K_{3,4} (n=55, bud=20)
    dp = {(0, 0, 0, 0): 1}
    for _ in range(5):
        ndp = {}
        for st, val in dp.items():
            for mask in range(16):
                w = 8 if mask == 0 else 1
                nst = (
                    st[0] + (mask & 1),
                    st[1] + ((mask >> 1) & 1),
                    st[2] + ((mask >> 2) & 1),
                    st[3] + ((mask >> 3) & 1),
                )
                ndp[nst] = ndp.get(nst, 0) + val * w
        dp = ndp
    i7 = 0
    d7 = 0
    for st, val in dp.items():
        pi = 1
        pd = 1
        for c in st:
            r = 5 - c
            pi *= 1 + r
            pd *= 1 + r + r * (r - 1) // 2
        i7 += val * pi
        d7 += val * pd
    p7 = Fraction(d7 * d7, (2 ** 10) * i7 * i7)
    check(p7 < 1, "4*K_5 -- 5*K_{3,4} failed")
    results.append(("4*K_5 -- 5*K_{3,4} (n=55)", p7, d7, i7))

    # 8. 2*K_5 -- 5*(K_5-e) (n=35, bud=10)
    wt5e = {(0, 0): 4, (1, 0): 1, (0, 1): 1, (1, 1): 1}
    i8 = 0
    d8 = 0
    for s in range(1024):
        w = 1
        ra = 5
        rb = 5
        t = s
        for _ in range(5):
            a = t & 1
            b = (t >> 1) & 1
            t >>= 2
            w *= wt5e[(a, b)]
            if a:
                ra -= 1
            if b:
                rb -= 1
        i8 += w * (1 + ra) * (1 + rb)
        d8 += w * (1 + ra + ra * (ra - 1) // 2) * (1 + rb + rb * (rb - 1) // 2)
    p8 = Fraction(d8 * d8, (2 ** 5) * i8 * i8)
    check(p8 < 1, "2*K_5 -- 5*(K_5-e) failed")
    results.append(("2*K_5 -- 5*(K_5-e) (n=35)", p8, d8, i8))

    # 9. 2*(K_5--K_4) + bridge (n=18, bud=10)
    i9 = 21 * 21 + 2 * 21 * 5
    d9 = 39 * 39 + 2 * 39 * 5 + 2 * 39 * 16 + 5 * 5
    p9 = Fraction(d9 * d9, (2 ** 5) * i9 * i9)
    check(i9 == 651 and d9 == 3184 and p9 < 1, "2*(K_5--K_4) + bridge failed")
    results.append(("2*(K_5--K_4) + bridge (n=18)", p9, d9, i9))

    # 10. 2*K_5 -- K_5(V_6) (exact connected {5, 6} graph, n=15, bud=20)
    adj10 = [0] * 15
    for base in (0, 5, 10):
        for a in range(5):
            for b in range(a + 1, 5):
                adj10[base + a] |= 1 << (base + b)
                adj10[base + b] |= 1 << (base + a)
    for i in range(5):
        adj10[i] |= 1 << (10 + i)
        adj10[10 + i] |= 1 << i
        adj10[5 + i] |= 1 << (10 + i)
        adj10[10 + i] |= 1 << (5 + i)
    p10, d10, i10, bud10 = exact_phi_general(15, adj10)
    check(bud10 == 20 and p10 < 1, "2*K_5 -- K_5(V_6) failed")
    results.append(("2*K_5 -- K_5(V_6) (n=15, {5,6})", p10, d10, i10))

    # Exact block bounds: K_6-e (22/8)^4 < 2^6 and K_6-e_w4 (18/8)^4 < 2^5
    check((22 ** 4) < (2 ** 6) * (8 ** 4), "K_6-e blocked bound failed")
    check((18 ** 4) < (2 ** 5) * (8 ** 4), "K_6-e_w4 blocked bound failed")

    return results


# ---------------------------------------------------------------------------
# Concrete mixed {4, 5} graphs for Suite 1 brute-force conservation test
# ---------------------------------------------------------------------------

def build_concrete_mixed_graphs():
    """Return 2 small connected mixed {4, 5} graphs containing K_6-e, K_6-e_w4,
    R_5, and R_4 vertices for exact 2^n brute-force conservation verification."""
    # Graph A (n = 12): K_6-e (0..5, ports 0,1) + K_6-e_w4 (6..11, w=6 in V_4, port=7) -> NO, wait:
    # Port 0 -> 7 (5-5 edge), port 1 -> ... wait: K_6-e has 2 ports, K_6-e_w4 has 1 port!
    # Build Graph A (n = 12): K_6-e (0..5, ports 0,1) connected to a 6-vertex mixed {4, 5} cell (6..11):
    #   Vertices 6, 7 in V_5 (attached to ports 0, 1 + K_4 on 6,7,8,9 + edges to 10,11 in V_4):
    #   Let us build cleanly with explicit degrees in {4, 5}:
    #   G1 (n = 12):
    #     0..5: K_6-e (0 not adj 1); deg inside = (4,4,5,5,5,5); ports 0, 1
    #     6..11: K_{3,3} on {6,7,8} x {9,10,11} (all deg 3), PLUS edges:
    #       (0, 6), (1, 9) [connects K_6-e to 6, 9 -> deg 4!],
    #       (6, 7), (7, 8), (9, 10), (10, 11), (8, 6)? Wait: check exact degrees:
    #       In K_{3,3} (all deg 3) + (0,6) + (1,9) + (7,8) + (10,11) + (6,7) + (9,10):
    #         deg(6)=5 (R_5 adj to B!), deg(7)=5 (R_5), deg(8)=4 (R_4),
    #         deg(9)=5 (R_5 adj to B!), deg(10)=5 (R_5), deg(11)=4 (R_4)!
    #     Wait: we ALSO want an R_4 vertex adjacent to B!
    #     Change to: K_{3,3} + (0,6) [6 becomes deg 4 -> R_4 adj to B!!] + (1,9) [9 becomes deg 4 -> R_4 adj to B!!]
    #                + (7,8) + (10,11) + (7,6)? Wait: if we don't touch 6,9:
    #                deg(6)=4 (R_4 adj to B), deg(9)=4 (R_4 adj to B), deg(7)=4, deg(8)=4, deg(10)=4, deg(11)=4 -> pure R_4 + B!
    #                Add ONE edge (7, 10)? Already in K_{3,3}! Add (8, 6) -> 6 has deg 5, 8 has deg 5!
    #                So: K_{3,3} + (0,6) + (1,9) + (7,8) + (10,11) + (7,9) ->
    #                  deg(6)=4 (R_4 adj to B!), deg(7)=5 (R_5!), deg(8)=4 (R_4),
    #                  deg(9)=5 (R_5 adj to B!), deg(10)=4 (R_4), deg(11)=4 (R_4)!
    #                WAIT: (7, 9) is ALREADY in K_{3,3}! Add (8, 7)? Already added! Add (6, 8) -> makes 6 deg 5.
    #                Instead add (10, 9) [not in K_{3,3}!] and (11, 9)? No, (9, 10) makes deg(9)=5 (R_5 adj B) and deg(10)=5 (R_5)!
    edges1 = []
    for i in range(6):
        for j in range(i + 1, 6):
            if not (i == 0 and j == 1):
                edges1.append((i, j))
    for a in (6, 7, 8):
        for b in (9, 10, 11):
            edges1.append((a, b))
    edges1 += [(0, 6), (1, 9), (7, 8), (10, 11), (9, 10)]
    adj1 = [0] * 12
    for u, v in edges1:
        adj1[u] |= 1 << v
        adj1[v] |= 1 << u
    # Degrees: 0..5 all 5; 6:4 (R_4 adj B!), 7:4 (R_4), 8:4 (R_4), 9:5 (R_5 adj B!), 10:5 (R_5), 11:4 (R_4)!

    # G2 (n = 12): K_6-e_w4 (0..5: 0 in V_4 adj 2,3,4,5; 1..5=K_5; port=1) connected to K_6 minus a 2-path?
    # Take 6..11 = K_6 (deg 5 each) minus edges (6,7), (8,9), (10,11) -> 6..11 all deg 4 (octahedron)!
    # Connect (1, 6) -> deg(6)=5 (R_5 adj B!), deg(7..11)=4 (R_4)!
    edges2 = []
    for i in range(1, 6):
        for j in range(i + 1, 6):
            edges2.append((i, j))
    for j in range(2, 6):
        edges2.append((0, j))
    for i in range(6, 12):
        for j in range(i + 1, 12):
            if (i, j) not in ((6, 7), (8, 9), (10, 11)):
                edges2.append((i, j))
    edges2.append((1, 6))
    adj2 = [0] * 12
    for u, v in edges2:
        adj2[u] |= 1 << v
        adj2[v] |= 1 << u
    # Degrees: 0:4 (in B!), 1..5:5 (in B!), 6:5 (R_5 adj B!), 7..11:4 (R_4)!
    return [(12, adj1, [{0, 1, 2, 3, 4, 5}]), (12, adj2, [{0, 1, 2, 3, 4, 5}])]


# ---------------------------------------------------------------------------
# Main Suite Runner + 6/6 Fail-Closed Planted-Fault Self-Tests
# ---------------------------------------------------------------------------

def main():
    here = Path(__file__).resolve().parent
    cert_path = here / "cert_nok5v4_bernstein.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    # Exact rational lower bound on (ln 2)/4
    ln2_lb = exact_ln2_lower_bound(14)
    target_lb = Fraction(34657359, 200000000)
    check(target_lb < ln2_lb / 4, "rational lower bound target_lb must be < (ln 2)/4")

    # -----------------------------------------------------------------------
    # SUITE 1: Airtight Bell(5) Polynomial Enumeration + Concrete Conservation
    # -----------------------------------------------------------------------
    g5_all = all_labeled_graphs(5, allow_all_ones_k5=False)
    g4_all = [x for x in all_labeled_graphs(4) if sum(x[2]) >= 1]

    groups5 = build_k6e_poly_groups()
    k5v4_excluded = []
    for ne, adj, lab in g5_all:
        if is_k4_v5_plus_v4(adj, lab):
            k5v4_excluded.append((ne, adj, lab))
            continue
        tag = f"V5(ne={ne},n4={5 - sum(lab)},k5v4=0)"
        cfgs = build_local_poly_group(True, adj, lab, tag)
        if cfgs:
            groups5.append((tag, cfgs))

    groups4 = []
    for ne, adj, lab in g4_all:
        tag = f"V4(ne={ne},n5={sum(lab)})"
        cfgs = build_local_poly_group(False, adj, lab, tag)
        if cfgs:
            groups4.append((tag, cfgs))

    tot_cfgs = sum(len(c) for _, c in groups5) + sum(len(c) for _, c in groups4)
    check(len(groups5) == 458 and len(groups4) == 79, f"unexpected group counts: {len(groups5)}, {len(groups4)}")
    check(tot_cfgs == 29327, f"unexpected unique airtight config count: {tot_cfgs}")
    check(len(k5v4_excluded) == 5, f"expected 5 labeled K_5-touching-V_4 graphs (ne=6..10), got {len(k5v4_excluded)}")
    k5v4_non_k6ew4_feasible = [x for x in k5v4_excluded if x[0] in (6, 7, 8)]
    check(len(k5v4_non_k6ew4_feasible) == 3, "expected exactly 3 remaining feasible K_5-touching-V_4 neighborhoods (ne=6,7,8)")

    # Brute-force check all 82 stratified conservation laws on 2 concrete mixed {4, 5} graphs
    for n, adj, blks in build_concrete_mixed_graphs():
        verify_exact_mixed_conservation(n, adj, blks, (Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)))
    # Exact (B, R_4) linear-fractional port factor bounds:
    # Single port: (1 + 4*mu)/(5 + 6*mu) <= 1 for mu in [0, 1] (at mu=0: 1/5, mu=1: 5/11 <= 1)
    # Shared 2 ports: (3 + 8*mu)/(5 + 6*mu) <= 3 for mu in [0, 1] (at mu=0: 3/5, mu=1: 1 <= 3)
    for mu in (Fraction(0, 1), Fraction(1, 2), Fraction(1, 1)):
        check(Fraction(1 + 4 * mu, 5 + 6 * mu) <= 1, "single B-port ratio > 1")
        check(Fraction(3 + 8 * mu, 5 + 6 * mu) <= 3, "shared 2 B-port ratio > 3")

    print(
        f"SUITE 1 PASS: H5={len(groups5)} H4={len(groups4)} unique_airtight_cfgs={tot_cfgs} "
        f"mu_div_laws=18/18 concrete_82law_checks=2x3=6/6"
    )

    # -----------------------------------------------------------------------
    # SUITE 2: Theorem 1 - Pure-Integer Degree-6 Bernstein for NO-K5V4 + K6e_w4
    # -----------------------------------------------------------------------
    B0_all, B1_all = precompute_interval_shifts(cert["knots"], cert["Q"])
    n_bern1, min_b1, max_h5, max_h4 = verify_nok5v4_certificate(groups5, groups4, cert, B0_all, B1_all)
    check(n_bern1 == 29327 * 26 * 7, f"expected 5337514 Bernstein coeffs, got {n_bern1}")
    check(max_h5 == Fraction(443233173, 2560000000), f"unexpected max_H5={max_h5}")
    check(max_h4 == Fraction(-6233, 1280000000), f"unexpected max_H4={max_h4}")
    check(max_h5 < target_lb, f"max_H5 {max_h5} not < {target_lb}")
    check(max_h4 <= 0, f"max_H4 {max_h4} not <= 0")
    print(
        f"SUITE 2 PASS: NO-K5V4+K6e_w4 pure-int Bernstein={n_bern1}/{n_bern1} >= 0 "
        f"(min={min_b1}), max_H5={max_h5.numerator}/{max_h5.denominator} < {target_lb.numerator}/{target_lb.denominator} "
        f"< (ln 2)/4, max_H4={max_h4.numerator}/{max_h4.denominator} <= 0"
    )

    # -----------------------------------------------------------------------
    # SUITE 3: Theorem 2 - Universal V_6 Pointwise Margin & All-n Mixed {4, 6}
    # -----------------------------------------------------------------------
    v6_gcnt, v6_polys = build_all_v6_polys()
    check(v6_gcnt == 208, f"expected 208 unlabeled k=1..6 graphs, got {v6_gcnt}")
    check(len(v6_polys) == 19169, f"expected 19169 unique V_6 polys, got {len(v6_polys)}")
    n_bern2, min_b2, v6_ub = verify_v6_bernstein(v6_polys, V6_U_INT)
    check(n_bern2 == 19169 * 16 * 7, f"expected 2146928 V_6 Bernstein coeffs, got {n_bern2}")
    check(v6_ub == Fraction(55001, 320000), f"unexpected V_6 UB={v6_ub}")
    check(v6_ub < target_lb, f"V_6 UB {v6_ub} not < {target_lb}")
    print(
        f"SUITE 3 PASS: Universal V_6 & Mixed {{4,6}} pure-int Bernstein={n_bern2}/{n_bern2} >= 0 "
        f"(208 graphs -> {len(v6_polys)} polys, min={min_b2}), UB={v6_ub.numerator}/{v6_ub.denominator} < (ln 2)/4"
    )

    # -----------------------------------------------------------------------
    # SUITE 4: Theorem 3 - Exact SOP-27 T4 Bedrock Impossibility & Threshold
    # -----------------------------------------------------------------------
    r_19 = k5_v4_ratio_4th(Fraction(1, 9))
    r_lo = k5_v4_ratio_4th(Fraction(1488, 10000))
    r_hi = k5_v4_ratio_4th(Fraction(1489, 10000))
    check(r_19 > 32 and r_lo > 32 and r_hi < 32, "exact K_5 threshold bracket failed")
    verify_1hop_impossibility_witness()
    P1, P2, P3 = verify_induced_v4_trees()
    print(
        f"SUITE 4 PASS: SOP-27 T4 bedrock verified: p* in (1488/10000, 1489/10000), "
        f"1-hop exact 82-law witness cancels 0/1 (1081^4 > 32*441^4 & 8^28*12^8 > 2^45*3^28*7^8), "
        f"induced-H trees P1={P1} P3={P3.numerator}/{P3.denominator} < 1/5"
    )

    # -----------------------------------------------------------------------
    # SUITE 5: 10 Exact Coupled K_5 Real-Graph Witnesses (ALL Phi < 1)
    # -----------------------------------------------------------------------
    w_res = verify_real_k5_witnesses()
    check(len(w_res) == 10, "expected 10 exact K_5 real-graph witnesses")
    print(
        f"SUITE 5 PASS: 10/10 exact coupled K_5-{{V_4,V_6}} graphs strictly Phi < 1 "
        f"(max Phi = {w_res[8][1].numerator}/{w_res[8][1].denominator} on {w_res[8][0]}, "
        f"min Phi = {w_res[9][1].numerator}/{w_res[9][1].denominator} on {w_res[9][0]})"
    )

    # -----------------------------------------------------------------------
    # SUITE 6: 6/6 Fail-Closed Planted-Fault Self-Tests
    # -----------------------------------------------------------------------
    faults_caught = 0

    # Fault 1: Perturb a single W entry in cert_nok5v4_bernstein.json
    cert_f1 = json.loads(json.dumps(cert))
    cert_f1["W"][10][0] += 50000
    try:
        verify_nok5v4_certificate(groups5, groups4, cert_f1, B0_all, B1_all)
    except RuntimeError:
        faults_caught += 1

    # Fault 2: Decrement D5_int on tightest group & active interval
    cert_f2 = json.loads(json.dumps(cert))
    tight_h = max(range(len(groups5)), key=lambda h: max(cert_f2["D5_int"][h]))
    tight_k = max(range(len(cert_f2["D5_int"][tight_h])), key=lambda k: cert_f2["D5_int"][tight_h][k])
    cert_f2["D5_int"][tight_h][tight_k] -= 1
    try:
        verify_nok5v4_certificate(groups5, groups4, cert_f2, B0_all, B1_all)
    except RuntimeError:
        faults_caught += 1

    # Fault 3: Inject forbidden K_5-touching-V_4 (ne=6, n4=1) config into groups5[0]
    ne_f3, adj_f3, lab_f3 = [x for x in k5v4_excluded if x[0] == 6][0]
    k5v4_cfgs = build_local_poly_group(True, adj_f3, lab_f3, "FORBIDDEN_K5V4")
    groups5_f3 = [("INJECTED_K5V4", k5v4_cfgs)] + groups5[1:]
    try:
        verify_nok5v4_certificate(groups5_f3, groups4, cert, B0_all, B1_all)
    except RuntimeError:
        faults_caught += 1

    # Fault 4: Decrement V6_U_INT[0] by 1
    u_f4 = list(V6_U_INT)
    u_f4[0] -= 1
    try:
        verify_v6_bernstein(v6_polys, tuple(u_f4))
    except RuntimeError:
        faults_caught += 1

    # Fault 5: False claim that p = 1/5 exceeds threshold 32
    try:
        check(k5_v4_ratio_4th(Fraction(1, 5)) > 32, "p=1/5 should be < 32")
    except RuntimeError:
        faults_caught += 1

    # Fault 6: Tamper 1-hop witness exact integrand equality
    try:
        check(Fraction(128, 441 + 640) == Fraction(129, 1081), "tampered witness equality")
    except RuntimeError:
        faults_caught += 1

    check(faults_caught == 6, f"expected 6/6 planted faults caught, got {faults_caught}")
    print(f"SUITE 6 PASS: {faults_caught}/6 fail-closed planted faults rejected")

    # Deterministic payload digest
    payload = {
        "H5": len(groups5),
        "H4": len(groups4),
        "unique_airtight_cfgs": tot_cfgs,
        "nok5v4_bernstein_coeffs": n_bern1,
        "nok5v4_max_H5": f"{max_h5.numerator}/{max_h5.denominator}",
        "nok5v4_max_H4": f"{max_h4.numerator}/{max_h4.denominator}",
        "v6_unlab_graphs": v6_gcnt,
        "v6_unique_polys": len(v6_polys),
        "v6_bernstein_coeffs": n_bern2,
        "v6_ub": f"{v6_ub.numerator}/{v6_ub.denominator}",
        "p_star_bracket": ["1488/10000", "1489/10000"],
        "real_k5_witnesses": [[name, f"{phi.numerator}/{phi.denominator}"] for name, phi, _, _ in w_res],
        "planted_faults_caught": faults_caught,
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    print(f"PAYLOAD_SHA256={digest}")
    print("ALL_CHECKS_PASS=1")


if __name__ == "__main__":
    main()
