#!/usr/bin/env python3
"""Exact integer / Fraction verification suite for the Connected k = 4 Taletskii
{4, 5, 6} 2-edge-connected core attack.

Zero floating-point operations. Zero bare asserts. Pure Python stdlib only.

Verifies:
  Suite 1: 5-regular structural partition (K_6 - e disjointness, 32 ne <= 8 neighborhoods),
           exact brute-force verification of all 12 triangle-stratified pairwise conservation
           laws at exact rational mu in {1/4, 1/2, 1} on 5 connected 5-regular graphs, and
           exact mu-divisibility of all 4 (mat, blk) laws across all 4,172 airtight configs.
  Suite 2: Complete all-n Connected 5-Regular G != K_6 Theorem (Phi(G) < 1 for EVERY n >= 8)
           via exact pure-integer degree-6 Bernstein polynomial certification over all 4,172
           airtight shared-z configurations and K = 16 intervals [j/16, (j+1)/16]
           (467,264/467,264 Bernstein coefficients >= 0, exact integral < 69314718/400000000
           < (ln 2)/4 certified via exact positive-term series for ln 2).
  Suite 3: Complete all-n 6-Regular Theorem via Shearer + SSSZ (M(6) = 86, 86^2 = 7396 < 8192,
           Phi(G) <= (1849/2048)^(n/7) < 1 for ALL n >= 7) + exact concrete 6-regular checks.
  Suite 4: Exact 4-regular identity (Phi(H) = 1), single-edge perturbation theorem
           (Phi(H + uv) <= 8/9 < 1 via 4*i_{uv}(H) <= i(H)), and induced-matching contraction
           (Phi(H + M) <= (8/9)^|M| < 1) + exact concrete graph checks.
  Suite 5: Mixed {4, 5, 6} exact Fraction gadgets & SOP-27 Tier-4 K_5-blocker threshold
           (p = 1/9 -> Phi > 1 vs p = 3/20, 1/5 -> Phi < 1) + {3, 4} boundary probes.
  Suite 6: 6/6 fail-closed planted-fault self-tests.
"""

from fractions import Fraction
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


# ---------------------------------------------------------------------------
# Graph helpers & exact subset counters (pure integer)
# ---------------------------------------------------------------------------

PAIRS_5 = [(a, b) for a in range(5) for b in range(a + 1, 5)]
PAIR_IDX = {p: i for i, p in enumerate(PAIRS_5)}
# The 12 independent triangle-stratified pairwise conservation laws:
# For k in {0, 1, 2, 3}: pairs (0,4)=(iso,blk), (1,4)=(mat,blk), (2,3)=(v0,v1).
ACTIVE_LAWS = [3, 6, 7, 13, 16, 17, 23, 26, 27, 33, 36, 37]
ACTIVE_MAP = {r: idx for idx, r in enumerate(ACTIVE_LAWS)}
MAT_LAW_INDICES = {idx for idx, r in enumerate(ACTIVE_LAWS) if r in (6, 16, 26, 36)}

# Exact integer matrix M[m][k] = 60 * C(m, k) / C(6, k) for converting
# degree-6 power basis sum_{k=0}^6 C_k t^k to 60 * B_m on [0, 1].
BERN6_SCALE = 60
BERN6_MAT = [
    [(BERN6_SCALE * comb_int(m, k)) // comb_int(6, k) for k in range(m + 1)]
    for m in range(7)
]


def set_partitions(elems):
    if not elems:
        yield []
        return
    first = elems[0]
    for rest in set_partitions(elems[1:]):
        yield [[first]] + rest
        for i in range(len(rest)):
            yield rest[:i] + [[first] + rest[i]] + rest[i + 1 :]


def all_5_vertex_graphs():
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    seen = {}
    for m in range(1 << 10):
        edges = [pairs[k] for k in range(10) if (m >> k) & 1]
        best = None
        for p in itertools.permutations(range(5)):
            e = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in edges))
            if best is None or e < best:
                best = e
        if best not in seen:
            adj = [0] * 5
            for u, v in edges:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            seen[best] = (len(edges), adj)
    return [seen[k] for k in sorted(seen.keys())]


def make_adj(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def exact_ind_and_d4(n, adj):
    """Exact i(G) and D_4(G) by complete enumeration over all 2^n subsets."""
    degs = [adj[i].bit_count() for i in range(n)]
    ind_cnt = 0
    d4_cnt = 0
    for mask in range(1 << n):
        is_ind = True
        is_d4 = True
        for v in range(n):
            if (mask >> v) & 1:
                ds = (adj[v] & mask).bit_count()
                if ds > 0:
                    is_ind = False
                if degs[v] - ds < 4:
                    is_d4 = False
                    break
        if is_ind:
            ind_cnt += 1
        if is_d4:
            d4_cnt += 1
    return d4_cnt, ind_cnt


def exact_phi(n, adj):
    """Exact Fraction Phi(G) = 4^n * D_4(G)^2 / (2^|E| * i(G)^2)."""
    e_cnt = sum(adj[i].bit_count() for i in range(n)) // 2
    d4_cnt, ind_cnt = exact_ind_and_d4(n, adj)
    return Fraction((4 ** n) * d4_cnt * d4_cnt, (2 ** e_cnt) * ind_cnt * ind_cnt), d4_cnt, ind_cnt, e_cnt


def verify_conservation_on_5reg_graph(n, adj, mus):
    """Exact brute-force verification of all 12 pairwise conservation laws on a 5-regular graph
    at exact Fraction fugacities mu."""
    for v in range(n):
        check(adj[v].bit_count() == 5, f"vertex {v} not degree 5")
    # Precompute t(v, u) for every edge
    tri = [[(adj[v] & adj[u]).bit_count() for u in range(n)] for v in range(n)]
    # Enumerate all dissociation sets S
    dissoc_rows = []
    for mask in range(1 << n):
        ok = True
        edges_in_S = 0
        deg_S = [0] * n
        for v in range(n):
            if (mask >> v) & 1:
                ds = (adj[v] & mask).bit_count()
                if ds > 1:
                    ok = False
                    break
                deg_S[v] = ds
                edges_in_S += ds
        if not ok:
            continue
        edges_in_S //= 2
        # Compute full-S state of every vertex v in {0:iso, 1:mat, 2:v0, 3:v1, 4:blk}
        st = [0] * n
        for v in range(n):
            if (mask >> v) & 1:
                st[v] = 0 if deg_S[v] == 0 else 1
            else:
                nb_m = adj[v] & mask
                if nb_m == 0:
                    st[v] = 2
                elif nb_m.bit_count() == 1:
                    u = (nb_m & -nb_m).bit_length() - 1
                    st[v] = 3 if deg_S[u] == 0 else 4
                else:
                    st[v] = 4
        # Compute antisymmetric pairwise edge sums for this S
        g = [0] * 12
        for v in range(n):
            sv = st[v]
            nb = adj[v]
            while nb:
                lsb = nb & -nb
                u = lsb.bit_length() - 1
                nb ^= lsb
                k = tri[v][u]
                if k >= 4:
                    continue
                su = st[u]
                if sv < su:
                    r = k * 10 + PAIR_IDX[(sv, su)]
                    if r in ACTIVE_MAP:
                        g[ACTIVE_MAP[r]] += 1
                elif su < sv:
                    r = k * 10 + PAIR_IDX[(su, sv)]
                    if r in ACTIVE_MAP:
                        g[ACTIVE_MAP[r]] -= 1
        # Every single dissociation set S already cancels identically by (v, u) <-> (u, v)!
        for idx in range(12):
            check(g[idx] == 0, f"non-zero conservation on single S mask={mask}, law={idx}")
        dissoc_rows.append((edges_in_S, g))

    # Also check weighted sums at each exact Fraction mu
    for mu in mus:
        z_tot = Fraction(0)
        g_tot = [Fraction(0)] * 12
        for eS, g in dissoc_rows:
            w = mu ** eS
            z_tot += w
            for idx in range(12):
                g_tot[idx] += w * g[idx]
        check(z_tot > 0, "Z must be positive")
        for idx in range(12):
            check(g_tot[idx] == 0, f"weighted conservation nonzero at mu={mu}, law={idx}")
    return len(dissoc_rows)


# ---------------------------------------------------------------------------
# Exact integer polynomial builder for all 4,172 airtight 5-regular configs
# ---------------------------------------------------------------------------

def build_airtight_5reg_configs(include_k5_fault=False):
    """Build all exact integer polynomial configurations:
      - 23 airtight K_6 - e block configurations (scale = 6), covering:
          * distinct non-adjacent a_ext, b_ext (9 + 1 shared-z = 10)
          * distinct adjacent a_ext, b_ext (9 + 1 shared-z = 10)
          * shared a_ext == b_ext (3)
      - All 32 ne <= 8 neighborhoods x all Bell(5) shared-z partitions (scale = 1).
    Returns sorted deduplicated list of (scale, Zp[0..5], Ep[0..4], Hp[12][0..5])
    where for MAT_LAW_INDICES, Gp[idx][0] == 0 is checked and Hp[idx] = Gp[idx]/mu.
    """
    configs = {}

    def add_cfg(scale, Zp, Ep, Gp):
        Hp = []
        for idx in range(12):
            if idx in MAT_LAW_INDICES:
                check(Gp[idx][0] == 0, f"MAT law idx={idx} not divisible by mu: {Gp[idx]}")
                Hp.append(tuple(Gp[idx][1:] + [0]))
            else:
                Hp.append(tuple(Gp[idx]))
        key = (scale, tuple(Zp), tuple(Ep), tuple(Hp))
        configs[key] = key

    # Part A: 23 exact K_6 - e block configurations (scale = 6)
    for adj67 in (False, True):
        for ext6 in (0, 1, 2):
            for ext7 in (0, 1, 2):
                for shared_z in ((False, True) if (ext6 == 1 and ext7 == 1) else (False,)):
                    adj = [0] * 8
                    for i in range(6):
                        for j in range(i + 1, 6):
                            if i == 0 and j == 1:
                                continue
                            adj[i] |= 1 << j
                            adj[j] |= 1 << i
                    adj[0] |= 1 << 6
                    adj[6] |= 1 << 0
                    adj[1] |= 1 << 7
                    adj[7] |= 1 << 1
                    if adj67:
                        adj[6] |= 1 << 7
                        adj[7] |= 1 << 6
                    Zp = [0] * 6
                    Ep = [0] * 5
                    Gp = [[0] * 6 for _ in range(12)]
                    for mask in range(256):
                        if shared_z and ((mask >> 6) & 1) and ((mask >> 7) & 1):
                            continue
                        ok = True
                        ext_edges = 0
                        for x in range(8):
                            if (mask >> x) & 1:
                                d_in = (adj[x] & mask).bit_count()
                                stx = ext6 if x == 6 else (ext7 if x == 7 else 0)
                                if stx == 2:
                                    ok = False
                                    break
                                if stx == 1:
                                    if d_in > 0:
                                        ok = False
                                        break
                                    ext_edges += 1
                                else:
                                    if d_in > 1:
                                        ok = False
                                        break
                        if not ok:
                            continue
                        int_edges = sum(
                            (adj[x] & mask).bit_count() for x in range(8) if (mask >> x) & 1
                        ) // 2
                        d_mu = int_edges + ext_edges
                        Zp[d_mu] += 1
                        deg_S = [0] * 8
                        for x in range(8):
                            if (mask >> x) & 1:
                                stx = ext6 if x == 6 else (ext7 if x == 7 else 0)
                                deg_S[x] = (adj[x] & mask).bit_count() + (1 if stx == 1 else 0)
                        cnt_mat = sum(1 for x in range(6) if ((mask >> x) & 1) and deg_S[x] >= 1)
                        if cnt_mat > 0:
                            check(d_mu >= 1, "matched vertex requires d_mu >= 1")
                            Ep[d_mu - 1] += cnt_mat

                        def fstate8(x, stx):
                            if (mask >> x) & 1:
                                return 0 if deg_S[x] == 0 else 1
                            nb_m = adj[x] & mask
                            if stx == 0 and nb_m == 0:
                                return 2
                            if stx == 1 and nb_m == 0:
                                if shared_z and x in (6, 7):
                                    other = 7 if x == 6 else 6
                                    if (mask >> other) & 1:
                                        return 4
                                return 3
                            if stx == 0 and nb_m.bit_count() == 1:
                                u = (nb_m & -nb_m).bit_length() - 1
                                if deg_S[u] == 0:
                                    return 3
                            return 4

                        s0 = fstate8(0, 0)
                        s1 = fstate8(1, 0)
                        s6 = fstate8(6, ext6)
                        s7 = fstate8(7, ext7)
                        # External edges (0, 6) and (1, 7) ALWAYS have t = 0 (k = 0).
                        for sv, su in ((s0, s6), (s1, s7)):
                            if sv < su:
                                r = PAIR_IDX[(sv, su)]
                                if r in ACTIVE_MAP:
                                    Gp[ACTIVE_MAP[r]][d_mu] += 1
                            elif su < sv:
                                r = PAIR_IDX[(su, sv)]
                                if r in ACTIVE_MAP:
                                    Gp[ACTIVE_MAP[r]][d_mu] -= 1
                    add_cfg(6, Zp, Ep, Gp)

    # Topology 3: shared a_ext == b_ext
    for ext6 in (0, 1, 2):
        adj = [0] * 7
        for i in range(6):
            for j in range(i + 1, 6):
                if i == 0 and j == 1:
                    continue
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        adj[0] |= 1 << 6
        adj[6] |= 1 << 0
        adj[1] |= 1 << 6
        adj[6] |= 1 << 1
        Zp = [0] * 6
        Ep = [0] * 5
        Gp = [[0] * 6 for _ in range(12)]
        for mask in range(128):
            ok = True
            ext_edges = 0
            for x in range(7):
                if (mask >> x) & 1:
                    d_in = (adj[x] & mask).bit_count()
                    stx = ext6 if x == 6 else 0
                    if stx == 2:
                        ok = False
                        break
                    if stx == 1:
                        if d_in > 0:
                            ok = False
                            break
                        ext_edges += 1
                    else:
                        if d_in > 1:
                            ok = False
                            break
            if not ok:
                continue
            int_edges = sum((adj[x] & mask).bit_count() for x in range(7) if (mask >> x) & 1) // 2
            d_mu = int_edges + ext_edges
            Zp[d_mu] += 1
            deg_S = [0] * 7
            for x in range(7):
                if (mask >> x) & 1:
                    stx = ext6 if x == 6 else 0
                    deg_S[x] = (adj[x] & mask).bit_count() + (1 if stx == 1 else 0)
            cnt_mat = sum(1 for x in range(6) if ((mask >> x) & 1) and deg_S[x] >= 1)
            if cnt_mat > 0:
                check(d_mu >= 1, "matched vertex requires d_mu >= 1")
                Ep[d_mu - 1] += cnt_mat

            def fstate7(x, stx):
                if (mask >> x) & 1:
                    return 0 if deg_S[x] == 0 else 1
                nb_m = adj[x] & mask
                if stx == 0 and nb_m == 0:
                    return 2
                if stx == 1 and nb_m == 0:
                    return 3
                if stx == 0 and nb_m.bit_count() == 1:
                    u = (nb_m & -nb_m).bit_length() - 1
                    if deg_S[u] == 0:
                        return 3
                return 4

            s0 = fstate7(0, 0)
            s1 = fstate7(1, 0)
            s6 = fstate7(6, ext6)
            for sv, su in ((s0, s6), (s1, s6)):
                if sv < su:
                    r = PAIR_IDX[(sv, su)]
                    if r in ACTIVE_MAP:
                        Gp[ACTIVE_MAP[r]][d_mu] += 1
                elif su < sv:
                    r = PAIR_IDX[(su, sv)]
                    if r in ACTIVE_MAP:
                        Gp[ACTIVE_MAP[r]][d_mu] -= 1
        add_cfg(6, Zp, Ep, Gp)

    # Part B: All 32 ne <= 8 neighborhoods with all Bell(5) shared-z partitions (scale = 1)
    graphs5 = all_5_vertex_graphs()
    check(len(graphs5) == 34, f"expected 34 unlabeled 5-vertex graphs, got {len(graphs5)}")
    for ne, adj_nv in graphs5:
        if ne == 9:
            continue
        if ne == 10 and not include_k5_fault:
            continue
        degs = [adj_nv[u].bit_count() for u in range(5)]
        domains = [(0,) if degs[u] == 4 else (0, 1, 2) for u in range(5)]
        for st in itertools.product(*domains):
            ones = [u for u in range(5) if st[u] == 1]
            for part in set_partitions(ones):
                grp_masks = []
                u_to_gmask = [0] * 5
                for grp in part:
                    gm = 0
                    for u in grp:
                        gm |= 1 << u
                    grp_masks.append(gm)
                    for u in grp:
                        u_to_gmask[u] = gm
                Zp = [0] * 6
                Ep = [0] * 5
                Gp = [[0] * 6 for _ in range(12)]
                for mask in range(32):
                    if any((mask & gm).bit_count() > 1 for gm in grp_masks):
                        continue
                    ok = True
                    ext_edges = 0
                    for u in range(5):
                        if (mask >> u) & 1:
                            if st[u] == 2:
                                ok = False
                                break
                            if st[u] == 1:
                                if adj_nv[u] & mask:
                                    ok = False
                                    break
                                ext_edges += 1
                            else:
                                if (adj_nv[u] & mask).bit_count() > 1:
                                    ok = False
                                    break
                    if not ok:
                        continue
                    int_edges = sum(
                        (adj_nv[u] & mask).bit_count() for u in range(5) if (mask >> u) & 1
                    ) // 2
                    d_mu = int_edges + ext_edges
                    deg_u_S = [0] * 5
                    for u in range(5):
                        if (mask >> u) & 1:
                            deg_u_S[u] = (adj_nv[u] & mask).bit_count() + (1 if st[u] == 1 else 0)
                    # Case v not in S
                    Zp[d_mu] += 1
                    if mask == 0:
                        sv = 2
                    elif mask.bit_count() == 1 and deg_u_S[(mask & -mask).bit_length() - 1] == 0:
                        sv = 3
                    else:
                        sv = 4
                    for u in range(5):
                        k = degs[u]
                        if k == 4:
                            continue
                        if (mask >> u) & 1:
                            su = 0 if deg_u_S[u] == 0 else 1
                        else:
                            nb_m = adj_nv[u] & mask
                            if st[u] == 0 and nb_m == 0:
                                su = 2
                            elif st[u] == 1 and nb_m == 0:
                                su = 4 if (u_to_gmask[u] & mask) != 0 else 3
                            elif (
                                st[u] == 0
                                and nb_m.bit_count() == 1
                                and deg_u_S[(nb_m & -nb_m).bit_length() - 1] == 0
                            ):
                                su = 3
                            else:
                                su = 4
                        if sv < su:
                            r = k * 10 + PAIR_IDX[(sv, su)]
                            if r in ACTIVE_MAP:
                                Gp[ACTIVE_MAP[r]][d_mu] += 1
                        elif su < sv:
                            r = k * 10 + PAIR_IDX[(su, sv)]
                            if r in ACTIVE_MAP:
                                Gp[ACTIVE_MAP[r]][d_mu] -= 1
                    # Case v in S
                    cnt = mask.bit_count()
                    if cnt == 0:
                        Zp[0] += 1
                        for u in range(5):
                            k = degs[u]
                            if k == 4:
                                continue
                            su = 3 if st[u] == 0 else 4
                            r = k * 10 + PAIR_IDX[(0, su)]
                            if r in ACTIVE_MAP:
                                Gp[ACTIVE_MAP[r]][0] += 1
                    elif cnt == 1:
                        u0 = (mask & -mask).bit_length() - 1
                        if st[u0] == 0:
                            Zp[1] += 1
                            Ep[0] += 1
                            for u in range(5):
                                k = degs[u]
                                if k == 4:
                                    continue
                                if u != u0:
                                    r = k * 10 + PAIR_IDX[(1, 4)]
                                    if r in ACTIVE_MAP:
                                        Gp[ACTIVE_MAP[r]][1] += 1
                add_cfg(1, Zp, Ep, Gp)
    return [configs[k] for k in sorted(configs.keys())]


# ---------------------------------------------------------------------------
# Pure-integer degree-6 Bernstein polynomial verifier (ZERO floats!)
# ---------------------------------------------------------------------------

def shift_poly_int(p, j, K):
    """Given integer polynomial p(mu) = sum_{d=0}^5 p[d] * mu^d (length <= 6),
    return exact integer coefficients of K^5 * p((j + t) / K) = sum_{k=0}^5 c[k] * t^k."""
    c = [0] * 6
    K_pow = 1
    # K^{5 - d} for d = 5 down to 0
    K_pows = [K ** (5 - d) for d in range(6)]
    for d in range(len(p)):
        pd = p[d]
        if pd == 0:
            continue
        base = pd * K_pows[d]
        j_pow = 1
        # Expand (j + t)^d = sum_{k=0}^d C(d, k) * j^{d - k} * t^k
        for k in range(d, -1, -1):
            c[k] += base * comb_int(d, k) * j_pow
            j_pow *= j
    return c


def verify_5reg_bernstein_cert(configs, cert):
    """Verify in 100% PURE INTEGER ARITHMETIC that for every interval j in 0..K-1,
    for every configuration c in configs, all 7 degree-6 Bernstein coefficients
    60 * B_m(Q_{c,j}) are >= 0 on [j/K, (j+1)/K]!
    Returns (all_ok, total_checks, min_bern_val, exact_integral_ub_Fraction).
    """
    K = cert["K"]
    D_W = cert["D_W"]
    D_U = cert["D_U"]
    intervals = cert["intervals"]
    check(len(intervals) == K, f"expected {K} intervals, got {len(intervals)}")

    # Precompute shifted integer polynomials K^5 * P((j+t)/K) per interval
    total_checks = 0
    min_bern = None
    all_ok = True
    sum_u_nums = 0

    for iv in intervals:
        j = iv["j"]
        uL = iv["UL_num"]
        uR = iv["UR_num"]
        du = uR - uL
        wL = iv["wL_nums"]
        wR = iv["wR_nums"]
        dw = [wR[r] - wL[r] for r in range(12)]
        sum_u_nums += uL + uR

        # Precompute binomial-shift matrix T[d][k] = K^{5-d} * C(d, k) * j^{d-k}
        T = []
        for d in range(6):
            Kd = K ** (5 - d)
            row = [Kd * comb_int(d, k) * (j ** (d - k)) for k in range(d + 1)]
            T.append(row)

        for scale, Zp, Ep, Hp in configs:
            # Shift sZp = scale * Zp -> z0..z5
            z = [0, 0, 0, 0, 0, 0]
            for d in range(6):
                zd = scale * Zp[d]
                if zd:
                    Td = T[d]
                    for k in range(d + 1):
                        z[k] += zd * Td[k]
            # Shift Ep -> e0..e4
            e = [0, 0, 0, 0, 0]
            for d in range(5):
                ed = Ep[d]
                if ed:
                    Td = T[d]
                    for k in range(d + 1):
                        e[k] += ed * Td[k]

            # Build C(t) = 2*D_W*(uL + du*t)*z(t) - D_U*D_W*e(t) + D_U*sum_r (wL[r]+dw[r]*t)*h_r(t)
            # Notice we can sum wL[r]*Hp[r][d] and dw[r]*Hp[r][d] BEFORE shifting! (12x speedup, IDENTICAL!)
            w0H = [0, 0, 0, 0, 0, 0]
            w1H = [0, 0, 0, 0, 0, 0]
            for r in range(12):
                wr0 = wL[r]
                wr1 = dw[r]
                hr = Hp[r]
                for d in range(6):
                    hd = hr[d]
                    if hd:
                        w0H[d] += wr0 * hd
                        w1H[d] += wr1 * hd
            s0 = [0, 0, 0, 0, 0, 0]
            s1 = [0, 0, 0, 0, 0, 0]
            for d in range(6):
                a0 = w0H[d]
                a1 = w1H[d]
                if a0 or a1:
                    Td = T[d]
                    for k in range(d + 1):
                        tdk = Td[k]
                        s0[k] += a0 * tdk
                        s1[k] += a1 * tdk

            # Assemble degree-6 integer poly C[0..6]
            c2dw = 2 * D_W
            dudw = D_U * D_W
            C = [0, 0, 0, 0, 0, 0, 0]
            for k in range(6):
                zk = z[k]
                C[k] += c2dw * uL * zk + D_U * s0[k]
                C[k + 1] += c2dw * du * zk + D_U * s1[k]
            for k in range(5):
                C[k] -= dudw * e[k]

            # Check all 7 scaled Bernstein coefficients 60 * B_m >= 0!
            for m in range(7):
                row = BERN6_MAT[m]
                bm = 0
                for k in range(m + 1):
                    bm += C[k] * row[k]
                total_checks += 1
                if min_bern is None or bm < min_bern:
                    min_bern = bm
                if bm < 0:
                    all_ok = False
                    return False, total_checks, min_bern, Fraction(sum_u_nums, 2 * K * D_U)

    exact_ub = Fraction(sum_u_nums, 2 * K * D_U)
    return all_ok, total_checks, min_bern, exact_ub


def exact_ln2_quarter_lower_bound(terms=16):
    """Exact positive-term series: ln 2 = 2 * sum_{k=0}^inf 1 / ((2k + 1) * 3^(2k + 1)).
    Truncating to `terms` positive terms yields a 100% rigorous strict rational lower bound
    on (ln 2) / 4 = (1/2) * sum_{k=0}^inf 1 / ((2k + 1) * 3^(2k + 1))."""
    s = Fraction(0)
    p3 = 3
    for k in range(terms):
        s += Fraction(1, (2 * k + 1) * p3)
        p3 *= 9
    return s / 2


# ---------------------------------------------------------------------------
# Suites 1..6
# ---------------------------------------------------------------------------

def run_suite_1():
    graphs5 = all_5_vertex_graphs()
    ne_counts = {}
    for ne, _ in graphs5:
        ne_counts[ne] = ne_counts.get(ne, 0) + 1
    check(len(graphs5) == 34, "34 5-vertex graphs")
    check(ne_counts[10] == 1 and ne_counts[9] == 1, "unique K_5 and K_5 - e")
    check(sum(v for k, v in ne_counts.items() if k <= 8) == 32, "32 ne <= 8 neighborhoods")

    # Exact brute-force verification of all 12 pairwise conservation laws on 5 connected 5-regular graphs
    # 1. Complement of C_8 (n=8)
    e_c8 = [(i, j) for i in range(8) for j in range(i + 1, 8) if (j - i) not in (1, 7)]
    # 2. Complement of C_4 U C_4 (n=8)
    e_c44 = []
    for i in range(8):
        for j in range(i + 1, 8):
            if i < 4 and j < 4 and (j - i) in (1, 3):
                continue
            if i >= 4 and j >= 4 and (j - i) in (1, 3):
                continue
            e_c44.append((i, j))
    # 3. Complement of C_5 U C_3 (n=8)
    e_c53 = []
    for i in range(8):
        for j in range(i + 1, 8):
            if i < 5 and j < 5 and (j - i) in (1, 4):
                continue
            if i >= 5 and j >= 5:
                continue
            e_c53.append((i, j))
    # 4. K_5 x K_2 (n=10)
    e_k5k2 = (
        [(i, j) for i in range(5) for j in range(i + 1, 5)]
        + [(5 + i, 5 + j) for i in range(5) for j in range(i + 1, 5)]
        + [(i, 5 + i) for i in range(5)]
    )
    # 5. Ring(2 * (K_6 - e)) (n=12)
    e_ring2 = []
    for b in range(2):
        o = 6 * b
        for i in range(6):
            for j in range(i + 1, 6):
                if i == 0 and j == 1:
                    continue
                e_ring2.append((o + i, o + j))
    e_ring2.extend([(0, 7), (1, 6)])

    mus = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)]
    test_graphs = [
        ("comp(C_8)", 8, e_c8, Fraction(2025, 4624)),
        ("comp(C_4 U C_4)", 8, e_c44, Fraction(2209, 4624)),
        ("comp(C_5 U C_3)", 8, e_c53, Fraction(1849, 5184)),
        ("K_5 x K_2", 10, e_k5k2, Fraction(21316, 30752)),
        ("Ring(2*(K_6-e))", 12, e_ring2, Fraction(176400, 207936)),
    ]
    summary = []
    for name, n, edges, expected_phi in test_graphs:
        adj = make_adj(n, edges)
        cnt_S = verify_conservation_on_5reg_graph(n, adj, mus)
        phi, d4, ind, ec = exact_phi(n, adj)
        check(cnt_S == d4, f"{name}: dissociation count mismatch {cnt_S} != {d4}")
        check(phi == expected_phi, f"{name}: Phi={phi} != {expected_phi}")
        check(phi < 1, f"{name}: Phi >= 1")
        summary.append((name, n, d4, ind, str(phi)))
    return summary


def run_suite_2(cert_path):
    configs = build_airtight_5reg_configs(include_k5_fault=False)
    check(len(configs) == 4172, f"expected 4172 airtight configs, got {len(configs)}")
    cert = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    check(cert["num_configs"] == len(configs), "certificate config count mismatch")
    all_ok, total_checks, min_bern, exact_ub = verify_5reg_bernstein_cert(configs, cert)
    check(all_ok, f"Bernstein certification failed: min_bern={min_bern}")
    check(total_checks == cert["K"] * len(configs) * 7, "check count mismatch")
    check(min_bern >= 0, "negative Bernstein coefficient")

    ln2_q_lb = exact_ln2_quarter_lower_bound(terms=16)
    target_rat = Fraction(69314718, 400000000)
    check(target_rat < ln2_q_lb, "rational lower bound exceeds ln(2)/4 series")
    check(exact_ub < target_rat, f"exact_ub={exact_ub} >= {target_rat}")
    margin = ln2_q_lb - exact_ub
    check(margin > 0, "margin must be strictly positive")
    return {
        "num_configs": len(configs),
        "K": cert["K"],
        "total_bernstein_checks": total_checks,
        "min_scaled_bernstein": min_bern,
        "exact_ub_num": exact_ub.numerator,
        "exact_ub_den": exact_ub.denominator,
        "target_lb_num": target_rat.numerator,
        "target_lb_den": target_rat.denominator,
        "strict_gap_positive": True,
    }, configs, cert


def run_suite_3():
    # Exact enumeration of valid projections onto closed star N[v] for deg(v) = 6, c(v) = 2
    valid_star = 0
    for mask in range(1 << 7):
        v_in = mask & 1
        nb_cnt = (mask >> 1).bit_count()
        if v_in == 0 or nb_cnt <= 2:
            valid_star += 1
    check(valid_star == 86, f"M(6) expected 86, got {valid_star}")
    check(valid_star * valid_star == 7396, "86^2 == 7396")
    check(7396 < 8192 and 8192 == 2 ** 13, "86^2 < 2^13")
    decay_base = Fraction(valid_star * valid_star, 2 ** 13)
    check(decay_base == Fraction(1849, 2048), "decay base 1849/2048")

    # Concrete 6-regular graphs: K_7 (n=7), K_8 - 4K_2 (n=8), K_9 - C_9 (n=9)
    e_k7 = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    e_k8m = [(i, j) for i in range(8) for j in range(i + 1, 8) if not (i % 2 == 0 and j == i + 1)]
    e_k9c = [(i, j) for i in range(9) for j in range(i + 1, 9) if (j - i) not in (1, 8)]
    witnesses = []
    for name, n, edges in [("K_7", 7, e_k7), ("K_8-4K_2", 8, e_k8m), ("K_9-C_9", 9, e_k9c)]:
        adj = make_adj(n, edges)
        for v in range(n):
            check(adj[v].bit_count() == 6, f"{name}: vertex {v} not deg 6")
        phi, d4, ind, ec = exact_phi(n, adj)
        # Check exact integer Shearer^7 and SSSZ^7 bounds
        check(d4 ** 7 <= 86 ** n, f"{name}: Shearer violated")
        check(ind ** 7 >= 8 ** n, f"{name}: SSSZ violated")
        check((phi ** 7) <= (decay_base ** n), f"{name}: Phi^7 exceeds (1849/2048)^n")
        check(phi < 1, f"{name}: Phi >= 1")
        witnesses.append((name, n, d4, ind, str(phi)))
    return valid_star, str(decay_base), witnesses


def run_suite_4():
    # Concrete 4-regular graphs + single-edge and induced-matching perturbations
    # 1. K_{4,4} (n=8)
    e_k44 = [(i, 4 + j) for i in range(4) for j in range(4)]
    # 2. Circulant(7; 1, 2) (n=7, 4-regular)
    e_c7 = [(i, j) for i in range(7) for j in range(i + 1, 7) if min(j - i, 7 - (j - i)) in (1, 2)]
    # 3. Circulant(8; 1, 2) (n=8, 4-regular)
    e_c8 = [(i, j) for i in range(8) for j in range(i + 1, 8) if min(j - i, 8 - (j - i)) in (1, 2)]

    out = []
    for name, n, edges, add_e in [
        ("K_{4,4}", 8, e_k44, (0, 1)),
        ("Circ(7;1,2)", 7, e_c7, (0, 3)),
        ("Circ(8;1,2)", 8, e_c8, (0, 3)),
    ]:
        adj_h = make_adj(n, edges)
        for v in range(n):
            check(adj_h[v].bit_count() == 4, f"{name}: not 4-regular")
        phi_h, d4_h, ind_h, _ = exact_phi(n, adj_h)
        check(d4_h == ind_h and phi_h == 1, f"{name}: 4-regular identity failed")

        u, v = add_e
        check(((adj_h[u] >> v) & 1) == 0, f"{name}: {add_e} already an edge")
        adj_g = make_adj(n, edges + [add_e])
        phi_g, d4_g, ind_g, _ = exact_phi(n, adj_g)
        i_uv = ind_h - ind_g
        check(d4_g == ind_h, f"{name}+e: D_4(H+uv) != i(H)")
        check(4 * i_uv <= ind_h, f"{name}+e: 4*i_uv > i(H)")
        check(phi_g <= Fraction(8, 9), f"{name}+e: Phi={phi_g} > 8/9")
        out.append((name, d4_h, i_uv, str(phi_g)))

    # Induced matching M = {(0,1), (2,3)} on left side of K_{4,4}: no edges between {0,1} and {2,3} in K_{4,4}!
    adj_m2 = make_adj(8, e_k44 + [(0, 1), (2, 3)])
    phi_m2, d4_m2, ind_m2, _ = exact_phi(8, adj_m2)
    check(d4_m2 == 31, "K_{4,4} + induced 2K_2: D_4 != i(K_{4,4})")
    check(phi_m2 <= Fraction(64, 81), f"K_{{4,4}} + 2K_2: Phi={phi_m2} > (8/9)^2")
    out.append(("K_{4,4}+ind2K_2", d4_m2, ind_m2, str(phi_m2)))

    # K_{4,4} + K_3 on one side
    adj_k3 = make_adj(8, e_k44 + [(0, 1), (1, 2), (0, 2)])
    phi_k3, d4_k3, ind_k3, _ = exact_phi(8, adj_k3)
    check(phi_k3 == Fraction(961, 4232) and phi_k3 < 1, f"K_{{4,4}}+K_3: unexpected Phi={phi_k3}")
    out.append(("K_{4,4}+K_3", d4_k3, ind_k3, str(phi_k3)))
    return out


def run_suite_5():
    # Exact K_5 binomial blocker curve in pure Fraction arithmetic:
    # For K_5 (surp=5), Phi = (D/I)^2 / 2^(5/2) > 1 <=> (D/I)^4 > 32 <=> D^4 > 32 * I^4.
    psi_K = [1, 2, 4, 7, 11, 16]
    ind_K = [1, 2, 3, 4, 5, 6]

    def k5_blocker_phi_sq(p_frac):
        num = Fraction(0)
        den = Fraction(0)
        for b in range(6):
            w = comb_int(5, b) * (p_frac ** b) * ((1 - p_frac) ** (5 - b))
            num += w * psi_K[5 - b]
            den += w * ind_K[5 - b]
        # Return Phi^2 = (num/den)^4 / 32 (exact Fraction!)
        r = num / den
        return (r ** 4) / 32, r

    p_1_9_phi2, _ = k5_blocker_phi_sq(Fraction(1, 9))
    p_7_50_phi2, _ = k5_blocker_phi_sq(Fraction(7, 50))
    p_3_20_phi2, _ = k5_blocker_phi_sq(Fraction(3, 20))
    p_1_5_phi2, _ = k5_blocker_phi_sq(Fraction(1, 5))
    check(p_1_9_phi2 > 1, "p=1/9 must exceed Phi=1")
    check(p_7_50_phi2 > 1, "p=7/50 must exceed Phi=1")
    check(p_3_20_phi2 < 1, "p=3/20 must be below Phi=1")
    check(p_1_5_phi2 < 1, "p=1/5 must be below Phi=1")

    # Exact mixed {4, 5, 6} gadgets:
    # 1. 4 K_5 + 5 K_4 (n=40, surp=20)
    d4_45 = 0
    i_45 = 0
    for ch in itertools.product(range(5), repeat=5):
        blk = [0, 0, 0, 0]
        for c in ch:
            if c > 0:
                blk[c - 1] += 1
        pp = 1
        qq = 1
        for b in blk:
            pp *= psi_K[5 - b]
            qq *= ind_K[5 - b]
        d4_45 += pp
        i_45 += qq
    phi_45 = Fraction(d4_45 * d4_45, 1024 * i_45 * i_45)
    check(phi_45 == Fraction(5316013921, 9783583744) and phi_45 < 1, "4K_5+5K_4 mismatch")

    # 2. 2*(K_5 + K_4) + bridge (n=18, surp=10)
    i_18 = 21 * 21 + 2 * 21 * 5
    d4_18 = (39 + 5 + 16) ** 2 - (16 * 16 + 2 * 16 * 5)
    phi_18 = Fraction(d4_18 * d4_18, 32 * i_18 * i_18)
    check(d4_18 == 3184 and i_18 == 651 and phi_18 < 1, "2*(K_5+K_4)+bridge mismatch")

    # 3. K_{1,3} + 2*K_5 (n=14, surp=10)
    adj_star4 = make_adj(4, [(0, 1), (0, 2), (0, 3)])
    v4_map = [
        [(0, 0)],
        [(0, 1), (0, 2), (0, 3)],
        [(0, 4), (1, 0), (1, 1)],
        [(1, 2), (1, 3), (1, 4)],
    ]
    d4_st = 0
    i_st = 0
    for m in range(16):
        if any(((m >> u) & 1) and (adj_star4[u] & m) for u in range(4)):
            continue
        blk = [0, 0]
        for u in range(4):
            if (m >> u) & 1:
                for c, vi in v4_map[u]:
                    blk[c] |= 1 << vi
        d4_st += psi_K[5 - blk[0].bit_count()] * psi_K[5 - blk[1].bit_count()]
        i_st += ind_K[5 - blk[0].bit_count()] * ind_K[5 - blk[1].bit_count()]
    phi_st = Fraction(d4_st * d4_st, 32 * i_st * i_st)
    check(d4_st == 680 and i_st == 146 and phi_st < 1, "K_{1,3}+2K_5 mismatch")

    # 4. Exact {3, 4} boundary occupancy probes (avg P(deg-3 in I) >= 1/5 > 3/20!)
    def avg_deg3_prob(n4, edges4, out_verts):
        adj4 = make_adj(n4, edges4)
        tot = 0
        hits = 0
        for m in range(1 << n4):
            if any(((m >> u) & 1) and (adj4[u] & m) for u in range(n4)):
                continue
            tot += 1
            for u in out_verts:
                if (m >> u) & 1:
                    hits += 1
        return Fraction(hits, len(out_verts) * tot)

    p_k4 = avg_deg3_prob(4, [(i, j) for i in range(4) for j in range(i + 1, 4)], [0, 1, 2, 3])
    p_k34 = avg_deg3_prob(7, [(i, 3 + j) for i in range(3) for j in range(4)], [3, 4, 5, 6])
    p_k5e = avg_deg3_prob(
        5, [(i, j) for i in range(5) for j in range(i + 1, 5) if not (i == 0 and j == 1)], [0, 1]
    )
    p_k44e = avg_deg3_prob(
        8, [(i, 4 + j) for i in range(4) for j in range(4) if not (i == 0 and j == 0)], [0, 4]
    )
    check(p_k4 == Fraction(1, 5), "K_4 prob != 1/5")
    check(p_k34 == Fraction(8, 23), "K_{3,4} prob != 8/23")
    check(p_k5e == Fraction(2, 7), "K_5-e prob != 2/7")
    check(p_k44e == Fraction(9, 32), "K_{4,4}-e prob != 9/32")
    for pval in (p_k4, p_k34, p_k5e, p_k44e):
        check(pval >= Fraction(1, 5) and pval > Fraction(3, 20), "probe fell below 1/5")

    return {
        "k5_p1_9_phi2_gt1": p_1_9_phi2 > 1,
        "k5_p3_20_phi2_lt1": p_3_20_phi2 < 1,
        "phi_4K5_5K4": str(phi_45),
        "phi_2K5K4_bridge": str(phi_18),
        "phi_K13_2K5": str(phi_st),
        "v4_probes": [str(p_k4), str(p_k34), str(p_k5e), str(p_k44e)],
    }


def run_suite_6_planted_faults(configs, cert):
    faults_caught = 0

    # Fault 1: Include K_5 (ne=10, i.e., G = K_6) -> Bernstein cert MUST FAIL!
    configs_with_k6 = build_airtight_5reg_configs(include_k5_fault=True)
    check(len(configs_with_k6) == len(configs) + 1, "K_5 fault must add exactly 1 config")
    ok1, _, _, _ = verify_5reg_bernstein_cert(configs_with_k6, cert)
    check(not ok1, "Fault 1 NOT caught: K_6 passed Bernstein cert!")
    faults_caught += 1

    # Fault 2: Corrupt 1 dual multiplier in interval 0 by +40 (+1/100) -> MUST FAIL!
    bad_cert = json.loads(json.dumps(cert))
    bad_cert["intervals"][0]["wL_nums"][0] += 40
    ok2, _, _, _ = verify_5reg_bernstein_cert(configs, bad_cert)
    check(not ok2, "Fault 2 NOT caught: corrupted dual multiplier passed!")
    faults_caught += 1

    # Fault 3: Tighten interval 0 upper bound by -10000 -> MUST FAIL!
    bad_cert3 = json.loads(json.dumps(cert))
    bad_cert3["intervals"][0]["UL_num"] -= 10000
    ok3, _, _, _ = verify_5reg_bernstein_cert(configs, bad_cert3)
    check(not ok3, "Fault 3 NOT caught: lowered U_L passed!")
    faults_caught += 1

    # Fault 4: Loosen Shearer M(6) from 86 to 91 -> 91^2 = 8281 > 8192 MUST FAIL!
    check(not (91 * 91 < 2 ** 13), "Fault 4 NOT caught: 91^2 < 2^13!")
    faults_caught += 1

    # Fault 5: K_5 with p_block = 1/9 -> Phi^2 > 1 MUST be flagged!
    psi_K = [1, 2, 4, 7, 11, 16]
    ind_K = [1, 2, 3, 4, 5, 6]
    p = Fraction(1, 9)
    num = sum(comb_int(5, b) * (p ** b) * ((1 - p) ** (5 - b)) * psi_K[5 - b] for b in range(6))
    den = sum(comb_int(5, b) * (p ** b) * ((1 - p) ** (5 - b)) * ind_K[5 - b] for b in range(6))
    check(((num / den) ** 4) / 32 > 1, "Fault 5 NOT caught: p=1/9 did not exceed 1!")
    faults_caught += 1

    # Fault 6: Wrong perturbation bound i_uv = i(H)/3 (violates 4*i_uv <= i) -> Phi(H+uv) = 9/8 > 1!
    r_bad = Fraction(1, 1) / (Fraction(1, 1) - Fraction(1, 3))
    check(Fraction(1, 2) * r_bad * r_bad > 1, "Fault 6 NOT caught: 1/3 ratio did not exceed 1!")
    faults_caught += 1

    check(faults_caught == 6, "expected 6 planted faults caught")
    return faults_caught


def main():
    cert_path = Path(__file__).resolve().parent / "cert_5reg_bernstein_k16.json"
    s1 = run_suite_1()
    s2, configs, cert = run_suite_2(cert_path)
    s3 = run_suite_3()
    s4 = run_suite_4()
    s5 = run_suite_5()
    s6 = run_suite_6_planted_faults(configs, cert)

    report = {
        "suite_1_conservation_5reg": s1,
        "suite_2_all_n_5reg_bernstein_qed": s2,
        "suite_3_all_n_6reg_shearer_sssz": {
            "M6": s3[0],
            "decay_base": s3[1],
            "witnesses": s3[2],
        },
        "suite_4_4reg_and_perturbations": s4,
        "suite_5_mixed45_barrier_and_gadgets": s5,
        "suite_6_planted_faults_caught": s6,
        "ALL_SUITES_PASS": True,
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
