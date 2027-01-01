"""Exact zero-float Phase-1 Discovery Oracle for #9508 (Post-Millennium.Problems,
SFT_PAPER / Zenodo 25639992 Diophantine delta, and elliotglazer Law-1 re-entry).

Stdlib only (int / fractions.Fraction), zero floats, zero bare asserts.
"""

from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import re


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# =============================================================================
# SUITE 1: Post-Millennium.Problems (H54 BUNKBED DP + PHASE WINDOW, LONELY RUNNER)
# =============================================================================

def suite_1_postmill_bunkbed_lonely_runner():
    # Generate all B_5 = 52 canonical RGS partitions of {A, B, C, u, v}
    all_p = []
    for b in range(2):
        for c in range(3):
            for d in range(4):
                for e in range(5):
                    xs = (0, b, c, d, e)
                    seen = {}
                    norm = tuple(seen.setdefault(x, len(seen)) for x in xs)
                    if norm == xs:
                        all_p.append(xs)
    check(len(all_p) == 52, "Bell(5) == 52")
    p_idx = {p: i for i, p in enumerate(all_p)}

    def norm_rgs(xs):
        seen = {}
        return tuple(seen.setdefault(x, len(seen)) for x in xs)

    def join_rgs(p1, p2):
        par = list(range(5))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        def union(x, y):
            rx, ry = find(x), find(y)
            if rx != ry:
                par[max(rx, ry)] = min(rx, ry)

        for p in (p1, p2):
            for i in range(5):
                for j in range(i + 1, 5):
                    if p[i] == p[j]:
                        union(i, j)
        return norm_rgs([find(i) for i in range(5)])

    join_tbl = [[p_idx[join_rgs(p1, p2)] for p2 in all_p] for p1 in all_p]
    spokes = [
        lambda i: i <= 9 or (26 <= i <= 35),
        lambda i: 16 <= i <= 45,
        lambda i: i <= 19 or (41 <= i <= 50),
    ]
    N = 51
    sc = [[[sum(1 for k in range(s, t + 1) if spokes[h](k)) for t in range(N)] for s in range(N)] for h in range(3)]
    edge_count = (N - 1) + sc[0][0][N - 1] + sc[1][0][N - 1] + sc[2][0][N - 1]
    check(edge_count == 130, f"H54 edge count 130, got {edge_count}")
    check([sc[h][0][N - 1] for h in range(3)] == [20, 30, 30], "hub spoke counts [20, 30, 30]")

    def block_idx(mask, s, t):
        inb = [(mask & 1) != 0, (mask & 2) != 0, (mask & 4) != 0, s == 0, t == N - 1]
        return p_idx[norm_rgs([0 if inb[i] else i + 1 for i in range(5)])]

    def glue_conn(p1, p2, plus):
        par = list(range(7))
        map2 = [0, 1, 2, 5, 6]

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        def union(x, y):
            rx, ry = find(x), find(y)
            if rx != ry:
                par[max(rx, ry)] = min(rx, ry)

        for i in range(5):
            for j in range(i + 1, 5):
                if p1[i] == p1[j]:
                    union(i, j)
                if p2[i] == p2[j]:
                    union(map2[i], map2[j])
        return find(3) == find(4 if plus else 6)

    q_pairs = []
    stay_only = 0
    cross_only = 0
    for i in range(52):
        for j in range(52):
            gp = glue_conn(all_p[i], all_p[j], True)
            gm = glue_conn(all_p[i], all_p[j], False)
            if gp and not gm:
                stay_only += 1
                q_pairs.append((i, j, 1))
            elif gm and not gp:
                cross_only += 1
                q_pairs.append((i, j, -1))
    check(stay_only == 691 and cross_only == 329, "52x52 Bunkbed kernel counts")

    def run_h54_rational(num, den):
        q = den - num
        init = [0] * 52
        init[p_idx[(0, 1, 2, 3, 4)]] = 1
        dp = []
        for t in range(N):
            dt = [0] * 52
            for s in range(t + 1):
                prev = init if s == 0 else dp[s - 1]
                p_wt = (q if s > 0 else 1) * (num ** (t - s))
                for mask in range(8):
                    h_wt = p_wt
                    for h in range(3):
                        c = sc[h][s][t]
                        h_wt *= (den ** c - q ** c) if ((mask >> h) & 1) else (q ** c)
                    if h_wt == 0:
                        continue
                    bi = block_idx(mask, s, t)
                    for ri, w in enumerate(prev):
                        if w:
                            dt[join_tbl[ri][bi]] += h_wt * w
            dp.append(dt)
        D = dp[N - 1]
        check(sum(D) == den ** 130, f"mass conservation at {num}/{den}")
        gap = sum(sgn * D[i] * D[j] for i, j, sgn in q_pairs)
        return gap

    gap_half = run_h54_rational(1, 2)
    expected_gap = -44048346544912417043202761606423595644343
    check(gap_half == expected_gap, "exact H54 gap mismatch")

    # Exact phase-window verification on p = k/100 for k in 48..56 plus finer endpoints 495/1000, 545/1000!
    phase_signs = {}
    for num, den in [(48, 100), (49, 100), (495, 1000), (50, 100), (51, 100), (52, 100), (53, 100), (54, 100), (545, 1000), (55, 100)]:
        g = run_h54_rational(num, den)
        phase_signs[f"{num}/{den}"] = "NEG" if g < 0 else ("POS" if g > 0 else "ZERO")
    check(phase_signs["49/100"] == "POS" and phase_signs["50/100"] == "NEG", "lower phase transition in (49/100, 50/100)")
    check(phase_signs["54/100"] == "NEG" and phase_signs["55/100"] == "POS", "upper phase transition in (54/100, 55/100)")

    # Independent verification of LonelyRunner k = 7, 1 <= v_i <= 10 (all C(10, 7) = 120 subsets, q <= 24)
    lr_pass = 0
    for speeds in itertools.combinations(range(1, 11), 7):
        ok = False
        for q in range(1, 25):
            for p_num in range(1, q):
                if all(q <= 8 * ((p_num * v) % q) and q <= 8 * (q - ((p_num * v) % q)) for v in speeds):
                    ok = True
                    break
            if ok:
                break
        check(ok, f"LonelyRunner failed on {speeds}")
        lr_pass += 1
    check(lr_pass == 120, "all 120 k=7 subsets <= 10 verified")

    return {
        "h54_edges": edge_count,
        "h54_hub_spokes": [20, 30, 30],
        "h54_bell5": 52,
        "h54_Q_stay_only_vs_cross_only": [stay_only, cross_only],
        "h54_p_half_exact_gap_str": str(gap_half),
        "h54_phase_window_signs": phase_signs,
        "lonely_runner_k7_le10_verified": lr_pass,
    }


# =============================================================================
# SUITE 2: 3-WAY HADWIGER-NELSON COLLISION (G449 x space8 E8 x sphere 3D)
# =============================================================================

def suite_2_hadwiger_nelson_3way():
    base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/portals_jan01_postmill_sft_glazer/t0_sources")

    # 2A. Exact Z[zeta_42]/49 audit of ALL 449 vertices in Post-Millennium.Problems/G449.lean
    g449_txt = (base / "Post-Millennium.Problems/PostMillenniumProblems/Combinatorics/G449.lean").read_text()
    vecs = [[int(x) for x in m.split(",")] for m in re.findall(r'!\[([^\]]+)\]', g449_txt)]
    check(len(vecs) == 449 and len(set(tuple(v) for v in vecs)) == 449, "449 distinct vertices in G449.lean")
    all_div7 = all(x % 7 == 0 for v in vecs for x in v)
    check(all_div7, "all 449*12 coords divisible by 7 (49x norm-square redundancy)")
    v7 = [[x // 7 for x in v] for v in vecs]
    g449_adj = [set() for _ in range(449)]
    g449_edges = 0
    for i in range(449):
        vi = v7[i]
        for j in range(i + 1, 449):
            vj = v7[j]
            d = [vi[k] - vj[k] for k in range(12)]
            ac = [0] * 12
            for k in range(12):
                dk = d[k]
                if dk:
                    ac[0] += dk * dk
                    for r in range(1, 12 - k):
                        ac[r] += dk * d[k + r]
            s21 = [ac[0]] + [ac[r] for r in range(1, 10)] + [ac[10] - ac[11], ac[11] - ac[10]] + [-ac[21 - m] for m in range(12, 21)]
            for deg in range(20, 11, -1):
                c = s21[deg]
                if c:
                    sh = deg - 12
                    s21[sh] -= c
                    s21[sh + 1] -= c
                    s21[sh + 3] += c
                    s21[sh + 4] += c
                    s21[sh + 6] -= c
                    s21[sh + 8] += c
                    s21[sh + 9] += c
                    s21[sh + 11] -= c
                    s21[sh + 12] -= c
            if s21[0] == 49 and not any(s21[1:12]):
                g449_edges += 1
                g449_adj[i].add(j)
                g449_adj[j].add(i)
    degs = [len(a) for a in g449_adj]
    tri, k4 = 0, 0
    for u in range(449):
        nu = [w for w in g449_adj[u] if w > u]
        for ia, a in enumerate(nu):
            cab = g449_adj[a] & set(nu[ia + 1:])
            tri += len(cab)
            for b in cab:
                for c in cab:
                    if c > b and c in g449_adj[b]:
                        k4 += 1
    check(g449_edges == 2198 and min(degs) == 5 and max(degs) == 25 and tri == 483 and k4 == 0, "G449 exact stats")

    # 2B. Exact Q(sqrt 2) + E8 lattice + DSATUR chromatic audit of Glazer space8 (26v, 8D) and sphere (30v, 3D)
    def audit_glazer_unit(fname):
        d = json.loads((base / fname).read_text())
        dim = d["dimension"]
        disc = d["discovery"]
        coords = disc["coordinates"]
        edges = disc["edges"]
        n = len(coords)
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        pts = []
        pure_q = True
        for row in coords:
            check(len(row) == 1 + 2 * dim, "row width")
            q = row[0]
            a = [Fraction(x, q) for x in row[1:1 + dim]]
            b = [Fraction(x, q) for x in row[1 + dim:]]
            if any(x != 0 for x in b):
                pure_q = False
            pts.append((a, b))
        exact_e = 0
        for i in range(n):
            ai, bi = pts[i]
            for j in range(i + 1, n):
                aj, bj = pts[j]
                re_s, im_s = Fraction(0), Fraction(0)
                for k in range(dim):
                    da = ai[k] - aj[k]
                    db = bi[k] - bj[k]
                    re_s += da * da + 2 * db * db
                    im_s += 2 * da * db
                is_u = (re_s == 1 and im_s == 0)
                check(is_u == (j in adj[i]), f"edge mismatch {fname} ({i},{j})")
                if is_u:
                    exact_e += 1

        def is_k_col(k_col):
            color = [-1] * n

            def solve(cnt):
                if cnt == n:
                    return True
                bv, bsat, bdeg, bused = -1, -1, -1, None
                for v in range(n):
                    if color[v] != -1:
                        continue
                    used = {color[u] for u in adj[v] if color[u] != -1}
                    sat = len(used)
                    if sat == k_col:
                        return False
                    if sat > bsat or (sat == bsat and len(adj[v]) > bdeg):
                        bv, bsat, bdeg, bused = v, sat, len(adj[v]), used
                max_c = max((c for c in color if c != -1), default=-1)
                for c in range(min(k_col, max_c + 2)):
                    if c not in bused:
                        color[bv] = c
                        if solve(cnt + 1):
                            return True
                        color[bv] = -1
                return False

            return solve(0)

        chi = disc["chromatic_number"]
        check(not is_k_col(chi - 1) and is_k_col(chi), f"exact chi={chi} failed on {fname}")

        max_clq = 0

        def bk(R, P, X):
            nonlocal max_clq
            if not P and not X:
                if len(R) > max_clq:
                    max_clq = len(R)
                return
            if len(R) + len(P) <= max_clq:
                return
            u = next(iter(P | X))
            for v in list(P - adj[u]):
                bk(R | {v}, P & adj[v], X & adj[v])
                P.remove(v)
                X.add(v)

        bk(set(), set(range(n)), set())

        alpha = 0

        def mind(R, P):
            nonlocal alpha
            if len(R) + len(P) <= alpha:
                return
            if not P:
                if len(R) > alpha:
                    alpha = len(R)
                return
            v = next(iter(P))
            P2 = P - {v}
            mind(R | {v}, P2 - adj[v])
            mind(R, P2)

        mind(set(), set(range(n)))
        extra = {}
        if dim == 8:
            # Verify 25/25 non-origin vertices map via W_8/2 into D_8^+ (GU-2 E8 isometry!) with dot products in {0, 2}!
            W8 = [[1 if bin(i & j).count("1") % 2 == 0 else -1 for j in range(8)] for i in range(8)]
            v2 = [[int(x * 2) for x in a] for a, _ in pts[1:]]
            check(all(sum(x * x for x in v) == 4 for v in v2), "25 norm-4 vectors")
            d8_hits = 0
            for v in v2:
                w = [sum(W8[i][j] * v[j] for j in range(8)) for i in range(8)]
                check(all(x % 2 == 0 for x in w), "W8 parity")
                w2 = [x // 2 for x in w]
                if sum(x * x for x in w2) == 8 and (all(x % 2 == 0 for x in w2) or all(x % 2 != 0 for x in w2)):
                    d8_hits += 1
            check(d8_hits == 25, "all 25 map into D_8^+")
            ips = {}
            for i in range(25):
                for j in range(i + 1, 25):
                    ip = sum(v2[i][k] * v2[j][k] for k in range(8))
                    ips[ip] = ips.get(ip, 0) + 1
            check(ips == {0: 99, 2: 201}, f"acute E8 root dots {ips}")
            extra = {"W8_half_in_D8_plus": "25/25", "pairwise_dots_of_2v": {"0": 99, "2": 201}}
        return {
            "dim": dim, "verts": n, "edges": exact_e, "pure_Q": pure_q,
            "omega": max_clq, "alpha": alpha, "chi": chi, **extra,
        }

    sp8 = audit_glazer_unit("space8-output.json")
    sph3 = audit_glazer_unit("sphere-output.json")
    return {
        "G449_PostMillennium": {
            "verts": 449, "all_coords_div_by_7": True, "reduced_norm_target": 49,
            "edges": g449_edges, "deg_min": min(degs), "deg_max": max(degs),
            "triangles": tri, "K4s": k4,
        },
        "Glazer_space8_E8": sp8,
        "Glazer_sphere3D": sph3,
    }


# =============================================================================
# SUITE 3: SFT_PAPER / ZENODO 25639992 UNTOUCHED DIOPHANTINE PROBE DELTA
# =============================================================================

def suite_3_sft_diophantine_probe():
    # Exact Rational Root Theorem across k = 2..40 for (y+1)^k - y^k = 2^{k-1} on (0, 1]
    rat_hits = {}
    for k in range(2, 41):
        C = (1 << (k - 1)) - 1
        divs_d = [d for d in range(1, k + 1) if k % d == 0]
        found = []
        for d in divs_d:
            for n in range(1, d + 1):
                if math.gcd(n, d) == 1 and C % n == 0:
                    if (n + d) ** k - n ** k == (1 << (k - 1)) * (d ** k):
                        found.append(f"{n}/{d}")
        if found:
            rat_hits[k] = found
    check(rat_hits == {2: ["1/2"]}, f"only k=2 rational collision, got {rat_hits}")

    # Mod-5 check BEFORE vs AFTER cancelling d on (n+d)^4 - n^4 = 8 d^4 vs (2n+d)((n+d)^2+n^2) = 8 d^3
    uncancelled_mod5 = [(n, d) for n in range(5) for d in range(5) if ((n + d) ** 4 - n ** 4 - 8 * d ** 4) % 5 == 0]
    cancelled_mod5 = [(n, d) for n in range(5) for d in range(5) if ((2 * n + d) * ((n + d) ** 2 + n ** 2) - 8 * d ** 3) % 5 == 0]
    check(len(uncancelled_mod5) == 5 and cancelled_mod5 == [(0, 0)], "mod-5 cancellation check")

    # Exact cubic real collision bracket for SFT's k = 4 probe: 4 y^3 + 6 y^2 + 4 y - 7 = 0
    def f4(y):
        return 4 * y ** 3 + 6 * y ** 2 + 4 * y - 7

    lo_y = Fraction(69384, 100000)
    hi_y = Fraction(69385, 100000)
    check(f4(lo_y) < 0 < f4(hi_y), "exact real collision bracket y_4")
    # Also k = 3 golden ratio check: 3 y^2 + 3 y - 3 = 0 <=> y^2 + y - 1 = 0, disc = 5 non-square!
    check(Fraction(61803, 100000) ** 2 + Fraction(61803, 100000) - 1 < 0 < Fraction(61804, 100000) ** 2 + Fraction(61804, 100000) - 1, "k=3 golden bracket")

    return {
        "rational_collisions_k_2_to_40": rat_hits,
        "k4_mod5_uncancelled_solutions": len(uncancelled_mod5),
        "k4_mod5_cancelled_solutions": cancelled_mod5,
        "k4_real_collision_bracket": ["69384/100000", "69385/100000"],
        "k3_real_collision_golden_bracket": ["61803/100000", "61804/100000"],
    }


def main():
    report = {
        "suite_1_postmill_bunkbed_lr": suite_1_postmill_bunkbed_lonely_runner(),
        "suite_2_hadwiger_nelson_3way": suite_2_hadwiger_nelson_3way(),
        "suite_3_sft_diophantine_delta": suite_3_sft_diophantine_probe(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
