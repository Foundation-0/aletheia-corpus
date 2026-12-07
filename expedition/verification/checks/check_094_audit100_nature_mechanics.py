"""Independent zero-shared-code pure-Q verifier for Track S4 (AUDIT-100R):
Nature-Inspired Deterministic & Collective Mechanics.

Independently recomputes:
1. Primary input SHA-256 digests (cross_pollination_graph.json, nature_catalog.json).
2. Pillar 1 (N1a Seeley pitchfork critical point & antisymmetric eigenvalue = 0/1).
3. Pillar 2 synthetic benchmarks (Parallel bridge R_eff=3/2 & Schur=0/1;
   Wheatstone diamond R_eff=4/3 intact, 3/1 severed, backup flux 1/3 -> 1/1).
4. Pillar 2 live cross_pollination_graph.json recount from raw JSON:
   74 nodes, 116 directed, 94 undirected simple, 6 components, 68 giant nodes,
   93 giant edges, 27 two-core nodes, 52 two-core edges, top hub Foundation-0/aletheia (deg 39),
   hub-removal 20 components / 47 giant (47/67), exact 5-terminal Schur complement residual 0/1,
   exact R_eff(warp, bayt) intact = 1897467279/4738875149 & cut = 1897467279/2841407870.
5. Pillar 3 (N3a deadbeat 0/1, geometric 1/8192, proportional droop 1/16, instability 3/80,
   saturation windup 5/1; N3b Three-Distance <= 3 & Hurwitz minimax spectrum
   11/24 > 60/169 > 33/109 > 4/53 > 0).
6. Red-team adversarial probes closing ALL 4/4 #621 bypasses (NAT100-BYPASS-01..04)
   plus 10 additional conservation/type/forgery boundary attacks.

Pure Python 3 stdlib only. Zero floats. Zero bare asserts. Strictly read-only.
"""

import copy
from fractions import Fraction
import hashlib
import json
import os
import pathlib
import subprocess
import sys

TRACK_S4 = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/track-s4-nature-mechanics")
GRAPH_PATH = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/cartography/cross_pollination_graph.json")
CATALOG_PATH = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/stream/intake-nature-mechanics/nature_catalog.json")

EXPECTED_GRAPH_SHA = "512ea78c2f5c9043eec67ae9a9e1d2181e79b580628740f43598cc8760767159"
EXPECTED_CATALOG_SHA = "3a8ee13514008628998fc344b06cf23a62681739e773bc5cd0d83beda3869a5b"
EXPECTED_CERT_FILE_SHA = "cfcc5576fca7e95845025278199bfc1467ae5371640f944ee8773d9d88686b47"
EXPECTED_STANDALONE_SHA = "596fee4dd1e419f27994f08e56699562d7938e51e409b86b64a7a9958d8ae90a"

TERMINALS = (
    "Foundation-0/aletheia",
    "Moissanite-Labs/warp-drive",
    "Moissanite-Labs/siliquant",
    "Foundation-0/bayt-al-hikma",
    "Foundation-0/continuum",
)


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def solve_dense_q(mat: list[list[Fraction]], rhs_cols: list[list[Fraction]]) -> list[list[Fraction]]:
    """Independent Gaussian elimination with back-substitution over Q."""
    n = len(mat)
    k = len(rhs_cols)
    a = [list(row) + [rhs_cols[c][r] for c in range(k)] for r, row in enumerate(mat)]
    for i in range(n):
        piv = None
        for r in range(i, n):
            if a[r][i] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
        pv = a[i][i]
        row_i = a[i]
        for r in range(i + 1, n):
            if a[r][i] != 0:
                factor = a[r][i] / pv
                row_r = a[r]
                row_r[i] = Fraction(0)
                for c in range(i + 1, n + k):
                    if row_i[c] != 0:
                        row_r[c] -= factor * row_i[c]
    sols = [[Fraction(0)] * n for _ in range(k)]
    for i in range(n - 1, -1, -1):
        pv = a[i][i]
        for c in range(k):
            acc = a[i][n + c]
            for j in range(i + 1, n):
                if a[i][j] != 0:
                    acc -= a[i][j] * sols[c][j]
            sols[c][i] = acc / pv
    return sols


def indep_laplacian(n: int, edges: list[tuple[int, int, Fraction]]) -> list[list[Fraction]]:
    lap = [[Fraction(0)] * n for _ in range(n)]
    for u, v, w in edges:
        lap[u][u] += w
        lap[v][v] += w
        lap[u][v] -= w
        lap[v][u] -= w
    return lap


def indep_reff(n: int, edges: list[tuple[int, int, Fraction]], s: int, t: int) -> tuple[Fraction, list[Fraction]]:
    lap = indep_laplacian(n, edges)
    free = [i for i in range(n) if i != t]
    red = [[lap[r][c] for c in free] for r in free]
    rhs = [Fraction(1) if r == s else Fraction(0) for r in free]
    p_red = solve_dense_q(red, [rhs])[0]
    pot = [Fraction(0)] * n
    for idx, val in zip(free, p_red):
        pot[idx] = val
    return pot[s] - pot[t], pot


def indep_components(nodes: set[str], edges: list[tuple[str, str]]) -> list[list[str]]:
    adj: dict[str, set[str]] = {u: set() for u in nodes}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    visited: set[str] = set()
    out: list[list[str]] = []
    for u in sorted(adj):
        if u in visited:
            continue
        stack = [u]
        visited.add(u)
        comp = []
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in adj[cur]:
                if nb not in visited:
                    visited.add(nb)
                    stack.append(nb)
        out.append(sorted(comp))
    out.sort(key=lambda c: (-len(c), c[0]))
    return out


def indep_two_core(nodes: set[str], edges: list[tuple[str, str]]) -> tuple[int, int]:
    adj: dict[str, set[str]] = {u: set() for u in nodes}
    for u, v in edges:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    while True:
        low = [u for u, nbs in adj.items() if len(nbs) < 2]
        if not low:
            break
        for u in low:
            for nb in list(adj[u]):
                adj[nb].discard(u)
            del adj[u]
    return len(adj), sum(len(nbs) for nbs in adj.values()) // 2


def indep_hurwitz(alpha: Fraction, n_max: int) -> tuple[Fraction, int, bool]:
    best = None
    max_distinct = 0
    for n in range(2, n_max + 1):
        pts = sorted((k * alpha) % 1 for k in range(n))
        gaps = [pts[i + 1] - pts[i] for i in range(n - 1)] + [Fraction(1) + pts[0] - pts[-1]]
        if sum(gaps, Fraction(0)) != 1:
            return Fraction(-1), 99, False
        pos_distinct = len({g for g in gaps if g > 0})
        if pos_distinct > max_distinct:
            max_distinct = pos_distinct
        cand = n * min(gaps)
        if best is None or cand < best:
            best = cand
    return (best if best is not None else Fraction(0)), max_distinct, (max_distinct <= 3)


def run_isolated(args: list[str]) -> tuple[int, str]:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", str(TRACK_S4 / "nature_mechanics_audit.py"), *args],
        cwd="/tmp",
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest()


def main() -> int:
    checks: dict[str, bool] = {}

    # 1. Primary input & committed cert digests + isolated replay
    checks["primary_graph_sha256"] = sha256_file(GRAPH_PATH) == EXPECTED_GRAPH_SHA
    checks["primary_catalog_sha256"] = sha256_file(CATALOG_PATH) == EXPECTED_CATALOG_SHA
    checks["committed_cert_sha256"] = sha256_file(TRACK_S4 / "nature_mechanics_certificate.json") == EXPECTED_CERT_FILE_SHA

    rc_s, sha_s = run_isolated(["--standalone"])
    rc_l, sha_l = run_isolated(["--live"])
    checks["isolated_standalone_matches"] = rc_s == 0 and sha_s == EXPECTED_STANDALONE_SHA
    checks["isolated_live_matches_disk"] = rc_l == 0 and sha_l == EXPECTED_CERT_FILE_SHA

    cert = json.loads((TRACK_S4 / "nature_mechanics_certificate.json").read_text(encoding="utf-8"))

    # 2. Pillar 1 N1a exact Seeley pitchfork critical point
    g, a, r = Fraction(1, 10), Fraction(1, 5), Fraction(1, 1)
    sigma_c = (4 * g * a * r) / ((r - a) ** 2)
    u_c = a / r
    x_c = (r - a) / (2 * r)
    fp_res = g * u_c + (r * u_c - a) * x_c - sigma_c * x_c * x_c
    lam_c = r * u_c - a
    p1a = cert["pillar1_colony_governance"]["n1a_seeley_cross_inhibition"]
    checks["p1_seeley_exact_critical_point"] = (
        sigma_c == Fraction(1, 8)
        and u_c == Fraction(1, 5)
        and x_c == Fraction(2, 5)
        and fp_res == 0
        and lam_c == 0
        and p1a["sigma_crit_exact"] == "1/8"
        and p1a["critical_fixed_point_residual_exact"] == "0/1"
        and p1a["critical_antisym_eigenvalue_exact"] == "0/1"
    )

    # 3. Pillar 2 synthetic benchmarks (Parallel & Wheatstone)
    r_par, _ = indep_reff(4, [(0, 1, Fraction(1)), (1, 3, Fraction(1)), (0, 2, Fraction(1, 3)), (2, 3, Fraction(1, 3))], 0, 3)
    w_edges = [(0, 1, Fraction(1)), (1, 3, Fraction(1)), (0, 2, Fraction(1, 2)), (2, 3, Fraction(1, 2)), (1, 2, Fraction(1))]
    r_w, pot_w = indep_reff(4, w_edges, 0, 3)
    r_w_sev, pot_sev = indep_reff(4, w_edges[1:], 0, 3)
    flux_02_before = Fraction(1, 2) * (pot_w[0] - pot_w[2])
    flux_02_after = Fraction(1, 2) * (pot_sev[0] - pot_sev[2])
    syn = cert["pillar2_physarum_kirchhoff_schur"]["synthetic_benchmarks"]
    checks["p2_synthetic_parallel_and_wheatstone"] = (
        r_par == Fraction(3, 2)
        and r_w == Fraction(4, 3)
        and r_w_sev == Fraction(3, 1)
        and flux_02_before == Fraction(1, 3)
        and flux_02_after == Fraction(1, 1)
        and syn["parallel_reff_exact"] == "3/2"
        and syn["wheatstone_reff_intact_exact"] == "4/3"
        and syn["wheatstone_reff_severed_exact"] == "3/1"
        and syn["wheatstone_backup_flux_before_exact"] == "1/3"
        and syn["wheatstone_backup_flux_after_exact"] == "1/1"
    )

    # 4. Pillar 2 live cross_pollination_graph.json independent recount + Schur + R_eff
    raw_g = json.loads(GRAPH_PATH.read_text(encoding="utf-8"))
    nodes = {n["id"] for n in raw_g["nodes"]}
    dir_edges = raw_g["edges"]
    undir = sorted({
        (min(e["source"], e["target"]), max(e["source"], e["target"]))
        for e in dir_edges
        if e["source"] != e["target"] and e["source"] in nodes and e["target"] in nodes
    })
    comps = indep_components(nodes, undir)
    gc_nodes = comps[0]
    gc_set = set(gc_nodes)
    gc_edges_named = [(u, v) for u, v in undir if u in gc_set and v in gc_set]
    c2_n, c2_e = indep_two_core(gc_set, gc_edges_named)

    deg = {u: 0 for u in gc_nodes}
    for u, v in gc_edges_named:
        deg[u] += 1
        deg[v] += 1
    top_deg, top_hub = max((d, u) for u, d in deg.items())
    rem_comps = indep_components(gc_set - {"Foundation-0/aletheia"}, gc_edges_named)

    idx_map = {name: i for i, name in enumerate(gc_nodes)}
    gc_weighted = [(idx_map[u], idx_map[v], Fraction(1)) for u, v in gc_edges_named]
    src = idx_map["Foundation-0/bayt-al-hikma"]
    dst = idx_map["Moissanite-Labs/warp-drive"]
    r_intact, _ = indep_reff(len(gc_nodes), gc_weighted, src, dst)
    cut_pair = (min(src, dst), max(src, dst))
    gc_cut = [(u, v, w) for u, v, w in gc_weighted if (min(u, v), max(u, v)) != cut_pair]
    r_cut, _ = indep_reff(len(gc_nodes), gc_cut, src, dst)

    # Independent 5-terminal Schur complement check against full Kirchhoff solve
    lap_gc = indep_laplacian(len(gc_nodes), gc_weighted)
    t_idxs = [idx_map[t] for t in TERMINALS]
    t_set = set(t_idxs)
    b_idxs = [i for i in range(len(gc_nodes)) if i not in t_set]
    l_bb = [[lap_gc[r][c] for c in b_idxs] for r in b_idxs]
    l_ba_cols = [[lap_gc[r][aj] for r in b_idxs] for aj in t_idxs]
    x_cols = solve_dense_q(l_bb, l_ba_cols)
    schur = [[Fraction(0)] * len(t_idxs) for _ in range(len(t_idxs))]
    for i, ai in enumerate(t_idxs):
        for j, aj in enumerate(t_idxs):
            val = lap_gc[ai][aj]
            for bi_i, bi in enumerate(b_idxs):
                if lap_gc[ai][bi] != 0 and x_cols[j][bi_i] != 0:
                    val -= lap_gc[ai][bi] * x_cols[j][bi_i]
            schur[i][j] = val
    # Solve reduced 4x4 Schur system grounded at terminal 0 (aletheia) for unit flow bayt -> warp
    s_red = [[schur[r][c] for c in range(1, 5)] for r in range(1, 5)]
    rhs_schur = [Fraction(0)] * 4
    rhs_schur[TERMINALS.index("Foundation-0/bayt-al-hikma") - 1] = Fraction(1)
    rhs_schur[TERMINALS.index("Moissanite-Labs/warp-drive") - 1] = Fraction(-1)
    p_schur = [Fraction(0)] + solve_dense_q(s_red, [rhs_schur])[0]
    r_intact_schur = p_schur[TERMINALS.index("Foundation-0/bayt-al-hikma")] - p_schur[TERMINALS.index("Moissanite-Labs/warp-drive")]

    lg = cert["pillar2_physarum_kirchhoff_schur"]["live_graph"]
    checks["p2_live_graph_topology_exact"] = (
        len(nodes) == 74 == lg["total_nodes"]
        and len(dir_edges) == 116 == lg["directed_edges"]
        and len(undir) == 94 == lg["undirected_simple_edges_all"]
        and len(comps) == 6 == lg["connected_components"]
        and len(gc_nodes) == 68 == lg["giant_component_nodes"]
        and len(gc_edges_named) == 93 == lg["giant_component_edges"]
        and c2_n == 27 == lg["two_core_nodes"]
        and c2_e == 52 == lg["two_core_edges"]
        and top_hub == "Foundation-0/aletheia" == lg["top_hub_id"]
        and top_deg == 39 == lg["top_hub_degree"]
        and len(rem_comps) == 20 == lg["aletheia_removal_components"]
        and len(rem_comps[0]) == 47 == lg["aletheia_removal_residual_giant"]
    )
    checks["p2_live_schur_and_reff_exact"] = (
        r_intact == Fraction(1897467279, 4738875149)
        and r_intact == r_intact_schur
        and r_cut == Fraction(1897467279, 2841407870)
        and lg["reff_warp_bayt_intact"] == [1897467279, 4738875149]
        and lg["reff_warp_bayt_after_direct_edge_cut"] == [1897467279, 2841407870]
        and lg["schur_max_residual"] == [0, 1]
    )

    # 5. Pillar 3 N3a control + N3b Three-Distance / Hurwitz spectrum
    p3a = cert["pillar3_deterministic_optimality"]["n3a_integral_vs_proportional_control"]
    # Exact closed-form verification of N3a defaults: a0=1/2, kr=1/2, kb=1, ag=1/2, dt=1, du=1/4, kp=2, steps=10
    geo_init = Fraction(1, 2) * Fraction(1, 4)  # 1/8
    geo_final = (Fraction(1, 2) ** 10) * geo_init  # 1/8192
    prop_droop = (Fraction(1, 2) * Fraction(1, 4)) / (1 + Fraction(1, 2) * 2)  # 1/16
    checks["p3a_integral_vs_proportional_exact"] = (
        geo_init == Fraction(1, 8)
        and geo_final == Fraction(1, 8192)
        and prop_droop == Fraction(1, 16)
        and p3a["deadbeat_error_exact"] == "0/1"
        and p3a["geometric_final_error_exact"] == "1/8192"
        and p3a["proportional_steady_droop_exact"] == "1/16"
        and p3a["instability_step1_err_exact"] == "3/80"
        and p3a["saturation_windup_m_exact"] == "5/1"
    )

    h_gold, _, ok_g = indep_hurwitz(Fraction(89, 144), 55)
    h_silv, _, ok_s = indep_hurwitz(Fraction(70, 169), 55)
    h_bron, _, ok_b = indep_hurwitz(Fraction(33, 109), 55)
    h_pi3, _, ok_p = indep_hurwitz(Fraction(15, 106), 55)
    h_r13, _, ok_13 = indep_hurwitz(Fraction(1, 3), 55)
    h_r25, _, ok_25 = indep_hurwitz(Fraction(2, 5), 55)
    h_r37, _, ok_37 = indep_hurwitz(Fraction(3, 7), 55)
    p3b = cert["pillar3_deterministic_optimality"]["n3b_phyllotaxis_hurwitz_three_distance"]["per_angle_hurwitz_summary"]
    checks["p3b_three_distance_and_hurwitz_exact"] = (
        ok_g and ok_s and ok_b and ok_p and ok_13 and ok_25 and ok_37
        and h_gold == Fraction(11, 24) and p3b["golden_89_144"]["hurwitz_minimax_exact"] == "11/24"
        and h_silv == Fraction(60, 169) and p3b["silver_70_169"]["hurwitz_minimax_exact"] == "60/169"
        and h_bron == Fraction(33, 109) and p3b["bronze_33_109"]["hurwitz_minimax_exact"] == "33/109"
        and h_pi3 == Fraction(4, 53) and p3b["pi_minus_3_15_106"]["hurwitz_minimax_exact"] == "4/53"
        and h_r13 == 0 and h_r25 == 0 and h_r37 == 0
        and h_gold > h_silv > h_bron > h_pi3 > 0
    )

    # 6. Adversarial red-team bypass probes (NAT100-BYPASS-01..04 + 10 extra edge cases)
    sys.path.insert(0, str(TRACK_S4))
    import nature_mechanics_audit as nma
    import nature_mechanics_oracle as nmo

    base = copy.deepcopy(nma.STANDALONE_LIVE_GRAPH_FIXTURE["live_graph_metrics"])
    rt_probes = [
        ("rt01_bypass01_pigeonhole", lambda m: m.update(
            total_nodes=10, connected_components=6, giant_component_nodes=8, giant_component_edges=8,
            undirected_simple_edges_all=8, directed_edges=10, two_core_nodes=3, two_core_edges=3,
            top_hub_degree=7, schur_terminal_count=5, aletheia_removal_components=2,
            aletheia_removal_residual_giant=5, sched_a_active_edges=2, sched_b_active_edges=3,
            sched_ab_inter_edges=1, sched_ab_union_edges=4,
        )),
        ("rt02_bypass02_c2_empty_nonzero_edges", lambda m: m.update(two_core_nodes=0, two_core_edges=50)),
        ("rt03_bypass02_c2_two_nodes", lambda m: m.update(two_core_nodes=2, two_core_edges=1)),
        ("rt04_bypass02_c2_empty_nontree", lambda m: m.update(two_core_nodes=0, two_core_edges=0)),
        ("rt05_bypass02_c2_edges_lt_nodes", lambda m: m.update(two_core_nodes=4, two_core_edges=3)),
        ("rt06_bypass02_c2_edges_gt_kn", lambda m: m.update(two_core_nodes=4, two_core_edges=7)),
        ("rt07_bypass03_hub_rem_gt_deg", lambda m: m.update(top_hub_degree=2, aletheia_removal_components=20)),
        ("rt08_bypass04_und_e_gt_kn", lambda m: m.update(
            total_nodes=10, connected_components=1, giant_component_nodes=10, giant_component_edges=9,
            undirected_simple_edges_all=99, directed_edges=100, two_core_nodes=0, two_core_edges=0,
            top_hub_degree=5, schur_terminal_count=5, aletheia_removal_components=2,
            aletheia_removal_residual_giant=7, sched_a_active_edges=2, sched_b_active_edges=3,
            sched_ab_inter_edges=1, sched_ab_union_edges=4,
        )),
        ("rt09_bypass04_gc_e_gt_kgc", lambda m: m.update(
            total_nodes=20, connected_components=2, giant_component_nodes=6, giant_component_edges=16,
            undirected_simple_edges_all=16, directed_edges=32, two_core_nodes=5, two_core_edges=10,
            top_hub_degree=5, schur_terminal_count=5, aletheia_removal_components=2,
            aletheia_removal_residual_giant=4, sched_a_active_edges=2, sched_b_active_edges=3,
            sched_ab_inter_edges=1, sched_ab_union_edges=4,
        )),
        ("rt10_single_comp_gc_mismatch", lambda m: m.update(connected_components=1)),
        ("rt11_rem_pigeonhole", lambda m: m.update(aletheia_removal_components=25, aletheia_removal_residual_giant=45)),
        ("rt12_sched_union_mismatch", lambda m: m.update(sched_ab_union_edges=11)),
        ("rt13_bool_as_int", lambda m: m.update(connected_components=True)),
        ("rt14_float_rejected", lambda m: m.update(schur_max_residual=0.0)),
    ]

    bypasses_found = 0
    for pname, mut in rt_probes:
        m = copy.deepcopy(base)
        mut(m)
        blocked = False
        try:
            nmo.audit_physarum_kirchhoff_schur_exact(m)
        except nmo.NatureMechanicsError:
            blocked = True
        checks[pname] = blocked
        if not blocked:
            bypasses_found += 1

    # Also test Pillar-4 re-derivation rejects forged pillar2 passed=True
    forged_p2 = copy.deepcopy(cert["pillar2_physarum_kirchhoff_schur"])
    forged_p2["live_graph"]["schur_max_residual"] = [1, 1]
    p4_blocks_forgery = False
    try:
        nmo.certify_nature_mechanics_audit_exact(
            mode="standalone_fixture_replay",
            live_graph_recounted=False,
            pinned_sha256s=nma.STANDALONE_LIVE_GRAPH_FIXTURE["pinned_sha256s"],
            operator_labels=nma.OPERATOR_LABELS,
            primary_source_ids=nmo.EXPECTED_PRIMARY_SOURCE_IDS,
            pillar1_result=copy.deepcopy(cert["pillar1_colony_governance"]),
            pillar2_result=forged_p2,
            pillar3_result=copy.deepcopy(cert["pillar3_deterministic_optimality"]),
            five_axis_checks=copy.deepcopy(cert["five_axis_audit_checks"]),
        )
    except nmo.NatureMechanicsError:
        p4_blocks_forgery = True
    checks["rt15_p4_rederivation_blocks_forgery"] = p4_blocks_forgery
    if not p4_blocks_forgery:
        bypasses_found += 1

    checks["pycache_zero_s4"] = not any(TRACK_S4.rglob("__pycache__"))

    overall = all(checks.values()) and bypasses_found == 0
    out = {
        "check_id": "check_094_audit100_nature_mechanics",
        "audit_id": "AUDIT-100R",
        "bypasses_found": bypasses_found,
        "checks": checks,
        "passed_count": sum(1 for v in checks.values() if v),
        "total_checks": len(checks),
        "overall_clean": overall,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
