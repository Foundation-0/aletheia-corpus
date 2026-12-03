#!/usr/bin/env python3
"""Independent zero-shared-code verification & adversarial red-team for AUDIT-070.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/arm3-zenodo-rns-pnp/
Read-only Zenodo staging: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/zenodo-23644664/
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path
import random
import sys
from typing import Any

import sympy as sp

ARM3_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/arm3-zenodo-rns-pnp")
Z_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/zenodo-23644664")


def _load_mod(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_any_float(k) or _has_any_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_any_float(v) for v in obj)
    return False


def _sympy_inertia(M_list: list[list[int]]) -> tuple[int, int, int]:
    """Independent SymPy Sturm-sequence exact real-root sign count of charpoly(M)."""
    M = sp.Matrix(M_list)
    x = sp.Symbol("x")
    poly = sp.Poly(M.charpoly(x).as_expr(), x, domain="QQ")
    # Factor out x^k for zero eigenvalues
    n_zero = 0
    expr = poly.as_expr()
    while expr.subs(x, 0) == 0:
        expr = sp.simplify(expr / x)
        n_zero += 1
    p_nz = sp.Poly(expr, x, domain="QQ")
    if p_nz.degree() == 0:
        return (0, 0, n_zero)
    # Count real roots (with multiplicity) on (0, +oo) and (-oo, 0) via exact real_roots()
    roots = sp.real_roots(p_nz)
    n_pos = sum(1 for r in roots if r > 0)
    n_neg = sum(1 for r in roots if r < 0)
    return (n_pos, n_neg, n_zero)


def _verify_zenodo_staging_and_cert(mod: Any) -> dict[str, Any]:
    cert = json.loads((ARM3_DIR / "zenodo_rns_pnp_certificate.json").read_text(encoding="utf-8"))
    no_floats = not _has_any_float(cert)

    body = cert["certificate"]
    canon = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    sha_match = hashlib.sha256(canon.encode("utf-8")).hexdigest() == cert["certificate_sha256"]

    # Verify all 12 downloaded files against Zenodo API official MD5 in record_23644664.json
    rec = json.loads((Z_DIR / "record_23644664.json").read_text(encoding="utf-8"))
    man = json.loads((Z_DIR / "DOWNLOAD_MANIFEST.json").read_text(encoding="utf-8"))
    api_md5_map = {f["key"]: f["checksum"].split(":")[1] for f in rec["files"]}
    md5_ok = 0
    sha_ok = 0
    for item in man["downloaded"]:
        key = item["key"]
        raw = (Z_DIR / key).read_bytes()
        if hashlib.md5(raw).hexdigest() == api_md5_map.get(key):
            md5_ok += 1
        if hashlib.sha256(raw).hexdigest() == item["sha256"]:
            sha_ok += 1

    # Verify Code V01 vs Code V02 byte-identical 4 benchmark scripts
    ext = Z_DIR / "extracted"
    names = (
        "rns_3sat_benchmark.py",
        "rns_knapsack_benchmark.py",
        "rns_scheduling_benchmark.py",
        "rns_tsp_benchmark.py",
    )
    v01_v02_same = all(
        (ext / "Code V01" / n).read_bytes() == (ext / "Code V02" / n).read_bytes()
        for n in names
    )

    # Verify Code V00 rns_benchmark_suite.py SyntaxError at line 195
    suite_err_line = -1
    try:
        compile((ext / "Code V00" / "rns_benchmark_suite.py").read_text(encoding="utf-8"), "suite.py", "exec")
    except SyntaxError as exc:
        suite_err_line = int(exc.lineno or -1)

    # Verify Code V03/gemini-code-1792867608655.py is raw markdown (SyntaxError at L6)
    v03_md_err_line = -1
    try:
        compile((ext / "Code V03" / "gemini-code-1792867608655.py").read_text(encoding="utf-8"), "v03md.py", "exec")
    except SyntaxError as exc:
        v03_md_err_line = int(exc.lineno or -1)

    # Verify exact author code execution on Pillar D counterexamples!
    knap_mod = _load_mod("author_knap", ext / "Code V01" / "rns_knapsack_benchmark.py")
    sched_mod = _load_mod("author_sched", ext / "Code V01" / "rns_scheduling_benchmark.py")
    import numpy as np

    ak3_v, ak3_w = knap_mod.solve_knapsack_rns(np.array([1, 1, 1000]), np.array([2, 2, 1000]), 1000)
    ass5_v, ass5_w = knap_mod.solve_knapsack_rns(
        np.array([52, 25, 25, 25, 25]), np.array([52, 25, 25, 25, 25]), 100
    )
    asc2_loads, asc2_ideal = sched_mod.solve_rns_sched_elastic([36, 29, 24, 16, 14, 12, 11], 2, max_pivots=2)
    asc3_loads, asc3_ideal = sched_mod.solve_rns_sched_elastic([30, 29, 29, 28, 26, 25, 20, 14, 12], 3, max_pivots=2)

    # Verify Code V00/gemini-code-1792854013867.py patch_tours distance_euc call count symbolically
    # 50 batches of 60: merge k=1..49 merges len_a=60k with len_b=60:
    # outer d_u = 60k; inner d_v + c1(2) + c2(2) = 5 * (60k * 60)
    outer_calls = sum(60 * k for k in range(1, 50))
    inner_pairs = sum((60 * k) * 60 for k in range(1, 50))
    total_dist_calls = outer_calls + 5 * inner_pairs

    return {
        "cert_zero_floats": no_floats,
        "cert_sha256_match": sha_match,
        "zenodo_api_md5_verified": md5_ok,
        "manifest_sha256_verified": sha_ok,
        "downloaded_total": len(man["downloaded"]),
        "v01_v02_4_scripts_byte_identical": v01_v02_same,
        "v00_suite_syntax_error_line": suite_err_line,
        "v03_raw_markdown_syntax_error_line": v03_md_err_line,
        "author_real_knapsack_k3_vw": [int(ak3_v), int(ak3_w)],
        "author_real_subset_sum_ss5_vw": [int(ass5_v), int(ass5_w)],
        "author_real_sched_m2_n7_makespan": int(max(asc2_loads)),
        "author_real_sched_m3_n9_makespan": int(max(asc3_loads)),
        "patch_tours_exact_calls": [outer_calls, inner_pairs, total_dist_calls],
    }


def _verify_sympy_pillars(mod: Any) -> dict[str, Any]:
    # Pillar A: Tseitin K_4 independent SymPy construction & GF(2) rank check
    def _xor3(v1: int, v2: int, v3: int, rhs: int) -> list[tuple[int, int, int]]:
        res = []
        for vals in itertools.product((0, 1), repeat=3):
            if (vals[0] ^ vals[1] ^ vals[2]) != rhs:
                res.append(
                    (
                        v1 if vals[0] == 0 else -v1,
                        v2 if vals[1] == 0 else -v2,
                        v3 if vals[2] == 0 else -v3,
                    )
                )
        return res

    def _build_B(clauses: list[tuple[int, int, int]]) -> sp.Matrix:
        rows = []
        for cl in clauses:
            r = [0] * 6
            for lit in cl:
                r[abs(lit) - 1] = 1 if lit > 0 else -1
            rows.append(r)
        return sp.Matrix(rows)

    cl_sat = _xor3(1, 2, 3, 0) + _xor3(1, 4, 5, 0) + _xor3(2, 4, 6, 0) + _xor3(3, 5, 6, 0)
    cl_unsat = _xor3(1, 2, 3, 0) + _xor3(1, 4, 5, 0) + _xor3(2, 4, 6, 0) + _xor3(3, 5, 6, 1)
    B_sat = _build_B(cl_sat)
    B_unsat = _build_B(cl_unsat)
    W_sat = B_sat.T * B_sat
    W_unsat = B_unsat.T * B_unsat
    bias_sat = sp.ones(1, 16) * B_sat
    bias_unsat = sp.ones(1, 16) * B_unsat
    eye8 = 8 * sp.eye(6)

    def _count_models(clauses: list[tuple[int, int, int]]) -> int:
        cnt = 0
        for assign in itertools.product((0, 1), repeat=6):
            if all(any(assign[abs(l) - 1] == (1 if l > 0 else 0) for l in cl) for cl in clauses):
                cnt += 1
        return cnt

    m_sat = _count_models(cl_sat)
    m_unsat = _count_models(cl_unsat)

    # SymPy GF(2) rank test: rank(A) vs rank([A|b]) over GF(2)
    A_gf2 = sp.Matrix(
        [
            [1, 1, 1, 0, 0, 0],
            [1, 0, 0, 1, 1, 0],
            [0, 1, 0, 1, 0, 1],
            [0, 0, 1, 0, 1, 1],
        ]
    )
    b0_aug = A_gf2.row_join(sp.Matrix([0, 0, 0, 0]))
    b1_aug = A_gf2.row_join(sp.Matrix([0, 0, 0, 1]))
    # Exact GF(2) rank via DomainMatrix
    dm_A = A_gf2.to_DM(sp.GF(2))
    dm_b0 = b0_aug.to_DM(sp.GF(2))
    dm_b1 = b1_aug.to_DM(sp.GF(2))
    gf2_ranks = [len(dm_A.rref()[1]), len(dm_b0.rref()[1]), len(dm_b1.rref()[1])]

    # Pillar B: G_10 = K_{4,4} + bridge(7,8) + K_2 exact SymPy inertia
    A0 = [[0] * 10 for _ in range(10)]
    for i in range(4):
        for j in range(4, 8):
            A0[i][j] = A0[j][i] = 1
    A0[7][8] = A0[8][7] = 1
    A0[8][9] = A0[9][8] = 1
    A = [[A0[i][j] + (1 if i == j else 0) for j in range(10)] for i in range(10)]
    A_m3 = [[A[i][j] - (3 if i == j else 0) for j in range(10)] for i in range(10)]
    A_p3 = [[A[i][j] + (3 if i == j else 0) for j in range(10)] for i in range(10)]
    A_psd = [[A0[i][j] + (5 if i == j else 0) for j in range(10)] for i in range(10)]

    in_m3 = _sympy_inertia(A_m3)
    in_p3 = _sympy_inertia(A_p3)
    in_psd = _sympy_inertia(A_psd)

    # Also cross-check mod.bareiss_symmetric_inertia_exact vs SymPy on 25 adversarial matrices incl. zero-diag
    rng = random.Random(707070)
    bareiss_mismatches = 0
    adv_mats = [
        [[0, 0, 0], [0, 0, 1], [0, 1, 0]],
        [[0, 1, 2, 0], [1, 0, 0, 3], [2, 0, 0, 1], [0, 3, 1, 0]],
        [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 0, -5], [0, 0, -5, 0]],
    ]
    for _ in range(22):
        n = rng.randint(2, 5)
        M = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                v = rng.randint(-3, 3)
                M[i][j] = M[j][i] = v
            # 50% chance zero diagonal
            M[i][i] = 0 if rng.random() < 0.5 else rng.randint(-3, 3)
        adv_mats.append(M)
    for M in adv_mats:
        if mod.bareiss_symmetric_inertia_exact(M) != _sympy_inertia(M):
            bareiss_mismatches += 1

    # Pillar C: Symbolic exact Euclidean verification of ALL 12 undirected 5-cycles in Teorema 4.1!
    M_sym = sp.Symbol("M", positive=True)
    # Assume M > 8 (e.g. substitute M = u + 8 with u > 0)
    u = sp.Symbol("u", positive=True)
    pts_sym = [(0, 0), (0, 8), (-15, 0), (15, 0), (0, u + 8)]

    def _d_sym(p1: tuple[Any, Any], p2: tuple[Any, Any]) -> Any:
        return sp.sqrt((p1[0] - p2[0]) ** 2 + (p1[1] - p2[1]) ** 2)

    # Enumerate all 12 undirected cycles starting at 0 (fixing orientation perm[0] < perm[-1])
    opt_sym = None
    best_with_01_sym = None
    cycle_count = 0
    for perm in itertools.permutations([1, 2, 3, 4]):
        if perm[0] > perm[-1]:
            continue
        cycle_count += 1
        cyc = [0] + list(perm)
        length = sp.simplify(sum(_d_sym(pts_sym[cyc[i]], pts_sym[cyc[(i + 1) % 5]]) for i in range(5)))
        edges = {(cyc[i], cyc[(i + 1) % 5]) for i in range(5)} | {(cyc[(i + 1) % 5], cyc[i]) for i in range(5)}
        # Evaluate at u = 8000 (M=8008) for ordering and symbolically check gap
        val_8000 = length.subs(u, 8000)
        if (0, 1) in edges:
            if best_with_01_sym is None or val_8000 < best_with_01_sym[0]:
                best_with_01_sym = (val_8000, length, cyc)
        if opt_sym is None or val_8000 < opt_sym[0]:
            opt_sym = (val_8000, length, cyc)

    assert_gap_gt_1_all_u = False
    if opt_sym is not None and best_with_01_sym is not None:
        # Exact difference: best_with_01 - opt
        diff_expr = sp.simplify(best_with_01_sym[1] - opt_sym[1])
        # Check algebraic form: (40 + 2*sqrt((u+8)^2+225)) - (39 + (u+8) + sqrt((u+8)^2+225)) = 1 + sqrt((u+8)^2+225) - (u+8)
        expected_diff = 1 + sp.sqrt((u + 8) ** 2 + 225) - (u + 8)
        assert_gap_gt_1_all_u = sp.simplify(diff_expr - expected_diff) == 0

    # EUC_2D integer verification at M=8008
    pts_int = [(0, 0), (0, 8), (-15, 0), (15, 0), (0, 8008)]
    def _euc2d(a: tuple[int, int], b: tuple[int, int]) -> int:
        d2 = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
        r = math.isqrt(d2)
        return r + 1 if 4 * d2 > (2 * r + 1) ** 2 else r

    D5 = [[_euc2d(a, b) for b in pts_int] for a in pts_int]
    bf_opt = min(sum(D5[t[i]][t[(i + 1) % 5]] for i in range(5)) for p in itertools.permutations([1, 2, 3, 4]) for t in ([0] + list(p),))
    bf_with01 = min(
        sum(D5[t[i]][t[(i + 1) % 5]] for i in range(5))
        for p in itertools.permutations([1, 2, 3, 4])
        for t in ([0] + list(p),)
        if (0, 1) in ({(t[i], t[(i + 1) % 5]) for i in range(5)} | {(t[(i + 1) % 5], t[i]) for i in range(5)})
    )

    # Pillar D: Independent brute-force 2^N knapsack & partition optimality
    def _bf_knap(w: list[int], v: list[int], C: int) -> int:
        best = 0
        for mask in range(1 << len(w)):
            tw = sum(w[i] for i in range(len(w)) if (mask >> i) & 1)
            tv = sum(v[i] for i in range(len(w)) if (mask >> i) & 1)
            if tw <= C and tv > best:
                best = tv
        return best

    k3_bf_opt = _bf_knap([1, 1, 1000], [2, 2, 1000], 1000)
    ss5_bf_opt = _bf_knap([52, 25, 25, 25, 25], [52, 25, 25, 25, 25], 100)

    # Pillar E: Independent Mycielski M_4 (Grötzsch graph) triangle count and chromatic number
    adj = [[0] * 11 for _ in range(11)]
    for i in range(5):
        j = (i + 1) % 5
        adj[i][j] = adj[j][i] = 1
        adj[5 + i][j] = adj[j][5 + i] = 1
        adj[5 + j][i] = adj[i][5 + j] = 1
        adj[10][5 + i] = adj[5 + i][10] = 1
    m4_edges = sum(adj[i][j] for i in range(11) for j in range(i + 1, 11))
    m4_triangles = sum(
        1 for i in range(11) for j in range(i + 1, 11) for k in range(j + 1, 11)
        if adj[i][j] and adj[j][k] and adj[i][k]
    )
    # Exact 3-coloring existence check by fixing edge (0,1) -> (0,1)
    def _can_color(k_col: int) -> bool:
        col = [-1] * 11
        def dfs(v: int) -> bool:
            if v == 11:
                return True
            for c in range(k_col):
                if all(col[u] != c for u in range(11) if adj[v][u]):
                    col[v] = c
                    if dfs(v + 1):
                        return True
                    col[v] = -1
            return False
        return dfs(0)

    m4_3col = _can_color(3)
    m4_4col = _can_color(4)

    return {
        "pillar_a_W_both_equal_8I6": bool(W_sat == eye8 and W_unsat == eye8),
        "pillar_a_bias_both_zero": bool(bias_sat == sp.zeros(1, 6) and bias_unsat == sp.zeros(1, 6)),
        "pillar_a_models_sat_unsat": [m_sat, m_unsat],
        "pillar_a_gf2_ranks_A_Ab0_Ab1": gf2_ranks,
        "pillar_b_sympy_inertia_A_m3": list(in_m3),
        "pillar_b_sympy_inertia_A_p3": list(in_p3),
        "pillar_b_sympy_inertia_A_psd": list(in_psd),
        "pillar_b_bareiss_vs_sympy_mismatches_25_mats": bareiss_mismatches,
        "pillar_c_undirected_5cycles_checked": cycle_count,
        "pillar_c_symbolic_gap_exact_gt_1_all_M_gt_8": assert_gap_gt_1_all_u,
        "pillar_c_euc2d_8008_opt_and_with01": [bf_opt, bf_with01],
        "pillar_d_bf_opt_k3_ss5": [k3_bf_opt, ss5_bf_opt],
        "pillar_e_m4_edges_triangles_3col_4col": [m4_edges, m4_triangles, m4_3col, m4_4col],
    }


def _red_team_arm3(mod: Any) -> dict[str, Any]:
    bypasses: dict[str, bool] = {}

    # 1. graph_is_k_colorable_exact on self-loop graph [[1, 0], [0, 0]] with k=1
    try:
        res = mod.graph_is_k_colorable_exact([[1, 0], [0, 0]], 1)
        bypasses["coloring_accepts_self_loop_as_1_colorable"] = (res is not None)
    except mod.RnsAuditError:
        bypasses["coloring_accepts_self_loop_as_1_colorable"] = False

    # 2. graph_is_k_colorable_exact on non-0/1 adjacency [[0, 2], [2, 0]] with k=1
    try:
        res2 = mod.graph_is_k_colorable_exact([[0, 2], [2, 0]], 1)
        bypasses["coloring_ignores_weight_2_edge"] = (res2 is not None)
    except mod.RnsAuditError:
        bypasses["coloring_ignores_weight_2_edge"] = False

    # 3. verify_partition_certificate admits float/bool/negative durations
    try:
        res3 = mod.verify_partition_certificate([1.5, 1.5], [[1.5], [1.5]])
        bypasses["partition_cert_admits_floats"] = bool(res3.get("verified"))
    except mod.RnsAuditError:
        bypasses["partition_cert_admits_floats"] = False

    try:
        res4 = mod.verify_partition_certificate([True, True], [[True], [True]])
        bypasses["partition_cert_admits_bools"] = bool(res4.get("verified"))
    except mod.RnsAuditError:
        bypasses["partition_cert_admits_bools"] = False

    # 4. held_karp_tsp_exact with edge weight >= 10**18 (silent inf collision!)
    try:
        big = 10**18
        res5 = mod.held_karp_tsp_exact([[0, big, big], [big, 0, big], [big, big, 0]])
        bypasses["held_karp_silent_inf_corruption_on_large_weights"] = (res5["opt_cost"] != 3 * big)
    except mod.RnsAuditError:
        bypasses["held_karp_silent_inf_corruption_on_large_weights"] = False

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_mod("arm3_mod", ARM3_DIR / "zenodo_rns_pnp_audit.py")
    out = {
        "check_id": "check_062_audit070_zenodo_rns_pnp",
        "staging_and_author_code": _verify_zenodo_staging_and_cert(mod),
        "sympy_exact_pillars": _verify_sympy_pillars(mod),
        "red_team": _red_team_arm3(mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
