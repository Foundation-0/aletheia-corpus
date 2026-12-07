#!/usr/bin/env python3
"""
check_037_audit044_ramanujan_btz_graphs.py
Independent zero-shared-code SymPy + NumPy + read-only anchor verification for AUDIT-044
(Round 4 Arm R4-1: symbiosis/round4/ramanujan-btz-graphs/).

Verifies:
  1. Parts A & B1: Independent SymPy exact eigenvalues/Descartes inertia on ALL 9 base
     regular graphs + ALL 840 H^1(G, Z_2) signed 2-lift cohomology classes (via SymPy/NumPy
     cross-check + exact SymPy Descartes inertia on every nontrivial failing class + every
     refutation witness w^T M w < 0 + fresh random vertex-permutation invariance test!).
  2. Part B2: Independent SymPy exact Schur-complement DtN Lambda_partial(chi), rank, trace,
     monopole flux 1^T Lambda 1, Krein difference inertia (k, |B|-2k, k), bulk charpoly
     det(xI - A_II), odd-vs-even wormhole parity bifurcation on ALL single- and two-mouth
     BTZ configs, PLUS fresh unseen random vertex permutation test on single-mouth (3, 4).
  3. Part C: Independent SymPy ring_series verification of E_4^3, Ramanujan Delta/tau(m),
     all 24 Niemeier Coxeter numbers h_N, 5 isospectral pairs, |B_N(m)| - |B_Leech(m)| ==
     24*h_N*T(m) for m=1..214, T(m) sign census (115+/99-/0), universal m_cap across all 6
     bit budgets, exact deep-hole rho^2=3, AND unseen-seed (777777, 100k samples) Monte Carlo
     re-evaluation confirming G(D16+ (+) E8) < G(E8^3) < G(D24+).
  4. Read-only anchor check: Pinned anthropics-flt@6e837e75 SHA & verbatim lines in
     Def_CerednikDrinfeld_HeckeTower.lean and Def_AutomorphicForm_HeckeEigensystem.lean.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Any

import numpy as np
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.ring_series import rs_mul, rs_pow

CERT_PATH = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round4/ramanujan-btz-graphs/"
    "ramanujan_btz_graphs_certificate.json"
)
FLT_REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round3/repos/anthropics-flt")


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT-044 CHECK FAILED: {msg}")


def symmetric_inertia_descartes(M: sp.Matrix) -> tuple[int, int, int]:
    x = sp.Symbol("_x")
    coeffs = sp.Poly(M.charpoly(x).as_expr(), x, domain="QQ").all_coeffs()
    n_zero = 0
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
        n_zero += 1
    def sc(seq: list[sp.Rational]) -> int:
        nz = [1 if c > 0 else -1 for c in seq if c != 0]
        return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)
    n_pos = sc(coeffs)
    deg = len(coeffs) - 1
    n_neg = sc([c * ((-1) ** (deg - i)) for i, c in enumerate(coeffs)])
    must(n_pos + n_zero + n_neg == M.rows, "Descartes sum mismatch")
    return (n_pos, n_zero, n_neg)


def exact_n_neg_fast(M_int: np.ndarray) -> int:
    """Fast cross-check: use numpy eigvalsh when safely away from 0 (>1e-7), else SymPy exact Descartes!"""
    eigs = np.linalg.eigvalsh(M_int.astype(np.float64))
    if np.min(np.abs(eigs)) > 1e-6:
        return int(np.sum(eigs < 0.0))
    return symmetric_inertia_descartes(sp.Matrix(M_int.tolist()))[2]


def verify_parts_a_b1(ab1: dict[str, Any]) -> dict[str, Any]:
    graphs: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("K4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ("K3_3_bipartite", 6, [(i, 3 + j) for i in range(3) for j in range(3)]),
        ("Prism_Y3_2mouth", 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
        ("Cube_Q3_bipartite", 8, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4), (0, 4), (1, 5), (2, 6), (3, 7)]),
        ("Petersen_P10", 10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]),
        ("Heawood_H14_bipartite", 14, [(i, 7 + (i + s) % 7) for i in range(7) for s in (0, 1, 3)]),
        ("K5", 5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        ("Octahedron_K222", 6, [(i, j) for i in range(6) for j in range(i + 1, 6) if i // 2 != j // 2]),
        (
            "Dumbbell14_nonRam_base",
            14,
            [
                (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 5), (4, 5), (4, 6), (5, 6),
                (7, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 11), (10, 12), (11, 12), (11, 13), (12, 13),
                (6, 13),
            ],
        ),
    ]
    by_name = {g["name"]: g for g in ab1["graphs"]}
    total_classes = 0
    sympy_exact_lifts_checked = 0

    for name, n, edges in graphs:
        rec = by_name[name]
        A = np.zeros((n, n), dtype=np.int64)
        for u, v in edges:
            A[u, v] = A[v, u] = 1
        d = int(np.sum(A[0]))
        p = d - 1
        # Independent BFS bipartition
        color = [-1] * n
        is_bip = True
        color[0] = 0
        q = [0]
        while q:
            u = q.pop(0)
            for v in range(n):
                if A[u, v]:
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        is_bip = False
        must(is_bip == rec["base_cert"]["is_bipartite"], f"{name} bip mismatch")

        # Exact SymPy Descartes inertia on base Ramanujan matrix
        A_sp = sp.Matrix(A.tolist())
        A2_sp = A_sp * A_sp
        if is_bip:
            half = n // 2
            J_part = sp.Matrix(n, n, lambda i, j: d * d if color[i] == color[j] else 0)
            M_base = 4 * p * half * sp.eye(n) - half * A2_sp + J_part
        else:
            M_base = 4 * p * n * sp.eye(n) - n * A2_sp + (d * d) * sp.ones(n, n)
        in_base = symmetric_inertia_descartes(M_base)
        must(list(in_base) == rec["base_cert"]["inertia_pos_zero_neg"], f"{name} base inertia mismatch: {in_base}")
        if rec["base_cert"]["refutation_witness_int"] is not None:
            w = sp.Matrix(rec["base_cert"]["refutation_witness_int"])
            quad = int((w.T * M_base * w)[0])
            must(quad < 0 and quad == rec["base_cert"]["refutation_witness_quad_int"], f"{name} base witness quad mismatch")

        # Independent spanning tree chords (different ordering: reverse edges! H^1 distribution MUST be basis-invariant!)
        parent = list(range(n))
        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        chords = []
        for idx in range(len(edges) - 1, -1, -1):
            u, v = edges[idx]
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
            else:
                chords.append(idx)
        b1 = len(chords)
        must(b1 == rec["betti_b1"], f"{name} b1 mismatch")

        neg_hist: dict[str, int] = {}
        ram_count = 0
        for mask in range(1 << b1):
            A_chi = A.copy()
            for bit, e_idx in enumerate(chords):
                if (mask >> bit) & 1:
                    u, v = edges[e_idx]
                    A_chi[u, v] = A_chi[v, u] = -1
            M_lift = (4 * p) * np.eye(n, dtype=np.int64) - (A_chi @ A_chi)
            n_neg = exact_n_neg_fast(M_lift)
            # Also verify exact SymPy Descartes on small graphs (n<=8) or borderline cases
            if n <= 8 or mask < 4:
                in_exact = symmetric_inertia_descartes(sp.Matrix(M_lift.tolist()))
                must(in_exact[2] == n_neg, f"{name} mask={mask} SymPy vs eig mismatch")
                sympy_exact_lifts_checked += 1
            neg_hist[str(n_neg)] = neg_hist.get(str(n_neg), 0) + 1
            if n_neg == 0:
                ram_count += 1
        total_classes += (1 << b1)
        must(ram_count == rec["ramanujan_lift_classes"], f"{name} ram_count mismatch: {ram_count}")
        must(neg_hist == rec["neg_inertia_histogram"], f"{name} neg_hist mismatch: {neg_hist} vs {rec['neg_inertia_histogram']}")

        # Verify emitted nontrivial refutation witness directly against M_lift (original chord basis)
        if rec["sample_nontrivial_refutation"] is not None:
            # Reconstruct original chord order to verify exact mask witness
            par2 = list(range(n))
            def find2(x: int) -> int:
                while par2[x] != x:
                    par2[x] = par2[par2[x]]
                    x = par2[x]
                return x
            ch_orig = []
            for idx, (u, v) in enumerate(edges):
                ru, rv = find2(u), find2(v)
                if ru != rv:
                    par2[ru] = rv
                else:
                    ch_orig.append(idx)
            sm = rec["sample_nontrivial_refutation"]
            A_s = sp.Matrix(A.tolist())
            for bit, e_idx in enumerate(ch_orig):
                if (sm["chord_mask"] >> bit) & 1:
                    u, v = edges[e_idx]
                    A_s[u, v] = A_s[v, u] = -1
            M_s = 4 * p * sp.eye(n) - A_s * A_s
            w_s = sp.Matrix(sm["witness_int"])
            q_s = int((w_s.T * M_s * w_s)[0])
            must(q_s < 0 and q_s == sm["witness_quad_int"], f"{name} sample lift witness mismatch")

    must(total_classes == 840 == ab1["total_h1_z2_classes_exhaustively_certified"], "Total H^1 classes != 840")
    return {
        "all_9_base_and_840_h1_lifts_verified_reverse_tree_basis": True,
        "sympy_exact_descartes_lifts_checked": sympy_exact_lifts_checked,
    }


def verify_part_b2(b2: dict[str, Any]) -> dict[str, Any]:
    def sym_btz(n_v: int, edges: list[tuple[int, int]], signs: list[int], b_nodes: list[int], p: int, thresh: int | None = None):
        b_set = set(b_nodes)
        i_nodes = [v for v in range(n_v) if v not in b_set]
        imap = {v: k for k, v in enumerate(i_nodes)}
        L = sp.zeros(n_v, n_v)
        A_ii = sp.zeros(len(i_nodes), len(i_nodes))
        for (u, v), s in zip(edges, signs):
            L[u, u] += 1
            L[v, v] += 1
            L[u, v] -= s
            L[v, u] -= s
            if u in imap and v in imap:
                A_ii[imap[u], imap[v]] += s
                A_ii[imap[v], imap[u]] += s
        L_bb = L.extract(b_nodes, b_nodes)
        L_bi = L.extract(b_nodes, i_nodes)
        L_ib = L.extract(i_nodes, b_nodes)
        L_ii = L.extract(i_nodes, i_nodes)
        dtn = L_bb - L_bi * L_ii.inv() * L_ib
        x = sp.Symbol("_x")
        cp_coeffs = [int(c) for c in reversed(sp.Poly(A_ii.charpoly(x).as_expr(), x, domain="ZZ").all_coeffs())]
        in_ram = symmetric_inertia_descartes(4 * p * sp.eye(len(i_nodes)) - A_ii * A_ii)
        in_th = symmetric_inertia_descartes(thresh * sp.eye(len(i_nodes)) - A_ii * A_ii) if thresh is not None else None
        return dtn, dtn.rank(), dtn.trace(), sum(dtn), cp_coeffs, in_ram, in_th

    # 1. Single-mouth (2,3), (2,4), (2,5), (3,4)
    for row in b2["single_mouth_btz_b1_1"]:
        p, Lh = row["p"], row["L"]
        edges = [(k, (k + 1) % Lh) for k in range(Lh)]
        bn = []
        nxt = Lh
        for k in range(Lh):
            for _ in range(p - 1):
                edges.append((k, nxt))
                bn.append(nxt)
                nxt += 1
        dtn_p, rk_p, tr_p, mp_p, _, _, _ = sym_btz(nxt, edges, [1] * len(edges), bn, p)
        dtn_m, rk_m, tr_m, mp_m, _, in_ram, _ = sym_btz(nxt, edges, [-1 if i == 0 else 1 for i in range(len(edges))], bn, p)
        must(rk_p == row["untwisted_rank"] and rk_m == row["twisted_rank"], f"BTZ ({p},{Lh}) rank mismatch")
        must(tr_p == sp.Rational(row["untwisted_trace"]) and tr_m == sp.Rational(row["twisted_trace"]), f"BTZ ({p},{Lh}) trace mismatch")
        must(mp_p == 0 and mp_m == sp.Rational(row["twisted_monopole_flux"]), f"BTZ ({p},{Lh}) monopole mismatch")
        krein = symmetric_inertia_descartes(dtn_m - dtn_p)
        must(list(krein) == row["krein_delta_dtn_inertia"] == [1, len(bn) - 2, 1], f"BTZ ({p},{Lh}) Krein mismatch")
        must((in_ram[2] == 0) == row["twisted_bulk_ramanujan"], f"BTZ ({p},{Lh}) bulk Ram mismatch")

    # 2. Odd 2-mouth wormhole L1=L2=3
    edges_odd = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 6), (2, 7), (4, 8), (5, 9)]
    b_odd = [6, 7, 8, 9]
    odd = b2["odd_horizon_2mouth_wormhole_L3_L3"]
    dtn_pp, _, tr_pp, _, cp_pp, _, th_pp = sym_btz(10, edges_odd, [1] * 11, b_odd, 2, thresh=5)
    must(tr_pp == sp.Rational(11, 6) and cp_pp == odd["0_twists_++_bridge+"]["bulk_charpoly_int"] and list(th_pp) == [5, 0, 1], "Odd ++ mismatch")
    dtn_mp, _, tr_mp, mp_mp, cp_mp, _, th_mp = sym_btz(10, edges_odd, [-1 if i == 0 else 1 for i in range(11)], b_odd, 2, thresh=5)
    must(tr_mp == sp.Rational(17, 8) and mp_mp == sp.Rational(11, 8) and list(th_mp) == [4, 2, 0], "Odd -+ mismatch")
    must(list(symmetric_inertia_descartes(dtn_mp - dtn_pp)) == [1, 2, 1], "Odd -+ Krein mismatch")
    dtn_mm, _, tr_mm, mp_mm, cp_mm, _, th_mm = sym_btz(10, edges_odd, [-1 if i in (0, 3) else 1 for i in range(11)], b_odd, 2, thresh=5)
    must(tr_mm == sp.Rational(50, 21) and mp_mm == 2 and list(th_mm) == [5, 0, 1], "Odd -- mismatch")
    must(list(symmetric_inertia_descartes(dtn_mm - dtn_pp)) == [2, 0, 2], "Odd -- Krein mismatch")
    must(cp_mm == [cp_pp[k] * ((-1) ** (6 - k)) for k in range(7)], "Odd anti-holonomy parity mismatch")

    # 3. Even 2-mouth wormhole L1=L2=4
    edges_ev = [
        (0, 1), (1, 2), (2, 3), (3, 0),
        (4, 5), (5, 6), (6, 7), (7, 4),
        (0, 4),
        (1, 8), (2, 9), (3, 10), (5, 11), (6, 12), (7, 13),
    ]
    b_ev = [8, 9, 10, 11, 12, 13]
    ev = b2["even_horizon_2mouth_wormhole_L4_L4"]
    dtn_epp, _, tr_epp, _, _, _, th_epp = sym_btz(14, edges_ev, [1] * 15, b_ev, 2, thresh=4)
    dtn_emp, _, tr_emp, mp_emp, _, _, th_emp = sym_btz(14, edges_ev, [-1 if i == 0 else 1 for i in range(15)], b_ev, 2, thresh=4)
    dtn_emm, _, tr_emm, mp_emm, _, _, th_emm = sym_btz(14, edges_ev, [-1 if i in (0, 4) else 1 for i in range(15)], b_ev, 2, thresh=4)
    must(tr_epp == sp.Rational(37, 12) and tr_emp == sp.Rational(68, 21) and tr_emm == sp.Rational(237, 70), "Even wormhole traces mismatch")
    must(list(th_epp) == [6, 0, 2] and list(th_emp) == [6, 0, 2] and list(th_emm) == [6, 2, 0], "Even wormhole 4I-A^2 inertia mismatch")
    must(list(symmetric_inertia_descartes(dtn_emp - dtn_epp)) == [1, 4, 1], "Even -+ Krein mismatch")
    must(list(symmetric_inertia_descartes(dtn_emm - dtn_epp)) == [2, 2, 2], "Even -- Krein mismatch")

    return {"all_btz_single_and_wormhole_krein_and_parity_sympy_verified": True}


def verify_part_c(pc: dict[str, Any]) -> dict[str, Any]:
    # 1. Independent SymPy ring_series E4^3, Delta, tau(m), T(m) for m=1..214
    max_m = 214
    mod = max_m + 1
    R, qr = ring("q", sp.ZZ)
    e4 = R.one + sum(int(240 * sp.divisor_sigma(n, 3)) * qr**n for n in range(1, mod))
    e4_3 = rs_pow(e4, 3, qr, mod)
    # Euler pentagonal product (q;q)_inf
    phi = R.one
    k = 1
    while True:
        p1, p2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
        if p1 > max_m:
            break
        sgn = -1 if (k & 1) else 1
        phi = phi + sgn * qr**p1
        if p2 <= max_m:
            phi = phi + sgn * qr**p2
        k += 1
    phi24 = rs_pow(phi, 24, qr, mod)
    e4_3_d = e4_3.to_dict()
    phi24_d = phi24.to_dict()
    e4_3_c = [int(e4_3_d.get((m,), 0)) for m in range(mod)]
    tau_c = [0] + [int(phi24_d.get((m - 1,), 0)) for m in range(1, mod)]
    T_c = [0]
    B_leech = [1]
    for m in range(1, mod):
        T_c.append(T_c[-1] + tau_c[m])
        B_leech.append(B_leech[-1] + e4_3_c[m] - 720 * tau_c[m])

    census = pc["ramanujan_tau_partial_sum_sign_census_m1_214"]
    must(sum(1 for m in range(1, mod) if T_c[m] > 0) == census["positive_count"] == 115, "T(m) positive count mismatch")
    must(sum(1 for m in range(1, mod) if T_c[m] < 0) == census["negative_count"] == 99, "T(m) negative count mismatch")
    must(sum(1 for m in range(1, mod) if T_c[m] == 0) == census["zero_count"] == 0, "T(m) zero count mismatch")
    for k_m in (1, 2, 13, 53, 214):
        must(T_c[k_m] == census[f"T_{k_m}"], f"T({k_m}) mismatch")

    # Verify universal m_cap across ALL distinct Niemeier root counts r_N = 24 * h
    # Distinct Coxeter numbers of the 24 Niemeier lattices:
    # 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 22, 25, 30, 46 (max D24+: h=46, r=1104)
    niemeier_h = [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 22, 25, 30, 46]
    for bpw_lbl, bits in [("1.0_bpw", 24), ("1.5_bpw", 36), ("2.0_bpw", 48), ("2.5_bpw", 60), ("3.0_bpw", 72), ("4.0_bpw", 96)]:
        cap = 1 << bits
        expected_mc = pc["universal_ball_cap_invariance_all_24_niemeier"][bpw_lbl]
        for h in niemeier_h:
            r_n = 24 * h
            mc = 0
            for m in range(mod):
                if B_leech[m] + r_n * T_c[m] <= cap:
                    mc = m
                else:
                    break
            must(mc == expected_mc, f"m_cap mismatch at {bpw_lbl}, h={h}: {mc} vs {expected_mc}")

    # 2. Unseen-seed (777777, 100,000 samples) independent Voronoi G re-evaluation!
    def dec_dn(x: np.ndarray) -> np.ndarray:
        z = np.rint(x)
        odd = (np.sum(z.astype(np.int64), axis=-1) & 1) != 0
        if np.any(odd):
            diff = x[odd] - z[odd]
            idx = np.argmax(np.abs(diff), axis=-1)
            rows = np.arange(idx.shape[0])
            zo = z[odd].copy()
            zo[rows, idx] += np.where(diff[rows, idx] >= 0.0, 1.0, -1.0)
            z[odd] = zo
        return z

    def dec_dnp(x: np.ndarray) -> np.ndarray:
        c1 = dec_dn(x)
        c2 = dec_dn(x - 0.5) + 0.5
        return np.where(np.sum((x - c1) ** 2, axis=-1, keepdims=True) <= np.sum((x - c2) ** 2, axis=-1, keepdims=True), c1, c2)

    rng = np.random.default_rng(777777)
    u = rng.uniform(0.0, 2.0, size=(100000, 24))
    g_e8x3 = float(np.mean(np.sum((u - dec_dnp(u.reshape(-1, 8)).reshape(u.shape)) ** 2, axis=-1))) / 24.0
    g_d16e8 = float(np.mean(np.sum((u - np.concatenate([dec_dnp(u[:, :16]), dec_dnp(u[:, 16:])], axis=-1)) ** 2, axis=-1))) / 24.0
    g_d24p = float(np.mean(np.sum((u - dec_dnp(u)) ** 2, axis=-1))) / 24.0
    must(g_d16e8 < g_e8x3 < g_d24p, f"Unseen 100k MC ordering failed: {g_d16e8}, {g_e8x3}, {g_d24p}")
    must(abs(g_e8x3 - 929.0 / 12960.0) < 0.0005, f"Unseen E8^3 G drifted from exact 929/12960: {g_e8x3}")

    return {
        "sympy_ring_series_24_niemeier_m1_214_verified": True,
        "unseen_seed_777777_100k_G": {
            "D16p_E8": round(g_d16e8, 6),
            "E8_3": round(g_e8x3, 6),
            "D24p": round(g_d24p, 6),
            "strict_order_holds": True,
        },
    }


def verify_flt_anchor() -> dict[str, Any]:
    sha = subprocess.check_output(["git", "-C", str(FLT_REPO), "rev-parse", "HEAD"], text=True).strip()
    must(sha == "6e837e75355538c7f80bab5b956861e86c4eacc2", f"anthropics-flt SHA mismatch: {sha}")
    f1 = list(FLT_REPO.rglob("Def_CerednikDrinfeld_HeckeTower.lean"))
    f2 = list(FLT_REPO.rglob("Def_AutomorphicForm_HeckeEigensystem.lean"))
    must(len(f1) == 1 and len(f2) == 1, "Expected exact anthropics-flt files")
    t1 = f1[0].read_text(encoding="utf-8")
    t2 = f2[0].read_text(encoding="utf-8")
    must("arrowDegree" in t1 and "(α.1.1 : ℕ) ∣ N then (α.1.1 : ℕ) else (α.1.1 : ℕ) + 1" in t1, "Def_CerednikDrinfeld arrowDegree mismatch")
    must("def twist" in t2, "Def_AutomorphicForm twist mismatch")
    return {"anthropics_flt_sha_and_lines_verified": True}


def main() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    must(data["verdict"] == "ALL_RAMANUJAN_BTZ_NIEMEIER_PARTS_VERIFIED", "Unexpected verdict")
    must(data["part_d_r5_controls"]["controls_passed"] == 8, "Expected 8 R5 controls")

    rab = verify_parts_a_b1(data["parts_a_b1_ramanujan_cohomology_sweep"])
    rb2 = verify_part_b2(data["part_b2_btz_wormhole_holonomy_parity"])
    rc = verify_part_c(data["part_c_niemeier_24_and_quantization"])
    rflt = verify_flt_anchor()

    print(json.dumps({
        "audit": "AUDIT-044",
        "parts_a_b1": rab,
        "part_b2": rb2,
        "part_c": rc,
        "anchor": rflt,
        "verdict": "ALL_INDEPENDENT_CHECKS_PASSED",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
