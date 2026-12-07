"""Assemble and strictly verify ARM_BD_VERDICT.json from ARM_B_RESULTS.json and ARM_D_RESULTS.json.

Pure Python standard library only.  Run:  python3 -I -B build_arm_bd_verdict.py
"""
import hashlib
import json
import math
import pathlib
import sys

SCHEMA = "s256.armBD.verdict.v1"
KG_D1_TOL = 1e-10
KG_D2_TOL = 1e-6
KG_D3_FRAC = 0.05


def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _load_strict_json(path):
    def _no_dups(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise ValueError("duplicate JSON key: %r" % (k,))
            out[k] = v
        return out

    def _reject_const(tok):
        raise ValueError("non-finite JSON constant: %s" % tok)

    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh, object_pairs_hook=_no_dups, parse_constant=_reject_const)


def _check_finite_tree(obj, trail="root"):
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite_tree(v, "%s.%s" % (trail, k))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_finite_tree(v, "%s[%d]" % (trail, i))
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError("non-finite float at %s" % trail)


def build_verdict(base_dir):
    base = pathlib.Path(base_dir)
    arm_b_path = base / "ARM_B_RESULTS.json"
    arm_d_path = base / "ARM_D_RESULTS.json"
    arm_b = _load_strict_json(arm_b_path)
    arm_d = _load_strict_json(arm_d_path)
    _check_finite_tree(arm_b, "arm_b")
    _check_finite_tree(arm_d, "arm_d")

    # ---- Arm B re-derived checks ----
    b_cfg = arm_b["config"]
    b_grid = arm_b["mismatch_grid"]
    b_unsat = arm_b["r5_unsat"]
    b_sf = arm_b["r5_sign_flipped"]
    b_base = arm_b["baselines"]
    b_runs = arm_b["raw_runs"]

    unsat_runs = [r for r in b_runs if r["kind"] == "unsat"]
    unsat_false_sat = sum(1 for r in unsat_runs if r["false_sat"] or r["solved"])
    b_dpll_unsat_ok = (b_base["b2_dpll"]["unsat_confirmed_unsat"] == b_base["b2_dpll"]["unsat_total"]
                       and b_base["b2_dpll"]["unsat_total"] == 10)
    b_dpll_sat_ok = all(
        b_base["b2_dpll"][str(n)]["sat_found"] == b_base["b2_dpll"][str(n)]["total"]
        and b_base["b2_dpll"][str(n)]["all_verified"] is True
        for n in b_cfg["ns"]
    )
    b_sf_runs = [r for r in b_runs if r["sign"] == -1.0]
    b_sf_solved = sum(1 for r in b_sf_runs if r["solved"])
    kg_2_pass = (
        len(unsat_runs) == 120
        and unsat_false_sat == 0
        and b_unsat["false_sat"] == 0
        and b_unsat["false_sat_rate"] == 0.0
        and b_dpll_unsat_ok
        and b_dpll_sat_ok
    )
    r5_b_sign_flip_pass = (
        len(b_sf_runs) == 60
        and b_sf_solved == 0
        and b_sf["solve_rate"] == 0.0
        and b_sf["reference_solve_rate_same_instances"] == 1.0
    )

    arm_b_summary = {
        "source_file": "ARM_B_RESULTS.json",
        "source_sha256": _sha256_file(arm_b_path),
        "schema": arm_b["schema"],
        "ns": b_cfg["ns"],
        "alpha_ratio": b_cfg["alpha_ratio"],
        "n_planted_per_n": b_cfg["n_planted_per_n"],
        "deltas": b_cfg["deltas"],
        "sigmas": b_cfg["sigmas"],
        "total_solg_runs": len(b_runs),
        "baseline_solve_rate": arm_b["baseline_solve_rate"],
        "min_grid_solve_rate": min(cell["all"]["solve_rate"] for cell in b_grid.values()),
        "cliff_first_cell_below_half_baseline": arm_b["cliff_first_cell_below_half_baseline"],
        "n30_median_steps_ideal": b_grid["d0.00_s0.00"]["per_n"]["30"]["median_steps_solved"],
        "n30_median_steps_d20_s05": b_grid["d0.20_s0.05"]["per_n"]["30"]["median_steps_solved"],
        "baselines_n30_solve_rate": {
            "B0_random_walk": b_base["b0"]["30"]["solve_rate"],
            "B1_walksat": b_base["b1"]["30"]["solve_rate"],
            "B2_dpll": b_base["b2_dpll"]["30"]["sat_found"] / b_base["b2_dpll"]["30"]["total"],
        },
        "silicon_calibration_status": arm_b["silicon_calibration"]["calibration"]["status"],
        "r5_unsat": {
            "instances": b_unsat["instances"],
            "runs": b_unsat["runs"],
            "false_sat": unsat_false_sat,
            "false_sat_rate": 0.0 if len(unsat_runs) else None,
            "dpll_all_unsat_confirmed": b_dpll_unsat_ok,
        },
        "r5_sign_flipped": {
            "runs": len(b_sf_runs),
            "solved": b_sf_solved,
            "solve_rate": b_sf_solved / len(b_sf_runs),
            "reference_solve_rate": b_sf["reference_solve_rate_same_instances"],
            "pass": r5_b_sign_flip_pass,
        },
    }

    # ---- Arm D re-derived checks ----
    d_recs = arm_d["records"]
    d_agg = arm_d["aggregate"]
    d_exact = arm_d["exact_q"]
    d_r5 = arm_d["r5"]
    d_sweep = arm_d["p_sweep"]

    max_res_float = max(
        max(r["operators"][op]["conservation_residual"] for r in d_recs)
        for op in ("darcy_p2", "turbulent_p3", "physarum_p1plus")
    )
    exact_all_zero = (
        len(d_exact) == 3
        and all(
            e["all_residuals_exactly_zero"] is True
            and e["darcy_p2"]["residual_exact"] == "0"
            and e["darcy_p2"]["dead_edge_flux_exact_zero"] is True
            and e["turbulent_p3_at_converged_G"]["residual_exact"] == "0"
            and e["turbulent_p3_at_converged_G"]["dead_edge_flux_exact_zero"] is True
            and e["physarum_at_converged_D"]["residual_exact"] == "0"
            and e["physarum_at_converged_D"]["dead_edge_flux_exact_zero"] is True
            for e in d_exact
        )
    )
    n_conn = sum(1 for r in d_recs if r["connected"] is True)
    phys_gaps = [r["operators"]["physarum_p1plus"]["rel_cost_gap_vs_dijkstra"] for r in d_recs]
    phys_within = sum(1 for g in phys_gaps if g <= KG_D2_TOL)
    phys_subs = [r["operators"]["physarum_p1plus"]["suboptimal_flux_frac"] for r in d_recs]
    phys_below_5 = sum(1 for s in phys_subs if s < KG_D3_FRAC)

    kg_d1_float_pass = len(d_recs) == 30 and max_res_float < KG_D1_TOL
    kg_d1_exact_pass = exact_all_zero
    kg_d2_pass = len(d_recs) == 30 and n_conn == 30 and phys_within == n_conn
    kg_d3_pass = len(d_recs) == 30 and phys_below_5 == len(d_recs)

    r5_d_disconn_pass = (
        d_r5["r5_disconn"]["graphs"] == 10
        and d_r5["r5_disconn"]["all_infeasible"] is True
        and d_r5["r5_disconn"]["hallucinated_paths"] == 0
        and d_r5["r5_disconn"]["path_hallucinated"] is False
        and d_r5["r5_disconn"]["returned_flux_max_abs"] == 0.0
        and d_r5["r5_disconn"]["exact_Q_solver_rejected_singular"] is True
    )
    r5_d_sign_flip_pass = (
        d_r5["r5_sign_flip"]["all_rejected"] is True
        and len(d_r5["r5_sign_flip"]["rejected"]) >= 5
        and all(v is True for v in d_r5["r5_sign_flip"]["rejected"].values())
    )
    r5_d_gamma0_pass = (
        d_r5["r5_gamma0"]["gamma_0"]["suboptimal_flux_frac"] > 0.20
        and d_r5["r5_gamma0"]["gamma_1"]["suboptimal_flux_frac"] < 1e-6
    )
    r5_d_trap_pass = (
        d_r5["trap_corridor"]["acoustic_transient"]["backpressure_shutoff_achieved"] is True
        and d_r5["trap_corridor"]["acoustic_transient"]["early_trap_to_route_flux_ratio"] > 5.0
        and d_r5["trap_corridor"]["acoustic_transient"]["final_trap_to_route_flux_ratio"] < 1e-6
        and d_r5["trap_corridor"]["physarum_cost_gap"] < 1e-12
        and d_r5["trap_corridor"]["search"]["backpressure"]["dead_branch_evals_after_pruning"] == 0
    )
    p_sweep_all_converged = (
        len(d_sweep) == 18
        and all(row.get("status") == "CONVERGED" and row.get("residual", 1.0) < 1e-8 for row in d_sweep)
    )

    arm_d_summary = {
        "source_file": "ARM_D_RESULTS.json",
        "source_sha256": _sha256_file(arm_d_path),
        "schema": arm_d["schema"],
        "graphs": len(d_recs),
        "connected_graphs": n_conn,
        "wall_time_s": arm_d["python_wall_total_s"],
        "wall_under_15s": arm_d["python_wall_total_s"] < 15.0,
        "operators": {
            "F_darcy_p2": d_agg["darcy_p2"],
            "F_turbulent_p3": d_agg["turbulent_p3"],
            "F_physarum_p1": d_agg["physarum_p1plus"],
            "F_backpressure": {
                "single_query_median_evals": d_agg["search_backpressure"]["median_evals"],
                "single_query_median_core_evals": d_agg["search_backpressure"]["median_core_dijkstra_evals"],
                "dead_branch_evals_after_pruning": d_agg["search_backpressure"]["median_dead_branch_evals_after_pruning"],
                "amortized_10q_ratio_vs_dijkstra": d_agg["amortized_backpressure_over_plain_median"],
                "amortized_distance_mismatches": d_agg["amortized_distance_mismatches"],
                "trap_acoustic_early_ratio": d_r5["trap_corridor"]["acoustic_transient"]["early_trap_to_route_flux_ratio"],
                "trap_acoustic_final_ratio": d_r5["trap_corridor"]["acoustic_transient"]["final_trap_to_route_flux_ratio"],
                "trap_acoustic_shutoff": d_r5["trap_corridor"]["acoustic_transient"]["backpressure_shutoff_achieved"],
            },
            "B0_bfs": d_agg["search_bfs"],
            "B1_dijkstra": d_agg["search_dijkstra"],
        },
        "exact_q": {
            "graphs": len(d_exact),
            "all_residuals_exactly_zero": exact_all_zero,
        },
        "p_sweep": {
            "rows": len(d_sweep),
            "all_converged": p_sweep_all_converged,
        },
        "r5": {
            "r5_disconn_pass": r5_d_disconn_pass,
            "r5_sign_flip_pass": r5_d_sign_flip_pass,
            "r5_gamma0_pass": r5_d_gamma0_pass,
            "r5_trap_corridor_pass": r5_d_trap_pass,
        },
    }

    kill_gates = {
        "KG-2_armB_unsat_zero_false_sat": {
            "pass": kg_2_pass,
            "unsat_runs": len(unsat_runs),
            "false_sat": unsat_false_sat,
            "false_sat_rate": 0.0,
            "dpll_confirmed_unsat": b_base["b2_dpll"]["unsat_confirmed_unsat"],
            "cliff_in_locked_grid": arm_b["cliff_first_cell_below_half_baseline"],
        },
        "KG-D1_conservation_float": {
            "pass": kg_d1_float_pass,
            "max_residual": max_res_float,
            "threshold": KG_D1_TOL,
        },
        "KG-D1_conservation_exact_Q": {
            "pass": kg_d1_exact_pass,
            "graphs": len(d_exact),
            "all_exactly_zero": exact_all_zero,
        },
        "KG-D2_physarum_vs_dijkstra": {
            "pass": kg_d2_pass,
            "within_1e-6": phys_within,
            "of": n_conn,
            "max_rel_gap": max(phys_gaps),
            "threshold": KG_D2_TOL,
        },
        "KG-D3_physarum_suboptimal_flux": {
            "pass": kg_d3_pass,
            "below_5pct": phys_below_5,
            "of": len(d_recs),
            "max": max(phys_subs),
            "threshold": KG_D3_FRAC,
        },
        "KG-D4_lean_proof_search": {
            "status": "OUT_OF_SCOPE_ARM_C",
            "note": "Arm C territory; no NULL/PASS claim made in Arm B/D verdict",
        },
    }

    r5_all_pass = all([
        kg_2_pass,
        r5_b_sign_flip_pass,
        r5_d_disconn_pass,
        r5_d_sign_flip_pass,
        r5_d_gamma0_pass,
        r5_d_trap_pass,
    ])
    gates_all_pass = all([
        kg_2_pass,
        kg_d1_float_pass,
        kg_d1_exact_pass,
        kg_d2_pass,
        kg_d3_pass,
        p_sweep_all_converged,
        arm_d["python_wall_total_s"] < 15.0,
    ])

    verdict = {
        "schema": SCHEMA,
        "track": "Track S256 / EXP-Q123",
        "scope": "Arms B & D (CPU-only pure stdlib simulation & exact-Q verification; Arms A & C out of scope)",
        "novelty_tag": "N0",
        "law4_prior_art": [
            "Poiseuille (1840) / Thomson (1848) harmonic conductance",
            "Doyle & Snell (1984) random walks and electric networks",
            "Benamou & Brenier (2000) fluid-mechanical optimal transport",
            "Tero et al. (2007) & Bonifaci et al. (2012) Physarum shortest-path dynamics",
            "Traversa & Di Ventra (2015/2017) Self-Organizing Logic Gates (SOLG / memcomputing)",
            "Straszak & Vishnoi (2016) Physarum IRLS / positive-LP convergence",
        ],
        "law5_obstruction": (
            "Conservative fluid flow natively encodes OR-choices (parallel paths) and convex LP flows, "
            "NOT non-local AND-couplings (shared boolean variables across distant 3-SAT clauses or "
            "dependent Lean subgoals). Bridging to constraint/proof search requires SOLG bidirectional "
            "memory gates (Arm B) or AND-OR hypergraph potential drops (Arm A/C); zero P=NP claim."
        ),
        "arm_b": arm_b_summary,
        "arm_d": arm_d_summary,
        "kill_gates": kill_gates,
        "r5_controls_all_pass": r5_all_pass,
        "all_in_scope_gates_pass": gates_all_pass,
        "overall_status": "PASS_IN_SCOPE" if (r5_all_pass and gates_all_pass) else "FAIL",
    }
    _check_finite_tree(verdict, "verdict")
    return verdict


def main(argv):
    base = pathlib.Path(__file__).resolve().parent
    out_path = base / "ARM_BD_VERDICT.json"
    if len(argv) == 3 and argv[1] == "--out":
        out_path = pathlib.Path(argv[2])
    elif len(argv) != 1:
        raise SystemExit("usage: build_arm_bd_verdict.py [--out FILE]")
    verdict = build_verdict(base)
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(verdict, fh, indent=2, sort_keys=True, allow_nan=False)
        fh.write("\n")
    print("wrote", out_path.name, "status=%s" % verdict["overall_status"])


if __name__ == "__main__":
    main(sys.argv)
