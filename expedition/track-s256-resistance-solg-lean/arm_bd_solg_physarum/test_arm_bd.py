"""Independent adversarial verification suite for Track S256 / EXP-Q123 Arms B & D.

Pure Python standard library only, zero bare asserts.
Run 3x -I:
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_arm_bd.py
  PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_arm_bd.py
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_arm_bd.py
"""
import hashlib
import json
import math
import pathlib
import sys
import unittest
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import build_arm_bd_verdict as verdict_mod
import fluid_physarum_sim as fps
import solg_sim


def _strict_json_eq(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        return a == b
    return a == b


def _load_strict(path):
    def _no_dups(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise ValueError("duplicate key: %r" % (k,))
            out[k] = v
        return out

    def _reject_const(tok):
        raise ValueError("non-finite JSON constant: %s" % tok)

    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh, object_pairs_hook=_no_dups, parse_constant=_reject_const)


class TestArmBDVerdictAndHygiene(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.arm_b = _load_strict(HERE / "ARM_B_RESULTS.json")
        cls.arm_d = _load_strict(HERE / "ARM_D_RESULTS.json")
        cls.verdict = _load_strict(HERE / "ARM_BD_VERDICT.json")

    def test_no_raw_home_paths_or_pycache(self):
        forbidden = "/" + "home" + "/"
        for path in HERE.iterdir():
            if path.is_dir():
                self.assertNotEqual(path.name, "__pycache__")
                continue
            if path.suffix in (".py", ".json", ".md"):
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(forbidden, text, "raw home path found in %s" % path.name)
                self.assertNotIn("\r", text, "CRLF found in %s" % path.name)

    def test_verdict_rederivation_exact_match(self):
        rederived = verdict_mod.build_verdict(HERE)
        self.assertTrue(_strict_json_eq(rederived, self.verdict))
        self.assertEqual(self.verdict["overall_status"], "PASS_IN_SCOPE")
        self.assertIs(self.verdict["r5_controls_all_pass"], True)
        self.assertIs(self.verdict["all_in_scope_gates_pass"], True)
        self.assertEqual(self.verdict["novelty_tag"], "N0")

    def test_source_sha256_integrity(self):
        for fname, recorded in (
            ("ARM_B_RESULTS.json", self.verdict["arm_b"]["source_sha256"]),
            ("ARM_D_RESULTS.json", self.verdict["arm_d"]["source_sha256"]),
        ):
            digest = hashlib.sha256((HERE / fname).read_bytes()).hexdigest()
            self.assertEqual(digest, recorded)
            self.assertEqual(len(digest), 64)


class TestArmBSolg(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.arm_b = _load_strict(HERE / "ARM_B_RESULTS.json")

    def test_arm_b_aggregation_parity_and_coverage(self):
        cfg = self.arm_b["config"]
        self.assertEqual(cfg["ns"], [10, 20, 30])
        self.assertEqual(cfg["alpha_ratio"], 4.26)
        self.assertEqual(cfg["deltas"], [0.0, 0.05, 0.1, 0.2])
        self.assertEqual(cfg["sigmas"], [0.0, 0.01, 0.05])
        self.assertEqual(len(self.arm_b["raw_runs"]), 900)
        self.assertEqual(len(self.arm_b["raw_baselines"]), 70)
        re = solg_sim.aggregate(
            self.arm_b["raw_runs"],
            self.arm_b["raw_baselines"],
            tuple(cfg["ns"]),
            cfg["n_planted_per_n"],
            tuple(cfg["deltas"]),
            tuple(cfg["sigmas"]),
            cfg["max_steps"],
            self.arm_b["python_wall_total_s"],
            calib_path=None,
            ext_cells=(),
        )
        self.assertEqual(re["r5_unsat"], self.arm_b["r5_unsat"])
        self.assertEqual(re["r5_sign_flipped"], self.arm_b["r5_sign_flipped"])
        self.assertEqual(re["baselines"], self.arm_b["baselines"])
        self.assertEqual(re["baseline_solve_rate"], 1.0)

    def test_arm_b_r5_unsat_zero_false_sat_and_dpll_oracle(self):
        unsat_runs = [r for r in self.arm_b["raw_runs"] if r["kind"] == "unsat"]
        self.assertEqual(len(unsat_runs), 120)
        self.assertEqual(sum(1 for r in unsat_runs if r["false_sat"] or r["solved"]), 0)
        self.assertEqual(self.arm_b["r5_unsat"]["false_sat"], 0)
        self.assertEqual(self.arm_b["r5_unsat"]["false_sat_rate"], 0.0)
        b2 = self.arm_b["baselines"]["b2_dpll"]
        self.assertEqual(b2["unsat_confirmed_unsat"], 10)
        self.assertEqual(b2["unsat_total"], 10)
        for n_str in ("10", "20", "30"):
            self.assertEqual(b2[n_str]["sat_found"], 20)
            self.assertIs(b2[n_str]["all_verified"], True)

    def test_arm_b_r5_sign_flip_collapse_live_and_recorded(self):
        sf_runs = [r for r in self.arm_b["raw_runs"] if r["sign"] == -1.0]
        self.assertEqual(len(sf_runs), 60)
        self.assertEqual(sum(1 for r in sf_runs if r["solved"]), 0)
        self.assertEqual(self.arm_b["r5_sign_flipped"]["solve_rate"], 0.0)
        self.assertEqual(self.arm_b["r5_sign_flipped"]["reference_solve_rate_same_instances"], 1.0)
        # Live spot-check reproducing exact planted solve, sign-flip collapse, and UNSAT rejection
        cls_sat, plant = solg_sim.planted_instance(10, solg_sim.inst_seed("planted", 10, 0))
        self.assertTrue(solg_sim.verify(cls_sat, plant))
        res_ok = solg_sim._job(("planted", 10, 0, 0.0, 0.0, 5000, 1.0))
        res_flip = solg_sim._job(("planted", 10, 0, 0.0, 0.0, 5000, -1.0))
        self.assertTrue(res_ok["solved"])
        self.assertEqual(res_ok["final_unsat"], 0)
        self.assertFalse(res_flip["solved"])
        self.assertGreater(res_flip["final_unsat"], 0)
        cls_un = solg_sim.unsat_instance(10, solg_sim.inst_seed("unsat", 10, 0))
        sat_dpll, _, _, _ = solg_sim.dpll(cls_un, 10)
        self.assertFalse(sat_dpll)
        res_un = solg_sim.solg_run(cls_un, 10, solg_sim.inst_seed("unsat", 10, 0), 0.2, 0.05, max_steps=300)
        self.assertFalse(res_un["solved"])
        self.assertGreater(res_un["final_unsat"], 0)


class TestArmDFluidPhysarum(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.arm_d = _load_strict(HERE / "ARM_D_RESULTS.json")

    def test_arm_d_runtime_and_kill_gates_rederived(self):
        self.assertLess(self.arm_d["python_wall_total_s"], 15.0)
        recs = self.arm_d["records"]
        self.assertEqual(len(recs), 30)
        self.assertEqual(sum(1 for r in recs if r["connected"] is True), 30)
        for r in recs:
            for op in ("darcy_p2", "turbulent_p3", "physarum_p1plus"):
                self.assertLess(r["operators"][op]["conservation_residual"], fps.KG_D1_TOL)
            phys = r["operators"]["physarum_p1plus"]
            self.assertLessEqual(phys["rel_cost_gap_vs_dijkstra"], fps.KG_D2_TOL)
            self.assertLess(phys["suboptimal_flux_frac"], fps.KG_D3_FRAC)
            self.assertLess(phys["dead_edge_max_abs_q"], 1e-12)
            self.assertEqual(r["search"]["backpressure"]["dead_branch_evals_after_pruning"], 0)
            self.assertEqual(r["amortized"]["distance_mismatches"], 0)
        self.assertLess(self.arm_d["aggregate"]["amortized_backpressure_over_plain_median"], 0.85)

    def test_exact_Q_kirchhoff_conservation_and_dead_branch_zero_live(self):
        # Live exact rational check on small dead-end porous graph (zero float)
        g, _ = fps.maze_graph(18, 0.5, 0)
        dead, removed = fps.dead_edge_flags(g)
        self.assertGreater(sum(dead), 0)
        Gq = [Fraction(1, e[2]) for e in g.edges]
        q_exact, res_exact = fps.exact_flow_Q(g, Gq)
        self.assertEqual(res_exact, Fraction(0))
        for e, is_dead in enumerate(dead):
            if is_dead:
                self.assertEqual(q_exact[e], Fraction(0))
        # Also verify recorded exact_q checks across all 3 graphs
        self.assertEqual(len(self.arm_d["exact_q"]), 3)
        for row in self.arm_d["exact_q"]:
            self.assertIs(row["all_residuals_exactly_zero"], True)
            for key in ("darcy_p2", "turbulent_p3_at_converged_G", "physarum_at_converged_D"):
                self.assertEqual(row[key]["residual_exact"], "0")
                self.assertIs(row[key]["dead_edge_flux_exact_zero"], True)

    def test_p_sweep_convergence_and_regime_ordering(self):
        sweep = self.arm_d["p_sweep"]
        self.assertEqual(len(sweep), 18)
        for row in sweep:
            self.assertEqual(row["status"], "CONVERGED")
            self.assertLess(row["residual"], 1e-8)
        # On multi-bridge V=160 graph: suboptimal flux strictly increases with p; max load decreases
        v160 = {row["p"]: row for row in sweep if row["V"] == 160}
        ps = [1.0, 1.5, 2.0, 3.0, 4.0, 6.0]
        self.assertEqual(sorted(v160.keys()), ps)
        subs = [v160[p]["suboptimal_flux_frac"] for p in ps]
        loads = [v160[p]["max_edge_load"] for p in ps]
        for a, b in zip(subs, subs[1:]):
            self.assertLess(a, b)
        for a, b in zip(loads, loads[1:]):
            self.assertGreater(a, b)

    def test_r5_disconn_zero_flux_live_and_recorded(self):
        r5d = self.arm_d["r5"]["r5_disconn"]
        self.assertEqual(r5d["graphs"], 10)
        self.assertIs(r5d["all_infeasible"], True)
        self.assertEqual(r5d["hallucinated_paths"], 0)
        self.assertIs(r5d["path_hallucinated"], False)
        self.assertEqual(r5d["returned_flux_max_abs"], 0.0)
        self.assertIs(r5d["exact_Q_solver_rejected_singular"], True)
        # Live disconnected check across all operators + exact_flow_Q singular guard
        g, bridges = fps.maze_graph(80, 0.6, 0)
        gd = g.without_edges(set(bridges))
        self.assertFalse(fps.components_connect(gd, gd.s, gd.t))
        for op in ("darcy_p2", "turbulent_p3", "physarum_p1plus", "backpressure"):
            res = fps.solve_flow_checked(gd, operator=op)
            self.assertEqual(res["status"], "INFEASIBLE_DISCONNECTED")
            self.assertIs(res["feasible"], False)
            self.assertIs(res["path_hallucinated"], False)
            self.assertEqual(res["max_abs_flux"], 0.0)
        small, sb = fps.maze_graph(18, 0.4, 0)
        smalld = small.without_edges(set(sb))
        with self.assertRaises(ZeroDivisionError):
            fps.exact_flow_Q(smalld, [Fraction(1, e[2]) for e in smalld.edges])

    def test_r5_sign_flip_live_real_solvers(self):
        g, _ = fps.maze_graph(18, 0.4, 0)
        _, rem = fps.dead_edge_flags(g)
        core = [not r for r in rem]
        m = len(g.edges)
        neg_G = [-1.0] + [1.0 / e[2] for e in g.edges[1:]]
        zero_G = [0.0] + [1.0 / e[2] for e in g.edges[1:]]
        nan_G = [float("nan")] + [1.0 / e[2] for e in g.edges[1:]]
        neg_Gq = [Fraction(-1, 1)] + [Fraction(1, e[2]) for e in g.edges[1:]]
        g_neg_len = fps.Graph(g.n, [(u, v, -L if i == 0 else L) for i, (u, v, L) in enumerate(g.edges)], g.s, g.t)
        with self.assertRaises(ValueError):
            fps.solve_p2(g, active=core, G_override=neg_G)
        with self.assertRaises(ValueError):
            fps.solve_p2(g, active=core, G_override=zero_G)
        with self.assertRaises(ValueError):
            fps.solve_p2(g, active=core, G_override=nan_G)
        with self.assertRaises(ValueError):
            fps.irls_p(g, 3.0, core, eps=1e-6, G_init=neg_G)
        with self.assertRaises(ValueError):
            fps.physarum(g, core, D_init=[-1.0] + [1.0] * (m - 1))
        with self.assertRaises(ValueError):
            fps.physarum(g_neg_len, core)
        with self.assertRaises(ValueError):
            fps.exact_flow_Q(g, neg_Gq)

    def test_r5_gamma0_and_trap_corridor_acoustic_reflection(self):
        g0 = self.arm_d["r5"]["r5_gamma0"]
        self.assertGreater(g0["gamma_0"]["suboptimal_flux_frac"], 0.25)
        self.assertLess(g0["gamma_1"]["suboptimal_flux_frac"], 1e-6)
        trap = self.arm_d["r5"]["trap_corridor"]
        self.assertLess(trap["physarum_cost_gap"], 1e-12)
        self.assertLess(trap["physarum_trap_lobe_max_abs_q"], 1e-18)
        self.assertEqual(trap["search"]["backpressure"]["dead_branch_evals_after_pruning"], 0)
        ac = trap["acoustic_transient"]
        self.assertIs(ac["backpressure_shutoff_achieved"], True)
        self.assertGreater(ac["early_trap_to_route_flux_ratio"], 5.0)
        self.assertLess(ac["final_trap_to_route_flux_ratio"], 1e-6)
        self.assertGreater(ac["final_trap_entrance_pressure"], 0.9999)
        self.assertGreater(ac["final_trap_tip_pressure"], 0.9999)


if __name__ == "__main__":
    unittest.main(verbosity=2)
