"""Assertion-free, -O-safe R5 verification suite for Track S4 (AUDIT-100):
Nature-Inspired Deterministic & Collective Mechanics.

Pins every pure-Q primitive, exact Kirchhoff-Schur solver invariant, colony
governance bifurcation/switching threshold, integral-vs-proportional control
theorem, Hurwitz-Markov Three-Distance geometry, Pillar-4 full re-derivation,
and a hand-computed known-answer mini-graph test through compute_live_graph_measurements().
"""

import copy
from fractions import Fraction
import hashlib
import io
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import nature_mechanics_oracle as o
import nature_mechanics_audit as a


EXPECTED_LIVE_SHA = "5eec8c09a5ddb31a304ee4aec02daeb537a36fd6eec77f97aa2566218cf6256b"
EXPECTED_ST_SHA = "97a863418a2cf528371414b58911dec82a4c2dff38f7ab6a29cbf31c24abb637"


class TestPrimitivesAndLinearAlgebra(unittest.TestCase):
    def _assert_err(self, code, fn, *args, **kwargs):
        with self.assertRaises(o.NatureMechanicsError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_primitives_and_hygiene_guard(self):
        o.verify_no_floats({"k": [1, Fraction(1, 2), ("s", True, None)], "s": {1}, "fs": frozenset([2])})
        self._assert_err("FLOAT_FORBIDDEN", o.verify_no_floats, 0.5)
        self._assert_err("FLOAT_FORBIDDEN", o.verify_no_floats, 1 + 2j)
        self._assert_err("FLOAT_FORBIDDEN", o.verify_no_floats, {1.5: "a"})
        self._assert_err("FLOAT_FORBIDDEN", o.verify_no_floats, [1, (2.0,)])

        self.assertEqual(o.require_non_empty_str(" ~ok\u0080 ", "f"), "~ok\u0080")
        self._assert_err("INVALID_TYPE", o.require_non_empty_str, 5, "f")
        self._assert_err("CONTROL_CHAR", o.require_non_empty_str, "a\x1fb", "f")
        self._assert_err("CONTROL_CHAR", o.require_non_empty_str, "a\x7fb", "f")
        self._assert_err("CONTROL_CHAR", o.require_non_empty_str, "a\u200bb", "f")
        self._assert_err("EMPTY_STRING", o.require_non_empty_str, "   ", "f")

        self.assertIs(o.require_exact_bool(True, "b"), True)
        self.assertIs(o.require_exact_bool(False, "b"), False)
        self._assert_err("INVALID_BOOL", o.require_exact_bool, 1, "b")

        self.assertEqual(o.require_exact_int(5, "x", 5, 5), 5)
        self._assert_err("INVALID_INT", o.require_exact_int, True, "x")
        self._assert_err("RANGE_ERROR", o.require_exact_int, 4, "x", min_value=5)
        self._assert_err("RANGE_ERROR", o.require_exact_int, 6, "x", max_value=5)

        self.assertEqual(o.require_exact_fraction(3, "q", Fraction(3, 1), Fraction(3, 1)), Fraction(3, 1))
        self.assertEqual(o.require_exact_fraction([2, 4], "q"), Fraction(1, 2))
        self.assertEqual(o.require_exact_fraction(Fraction(1, 2), "q", Fraction(1, 2), Fraction(1, 2)), Fraction(1, 2))
        self._assert_err("INVALID_FRACTION", o.require_exact_fraction, False, "q")
        self._assert_err("INVALID_FRACTION", o.require_exact_fraction, "1/2", "q")
        self._assert_err("INVALID_FRACTION", o.require_exact_fraction, [1, 2, 3], "q")
        self._assert_err("RANGE_ERROR", o.require_exact_fraction, [1, 0], "q")
        self._assert_err("RANGE_ERROR", o.require_exact_fraction, Fraction(1, 3), "q", min_value=Fraction(1, 2))
        self._assert_err("RANGE_ERROR", o.require_exact_fraction, Fraction(2, 3), "q", max_value=Fraction(1, 2))

        self.assertEqual(o.frac_str(Fraction(4, 6)), "2/3")
        self.assertEqual(o.frac_pair(Fraction(4, 6)), [2, 3])
        self.assertEqual(o.format_exact_decimal(Fraction(3, 2), 0), "2")
        self.assertEqual(o.format_exact_decimal(Fraction(-3, 2), 0), "-2")
        self.assertEqual(o.format_exact_decimal(Fraction(-1, 3), 0), "0")
        self.assertEqual(o.format_exact_decimal(Fraction(1, 20), 1), "0.1")
        self.assertEqual(o.format_exact_decimal(Fraction(49, 1000), 1), "0.0")
        self.assertEqual(o.format_exact_decimal(Fraction(-1, 200), 2), "-0.01")
        self.assertEqual(o.format_exact_decimal(Fraction(-1, 10000), 2), "0.00")
        self.assertEqual(o.quantize_fraction_exact(Fraction(1, 20), 10, min_num=0), Fraction(1, 10))
        self.assertEqual(o.quantize_fraction_exact(Fraction(1, 100), 10, min_num=1), Fraction(1, 10))
        self.assertEqual(o.canonical_json_bytes({"b": 1, "a": 2}), b'{"a":2,"b":1}')
        self.assertEqual(o.canonical_sha256({"x": 1}), hashlib.sha256(b'{"x":1}').hexdigest())

        guard = o.enforce_law5_label_hygiene(["Seeley_Bifurcation", "Kirchhoff-Schur"])
        self.assertTrue(guard["label_filter_ok"])
        self.assertEqual(guard["guard_scope"], "label_filter_only_not_mathematical_proof")
        self._assert_err("INVALID_LABELS", o.enforce_law5_label_hygiene, [])
        self._assert_err("INVALID_LABELS", o.enforce_law5_label_hygiene, "abc")
        self._assert_err("EMPTY_STRING", o.enforce_law5_label_hygiene, ["---"])
        self._assert_err("DUPLICATE_LABEL", o.enforce_law5_label_hygiene, ["a-b", "A_B"])
        for bad in ("\uff4d\uff49\uff52\uff41\uff43\uff4c\uff45", "quantum_consciousness", "divine-code", "magical", "numerology", "telepathy"):
            self._assert_err("METAPHOR_FORBIDDEN", o.enforce_law5_label_hygiene, [bad])

    def test_exact_linear_algebra_kirchhoff_and_schur(self):
        # Multi-RHS solve with pivot swap and non-unit diagonal
        mat = [[0, 2], [3, 1]]
        sol = o.solve_linear_multi_exact(mat, [[4, 7], [2, 1]])
        self.assertEqual(sol[0], [Fraction(5, 3), Fraction(2, 1)])
        self.assertEqual(sol[1], [Fraction(0, 1), Fraction(1, 1)])
        self._assert_err("INVALID_MATRIX", o.solve_linear_multi_exact, [], [[1]])
        self._assert_err("INVALID_RHS", o.solve_linear_multi_exact, [[1]], [])
        self._assert_err("DIMENSION_MISMATCH", o.solve_linear_multi_exact, [[1, 0], [0, 1]], [[1]])
        self._assert_err("INVALID_MATRIX", o.solve_linear_multi_exact, [[1, 0], [1]], [[1, 1]])
        self._assert_err("SINGULAR_MATRIX", o.solve_linear_multi_exact, [[1, 2], [2, 4]], [[1, 2]])

        # Laplacian & Kirchhoff guards
        self._assert_err("INVALID_GRAPH", o.build_weighted_laplacian, 2, [], [])
        self._assert_err("LENGTH_MISMATCH", o.build_weighted_laplacian, 2, [(0, 1)], [1, 1])
        self._assert_err("LENGTH_MISMATCH", o.build_weighted_laplacian, 2, [(0, 1)], [1], lengths=[1, 1])
        self._assert_err("INVALID_EDGE", o.build_weighted_laplacian, 2, [(0,)], [1])
        self._assert_err("SELF_LOOP", o.build_weighted_laplacian, 2, [(0, 0)], [1])
        self._assert_err("NON_POSITIVE_WEIGHT", o.build_weighted_laplacian, 2, [(0, 1)], [0])
        self._assert_err("NON_POSITIVE_WEIGHT", o.build_weighted_laplacian, 2, [(0, 1)], [1], lengths=[0])

        self._assert_err("DIMENSION_MISMATCH", o.solve_kirchhoff_exact, 2, [(0, 1)], [1], [1])
        self._assert_err("FLUX_UNBALANCED", o.solve_kirchhoff_exact, 2, [(0, 1)], [1], [1, 0])
        # Disconnected 3-node graph -> singular reduced Laplacian!
        self._assert_err("SINGULAR_MATRIX", o.solve_kirchhoff_exact, 3, [(0, 1)], [1], [1, -1, 0])

        # Exact Kirchhoff residual mismatch guard (simulated by corrupting solve_linear_multi_exact)
        with mock.patch.object(o, "solve_linear_multi_exact", return_value=[[Fraction(99, 1)]]):
            self._assert_err("KIRCHHOFF_RESIDUAL", o.solve_kirchhoff_exact, 2, [(0, 1)], [1], [1, -1], ground=1)

        # Schur complement guards & no-internal-node passthrough
        lap2 = o.build_weighted_laplacian(2, [(0, 1)], [Fraction(3, 1)])
        self.assertEqual(o.schur_complement_exact(lap2, [0, 1]), lap2)
        self._assert_err("INVALID_MATRIX", o.schur_complement_exact, [[1]], [0, 1])
        self._assert_err("INVALID_TERMINALS", o.schur_complement_exact, lap2, [0])
        self._assert_err("DUPLICATE_TERMINAL", o.schur_complement_exact, lap2, [0, 0])


class TestPillars1To4AndControls(unittest.TestCase):
    def _assert_err(self, code, fn, *args, **kwargs):
        with self.assertRaises(o.NatureMechanicsError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_pillar1_colony_governance_and_must_fail_controls(self):
        p1 = o.audit_colony_governance_exact()
        self.assertTrue(p1["passed"])
        self.assertEqual(p1["n1a_seeley_cross_inhibition"]["sigma_crit_exact"], "1/8")
        self.assertEqual(p1["n1a_seeley_cross_inhibition"]["critical_fixed_point_residual_exact"], "0/1")
        self.assertEqual(p1["n1a_seeley_cross_inhibition"]["critical_antisym_eigenvalue_exact"], "0/1")

        # N1a parameter guards & boundary/must-fail controls
        self.assertTrue(o.evaluate_seeley_cross_inhibition_exact(sigma_lo=Fraction(0, 1), dt=Fraction(1, 2))["passed"])
        for bad_kw in (
            {"gamma": 0}, {"alpha": 0}, {"rho": Fraction(1, 5)}, {"dt": 0},
            {"dt": Fraction(3, 5)}, {"eps": 0}, {"sigma_lo": -1}, {"sigma_hi": 0},
        ):
            self._assert_err("INVALID_PARAMS", o.evaluate_seeley_cross_inhibition_exact, **bad_kw)
        # Must-fail: sigma_lo >= sigma_crit fails subcritical deadlock!
        self.assertFalse(o.evaluate_seeley_cross_inhibition_exact(sigma_lo=Fraction(1, 2))["passed"])
        # Must-fail: sigma_hi <= sigma_crit fails supercritical symmetry breaking!
        self.assertFalse(o.evaluate_seeley_cross_inhibition_exact(sigma_hi=Fraction(1, 16))["passed"])
        # Exercise simplex clamping branch (extreme eps/sigma)
        r_clamp = o.evaluate_seeley_cross_inhibition_exact(sigma_hi=Fraction(20, 1), eps=Fraction(1, 10), steps=10)
        self.assertIn("passed", r_clamp)

        # N1b parameter guards & must-fail controls
        for bad_kw in (
            {"k_base": 0}, {"c1_init": -1}, {"c2_init": -1}, {"q1": 0}, {"q2": Fraction(1, 1)},
            {"evap_rho": 0}, {"evap_rho": 1}, {"neg_lambda": 0}, {"n1_marker": 0},
        ):
            self._assert_err("INVALID_PARAMS", o.evaluate_ant_pheromone_switching_exact, **bad_kw)
        # Must-fail: no entrenched branch (c1_init=0) -> lock-in control fails to stay trapped!
        self.assertFalse(o.evaluate_ant_pheromone_switching_exact(c1_init=0)["passed"])
        # Must-fail: tiny neg_lambda on huge entrenched c1 -> fails to reroute in 5 steps!
        self.assertFalse(o.evaluate_ant_pheromone_switching_exact(c1_init=500, neg_lambda=Fraction(1, 1000), steps=5)["passed"])

        # N1c parameter guards & must-fail controls
        for bad_kw in (
            {"delta": 0}, {"alpha_cap": 0}, {"xi": 0}, {"phi": 0},
            {"theta_min": 0}, {"theta_max": Fraction(1, 5)},
        ):
            self._assert_err("INVALID_PARAMS", o.evaluate_response_threshold_load_balance_exact, **bad_kw)
        # Must-fail: delta > capacity -> stimulus unbounded!
        self.assertFalse(o.evaluate_response_threshold_load_balance_exact(delta=Fraction(2, 1))["passed"])
        # Must-fail: tight threshold clip prevents specialization growth!
        self.assertFalse(
            o.evaluate_response_threshold_load_balance_exact(theta_min=Fraction(19, 10), theta_max=Fraction(21, 10))["passed"]
        )
        # Must-fail: short horizon + tiny cap prevents overload control exceeding 5
        self.assertFalse(o.evaluate_response_threshold_load_balance_exact(alpha_cap=Fraction(1, 10), steps=5)["passed"])
        # Pillar 1 combined pass flips when any sub-pillar fails
        self.assertFalse(o.audit_colony_governance_exact(n1a_params={"sigma_hi": Fraction(1, 16)})["passed"])
        self.assertFalse(o.audit_colony_governance_exact(n1b_params={"c1_init": 0})["passed"])
        self.assertFalse(o.audit_colony_governance_exact(n1c_params={"delta": Fraction(2, 1)})["passed"])

    def test_pillar2_physarum_synthetic_and_live_metrics_conjuncts(self):
        # run_physarum_network_exact guards + Hill-2 mode
        d_hill = o.run_physarum_network_exact(2, [(0, 1)], [Fraction(1, 1)], [(0, 1)], steps=3, dt=Fraction(1, 1), hill=True)
        self.assertEqual(len(d_hill), 1)
        self._assert_err("INVALID_PARAMS", o.run_physarum_network_exact, 2, [(0, 1)], [1], [(0, 1)], dt=0)
        self._assert_err("INVALID_PARAMS", o.run_physarum_network_exact, 2, [(0, 1)], [1], [(0, 1)], dt=2)
        self._assert_err("INVALID_TERMINALS", o.run_physarum_network_exact, 2, [(0, 1)], [1], [])
        self._assert_err("INVALID_TERMINALS", o.run_physarum_network_exact, 2, [(0, 1)], [1], [(0,)])
        self._assert_err("INVALID_TERMINALS", o.run_physarum_network_exact, 2, [(0, 1)], [1], [(0, 0)])

        fx_lg = copy.deepcopy(a.STANDALONE_LIVE_GRAPH_FIXTURE["live_graph_metrics"])
        p2 = o.audit_physarum_kirchhoff_schur_exact(fx_lg)
        self.assertTrue(p2["passed"])
        self.assertEqual(p2["synthetic_benchmarks"]["parallel_reff_exact"], "3/2")
        self.assertEqual(p2["synthetic_benchmarks"]["wheatstone_schur_residual_exact"], "0/1")
        self.assertEqual(p2["live_graph"]["schur_max_residual_exact"], "0/1")

        # Reuse verified synthetic benchmark output for the ~25 live-graph validation & boundary probes (10x faster R5!)
        with mock.patch.object(o, "evaluate_synthetic_physarum_benchmarks_exact", return_value=p2["synthetic_benchmarks"]):
            # Validation guards
            self._assert_err("INVALID_METRICS", o.audit_physarum_kirchhoff_schur_exact, "bad")
            bad = copy.deepcopy(fx_lg); del bad["top_hub_id"]
            self._assert_err("INVALID_METRICS", o.audit_physarum_kirchhoff_schur_exact, bad)
            bad = copy.deepcopy(fx_lg); bad["reff_warp_bayt_intact"] = [0, 1]
            self._assert_err("RANGE_ERROR", o.audit_physarum_kirchhoff_schur_exact, bad)
            bad = copy.deepcopy(fx_lg); bad["reff_warp_bayt_after_direct_edge_cut"] = [0, 1]
            self._assert_err("RANGE_ERROR", o.audit_physarum_kirchhoff_schur_exact, bad)
            bad = copy.deepcopy(fx_lg); bad["aletheia_removal_residual_giant"] = 60; bad["aletheia_removal_components"] = 10
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, bad)
            # Exact boundary rem_gc + rem_comp - 1 == gc_n - 1 passes (kills > vs >=)!
            eq_rem = copy.deepcopy(fx_lg); eq_rem["aletheia_removal_residual_giant"] = 48; eq_rem["aletheia_removal_components"] = 20
            self.assertTrue(o.audit_physarum_kirchhoff_schur_exact(eq_rem)["passed"])
            bad = copy.deepcopy(fx_lg); bad["sched_ab_union_edges"] = 11
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, bad)

            # NAT100-BYPASS-01..04 exact graph-conservation guards + exact equality boundaries!
            # 1. Component pigeonhole overflow (gc_n + n_comp - 1 > tot_n) & single-component consistency
            b1 = copy.deepcopy(fx_lg); b1["connected_components"] = 8  # 68 + 7 = 75 > 74
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b1)
            b1_eq = copy.deepcopy(fx_lg); b1_eq["connected_components"] = 7  # 68 + 6 == 74 exact boundary passes!
            self.assertTrue(o.audit_physarum_kirchhoff_schur_exact(b1_eq)["passed"])
            b1_sc = copy.deepcopy(fx_lg); b1_sc["connected_components"] = 1  # gc_n=68 != tot_n=74
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b1_sc)
            b1_se = copy.deepcopy(fx_lg); b1_se["connected_components"] = 1; b1_se["total_nodes"] = 68  # gc_e=93 != und_e=94
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b1_se)

            # 2. Simple 2-core bounds (empty 0/0 on tree, impossible 0/50, 0/0 on cyclic graph, 2/1, 4/3, 4/7; valid triangle 3/3!)
            b2_ok0 = copy.deepcopy(fx_lg)
            b2_ok0.update({"giant_component_edges": 67, "two_core_nodes": 0, "two_core_edges": 0})
            self.assertTrue(o.audit_physarum_kirchhoff_schur_exact(b2_ok0)["passed"])
            b2_bad_cyc = copy.deepcopy(fx_lg); b2_bad_cyc["two_core_nodes"] = 0; b2_bad_cyc["two_core_edges"] = 0
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b2_bad_cyc)
            b2_bad0 = copy.deepcopy(fx_lg); b2_bad0["giant_component_edges"] = 67; b2_bad0["two_core_nodes"] = 0; b2_bad0["two_core_edges"] = 50
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b2_bad0)
            for bad_c2n, bad_c2e in ((2, 1), (4, 3), (4, 7)):
                b2 = copy.deepcopy(fx_lg); b2["two_core_nodes"] = bad_c2n; b2["two_core_edges"] = bad_c2e
                self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b2)
            b2_tri = copy.deepcopy(fx_lg); b2_tri["two_core_nodes"] = 3; b2_tri["two_core_edges"] = 3
            self.assertTrue(o.audit_physarum_kirchhoff_schur_exact(b2_tri)["passed"])

            # 3. Hub removal components <= top_hub_degree (exact equality 20==20 passes, 20>2 fails!)
            b3 = copy.deepcopy(fx_lg); b3["top_hub_degree"] = 2; b3["aletheia_removal_components"] = 20
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b3)
            b3_eq = copy.deepcopy(fx_lg); b3_eq["top_hub_degree"] = 20; b3_eq["aletheia_removal_components"] = 20
            self.assertTrue(o.audit_physarum_kirchhoff_schur_exact(b3_eq)["passed"])

            # 4. Simple undirected edges <= K_n (both und_e and gc_e; exact K_10 equality 45==45 passes!)
            b4 = copy.deepcopy(fx_lg)
            b4.update({
                "total_nodes": 10, "connected_components": 1, "giant_component_nodes": 10,
                "directed_edges": 100, "undirected_simple_edges_all": 46, "giant_component_edges": 46,
                "two_core_nodes": 10, "two_core_edges": 45, "top_hub_degree": 9,
                "schur_terminal_count": 3, "aletheia_removal_components": 2, "aletheia_removal_residual_giant": 8,
                "sched_a_active_edges": 3, "sched_b_active_edges": 9, "sched_ab_inter_edges": 2, "sched_ab_union_edges": 10,
            })
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b4)
            b4_eq = copy.deepcopy(b4); b4_eq["undirected_simple_edges_all"] = 45; b4_eq["giant_component_edges"] = 45
            self.assertTrue(o.audit_physarum_kirchhoff_schur_exact(b4_eq)["passed"])
            b4_gc = copy.deepcopy(fx_lg)
            b4_gc.update({
                "total_nodes": 12, "connected_components": 2, "giant_component_nodes": 10,
                "directed_edges": 100, "undirected_simple_edges_all": 50, "giant_component_edges": 46,
                "two_core_nodes": 10, "two_core_edges": 45, "top_hub_degree": 9,
                "schur_terminal_count": 3, "aletheia_removal_components": 2, "aletheia_removal_residual_giant": 8,
                "sched_a_active_edges": 3, "sched_b_active_edges": 9, "sched_ab_inter_edges": 2, "sched_ab_union_edges": 10,
            })
            self._assert_err("CONSERVATION_ERROR", o.audit_physarum_kirchhoff_schur_exact, b4_gc)

            # Pin EVERY live-graph conjunct individually!
            # 1. live_schur_exact_zero
            b = copy.deepcopy(fx_lg); b["schur_max_residual"] = [1, 1000]
            self.assertFalse(o.audit_physarum_kirchhoff_schur_exact(b)["passed"])
            # 2. edge_cut_increases_reff
            b = copy.deepcopy(fx_lg); b["reff_warp_bayt_after_direct_edge_cut"] = list(fx_lg["reff_warp_bayt_intact"])
            self.assertFalse(o.audit_physarum_kirchhoff_schur_exact(b)["passed"])
            # 3. hub_removal_fragments_yet_preserves_core (both rem_comp > 1 and residual_core_frac > 1/2!)
            b = copy.deepcopy(fx_lg); b["aletheia_removal_components"] = 1
            self.assertFalse(o.audit_physarum_kirchhoff_schur_exact(b)["passed"])
            b = copy.deepcopy(fx_lg); b["aletheia_removal_residual_giant"] = 33  # 33/67 < 1/2
            self.assertFalse(o.audit_physarum_kirchhoff_schur_exact(b)["passed"])
            # 4. source_pair_sensitivity_disclosed (jaccard < 1/2: 5/10 == 1/2 fails!)
            b = copy.deepcopy(fx_lg); b["sched_a_active_edges"] = 6; b["sched_b_active_edges"] = 9; b["sched_ab_inter_edges"] = 5; b["sched_ab_union_edges"] = 10
            self.assertFalse(o.audit_physarum_kirchhoff_schur_exact(b)["passed"])

    def test_pillar3_integral_control_and_phyllotaxis(self):
        p3 = o.audit_deterministic_optimality_exact()
        self.assertTrue(p3["passed"])
        self.assertEqual(p3["n3a_integral_vs_proportional_control"]["deadbeat_error_exact"], "0/1")
        self.assertEqual(p3["n3a_integral_vs_proportional_control"]["proportional_balance_residual_exact"], "0/1")
        self.assertEqual(p3["n3b_phyllotaxis_hurwitz_three_distance"]["per_angle_hurwitz_summary"]["golden_89_144"]["hurwitz_minimax_exact"], "11/24")

        # N3a parameter guards & saturation/out-of-band must-fail
        for bad_kw in (
            {"k_r": 0}, {"k_b": 0}, {"k_r": Fraction(1, 1), "k_b": Fraction(1, 1)},
            {"alpha_gain": 0}, {"dt_geom": 0}, {"step_u": 0}, {"kp_prop": 0},
            {"dt_geom": Fraction(4, 1)},  # dt*kb*ag == 2 -> fails < 2!
        ):
            self._assert_err("INVALID_PARAMS", o.evaluate_integral_vs_proportional_control_exact, **bad_kw)
        # Huge nominal disturbance clips A_t to 0 -> fails deadbeat & geometric contraction!
        self.assertFalse(o.evaluate_integral_vs_proportional_control_exact(step_u=Fraction(50, 1))["passed"])
        # Exercise a_init=1 clip-above-1 branch cleanly
        r_hi = o.evaluate_integral_vs_proportional_control_exact(a0=Fraction(1, 1), step_u=Fraction(1, 8))
        self.assertTrue(r_hi["passed"])
        # Pillar 3 flips when N3a or N3b fails independently
        self.assertFalse(o.audit_deterministic_optimality_exact(n3a_params={"step_u": Fraction(50, 1)})["passed"])
        with mock.patch.object(o, "evaluate_phyllotaxis_hurwitz_three_distance_exact", return_value={"passed": False}):
            self.assertFalse(o.audit_deterministic_optimality_exact()["passed"])

        # circular_gaps_exact guards
        self._assert_err("RANGE_ERROR", o.circular_gaps_exact, Fraction(0, 1), 5)
        self._assert_err("RANGE_ERROR", o.circular_gaps_exact, Fraction(1, 1), 5)
        self._assert_err("RANGE_ERROR", o.circular_gaps_exact, Fraction(1, 3), 1)
        self._assert_err("RANGE_ERROR", o.circular_gaps_exact, Fraction(1, 3), 501)

    def test_pillar4_certification_and_rederivation(self):
        cert = a.run_audit(live=False)
        self.assertTrue(cert["all_gates_passed"])
        self.assertEqual(cert["verdict"], "AUDITED_NATURE_MECHANICS_EXACT_OPERATORS")
        self.assertEqual(cert["mode"], "standalone_fixture_replay")
        self.assertIs(cert["live_graph_recounted"], False)
        self.assertEqual(cert["certificate_sha256"], EXPECTED_ST_SHA)
        body_no_sha = {k: v for k, v in cert.items() if k != "certificate_sha256"}
        self.assertEqual(cert["certificate_sha256"], o.canonical_sha256(body_no_sha))

        p1 = cert["pillar1_colony_governance"]
        p2 = cert["pillar2_physarum_kirchhoff_schur"]
        p3 = cert["pillar3_deterministic_optimality"]
        axes = dict(cert["five_axis_audit_checks"])
        pins = dict(cert["pinned_input_sha256"])

        # Honest REJECTED_GATE_FAILED when live_graph fails and axes honestly reflect it
        bad_lg = copy.deepcopy(a.STANDALONE_LIVE_GRAPH_FIXTURE["live_graph_metrics"])
        bad_lg["schur_max_residual"] = [1, 100]
        p2_fail = o.audit_physarum_kirchhoff_schur_exact(bad_lg)
        axes_fail = dict(axes, live_cross_pollination_schur_and_sensitivity=False)
        rej = o.certify_nature_mechanics_audit_exact(
            "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS,
            o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2_fail, p3, axes_fail,
        )
        self.assertFalse(rej["all_gates_passed"])
        self.assertEqual(rej["verdict"], "REJECTED_GATE_FAILED")

        # All Pillar 4 fail-closed error guards
        self._assert_err("INVALID_MODE", o.certify_nature_mechanics_audit_exact, "bad", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes)
        self._assert_err("MODE_MISMATCH", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", True, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes)
        self._assert_err("MISSING_PROVENANCE", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, {}, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes)
        for bp in ("/abs", "a\\b", "a/../b", "file:///x"):
            self._assert_err("UNSAFE_PIN_PATH", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, {bp: "a" * 64}, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes)
        self._assert_err("DUPLICATE_PIN_PATH", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, {"a": "a" * 64, " a ": "b" * 64}, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes)
        for bs in ("0" * 64, "A" * 64, "xyz", 123):
            self._assert_err("INVALID_SHA256", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, {"a": bs}, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes)
        self._assert_err("INVALID_PROVENANCE_IDS", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, ["NAT-N0-01"], p1, p2, p3, axes)
        self._assert_err("INVALID_AXES", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, {"x": True})
        self._assert_err("INVALID_PILLAR", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, "bad", p2, p3, axes)

        p1_t = copy.deepcopy(p1); p1_t["passed"] = False
        self._assert_err("PILLAR_CONTRADICTION", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1_t, p2, p3, axes)
        p2_miss = {"passed": True}
        self._assert_err("PILLAR_CONTRADICTION", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2_miss, p3, axes)
        p2_t = copy.deepcopy(p2); p2_t["passed"] = False
        self._assert_err("PILLAR_CONTRADICTION", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2_t, p3, axes)
        p3_t = copy.deepcopy(p3); p3_t["passed"] = False
        self._assert_err("PILLAR_CONTRADICTION", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3_t, axes)
        axes_t = dict(axes, integral_control_vs_proportional_droop=False)
        self._assert_err("AXIS_CONTRADICTION", o.certify_nature_mechanics_audit_exact, "standalone_fixture_replay", False, pins, a.OPERATOR_LABELS, o.EXPECTED_PRIMARY_SOURCE_IDS, p1, p2, p3, axes_t)


class TestLiveGraphKnownAnswerAndRunner(unittest.TestCase):
    def test_known_answer_mini_graph_live_path(self):
        """Hand-computed 7-node synthetic graph verifying compute_live_graph_measurements()
        from raw JSON on disk:
        - Giant component (6 nodes): 4-cycle H-A-B-C-H + diagonal A-C + pendant leaf L attached to H
          (edges: (H,A), (A,B), (B,C), (C,H), (A,C), (H,L) -> 6 edges; plus isolated singleton Z!)
        - Exact hand-computed topology:
          * total_nodes = 7, directed_edges = 6, undirected_simple_edges_all = 6
          * connected_components = 2 ([6, 1]), giant_component_nodes = 6, giant_component_edges = 6
          * 2-core = {H, A, B, C} -> 4 nodes, 5 edges (L stripped!)
          * top_hub_id = "H" (degree 3: A, C, L)
          * Removing H splits GC-{H} into 2 components: {A,B,C} (size 3) and {L} (size 1)!
          * Exact R_eff(A, C) on unit-conductance 4-cycle + diagonal (A-C direct = 1, A-H-C len 2 = 1/2, A-B-C len 2 = 1/2):
            Total parallel conductance between A and C = 1 + 1/2 + 1/2 = 2 -> R_eff_intact = 1/2!
          * Cutting direct edge (A, C) leaves A-H-C (1/2) || A-B-C (1/2) -> conductance = 1 -> R_eff_cut = 1/1!
          * Exact Schur complement on terminals [H, A, C] has max residual == 0/1!
        """
        mini_graph = {
            "nodes": [{"id": x} for x in ("H", "A", "B", "C", "L", "Z", "D")],
            "edges": [
                {"source": "H", "target": "A"},
                {"source": "A", "target": "B"},
                {"source": "B", "target": "C"},
                {"source": "C", "target": "H"},
                {"source": "A", "target": "C"},
                {"source": "H", "target": "L"},
                {"source": "B", "target": "D"},
            ],
        }
        # Note: L and D are pendant leaves (deg 1), Z is isolated singleton!
        # Giant component = {H, A, B, C, L, D} (6 nodes, 7 edges), 2-core = {H, A, B, C} (4 nodes, 5 edges)
        # Removing H leaves {A, B, C, D} (size 4) and {L} (size 1) -> 2 components, residual giant = 4!
        # R_eff(A, C) intact = 1/2 (pendant leaves L, D carry zero current!), cut (A, C) -> R_eff = 1/1!
        with tempfile.TemporaryDirectory() as td:
            gp = os.path.join(td, "mini_graph.json")
            cp = os.path.join(td, "mini_cat.json")
            with open(gp, "w", encoding="utf-8") as fh:
                json.dump(mini_graph, fh)
            with open(cp, "w", encoding="utf-8") as fh:
                json.dump({"ok": True}, fh)
            g_sha = a.sha256_file(gp)
            c_sha = a.sha256_file(cp)

            # Fail-closed file/hash/schema/terminal guards
            for fn_call, code in [
                (lambda: a.compute_live_graph_measurements(os.path.join(td, "missing.json")), "GRAPH_MISSING"),
                (lambda: a.compute_live_graph_measurements(gp, expected_graph_sha="0" * 64), "SHA256_MISMATCH"),
                (lambda: a.compute_live_graph_measurements(gp, catalog_path=os.path.join(td, "no.json"), expected_graph_sha=g_sha), "CATALOG_MISSING"),
                (lambda: a.compute_live_graph_measurements(gp, catalog_path=cp, expected_graph_sha=g_sha, expected_catalog_sha="0" * 64), "SHA256_MISMATCH"),
                (lambda: a.compute_live_graph_measurements(gp, expected_graph_sha=g_sha, flagship_terminals=("H", "MISSING")), "MISSING_TERMINAL"),
                (lambda: a.compute_live_graph_measurements(gp, expected_graph_sha=g_sha, flagship_terminals=("H", "A", "C"), edge_cut_pair=("H", "B")), "MISSING_CUT_EDGE"),
                (lambda: a.compute_live_graph_measurements(gp, expected_graph_sha=g_sha, flagship_terminals=("H", "A", "C"), edge_cut_pair=("A", "C"), hub_ablation_node="Z"), "MISSING_HUB"),
            ]:
                with self.assertRaises(o.NatureMechanicsError) as ctx:
                    fn_call()
                self.assertEqual(ctx.exception.code, code)

            bad_gp = os.path.join(td, "bad.json")
            with open(bad_gp, "w", encoding="utf-8") as fh:
                fh.write("{}")
            with self.assertRaises(o.NatureMechanicsError) as ctx:
                a.compute_live_graph_measurements(bad_gp, expected_graph_sha=a.sha256_file(bad_gp))
            self.assertEqual(ctx.exception.code, "INVALID_GRAPH_JSON")

            # Live known-answer recount!
            meas = a.compute_live_graph_measurements(
                gp,
                catalog_path=cp,
                expected_graph_sha=g_sha,
                expected_catalog_sha=c_sha,
                physarum_steps=8,
                physarum_denom=1000,
                flagship_terminals=("H", "A", "C"),
                schedule_a_names=(("H", "A"), ("H", "C")),
                schedule_b_names=(("A", "B"), ("B", "C")),
                hub_ablation_node="H",
                edge_cut_pair=("A", "C"),
            )
            lg = meas["live_graph_metrics"]
            self.assertEqual(lg["total_nodes"], 7)
            self.assertEqual(lg["directed_edges"], 7)
            self.assertEqual(lg["undirected_simple_edges_all"], 7)
            self.assertEqual(lg["connected_components"], 2)
            self.assertEqual(lg["giant_component_nodes"], 6)
            self.assertEqual(lg["giant_component_edges"], 7)
            self.assertEqual(lg["two_core_nodes"], 4)
            self.assertEqual(lg["two_core_edges"], 5)
            self.assertEqual(lg["top_hub_degree"], 3)
            self.assertEqual(lg["schur_max_residual"], [0, 1])
            self.assertEqual(lg["reff_warp_bayt_intact"], [1, 2])
            self.assertEqual(lg["reff_warp_bayt_after_direct_edge_cut"], [1, 1])
            self.assertEqual(lg["aletheia_removal_components"], 2)
            self.assertEqual(lg["aletheia_removal_residual_giant"], 4)

    def test_runner_live_dispatch_and_cli(self):
        self.assertTrue(a.default_graph_path().endswith("cross_pollination_graph.json"))
        self.assertTrue(a.default_catalog_path().endswith("nature_catalog.json"))

        # Live dispatch via mock verifies live_graph_recount SHA matches pinned live cert
        with mock.patch.object(a, "compute_live_graph_measurements", return_value=a.STANDALONE_LIVE_GRAPH_FIXTURE) as m_live:
            live_cert = a.run_audit(live=True)
            m_live.assert_called_once_with(a.default_graph_path(), catalog_path=a.default_catalog_path())
            self.assertEqual(live_cert["mode"], "live_graph_recount")
            self.assertIs(live_cert["live_graph_recounted"], True)
            self.assertEqual(live_cert["certificate_sha256"], EXPECTED_LIVE_SHA)

        # CLI --standalone + --output + rc=0 and rc=1 + --live
        with tempfile.TemporaryDirectory() as td:
            out_p = os.path.join(td, "cert.json")
            buf = io.StringIO()
            with mock.patch.object(sys, "stdout", buf):
                rc = a.main(["--standalone", "--output", out_p])
            self.assertEqual(rc, 0)
            with open(out_p, "r", encoding="utf-8") as fh:
                self.assertEqual(fh.read(), buf.getvalue())
            self.assertEqual(json.loads(buf.getvalue())["certificate_sha256"], EXPECTED_ST_SHA)

        with mock.patch.object(a, "run_audit", return_value={"all_gates_passed": False}), mock.patch.object(sys, "stdout", io.StringIO()):
            self.assertEqual(a.main(["--standalone"]), 1)

        with mock.patch.object(a, "run_audit", return_value={"all_gates_passed": True}) as m_ra, mock.patch.object(sys, "stdout", io.StringIO()):
            self.assertEqual(a.main(["--live"]), 0)
            m_ra.assert_called_once_with(live=True, graph_path=None, catalog_path=None)


def run_all():
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=0).run(suite)
    if not result.wasSuccessful():
        sys.exit(1)
    print("ALL_AUDIT100_NATURE_MECHANICS_TESTS_PASSED")


if __name__ == "__main__":
    run_all()
