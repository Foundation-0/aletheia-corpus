#!/usr/bin/env python3
"""Assertion-free R5 verification & adversarial mutation/tamper-refusal suite for Track S145."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Dict
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_s145_mediterranean_africa_operators as mod


class TestS145MediterraneanAfricaOperators(unittest.TestCase):
    cert: Dict[str, Any] = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.cert = mod.build_certificate()

    def test_01_ast_zero_floats_zero_math_zero_asserts(self) -> None:
        src = (HERE / "verify_s145_mediterranean_africa_operators.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail("Bare assert found in S145 verifier")
            if isinstance(node, ast.Constant) and type(node.value) is float:
                self.fail(f"Float literal found in S145 verifier: {node.value!r}")
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [a.name for a in node.names]
                if "math" in names or getattr(node, "module", None) == "math":
                    self.fail("math module imported in S145 pure-Z/Q verifier")

    def test_02_primitive_guards_primes_gcd_and_json_tree(self) -> None:
        self.assertEqual(mod.check_int(0, "z"), 0)
        self.assertEqual(mod.check_int(-mod.MAX_INT_ABS, "z"), -mod.MAX_INT_ABS)
        self.assertEqual(mod.check_int(mod.MAX_INT_ABS, "z"), mod.MAX_INT_ABS)
        for bad in (True, False, 1.0, "1", mod.MAX_INT_ABS + 1, -(mod.MAX_INT_ABS + 1)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.check_int(bad, "z")
            self.assertEqual(cm.exception.code, "BAD_INT")

        self.assertEqual(mod.check_pos_int(1, "p"), 1)
        self.assertEqual(mod.check_pos_int(mod.MAX_INT_ABS, "p"), mod.MAX_INT_ABS)
        for bad in (0, -1):
            with self.assertRaises(mod.S145Error) as cm:
                mod.check_pos_int(bad, "p")
            self.assertEqual(cm.exception.code, "BAD_POS_INT")
        for bad_t in (True, mod.MAX_INT_ABS + 1):
            with self.assertRaises(mod.S145Error) as cm:
                mod.check_pos_int(bad_t, "p")
            self.assertEqual(cm.exception.code, "BAD_INT")

        self.assertEqual(mod.check_frac(0, "f"), Fraction(0, 1))
        self.assertEqual(mod.check_frac(-mod.MAX_INT_ABS, "f"), Fraction(-mod.MAX_INT_ABS, 1))
        self.assertEqual(mod.check_frac(mod.MAX_INT_ABS, "f"), Fraction(mod.MAX_INT_ABS, 1))
        self.assertEqual(
            mod.check_frac(Fraction(-mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1), "f"),
            Fraction(-mod.MAX_INT_ABS, mod.MAX_INT_ABS - 1),
        )
        self.assertEqual(mod.check_pos_frac(Fraction(1, mod.MAX_INT_ABS), "f"), Fraction(1, mod.MAX_INT_ABS))
        for bad_f in (
            True,
            0.5,
            "1/2",
            mod.MAX_INT_ABS + 1,
            -(mod.MAX_INT_ABS + 1),
            Fraction(mod.MAX_INT_ABS + 1, 1),
            Fraction(-(mod.MAX_INT_ABS + 1), 1),
            Fraction(1, mod.MAX_INT_ABS + 1),
        ):
            with self.assertRaises(mod.S145Error) as cm:
                mod.check_frac(bad_f, "f")
            self.assertEqual(cm.exception.code, "BAD_FRAC")
        for bad_pf in (0, -1, Fraction(0, 1), Fraction(-1, 3)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.check_pos_frac(bad_pf, "f")
            self.assertEqual(cm.exception.code, "BAD_POS_FRAC")

        self.assertEqual(mod.int_gcd(-24, -18), 6)
        self.assertEqual(mod.int_gcd(0, 7), 7)
        self.assertEqual(mod.int_gcd(7, 0), 7)

        for non_p in (-3, 0, 1, 4, 9, 25, 49, 221):
            self.assertFalse(mod.is_prime_int(non_p))
        for pr in (2, 3, 5, 19, 53, 127, 223):
            self.assertTrue(mod.is_prime_int(pr))

        mod.validate_json_tree_no_floats({"a": [1, "s", True, False, None]}, max_depth=2)
        mod.validate_json_tree_no_floats(0, max_depth=0)
        with self.assertRaises(mod.S145Error) as cm:
            mod.validate_json_tree_no_floats([1], max_depth=0)
        self.assertEqual(cm.exception.code, "JSON_DEPTH")
        with self.assertRaises(mod.S145Error) as cm:
            mod.validate_json_tree_no_floats({"f": 0.5})
        self.assertEqual(cm.exception.code, "FLOAT_FORBIDDEN")
        with self.assertRaises(mod.S145Error) as cm:
            mod.validate_json_tree_no_floats({1: "x"})
        self.assertEqual(cm.exception.code, "BAD_KEY")
        with self.assertRaises(mod.S145Error) as cm:
            mod.validate_json_tree_no_floats({"t": (1, 2)})
        self.assertEqual(cm.exception.code, "BAD_JSON_TYPE")

    def test_03_e1_antikythera_gears_and_guards(self) -> None:
        e1 = self.cert["e1_antikythera_epicyclic_gears"]
        self.assertTrue(e1["passed"])
        self.assertEqual(e1["metonic_sidereal_ratio"], "254/19")
        self.assertEqual(e1["metonic_synodic_ratio"], "235/19")
        self.assertEqual(e1["callippic_76_over_4_years"], "19/1")
        self.assertEqual(e1["callippic_year_days"], "1461/4")
        self.assertEqual(e1["callippic_synodic_month_days"], "27759/940")
        self.assertEqual(e1["saros_223_over_19_ratio"], "223/19")
        self.assertEqual(e1["saros_draconic_242_over_223"], "242/223")
        self.assertEqual(e1["saros_anomalistic_239_over_223"], "239/223")
        self.assertEqual(e1["exeligmos_synodic_months"], 669)
        self.assertEqual(e1["apsidal_diophantine_beat_254x223_minus_239x235"], 477)
        self.assertEqual(e1["apsidal_turntable_gear_rate"], "477/4237")
        self.assertEqual(e1["pin_slot_anomalistic_rate"], "56165/4237")
        self.assertEqual(e1["ibn_al_shatir_lunar_dist_ratio"], "17/13")
        self.assertEqual(e1["ptolemy_lunar_dist_ratio"], "3915/2047")
        self.assertEqual(e1["antikythera_pin_slot_velocity_ratio"], "5/4")
        self.assertTrue(e1["prime_gear_factors_verified"])

        # Single-mesh boundary & zero-eccentricity boundary (ecc == 0 -> ratio 1/1)
        self.assertEqual(mod.gear_train_ratio([(10, 5)]), Fraction(2, 1))
        self.assertEqual(mod.pin_and_slot_velocity_ratio(Fraction(5, 1), Fraction(0, 1)), Fraction(1, 1))

        # Refusal guards for gear_train_ratio and pin_and_slot_velocity_ratio
        for bad_train in ({(2, 1): 1}, [], [{0: 2, 1: 1}], [(2,)], [(2, 3, 4)]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.gear_train_ratio(bad_train)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_GEAR_TRAIN")
        for bad_ecc in (Fraction(-1, 10), Fraction(9, 1), Fraction(10, 1)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.pin_and_slot_velocity_ratio(Fraction(9, 1), bad_ecc)
            self.assertEqual(cm.exception.code, "BAD_ECCENTRICITY")

    def test_04_e2_petra_roman_schur_hydraulics_and_guards(self) -> None:
        e2 = self.cert["e2_petra_roman_schur_hydraulics"]
        self.assertTrue(e2["passed"])
        self.assertEqual(e2["petra_siq_slope"], "1/25")
        self.assertEqual(e2["petra_total_drop_m"], "72/1")
        self.assertEqual(e2["petra_36_basin_max_segment_head_m"], "2/1")
        self.assertEqual(e2["petra_6stage_unvented_surge_coupling"], "1/3")
        self.assertEqual(e2["petra_6stage_vented_surge_coupling"], "64/1365")
        self.assertEqual(e2["pont_du_gard_grade"], "1/4000")
        self.assertEqual(e2["petra_to_pont_du_gard_slope_ratio"], "160/1")
        self.assertEqual(e2["pont_du_gard_3span_schur_conductance"], "1/1")
        self.assertEqual(e2["lyon_gier_head_m"], "123/1")
        self.assertEqual(e2["lyon_gier_9pipe_hoop_stress_ratio"], "1/3")
        self.assertEqual(e2["lyon_gier_conductance_9_pipes"], "9/1")
        self.assertEqual(e2["lyon_gier_retained_fraction_8_of_9"], "8/9")
        self.assertEqual(e2["lyon_gier_retained_fraction_7_of_9"], "7/9")
        self.assertEqual(e2["gier_full_laplacian_inertia"], [10, 0, 1])
        self.assertTrue(e2["haynsworth_inertia_additivity_verified"])
        self.assertEqual(e2["audit019_h8_witness_inertia"], [4, 4, 0])
        self.assertTrue(e2["gate5_psd_vs_indefinite_non_congruence_verified"])

        # Boundary tests: n_nodes == MAX_LAPLACIAN_NODES, v == 0, zero shunt (gs == 0), n == 2 schur
        lap2 = mod.build_grounded_conductance_laplacian_q(2, [(1, 0, Fraction(3, 1))])
        self.assertEqual(mod.schur_pushforward_q(lap2, (0,)), [[Fraction(0, 1)]])
        max_edges = [(k, k + 1, Fraction(1, 1)) for k in range(mod.MAX_LAPLACIAN_NODES - 1)]
        lap_max = mod.build_grounded_conductance_laplacian_q(
            mod.MAX_LAPLACIAN_NODES,
            max_edges,
            ((0, Fraction(0, 1)), (mod.MAX_LAPLACIAN_NODES - 1, Fraction(1, 1))),
        )
        self.assertEqual(len(lap_max), mod.MAX_LAPLACIAN_NODES)
        sol_swap = mod.exact_linear_solve_q(
            [[Fraction(0, 1), Fraction(2, 1)], [Fraction(3, 1), Fraction(1, 1)]],
            [[Fraction(4, 1)], [Fraction(5, 1)]],
        )
        self.assertEqual(sol_swap, [[Fraction(1, 1)], [Fraction(2, 1)]])
        # Max dim exact_linear_solve_q
        eye_max = [
            [Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(mod.MAX_LAPLACIAN_NODES)]
            for i in range(mod.MAX_LAPLACIAN_NODES)
        ]
        rhs_max = [[Fraction(1, 1)] for _ in range(mod.MAX_LAPLACIAN_NODES)]
        self.assertEqual(len(mod.exact_linear_solve_q(eye_max, rhs_max)), mod.MAX_LAPLACIAN_NODES)

        # Single boundary node len(boundary) == 1 and len(boundary) == n - 1
        lap3 = mod.build_grounded_conductance_laplacian_q(3, ((0, 1, Fraction(2, 1)), (1, 2, Fraction(2, 1))), ((2, Fraction(1, 1)),))
        s_one = mod.schur_pushforward_q(lap3, (0,))
        self.assertEqual(len(s_one), 1)
        s_two = mod.schur_pushforward_q(lap3, (0, 2))
        self.assertEqual(len(s_two), 2)

        # symmetric_inertia_q with leading zero diagonal followed by positive pivot & pure zero matrix
        self.assertEqual(
            mod.symmetric_inertia_q([[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(3, 1)]]),
            (1, 0, 1),
        )
        self.assertEqual(mod.symmetric_inertia_q([[Fraction(0, 1)]]), (0, 0, 1))
        # Non-diagonal symmetric matrix with negative pivot to test elimination + negative branch
        self.assertEqual(
            mod.symmetric_inertia_q([[Fraction(-2, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(-2, 1)]]),
            (0, 2, 0),
        )

        # Refusal guards on build_grounded_conductance_laplacian_q
        with self.assertRaises(mod.S145Error) as cm:
            mod.build_grounded_conductance_laplacian_q(mod.MAX_LAPLACIAN_NODES + 1, [(0, 1, 1)])
        self.assertEqual(cm.exception.code, "BAD_GRAPH")
        for bad_edges in ({0: (0, 1, 1)}, []):
            with self.assertRaises(mod.S145Error) as cm:
                mod.build_grounded_conductance_laplacian_q(2, bad_edges)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_GRAPH")
        with self.assertRaises(mod.S145Error) as cm:
            mod.build_grounded_conductance_laplacian_q(2, [(0, 1, 1)], shunts={(0, 1): 1})  # type: ignore[arg-type]
        self.assertEqual(cm.exception.code, "BAD_GRAPH")
        for bad_e in ("bad", (0, 1), (0, 1, 1, 2)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.build_grounded_conductance_laplacian_q(2, [bad_e])  # type: ignore[list-item]
            self.assertEqual(cm.exception.code, "BAD_EDGE")
        for u_b, v_b in ((-1, 0), (2, 0), (0, -1), (0, 2)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.build_grounded_conductance_laplacian_q(2, [(u_b, v_b, 1)])
            self.assertEqual(cm.exception.code, "BAD_NODE")
        with self.assertRaises(mod.S145Error) as cm:
            mod.build_grounded_conductance_laplacian_q(2, [(1, 1, 1)])
        self.assertEqual(cm.exception.code, "SELF_LOOP")
        for bad_s in ({0: 0, 1: Fraction(1, 1)}, (0,), (0, 1, 2), (0, Fraction(-1, 2))):
            with self.assertRaises(mod.S145Error) as cm:
                mod.build_grounded_conductance_laplacian_q(2, [(0, 1, 1)], shunts=[bad_s])  # type: ignore[list-item]
            self.assertEqual(cm.exception.code, "BAD_SHUNT")
        for bad_sn in (-1, 2):
            with self.assertRaises(mod.S145Error) as cm:
                mod.build_grounded_conductance_laplacian_q(2, [(0, 1, 1)], shunts=[(bad_sn, 1)])
            self.assertEqual(cm.exception.code, "BAD_NODE")

        # Refusal guards on exact_linear_solve_q, schur_pushforward_q, symmetric_inertia_q
        bad_lin = (
            ({0: [1]}, [[1]]),
            ([], []),
            ([[1] * (mod.MAX_LAPLACIAN_NODES + 1)] * (mod.MAX_LAPLACIAN_NODES + 1), [[1]] * (mod.MAX_LAPLACIAN_NODES + 1)),
            ([[1]], {0: [1]}),
            ([[1, 0], [0, 1]], [[1]]),
            ([[1]], [[]]),
            ([[1, 2]], [[1]]),
            ([[1, 0], [0, 1]], [[1, 2], [1]]),
        )
        for a_b, r_b in bad_lin:
            with self.assertRaises(mod.S145Error) as cm:
                mod.exact_linear_solve_q(a_b, r_b)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_MATRIX")
        with self.assertRaises(mod.S145Error) as cm:
            mod.exact_linear_solve_q([[0, 1], [0, 2]], [[1], [1]])
        self.assertEqual(cm.exception.code, "SINGULAR_INTERIOR")

        for bad_lap in ({0: [Fraction(2, 1), Fraction(-1, 1)], 1: [Fraction(-1, 1), Fraction(2, 1)]}, [[1]]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.schur_pushforward_q(bad_lap, [0])  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_MATRIX")
        for bad_bnd in ({0: 0}, [], [0, 1, 2], [-1], [3], [0, 0]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.schur_pushforward_q(lap3, bad_bnd)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_BOUNDARY")

        for bad_sym in ({0: [1]}, [], [{0: 1}], [[1, 2]]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.symmetric_inertia_q(bad_sym)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_MATRIX")
        with self.assertRaises(mod.S145Error) as cm:
            mod.symmetric_inertia_q([[1, 2], [3, 1]])
        self.assertEqual(cm.exception.code, "NOT_SYMMETRIC")
        with self.assertRaises(mod.S145Error) as cm:
            mod.symmetric_inertia_q([[0, 1], [1, 0]])
        self.assertEqual(cm.exception.code, "INDEFINITE_ZERO_DIAG")

        # BoolOp truth-table tests for haynsworth_ok and gate5_non_congruent in certify_e2_hydraulics_schur
        inertia_seq_haynsworth_2 = [(10, 0, 1), (9, 0, 0), (1, 1, 0), (4, 4, 0)]
        with mock.patch.object(mod, "symmetric_inertia_q", side_effect=inertia_seq_haynsworth_2):
            r_h2 = mod.certify_e2_hydraulics_schur()
            self.assertFalse(r_h2["haynsworth_inertia_additivity_verified"])
            self.assertFalse(r_h2["passed"])
        inertia_seq_haynsworth_3 = [(10, 0, 1), (9, 0, 0), (1, 0, 2), (4, 4, 0)]
        with mock.patch.object(mod, "symmetric_inertia_q", side_effect=inertia_seq_haynsworth_3):
            r_h3 = mod.certify_e2_hydraulics_schur()
            self.assertFalse(r_h3["haynsworth_inertia_additivity_verified"])
            self.assertFalse(r_h3["passed"])
        inertia_seq_gate5_1 = [(9, 1, 1), (8, 1, 0), (1, 0, 1), (4, 4, 0)]
        with mock.patch.object(mod, "symmetric_inertia_q", side_effect=inertia_seq_gate5_1):
            r_g1 = mod.certify_e2_hydraulics_schur()
            self.assertFalse(r_g1["gate5_psd_vs_indefinite_non_congruence_verified"])
            self.assertFalse(r_g1["passed"])
        inertia_seq_gate5_2 = [(10, 0, 1), (9, 0, 0), (1, 0, 1), (5, 3, 0)]
        with mock.patch.object(mod, "symmetric_inertia_q", side_effect=inertia_seq_gate5_2):
            r_g2 = mod.certify_e2_hydraulics_schur()
            self.assertFalse(r_g2["gate5_psd_vs_indefinite_non_congruence_verified"])
            self.assertFalse(r_g2["passed"])

    def test_05_e3_chokwe_sona_and_guards(self) -> None:
        e3 = self.cert["e3_chokwe_sona_mirror_curves"]
        self.assertTrue(e3["passed"])
        self.assertEqual(e3["grids_checked"], 576)
        self.assertEqual(e3["exact_gcd_loop_matches"], 576)
        self.assertEqual(e3["uniform_cycle_length_matches"], 576)
        self.assertTrue(e3["coprime_iff_monolinear"])
        self.assertEqual(e3["obstruction_2x2_unwalled_loops"], [8, 8])
        self.assertEqual(e3["obstruction_2x2_vertical_mirror_merged"], [16])
        self.assertEqual(e3["obstruction_2x3_unwalled_loops"], [24])
        self.assertEqual(e3["obstruction_2x3_vertical_mirror_split"], [12, 12])

        # Boundary tests on simulate_sona_mirror_curves (incl. upper mirror bounds on 3x3) & certify_e3_chokwe_sona
        r_max = mod.simulate_sona_mirror_curves(mod.MAX_SONA_DIM, mod.MAX_SONA_DIM)
        self.assertEqual(r_max["loop_count"], mod.MAX_SONA_DIM)
        r_3x3_mirrors = mod.simulate_sona_mirror_curves(
            3,
            3,
            vertical_mirrors=((2, 1), (4, 5)),
            horizontal_mirrors=((1, 2), (5, 4)),
        )
        self.assertEqual(r_3x3_mirrors["total_segments"], 36)
        r_small = mod.certify_e3_chokwe_sona(max_dim=3)
        self.assertTrue(r_small["passed"])
        self.assertEqual(r_small["grids_checked"], 9)

        # Dimension cap refusals (including mocked simulate_sona_mirror_curves to isolate certify_e3's own cap guard)
        with self.assertRaises(mod.S145Error) as cm:
            mod.simulate_sona_mirror_curves(mod.MAX_SONA_DIM + 1, 1)
        self.assertEqual(cm.exception.code, "SONA_DIM_CAP")
        with self.assertRaises(mod.S145Error) as cm:
            mod.simulate_sona_mirror_curves(1, mod.MAX_SONA_DIM + 1)
        self.assertEqual(cm.exception.code, "SONA_DIM_CAP")
        with mock.patch.object(
            mod,
            "simulate_sona_mirror_curves",
            return_value={"loop_count": 1, "cycle_lengths": [4], "total_segments": 4, "is_monolinear": True},
        ):
            with self.assertRaises(mod.S145Error) as cm:
                mod.certify_e3_chokwe_sona(max_dim=mod.MAX_SONA_DIM + 1)
            self.assertEqual(cm.exception.code, "SONA_DIM_CAP")

        # Mirror sequence & tight coordinate refusals on 3x3 (two_m=6, two_n=6)
        for bad_vm in ({(2, 1): 1}, [{0: 2, 1: 1}], [(2,)], [(2, 1, 0)]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.simulate_sona_mirror_curves(3, 3, vertical_mirrors=bad_vm)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_MIRRORS")
        for bad_hm in ({(1, 2): 1}, [{0: 1, 1: 2}], [(1,)], [(1, 2, 0)]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.simulate_sona_mirror_curves(3, 3, horizontal_mirrors=bad_hm)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_MIRRORS")

        for bad_vc in ((0, 1), (6, 1), (3, 1), (2, -1), (2, 7), (2, 2)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.simulate_sona_mirror_curves(3, 3, vertical_mirrors=[bad_vc])
            self.assertEqual(cm.exception.code, "BAD_MIRROR_COORD")
        for bad_hc in ((-1, 2), (7, 2), (2, 2), (1, 0), (1, 6), (1, 3)):
            with self.assertRaises(mod.S145Error) as cm:
                mod.simulate_sona_mirror_curves(3, 3, horizontal_mirrors=[bad_hc])
            self.assertEqual(cm.exception.code, "BAD_MIRROR_COORD")

        # BoolOp & failure branches in certify_e3_chokwe_sona via targeted monkeypatch
        orig_sim = mod.simulate_sona_mirror_curves

        def fake_bad_total(m: int, n: int, vertical_mirrors: Any = (), horizontal_mirrors: Any = ()) -> Dict[str, Any]:
            d = orig_sim(m, n, vertical_mirrors, horizontal_mirrors)
            if m == 1 and n == 1 and not vertical_mirrors and not horizontal_mirrors:
                d = dict(d, total_segments=3)
            return d

        with mock.patch.object(mod, "simulate_sona_mirror_curves", side_effect=fake_bad_total):
            bad_tot = mod.certify_e3_chokwe_sona(max_dim=3)
            self.assertEqual(bad_tot["exact_gcd_loop_matches"], 8)
            self.assertFalse(bad_tot["passed"])

        def fake_bad_loop_and_mono(m: int, n: int, vertical_mirrors: Any = (), horizontal_mirrors: Any = ()) -> Dict[str, Any]:
            d = orig_sim(m, n, vertical_mirrors, horizontal_mirrors)
            if m == 1 and n == 2 and not vertical_mirrors and not horizontal_mirrors:
                d = dict(d, loop_count=2, cycle_lengths=[3, 5], is_monolinear=False)
            return d

        with mock.patch.object(mod, "simulate_sona_mirror_curves", side_effect=fake_bad_loop_and_mono):
            bad_lm = mod.certify_e3_chokwe_sona(max_dim=3)
            self.assertEqual(bad_lm["exact_gcd_loop_matches"], 8)
            self.assertEqual(bad_lm["uniform_cycle_length_matches"], 8)
            self.assertFalse(bad_lm["coprime_iff_monolinear"])
            self.assertFalse(bad_lm["passed"])

    def test_06_e4_bamana_ifa_gf2_and_guards(self) -> None:
        e4 = self.cert["e4_bamana_ifa_gf2_parity"]
        self.assertTrue(e4["passed"])
        self.assertEqual(e4["bamana_seed_space_exhausted"], 65536)
        self.assertEqual(e4["bamana_odd_judge_count"], 0)
        self.assertEqual(e4["bamana_even_judge_figures"], [0, 3, 5, 6, 9, 10, 12, 15])
        self.assertEqual(e4["bamana_uniform_even_multiplicity"], 8192)
        self.assertEqual(e4["a16_boolean_polynomial_exact_matches"], 65536)
        self.assertEqual(e4["a16_linear_code_dimension_codewords"], 2048)
        self.assertEqual(e4["a16_minimum_hamming_distance"], 4)
        self.assertEqual(e4["a16_single_bit_sec_recovered"], 16)
        self.assertEqual(e4["a16_double_bit_ded_detected"], 120)
        self.assertEqual(e4["a16_three_bit_alias_obstruction_syndrome"], 1)
        self.assertEqual(e4["ifa_total_odu"], 256)
        self.assertEqual(e4["ifa_principal_oju_odu"], 16)
        self.assertEqual(e4["ifa_composite_amulu_odu"], 240)
        self.assertTrue(e4["fwht256_involution_and_character_homomorphism"])

        # Boundary tests on popcount_int, bamana_tableau_from_word16, a16_secded_syndrome5, fwht_inplace_z
        self.assertEqual(mod.popcount_int(0), 0)
        with self.assertRaises(mod.S145Error) as cm:
            mod.popcount_int(-1)
        self.assertEqual(cm.exception.code, "NEG_BITMASK")

        t0 = mod.bamana_tableau_from_word16(0)
        self.assertEqual(t0["judge"], 0)
        t_max = mod.bamana_tableau_from_word16(65535)
        self.assertEqual(t_max["judge"], 0)
        self.assertEqual(mod.a16_secded_syndrome5(0), 0)
        self.assertEqual(mod.a16_secded_syndrome5(65535), 0)
        for bad_w in (-1, 65536):
            with self.assertRaises(mod.S145Error) as cm:
                mod.bamana_tableau_from_word16(bad_w)
            self.assertEqual(cm.exception.code, "BAD_WORD16")
            with self.assertRaises(mod.S145Error) as cm:
                mod.a16_secded_syndrome5(bad_w)
            self.assertEqual(cm.exception.code, "BAD_WORD16")

        self.assertEqual(mod.fwht_inplace_z([1, 2]), [3, -1])
        for bad_fw in ({0: 1, 1: 2}, [], [1], [1, 2, 3]):
            with self.assertRaises(mod.S145Error) as cm:
                mod.fwht_inplace_z(bad_fw)  # type: ignore[arg-type]
            self.assertEqual(cm.exception.code, "BAD_FWHT")

        # BoolOp truth-table tests for a16_secded_syndrome5 / fwht_inplace_z inside certify_e4_bamana_ifa_gf2
        for mask_attr in ("A16_MASK_P0", "A16_MASK_S0", "A16_MASK_S1", "A16_MASK_S2", "A16_MASK_S3"):
            with mock.patch.object(mod, mask_attr, 0x0001):
                res_bad = mod.certify_e4_bamana_ifa_gf2()
                self.assertLess(res_bad["a16_boolean_polynomial_exact_matches"], 65536)
                self.assertFalse(res_bad["passed"])

        # Test wr_par != wl_par vs p0 BoolOp arm & SEC/DED/FWHT BoolOp arms
        with mock.patch.object(mod, "a16_secded_syndrome5", return_value=2):
            res_syn2 = mod.certify_e4_bamana_ifa_gf2()
            self.assertEqual(res_syn2["a16_single_bit_sec_recovered"], 0)
            self.assertEqual(res_syn2["a16_double_bit_ded_detected"], 120)
            self.assertFalse(res_syn2["passed"])
        with mock.patch.object(mod, "a16_secded_syndrome5", return_value=0):
            res_syn0 = mod.certify_e4_bamana_ifa_gf2()
            self.assertEqual(res_syn0["a16_double_bit_ded_detected"], 0)
            self.assertFalse(res_syn0["passed"])

        # FWHT: (involution=True, homomorphism=False) and (involution=False, homomorphism=True)
        with mock.patch.object(mod, "fwht_inplace_z", side_effect=[[2] * 256, [256 if i == 0xA5 else 0 for i in range(256)]]):
            res_fw1 = mod.certify_e4_bamana_ifa_gf2()
            self.assertFalse(res_fw1["fwht256_involution_and_character_homomorphism"])
            self.assertFalse(res_fw1["passed"])
        with mock.patch.object(mod, "fwht_inplace_z", side_effect=[[1] * 256, [0] * 256]):
            res_fw2 = mod.certify_e4_bamana_ifa_gf2()
            self.assertFalse(res_fw2["fwht256_involution_and_character_homomorphism"])
            self.assertFalse(res_fw2["passed"])

    def test_07_certificate_tamper_refusal_and_cli(self) -> None:
        cert = self.cert
        mod.validate_certificate_payload(cert)
        self.assertTrue(cert["all_passed"])
        self.assertEqual(len(cert["certificate_sha256"]), 64)

        with self.assertRaises(mod.S145Error) as cm:
            mod.validate_certificate_payload([])
        self.assertEqual(cm.exception.code, "BAD_CERT_TYPE")

        bad_keys = copy.deepcopy(cert)
        bad_keys["extra"] = 1
        with self.assertRaises(mod.S145Error) as cm:
            mod.validate_certificate_payload(bad_keys)
        self.assertEqual(cm.exception.code, "BAD_CERT_KEYS")

        for field, val, code in (
            ("schema", "wrong", "BAD_SCHEMA"),
            ("prereg_w18_sha256", "0" * 64, "BAD_PREREG"),
            ("prereg_w19_sha256", "0" * 64, "BAD_PREREG"),
            ("zero_floats", False, "BAD_ZERO_FLOATS"),
            ("all_passed", False, "GATES_NOT_ALL_PASSED"),
        ):
            t = copy.deepcopy(cert)
            t[field] = val
            with self.assertRaises(mod.S145Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, code)

        for gk in (
            "e1_antikythera_epicyclic_gears",
            "e2_petra_roman_schur_hydraulics",
            "e3_chokwe_sona_mirror_curves",
            "e4_bamana_ifa_gf2_parity",
        ):
            for bad_sub in ("not_dict", {"passed": False}):
                t = copy.deepcopy(cert)
                t[gk] = bad_sub
                with self.assertRaises(mod.S145Error) as cm:
                    mod.validate_certificate_payload(t)
                self.assertEqual(cm.exception.code, "GATE_FAILED")

        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["payload_sha256"] = bad_sha
            with self.assertRaises(mod.S145Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "PAYLOAD_SHA_MISMATCH")

        for bad_sha in (123, "0" * 64):
            t = copy.deepcopy(cert)
            t["certificate_sha256"] = bad_sha
            with self.assertRaises(mod.S145Error) as cm:
                mod.validate_certificate_payload(t)
            self.assertEqual(cm.exception.code, "CERT_SHA_MISMATCH")

        with mock.patch.object(mod, "certify_e1_antikythera_gears", return_value={"passed": False}):
            with self.assertRaises(mod.S145Error) as cm:
                mod.build_certificate()
            self.assertEqual(cm.exception.code, "GATES_NOT_ALL_PASSED")

        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "cert.json"
            buf = io.StringIO()
            with mock.patch("sys.stdout", buf):
                rc = mod.main(["--standalone"])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(buf.getvalue())["certificate_sha256"], cert["certificate_sha256"])

            buf_w = io.StringIO()
            with mock.patch("sys.stdout", buf_w):
                rc_w = mod.main(["--write", str(out_path)])
            self.assertEqual(rc_w, 0)
            self.assertEqual(json.loads(buf_w.getvalue())["status"], "WRITTEN")

            buf_c = io.StringIO()
            with mock.patch("sys.stdout", buf_c):
                rc_c = mod.main(["--check", str(out_path)])
            self.assertEqual(rc_c, 0)
            self.assertEqual(json.loads(buf_c.getvalue())["status"], "PASS")

            # Live recompute mismatch when build_certificate returns a different valid cert
            alt_cert = copy.deepcopy(cert)
            alt_cert["e1_antikythera_epicyclic_gears"]["exeligmos_synodic_months"] = 999
            alt_payload = {k: v for k, v in alt_cert.items() if k not in ("payload_sha256", "certificate_sha256")}
            alt_cert["payload_sha256"] = mod.hashlib.sha256(mod._canonical_json_bytes(alt_payload)).hexdigest()
            alt_body = {k: v for k, v in alt_cert.items() if k != "certificate_sha256"}
            alt_cert["certificate_sha256"] = mod.hashlib.sha256(mod._canonical_json_bytes(alt_body)).hexdigest()
            err_buf = io.StringIO()
            with mock.patch.object(mod, "build_certificate", return_value=alt_cert), mock.patch("sys.stderr", err_buf):
                rc_mis = mod.main(["--check", str(out_path)])
            self.assertEqual(rc_mis, 2)
            self.assertIn("LIVE_RECOMPUTE_MISMATCH", err_buf.getvalue())

            # Missing/corrupt file -> READ_OR_JSON_ERR -> exit code 2
            err_buf2 = io.StringIO()
            with mock.patch("sys.stderr", err_buf2):
                rc_missing = mod.main(["--check", str(Path(tmp) / "missing.json")])
            self.assertEqual(rc_missing, 2)
            self.assertIn("READ_OR_JSON_ERR", err_buf2.getvalue())

            # Subprocess -I check forwarding -W error when active
            extra_flags = ["-W", "error"] if "error" in sys.warnoptions else []
            proc = subprocess.run(
                [sys.executable, "-I", "-B", *extra_flags, str(HERE / "verify_s145_mediterranean_africa_operators.py"), "--check", str(out_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)


if __name__ == "__main__":
    unittest.main()
