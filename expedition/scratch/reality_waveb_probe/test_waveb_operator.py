#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib exact-Q unit test suite for verify_waveb_operator.py (R3)."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

PROBE_DIR = Path(__file__).resolve().parent
if str(PROBE_DIR) not in sys.path:
    sys.path.insert(0, str(PROBE_DIR))

import verify_waveb_operator as vwo  # noqa: E402


class TestWaveBOperatorExactQ(unittest.TestCase):
    def test_kirchhoff_conservation_and_duality(self) -> None:
        edges = [
            (0, 1, Fraction(2, 1)),
            (1, 2, Fraction(3, 1)),
            (0, 2, Fraction(7, 1)),
        ]
        demand = [Fraction(1, 1), Fraction(0, 1), Fraction(-1, 1)]
        cond = [Fraction(3, 1), Fraction(2, 1), Fraction(1, 1)]
        _, flows, imb = vwo.solve_kirchhoff_exact_q(3, edges, demand, cond)
        self.assertEqual(imb, Fraction(0, 1))
        self.assertEqual(flows[0], flows[1])
        self.assertEqual(flows[0] + flows[2], Fraction(1, 1))

        oracle = vwo.exact_transshipment_oracle_with_dual_q(3, edges, demand)
        self.assertEqual(oracle["opt_cost"], Fraction(5, 1))
        self.assertEqual(oracle["duality_gap"], Fraction(0, 1))

    def test_physarum_mu1_escapes_decoy_while_both_mu2_variants_lock_in(self) -> None:
        edges = [
            (0, 1, Fraction(2, 1)),
            (0, 1, Fraction(5, 1)),
        ]
        demand = [Fraction(1, 1), Fraction(-1, 1)]
        init_d = [Fraction(1, 1), Fraction(10, 1)]

        res_mu1 = vwo.physarum_solve_exact_q(
            2, edges, demand, init_d, Fraction(1, 2), 35, 1000000000, 1000, mu_exponent=1
        )
        self.assertLessEqual(res_mu1["l1_cost"] - Fraction(2, 1), Fraction(1, 1000))
        self.assertGreater(res_mu1["conductances"][0], res_mu1["conductances"][1])

        for norm_flag in (True, False):
            res_mu2 = vwo.physarum_solve_exact_q(
                2, edges, demand, init_d, Fraction(1, 2), 35, 1000000000, 1000, mu_exponent=2, normalize_mu2=norm_flag
            )
            self.assertGreater(res_mu2["l1_cost"], Fraction(4, 1))
            self.assertGreater(res_mu2["conductances"][1], res_mu2["conductances"][0])

    def test_murray_ramanujan_cube_identity_exact(self) -> None:
        flows = [Fraction(216, 1), Fraction(27, 1), Fraction(64, 1), Fraction(125, 1)]
        lengths = [Fraction(2, 1), Fraction(3, 1), Fraction(2, 1), Fraction(4, 1)]
        u_murray = [Fraction(36, 1), Fraction(9, 1), Fraction(16, 1), Fraction(25, 1)]
        target_vol = Fraction(231, 1)
        vwo.verify_matched_volume_q(lengths, u_murray, target_vol)
        u_unif = vwo.normalize_areas_to_volume_q(lengths, [Fraction(1, 1) for _ in flows], target_vol)
        e_mur = vwo.evaluate_murray_junction_q(flows[0], flows[1:], lengths, u_murray)
        e_uni = vwo.evaluate_murray_junction_q(flows[0], flows[1:], lengths, u_unif)
        self.assertLess(e_mur, e_uni)

    def test_ssh_rref_compatibility_topological_vs_trivial(self) -> None:
        r_odd, h_odd = vwo.build_ssh_compatibility_and_chiral_q(9, Fraction(1, 1), Fraction(3, 2))
        rk_r, ker_r = vwo.rref_nullspace_exact_q(r_odd)
        _, ker_h = vwo.rref_nullspace_exact_q(h_odd)
        self.assertEqual(rk_r, 4)
        self.assertEqual(len(ker_r), 1)
        self.assertEqual(len(ker_h), 1)
        psi = ker_h[0]
        for j in range(4):
            self.assertGreater(abs(psi[2 * j]), abs(psi[2 * (j + 1)]))

        r_triv, h_triv = vwo.build_ssh_compatibility_and_chiral_q(8, Fraction(3, 2), Fraction(1, 1))
        _, ker_rt = vwo.rref_nullspace_exact_q(r_triv)
        _, ker_ht = vwo.rref_nullspace_exact_q(h_triv)
        self.assertEqual(len(ker_rt), 0)
        self.assertEqual(len(ker_ht), 0)

    def test_r8_analytical_equilibrium_and_ectopic_sharpness_wall(self) -> None:
        u_star, ode_res = vwo.solve_r8_analytical_compartment_equilibrium_q(Fraction(3, 1), Fraction(1, 1))
        self.assertLessEqual(ode_res, Fraction(1, 10000000))
        u_half = list(u_star)
        u_half[2] = -Fraction(1, 2)
        u_half[3] = -Fraction(1, 2)
        for _ in range(120):
            u_half = vwo.step_bioelectric_ring_q(u_half, Fraction(1, 16), Fraction(3, 1), True, Fraction(1, 1))
        self.assertLessEqual(max(abs(u_half[i] - u_star[i]) for i in range(12)), Fraction(1, 25))

        u_ect = list(u_star)
        u_ect[2] = -Fraction(1, 1)
        u_ect[3] = -Fraction(1, 1)
        for _ in range(120):
            u_ect = vwo.step_bioelectric_ring_q(u_ect, Fraction(1, 16), Fraction(3, 1), True, Fraction(1, 1))
        self.assertGreaterEqual(max(abs(u_ect[i] - u_star[i]) for i in range(12)), Fraction(9, 5))

    def test_nonplanar_k33_rho_star_and_antagonistic_bcr(self) -> None:
        k33_edges = [(u, 3 + v, Fraction(1, 1)) for u in range(3) for v in range(3)]
        beta = [Fraction(3, 1)] + [Fraction(0, 1) for _ in range(8)]
        rho_star, cyc = vwo.compute_rho_star_exact_q(6, k33_edges, beta)
        self.assertEqual(rho_star, Fraction(3, 4))
        self.assertEqual(len(cyc), 4)

        af_spec0 = vwo.eval_antagonistic_bcr_q([1, 1, 1, 1, -1, -1, -1, -1])
        self.assertEqual(af_spec0, (Fraction(9, 1), Fraction(0, 1), Fraction(0, 1)))
        af_all_on = vwo.eval_antagonistic_bcr_q([1 for _ in range(8)])
        self.assertEqual(af_all_on, (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)))

    def test_signed_burgers_shock_flux_and_parser_negative_paths(self) -> None:
        u_shock = [Fraction(2 * x, 63) - Fraction(1, 1) for x in range(64)]
        pi_signed, pi_l1 = vwo.compute_reynolds_cet_flux_q(u_shock, 4)
        self.assertGreater(pi_signed, Fraction(0, 1))
        self.assertGreater(pi_l1, Fraction(0, 1))

        for bad_q in ("--1", "²/2", "+3/4", "1/0", "1/-2", ""):
            with self.assertRaises(vwo.ProbeError):
                vwo.q_from_str(bad_q)
        for bad_json in (b"\xff\xfe", b"{bad", b"[1, 2]\n", b'{"x": 1.25}\n'):
            with self.assertRaises(vwo.ProbeError):
                vwo.loads_strict_exact_json(bad_json)

    def test_dec_exactness_and_r5_controls(self) -> None:
        prereg = vwo.loads_strict_exact_json(vwo.read_bytes_safe_nofollow(vwo.PREREG_PATH))
        vwo.validate_prereg_structure(prereg)
        triggered = vwo.run_r5_negative_controls(prereg)
        self.assertEqual(triggered, prereg["required_r5_controls"])

        ast_counts = vwo.audit_source_ast([vwo.SCRIPT_PATH, vwo.TEST_PATH])
        self.assertIn("bad_imports", ast_counts)
        for val in ast_counts.values():
            self.assertEqual(val, 0)

    def test_r10_local_fdc_vs_global_oracle_and_matched_n6_controls(self) -> None:
        pools = [Fraction(14, 1), Fraction(10, 1), Fraction(10, 1)]
        spec0 = [1, 1, 1, 1, -1, -1, -1, -1]
        spec1 = [1, 1, -1, -1, 1, 1, -1, -1]
        spec2 = [1, 1, -1, -1, -1, -1, 1, 1]
        cands = [list(spec0) for _ in range(6)] + [list(spec1), list(spec2)]
        afs = [vwo.eval_antagonistic_bcr_q(c) for c in cands]

        pop_fdc = vwo.select_light_zone_fdc_depletion_q(cands, afs, pools, 6)
        pop_ora = vwo.select_nonconsumable_global_oracle_coverage_max_q(cands, afs, pools, 6)
        won_fdc, br_fdc, _ = vwo.evaluate_repertoire_breadth_q(pop_fdc)
        won_ora, br_ora, _ = vwo.evaluate_repertoire_breadth_q(pop_ora)
        self.assertTrue(won_fdc)
        self.assertTrue(won_ora)
        self.assertEqual(br_fdc, Fraction(9, 1))
        self.assertEqual(br_ora, Fraction(9, 1))

        sc_local = [sum((pools[m] * af[m] for m in range(3)), Fraction(0, 1)) for af in afs]
        ranked_local = sorted(range(len(cands)), key=lambda i: sc_local[i], reverse=True)
        pop_local = [list(cands[i]) for i in ranked_local[:6]]
        won_loc, br_loc, _ = vwo.evaluate_repertoire_breadth_q(pop_local)
        self.assertFalse(won_loc)
        self.assertEqual(br_loc, Fraction(0, 1))

        prereg = vwo.loads_strict_exact_json(vwo.read_bytes_safe_nofollow(vwo.PREREG_PATH))
        t8 = vwo.run_t8_r10_germinal_center_pareto_breadth(prereg)
        self.assertEqual(t8["population_size"], 6)
        self.assertEqual(t8["generations_per_arm"], 36)
        self.assertEqual(t8["min_generations_executed"], 36)
        self.assertEqual(t8["matched_eval_budget"], 648)
        self.assertEqual(t8["gc_fdc_consumable_win_rate_q"], "13/15")
        self.assertEqual(t8["noncons_global_oracle_coverage_max_win_rate_q"], "4/5")
        self.assertEqual(t8["dz1_single_mut_fdc_win_rate_q"], "0")
        self.assertEqual(t8["dz2_noncons_local_sum_win_rate_q"], "0")
        self.assertEqual(t8["dz2_noncons_local_max_win_rate_q"], "0")
        self.assertEqual(t8["es2_pop_n6_local_win_rate_q"], "0")
        self.assertEqual(t8["cocktail_full_36g_win_rate_q"], "0")
        self.assertGreater(vwo.q_from_str(t8["cocktail_full_36g_mean_breadth_q"]), Fraction(2, 1))

    def test_t4_disjoint_cycle_mass_trace_and_kill_gate_reachability(self) -> None:
        res = vwo.run_full_stage1_probe()
        pl = res["payload"]
        prereg = vwo.loads_strict_exact_json(vwo.read_bytes_safe_nofollow(vwo.PREREG_PATH))
        suites = pl["suites"]
        t4 = suites["T4_dec_burgers_curl"]
        self.assertEqual(t4["disjoint_cycle_mass_step0_q"], "9")
        self.assertEqual(t4["disjoint_cycle_mass_step1_q"], "7")
        self.assertGreater(vwo.q_from_str(t4["disjoint_cycle_mass_step16_q"]), Fraction(20, 1))

        bad_t4 = dict(t4)
        bad_t4["subcritical_lyapunov_lhs_le_rhs"] = False
        gates_bad4 = vwo.evaluate_kill_gates(
            prereg,
            suites["T1_physarum_mirror_lp"],
            suites["T2_murray_cubic_law"],
            suites["T3_katifori_loop_vs_tree"],
            bad_t4,
            suites["T5_al_kashi_galactic_bracket"],
            suites["T6_r8_morphogenesis_lesion"],
            suites["T7_r9_unitary_wave_ssh"],
            suites["T8_r10_germinal_center_breadth"],
            suites["T9_r11_onsager_cet_flux"],
            pl["r5_controls_triggered"],
            pl["ast_purity"],
        )
        self.assertFalse(gates_bad4["KG4_R12_DEC_BURGERS_HOLONOMY_BIFURCATION"])

        bad_t9 = dict(suites["T9_r11_onsager_cet_flux"])
        bad_t9["holder_5point_monotone_order"] = False
        gates_bad9 = vwo.evaluate_kill_gates(
            prereg,
            suites["T1_physarum_mirror_lp"],
            suites["T2_murray_cubic_law"],
            suites["T3_katifori_loop_vs_tree"],
            t4,
            suites["T5_al_kashi_galactic_bracket"],
            suites["T6_r8_morphogenesis_lesion"],
            suites["T7_r9_unitary_wave_ssh"],
            suites["T8_r10_germinal_center_breadth"],
            bad_t9,
            pl["r5_controls_triggered"],
            pl["ast_purity"],
        )
        self.assertFalse(gates_bad9["KG9_R11_SIGNED_BURGERS_AND_ONSAGER_FLUX"])

    def test_full_probe_determinism_and_seed_counts(self) -> None:
        r1 = vwo.run_full_stage1_probe()
        r2 = vwo.run_full_stage1_probe()
        self.assertTrue(r1["payload"]["overall_pass"])
        self.assertTrue(vwo.strict_json_eq(r1, r2))
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        for s_name, s_val in r1["payload"]["suites"].items():
            self.assertEqual(s_val["seed_count"], 15, msg=s_name)


if __name__ == "__main__":
    unittest.main()
