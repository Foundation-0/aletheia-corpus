#!/usr/bin/env python3
"""Unit tests for the pure-stdlib W7 exact oracle."""

from __future__ import annotations

import sys
import unittest
from fractions import Fraction
from pathlib import Path

MODULE_DIR = Path(__file__).resolve().parent
if str(MODULE_DIR) not in sys.path:
    sys.path.insert(0, str(MODULE_DIR))

import verify_w7_mla_spec as w7


class ExactSpeculativeDecodingTests(unittest.TestCase):
    def test_fixed_boundary_marginals_are_exactly_unbiased(self) -> None:
        cases = w7.fixed_spec_cases()
        self.assertEqual(6, len(cases))
        for case in cases:
            with self.subTest(case_id=case["case_id"]):
                result = w7.exact_spec_marginal(case["p"], case["q"])
                self.assertEqual(Fraction(0), result["max_abs_drift"])
                self.assertEqual(list(case["p"]), result["p_out"])
        by_id = {case["case_id"]: case for case in cases}
        self.assertEqual(Fraction(0), by_id["tok0_zero_prob"]["p"][0])
        self.assertEqual(Fraction(1, 4), by_id["tok0_zero_prob"]["q"][0])
        self.assertEqual(Fraction(9, 10), by_id["tok0_dominant"]["p"][0])
        self.assertEqual(Fraction(1, 1000), by_id["tok0_tiny"]["p"][0])
        self.assertEqual(2, by_id["eos_boundary_high_prob"]["eos_id"])

    def test_seeded_random_rational_suite_is_exactly_unbiased(self) -> None:
        cases = w7.seeded_random_spec_cases()
        self.assertEqual(25, len(cases))
        self.assertEqual({4, 16, 64}, {case["vocab_size"] for case in cases})
        for case in cases:
            with self.subTest(case_id=case["case_id"]):
                result = w7.exact_spec_marginal(case["p"], case["q"])
                self.assertEqual(Fraction(0), result["max_abs_drift"])

    def test_beta_one_branch_is_exact(self) -> None:
        distribution = [Fraction(1, 8) for _ in range(8)]
        result = w7.exact_spec_marginal(distribution, list(distribution))
        self.assertEqual(Fraction(1), result["beta"])
        self.assertEqual(Fraction(0), result["max_abs_drift"])

    def test_clamped_inverse_cdf_never_emits_zero_mass_tok0_on_grid(self) -> None:
        grid = w7.inverse_cdf_grid_probe()
        self.assertEqual(Fraction(0), grid["p0"])
        self.assertEqual(0, grid["clamped_tok0_count"])
        self.assertTrue(grid["clamped_never_emits_zero_probability_tok0"])
        self.assertGreater(grid["probe_count"], 0)

    def test_unclamped_fp_drift_cdf_emits_spurious_tok0(self) -> None:
        grid = w7.inverse_cdf_grid_probe()
        self.assertGreater(grid["unclamped_tok0_count"], 0)
        self.assertEqual(grid["open_interval_probe_count"], grid["unclamped_tok0_count"])
        self.assertTrue(grid["unclamped_zero_hits_are_open_interval"])
        p = [Fraction(0), Fraction(1, 2), Fraction(1, 2)]
        eps = Fraction(1, 64)
        u = Fraction(1) - eps + Fraction(1, 256)
        self.assertLess(u, Fraction(1))
        self.assertEqual(0, w7.inv_cdf_unclamped_fp_drift(p, u, eps))
        self.assertNotEqual(0, w7.inv_cdf_clamped(p, u))

    def test_seeded_monte_carlo_exact_squared_standard_error_gate(self) -> None:
        result = w7.monte_carlo_inverse_cdf()
        self.assertEqual(20000, result["trials"])
        self.assertEqual(20000, sum(result["counts"]))
        self.assertEqual(0, result["tok0_count"])
        self.assertTrue(result["all_within_5_standard_errors"])
        for row in result["per_token"]:
            with self.subTest(token=row["token"]):
                self.assertTrue(row["within_5_standard_errors_exact_squared_test"])

    def test_eos_trimmed_tracker_invariant_and_naive_failure(self) -> None:
        result = w7.simulate_eos_buffer_tracking()
        self.assertEqual(4, result["batch_size"])
        self.assertEqual(4, result["gamma"])
        self.assertEqual(16, result["step_invariant_checks"])
        self.assertEqual(0, result["trimmed_length_mismatch_count"])
        self.assertTrue(result["trimmed_tracker_pass"])
        self.assertEqual(result["strict_eos_events"], result["strict_eos_naive_event_mismatches"])
        self.assertGreater(result["strict_eos_events"], 0)
        self.assertEqual(1, result["category_counts"]["eos_at_position_0"])
        self.assertEqual(2, result["category_counts"]["eos_mid_window"])
        self.assertEqual(1, result["category_counts"]["eos_final_bonus_token"])
        self.assertGreater(result["category_counts"]["no_eos"], 0)
        self.assertEqual(result["final_completed_lengths_trimmed"], result["final_end_positions_trimmed"])

    def test_no_residual_resampling_control_is_biased(self) -> None:
        case = w7.fixed_spec_cases()[0]
        broken = w7.no_residual_broken_marginal(case["p"], case["q"])
        exact = w7.exact_spec_marginal(case["p"], case["q"])
        self.assertLess(broken["total_mass"], Fraction(1))
        self.assertGreater(broken["max_abs_drift"], Fraction(0))
        self.assertEqual(Fraction(0), exact["max_abs_drift"])


class ExactMLATests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = w7.evaluate_mla_experiment()

    def test_mla_rollback_has_zero_latent_and_attention_drift(self) -> None:
        result = self.result
        self.assertEqual(9, len(result["rollback_rows"]))
        self.assertTrue(result["all_latent_entries_zero_drift"])
        self.assertTrue(result["all_attention_outputs_zero_drift"])
        self.assertEqual(Fraction(0), result["max_latent_drift"])
        self.assertEqual(Fraction(0), result["max_attention_drift"])
        for row in result["rollback_rows"]:
            with self.subTest(rollback_units=row["rollback_units"]):
                self.assertEqual(Fraction(0), row["latent_max_abs_drift"])
                self.assertEqual(Fraction(0), row["attention_max_abs_drift"])

    def test_mla_prefix_cache_is_not_recomputed(self) -> None:
        self.assertTrue(self.result["prefix_object_and_value_parity"])
        self.assertTrue(self.result["prefix_projection_recomputation_count_total_zero"])
        for row in self.result["rollback_rows"]:
            with self.subTest(rollback_units=row["rollback_units"]):
                self.assertTrue(row["prefix_object_identity_parity"])
                self.assertTrue(row["prefix_value_parity"])
                self.assertEqual(0, row["prefix_projection_recomputation_count"])

    def test_split_attention_online_merge_is_exact(self) -> None:
        self.assertTrue(self.result["all_split_attention_merges_zero_drift"])
        self.assertEqual(Fraction(0), self.result["max_split_attention_drift"])
        for row in self.result["rollback_rows"]:
            with self.subTest(rollback_units=row["rollback_units"]):
                self.assertEqual(Fraction(0), row["split_merge_max_abs_drift"])

    def test_off_by_one_mla_rollback_is_detected(self) -> None:
        control = self.result["off_by_one_control"]
        self.assertTrue(control["expected_failure_detected"])
        self.assertGreater(control["minus_one_attention_max_abs_drift"], Fraction(0))
        self.assertGreater(control["plus_one_attention_max_abs_drift"], Fraction(0))
        self.assertEqual(Fraction(0), control["exact_max_abs_drift"])


class RecurrentObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = w7.evaluate_ssm_obstructions()

    def test_singular_gdn_projection_collides_distinct_states(self) -> None:
        for dim in (2, 4):
            witness = self.result["witness_a_gated_deltanet_singular_projection"][f"dim{dim}"]
            with self.subTest(dim=dim):
                self.assertTrue(witness["initial_states_distinct"])
                self.assertTrue(witness["difference_equals_key_outer_u"])
                self.assertEqual(Fraction(1), witness["beta"])
                self.assertEqual(Fraction(0), witness["one_step_state_diff"])
                self.assertEqual(Fraction(0), witness["gamma_step_state_diff"])
                self.assertTrue(witness["gamma_step_collision_exact"])

    def test_forget_gate_alpha_zero_collides_distinct_states(self) -> None:
        witness = self.result["witness_b_forget_gate_reset"]
        self.assertEqual(Fraction(0), witness["alpha"])
        self.assertTrue(witness["initial_states_distinct"])
        self.assertEqual(Fraction(0), witness["gamma_step_state_diff"])
        self.assertTrue(witness["gamma_step_collision_exact"])

    def test_fp64_decay_inversion_blows_up_but_exact_ring_is_zero_drift(self) -> None:
        witness = self.result["witness_c_fp64_decay_inversion"]
        self.assertEqual(12, witness["gamma"])
        self.assertEqual("4096000000000000", witness["alpha_inverse_power_exact_decimal"])
        self.assertGreater(float(witness["fp64_max_relative_error"]), 0.1)
        self.assertTrue(witness["fp64_catastrophic_drift_detected"])
        self.assertEqual(Fraction(0), witness["exact_ring_recovery"]["max_abs_drift"])
        self.assertEqual(Fraction(0), witness["exact_ring_recovery"]["resumed_max_abs_drift"])
        self.assertGreater(witness["exact_ring_recovery"]["evicted_raw_drift"], Fraction(0))
        self.assertGreater(witness["exact_ring_recovery"]["undersized_raw_drift"], Fraction(0))
        self.assertTrue(witness["exact_ring_recovery"]["adversarial_overwrite_detected"])
        self.assertTrue(witness["exact_ring_recovery"]["pass"])

    def test_ring_buffers_restore_every_step_on_all_witnesses(self) -> None:
        witnesses = [
            self.result["witness_a_gated_deltanet_singular_projection"]["dim2"],
            self.result["witness_a_gated_deltanet_singular_projection"]["dim4"],
            self.result["witness_b_forget_gate_reset"],
        ]
        for witness in witnesses:
            with self.subTest(dimension=witness.get("dimension", 2), alpha=witness["alpha"]):
                recovery = witness["ring_recovery"]
                self.assertTrue(recovery["pass"])
                self.assertEqual(witness["gamma"] + 1, recovery["ring_capacity"])
                self.assertEqual(recovery["prefix_steps"], recovery["wrap_overwrites"])
                self.assertEqual(Fraction(0), recovery["max_abs_drift"])
                self.assertEqual(Fraction(0), recovery["resumed_max_abs_drift"])
                self.assertEqual(Fraction(0), recovery["prev_slot_replay_max_abs_drift"])
                self.assertTrue(recovery["evicted_prefix_rejected"])
                self.assertGreater(recovery["evicted_raw_drift"], Fraction(0))
                self.assertTrue(recovery["undersized_gamma_ring_rejected"])
                self.assertGreater(recovery["undersized_raw_drift"], Fraction(0))
                self.assertTrue(recovery["adversarial_overwrite_detected"])
                self.assertEqual(witness["gamma"] + 1, len(recovery["rows"]))
                for row in recovery["rows"]:
                    self.assertEqual(Fraction(0), row["max_abs_drift"])
                    self.assertEqual(Fraction(0), row["resumed_max_abs_drift"])
                    self.assertEqual(Fraction(0), row["prev_slot_replay_drift"])

    def test_circular_ring_recovery_is_non_tautological_and_falsifiable(self) -> None:
        ring = w7.CircularCheckpointRing(4)
        for step in range(7):
            ring.write(step, [Fraction(step, 1)])
        self.assertEqual(3, ring.wrap_overwrites)
        self.assertFalse(ring.can_restore(0))
        self.assertTrue(ring.can_restore(3))
        self.assertTrue(ring.can_restore(6))
        with self.assertRaises(KeyError):
            ring.restore(2)

        def step_fn(_idx: int, state: list[Fraction]) -> list[Fraction]:
            return [state[0] + Fraction(1)]

        def wrong_ref(step: int) -> list[Fraction]:
            return [Fraction(step + 1)]

        broken = w7.evaluate_circular_ring_recovery([Fraction(0)], 3, 2, step_fn, wrong_ref)
        self.assertFalse(broken["pass"])
        self.assertGreater(broken["max_abs_drift"], Fraction(0))


class EKA1TradeoffTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = w7.eka1_tradeoff_table()

    def test_eka1_memory_formulas_and_zero_draft_kv_invariants(self) -> None:
        result = self.result
        self.assertEqual(6, result["layer_counts"]["mla"])
        self.assertEqual(23, result["layer_counts"]["mamba2_ssm"])
        self.assertEqual(640, result["mla_target_kv_bytes_per_token_per_layer"])
        self.assertEqual(262144, result["ssm_state_elements_per_layer"])
        self.assertEqual(524288, result["ssm_state_bytes_per_layer"])
        self.assertTrue(result["hybrid_ring_constant_in_sequence_length"])
        self.assertEqual(18, len(result["rows"]))
        for row in result["rows"]:
            with self.subTest(batch=row["batch_size"], length=row["sequence_length"], gamma=row["gamma"]):
                self.assertEqual(0, row["hybrid_zero_draft_kv_mla_plus_ssm_ring"]["mla_draft_kv_bytes"])
                self.assertEqual("OBSTRUCTED_INVALID", row["naive_zero_cache_ssm"]["status"])
                expected_ring = (row["gamma"] + 1) * 23 * 524288 * row["batch_size"]
                self.assertEqual(expected_ring, row["hybrid_zero_draft_kv_mla_plus_ssm_ring"]["ssm_ring_buffer_bytes"])
                expected_draft = 5120 * row["batch_size"] * row["sequence_length"]
                self.assertEqual(expected_draft, row["standalone_autoregressive_drafter"]["incremental_draft_memory_bytes"])

    def test_exact_speedup_formula_and_law4_kill_gate(self) -> None:
        rows = w7.speedup_rows_for_gamma(4)
        by_alpha = {row["alpha"]: row for row in rows}
        self.assertEqual(Fraction(1031, 625), by_alpha[Fraction(2, 5)]["tau_expected_tokens"])
        self.assertEqual(Fraction(1441, 625), by_alpha[Fraction(3, 5)]["tau_expected_tokens"])
        self.assertEqual(Fraction(131, 75), by_alpha[Fraction(3, 5)]["net_speedup"])
        self.assertTrue(by_alpha[Fraction(2, 5)]["law4_stage1_kill_gate"])
        self.assertTrue(by_alpha[Fraction(3, 5)]["law4_stage1_kill_gate"])
        self.assertFalse(by_alpha[Fraction(3, 5)]["raw_tau_below_threshold"])
        self.assertTrue(by_alpha[Fraction(3, 5)]["net_speedup_below_threshold"])
        self.assertTrue(self.result["law4_stage1_kill_gate_present"])


class R5AndDeterminismTests(unittest.TestCase):
    def test_all_six_r5_controls_detect_expected_failures_and_clean_pass(self) -> None:
        artifacts = w7.compute_oracle_artifacts()
        controls = artifacts["controls"]
        self.assertEqual(6, len(controls))
        expected_ids = [
            "R5_CTRL_1_UNCLAMPED_CDF_TOK0",
            "R5_CTRL_2_EOS_NAIVE_LENGTH_CRASH",
            "R5_CTRL_3_NO_RESIDUAL_RESAMPLING",
            "R5_CTRL_4_SINGULAR_GDN_ZERO_CACHE_COLLISION",
            "R5_CTRL_5_FP64_DECAY_INVERSION_BLOWUP",
            "R5_CTRL_6_OFF_BY_ONE_MLA_ROLLBACK",
        ]
        self.assertEqual(expected_ids, [control["control_id"] for control in controls])
        for control in controls:
            with self.subTest(control_id=control["control_id"]):
                self.assertTrue(control["expected_failure_detected"])
                self.assertTrue(control["clean_pass"])
                self.assertIn("metrics", control)

    def test_deterministic_result_payload_is_bit_identical(self) -> None:
        first = w7.run_all_checks()
        second = w7.run_all_checks()
        self.assertEqual(w7.canonical_bytes(first), w7.canonical_bytes(second))
        self.assertEqual(w7.exact_tree_sha256(first), w7.exact_tree_sha256(second))
        self.assertTrue(first["overall_pass"])
        self.assertTrue(all(first["gates"].values()))

    def test_json_results_schema_and_gates(self) -> None:
        results = w7.run_all_checks()
        self.assertEqual("w7_mla_spec_obstruction.pure_python_exact_oracle.v1", results["schema"])
        self.assertEqual(0, results["clean_room"]["third_party_imports"])
        self.assertEqual(0, results["clean_room"]["copied_lines_from_apple_dstreamer"])
        self.assertEqual(7, len(results["gates"]))
        self.assertTrue(results["overall_pass"])


if __name__ == "__main__":
    unittest.main()
