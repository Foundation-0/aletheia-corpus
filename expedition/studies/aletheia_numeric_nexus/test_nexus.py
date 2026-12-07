#!/usr/bin/env python3
"""Comprehensive R5 negative-control & mutation-killing test suite for oracle.py and nexus_miner.py.

Zero bare asserts, zero host paths, zero GPU, 3x -I -B deterministic.
"""

from fractions import Fraction
from pathlib import Path
import sys
import unittest

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import oracle
import nexus_miner


class TestExactQOracleR5AndBoundaries(unittest.TestCase):
    """Domain-valid R5 controls + exact boundary tests targeting 100% mutation kill on oracle.py."""

    def _assert_refuses(self, expected_code: str, fn) -> None:
        with self.assertRaises(oracle.NexusRefusalError) as ctx:
            fn()
        self.assertEqual(ctx.exception.code, expected_code)

    def test_strict_type_and_pow_boundaries(self) -> None:
        self.assertEqual(oracle.int_pow(3, 0), 1)
        self.assertEqual(oracle.int_pow(3, 4), 81)
        self.assertEqual(oracle.frac_pow(Fraction(2, 3), 0), Fraction(1, 1))
        self.assertEqual(oracle.frac_pow(Fraction(2, 3), 3), Fraction(8, 27))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.int_pow(True, 2))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.int_pow(2, False))
        self._assert_refuses("NEXUS_H1_NONPOS_EXPONENT", lambda: oracle.int_pow(2, -1))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.frac_pow(2, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_EXPONENT", lambda: oracle.frac_pow(Fraction(2, 3), -1))

    def test_h1_variational_boundaries_and_refusals(self) -> None:
        # Optimal and non-optimal witnesses across (p, q)
        opt = oracle.verify_h1_variational_pq(2, 2, 1, 16, 2, expected_optimal=True)
        self.assertTrue(opt["is_optimal"])
        self.assertTrue(opt["slack_nonneg"])
        self.assertTrue(opt["slack_zero"])
        self.assertEqual(opt["alpha_sigma"], "1/4")
        self.assertEqual(opt["beta_weight"], "-1/2")

        nonopt = oracle.verify_h1_variational_pq(2, 2, 1, 16, 3, expected_optimal=False)
        self.assertFalse(nonopt["is_optimal"])
        self.assertTrue(nonopt["slack_nonneg"])
        self.assertFalse(nonopt["slack_zero"])
        self.assertGreater(int(nonopt["slack_str"]), 0)

        self._assert_refuses("NEXUS_H1_OPT_MISMATCH", lambda: oracle.verify_h1_variational_pq(2, 2, 1, 16, 3, expected_optimal=True))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.verify_h1_variational_pq(2, 2, 1, 16, 2, expected_optimal=1))

        # Boundary: p=0, q=0, a=0, b=0, d=0, bools
        self._assert_refuses("NEXUS_H1_NONPOS_EXPONENT", lambda: oracle.verify_h1_variational_pq(0, 2, 1, 16, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_EXPONENT", lambda: oracle.verify_h1_variational_pq(2, 0, 1, 16, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_variational_pq(2, 2, 0, 16, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_variational_pq(2, 2, 1, 0, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_variational_pq(2, 2, 1, 16, 0))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.verify_h1_variational_pq(True, 2, 1, 16, 2))

    def test_h1_gauge_conservation_and_holder(self) -> None:
        g_ok = oracle.check_h1_gauge_conservation(Fraction(1, 4), Fraction(-1, 2))
        self.assertEqual(g_ok["invariant"], "1")
        self._assert_refuses(
            "NEXUS_H1_GAUGE_BROKEN",
            lambda: oracle.check_h1_gauge_conservation(Fraction(1, 4), Fraction(0, 1)),
        )
        self._assert_refuses(
            "NEXUS_STRICT_TYPE_REJECTED",
            lambda: oracle.check_h1_gauge_conservation(1, Fraction(-1, 2)),
        )

        h_uni = oracle.verify_h1_multichannel_holder([(1, 3), (4, 3)], 2, 2, require_attained=True)
        self.assertTrue(h_uni["uniform"])
        self.assertTrue(h_uni["slack_nonneg"])
        self.assertTrue(h_uni["slack_zero"])
        self.assertFalse(h_uni["ratio_num_gt_den"])

        h_non = oracle.verify_h1_multichannel_holder([(1, 2), (4, 5)], 1, 2)
        self.assertFalse(h_non["uniform"])
        self.assertTrue(h_non["slack_nonneg"])
        self.assertFalse(h_non["slack_zero"])
        self.assertTrue(h_non["ratio_num_gt_den"])

        self._assert_refuses("NEXUS_H1_HOLDER_VIOLATION", lambda: oracle.verify_h1_multichannel_holder([(1, 2), (4, 5)], 1, 2, require_attained=True))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.verify_h1_multichannel_holder([(1, 3)], 2, 2, require_attained=1))

        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_multichannel_holder([], 2, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_multichannel_holder(((1, 2),), 2, 2))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.verify_h1_multichannel_holder([[1, 2]], 2, 2))
        self._assert_refuses("NEXUS_STRICT_TYPE_REJECTED", lambda: oracle.verify_h1_multichannel_holder([(1, 2, 3)], 2, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_multichannel_holder([(0, 2)], 2, 2))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.verify_h1_multichannel_holder([(1, 0)], 2, 2))

        extra = oracle.verify_h1_bayt_proportionals_and_power_obstructions()
        self.assertTrue(extra["hm_am_gm_verified"])
        self.assertTrue(extra["sqrt2_obstructed_1_to_64"])
        self.assertTrue(extra["fourth_root2_obstructed_1_to_64"])
        self.assertTrue(extra["asymmetric_p1_q2_opt_lt_s14"])
        self.assertTrue(extra["asymmetric_p2_q1_opt_lt_s14"])
        self.assertTrue(extra["symmetric_p2_q2_opt_lt_s12"])

    def test_h2_paradox_and_coherent_emergence_refusals(self) -> None:
        # Paradox triggered: signal grows 10->11 (+10%), bulk grows 10->15 (+50%)
        p_yes = oracle.check_h2_signal_fraction_paradox(
            Fraction(10, 1), Fraction(10, 1), Fraction(11, 1), Fraction(15, 1)
        )
        self.assertTrue(p_yes["signal_grew"])
        self.assertTrue(p_yes["paradox_triggered"])
        self.assertTrue(p_yes["cross_iff_matches"])

        # Condensing (no paradox): signal grows 10->15, bulk shrinks 10->9
        p_no = oracle.check_h2_signal_fraction_paradox(
            Fraction(10, 1), Fraction(10, 1), Fraction(15, 1), Fraction(9, 1)
        )
        self.assertTrue(p_no["signal_grew"])
        self.assertFalse(p_no["paradox_triggered"])
        self.assertTrue(p_no["cross_iff_matches"])

        # Boundary: equal signal energy e_sig1 == e_sig0 must refuse
        self._assert_refuses(
            "NEXUS_H2_PARADOX_MISSING_GROWTH",
            lambda: oracle.check_h2_signal_fraction_paradox(
                Fraction(10, 1), Fraction(10, 1), Fraction(10, 1), Fraction(15, 1)
            ),
        )
        self._assert_refuses(
            "NEXUS_H2_NONPOS_ENERGY",
            lambda: oracle.check_h2_signal_fraction_paradox(
                Fraction(0, 1), Fraction(10, 1), Fraction(11, 1), Fraction(15, 1)
            ),
        )
        self._assert_refuses(
            "NEXUS_H2_NONPOS_ENERGY",
            lambda: oracle.check_h2_signal_fraction_paradox(
                Fraction(10, 1), Fraction(0, 1), Fraction(11, 1), Fraction(15, 1)
            ),
        )

        # Coherent emergence accept on exact boundary (es1 == es0, align == align_min, ent == ent_min)
        ok = oracle.check_h2_coherent_emergence(
            Fraction(10, 1), Fraction(10, 1), Fraction(51, 10), Fraction(1, 1), Fraction(5, 1),
            Fraction(7, 10), Fraction(7, 10), Fraction(617, 1000), Fraction(618, 1000),
            Fraction(5, 100), Fraction(5, 100),
        )
        self.assertEqual(ok["status"], "BENIGN_COHERENT_EMERGENCE")
        self.assertTrue(ok["stage_b_scale_invariant"])

        # Each of the 5 emergence refusal clauses tested at exact boundary
        self._assert_refuses(
            "NEXUS_H2_NONPOS_ENERGY",
            lambda: oracle.check_h2_coherent_emergence(
                Fraction(10, 1), Fraction(9, 1), Fraction(10, 1), Fraction(1, 1), Fraction(5, 1),
                Fraction(9, 10), Fraction(7, 10), Fraction(4, 10), Fraction(618, 1000),
                Fraction(2, 10), Fraction(5, 100),
            ),
        )
        self._assert_refuses(
            "NEXUS_H2_NONPOS_ENERGY",
            lambda: oracle.check_h2_coherent_emergence(
                Fraction(10, 1), Fraction(10, 1), Fraction(5, 1), Fraction(1, 1), Fraction(5, 1),
                Fraction(9, 10), Fraction(7, 10), Fraction(4, 10), Fraction(618, 1000),
                Fraction(2, 10), Fraction(5, 100),
            ),
        )
        self._assert_refuses(
            "NEXUS_H2_UNALIGNED_REJECTED",
            lambda: oracle.check_h2_coherent_emergence(
                Fraction(10, 1), Fraction(11, 1), Fraction(10, 1), Fraction(1, 1), Fraction(5, 1),
                Fraction(69, 100), Fraction(7, 10), Fraction(4, 10), Fraction(618, 1000),
                Fraction(2, 10), Fraction(5, 100),
            ),
        )
        self._assert_refuses(
            "NEXUS_H2_RICCATI_EXPANSION",
            lambda: oracle.check_h2_coherent_emergence(
                Fraction(10, 1), Fraction(11, 1), Fraction(10, 1), Fraction(1, 1), Fraction(5, 1),
                Fraction(9, 10), Fraction(7, 10), Fraction(618, 1000), Fraction(618, 1000),
                Fraction(2, 10), Fraction(5, 100),
            ),
        )
        self._assert_refuses(
            "NEXUS_H2_ENTROPY_COLLAPSE",
            lambda: oracle.check_h2_coherent_emergence(
                Fraction(10, 1), Fraction(11, 1), Fraction(10, 1), Fraction(1, 1), Fraction(5, 1),
                Fraction(9, 10), Fraction(7, 10), Fraction(4, 10), Fraction(618, 1000),
                Fraction(49, 1000), Fraction(5, 100),
            ),
        )

        g31 = oracle.verify_h2_gemma31b_exact_layers()
        self.assertEqual(g31["layers_accepted"], 5)
        self.assertEqual(g31["paradox_layers"], 4)
        self.assertEqual(g31["condensing_layers"], 1)
        self.assertTrue(g31["golden_bracket_valid"])
        self.assertTrue(g31["cross_shard_agg_zero_and_schatten2_pos"])

    def test_h3_thue_morse_and_bf16_boundaries(self) -> None:
        self.assertEqual(oracle.popcount(0), 0)
        self.assertEqual(oracle.popcount(7), 3)
        self._assert_refuses("NEXUS_H3_INVALID_ORDER", lambda: oracle.popcount(-1))
        self._assert_refuses("NEXUS_H3_INVALID_ORDER", lambda: oracle.tm_sum_recursive(-1, lambda t: t, 0))
        self._assert_refuses("NEXUS_H3_INVALID_ORDER", lambda: oracle.tm_sum_explicit(-1, lambda t: t, 0))
        self.assertEqual(oracle.tm_sum_recursive(0, lambda t: t * t, 5), 25)
        self.assertEqual(oracle.tm_sum_explicit(0, lambda t: t * t, 5), 25)

        r2 = oracle.verify_h3_thue_morse_order_k(2, -3)
        self.assertEqual(r2["exact_degree_k_residual"], 4)
        self.assertTrue(r2["recursive_eq_explicit"])
        self.assertTrue(r2["palindromic"])
        r3 = oracle.verify_h3_thue_morse_order_k(3, 5)
        self.assertEqual(r3["exact_degree_k_residual"], -48)
        self.assertTrue(r3["recursive_eq_explicit"])
        self.assertFalse(r3["palindromic"])

        # Refusals: k=0, wrong override length/type, ABAB fails deg1, negated fails boundary, asymmetric fails palindrome
        self._assert_refuses("NEXUS_H3_INVALID_ORDER", lambda: oracle.verify_h3_thue_morse_order_k(0, 0))
        self._assert_refuses("NEXUS_H3_INVALID_ORDER", lambda: oracle.verify_h3_thue_morse_order_k(2, 0, signs_override=[1, -1]))
        self._assert_refuses("NEXUS_H3_INVALID_ORDER", lambda: oracle.verify_h3_thue_morse_order_k(2, 0, signs_override=(1, -1, -1, 1)))
        self._assert_refuses("NEXUS_H3_NONZERO_CANCEL", lambda: oracle.verify_h3_thue_morse_order_k(2, 0, signs_override=[1, -1, 1, -1]))
        self._assert_refuses("NEXUS_H3_BOUNDARY_MISMATCH", lambda: oracle.verify_h3_thue_morse_order_k(2, 0, signs_override=[-1, 1, 1, -1]))
        # Non-palindromic weight vector of len 4 cancelling deg 0, 1 and hitting +4 on deg 2:
        # s = [2, -3, 0, 1] -> sum=0, sum i*s_i = 0-3+0+3=0, sum i^2*s_i = 0-3+0+9=6 (nope);
        # solve s0+s1+s2+s3=0, s1+2s2+3s3=0, s1+4s2+9s3=4 -> s2 = 2 - 3*s3, s1 = 3*s3 - 4, s0 = 2 - s3.
        # Set s3 = 2 -> s = [0, 2, -4, 2]: sum=0, lin=2-8+6=0, quad=2-16+18=4, NOT palindromic (0 != 2)!
        self._assert_refuses("NEXUS_H3_PALINDROME_BROKEN", lambda: oracle.verify_h3_thue_morse_order_k(2, 0, signs_override=[0, 2, -4, 2]))

        # BF16 rounding branches: outside [256, 512), even inside, odd tie-to-even down (257->256), odd tie-to-even up (259->260)
        self.assertEqual(oracle.bf16_add_scale256(100, 1), 101)
        self.assertEqual(oracle.bf16_add_scale256(512, 1), 513)
        self.assertEqual(oracle.bf16_add_scale256(256, 0), 256)
        self.assertEqual(oracle.bf16_add_scale256(256, 1), 256)
        self.assertEqual(oracle.bf16_add_scale256(258, 1), 260)
        self.assertEqual(oracle.bf16_add_scale256(oracle.bf16_add_scale256(256, 1), 1), 256)
        self.assertEqual(oracle.bf16_add_scale256(256, oracle.bf16_add_scale256(1, 1)), 258)

    def test_h4_cf_lll_and_anti_numerology_boundaries(self) -> None:
        terms, convs = oracle.exact_cf_convergents(Fraction(36, 37), 8)
        self.assertEqual(terms, [0, 1, 36])
        self.assertEqual(convs[-1], Fraction(36, 37))
        self._assert_refuses("NEXUS_H1_NONPOS_EXPONENT", lambda: oracle.exact_cf_convergents(Fraction(1, 2), 0))
        self._assert_refuses("NEXUS_H1_NONPOS_PARAM", lambda: oracle.exact_lll_q([]))

        # Exact boundary on null_hit_fraction == 1/100 (passes) vs 101/10000 (fails)
        ok_b = oracle.classify_h4_relation("exact_boundary", True, Fraction(0, 1), Fraction(1, 100), promote_claim=True)
        self.assertEqual(ok_b["verdict"], "VERIFIED_EXACT_OPERATOR")
        self._assert_refuses(
            "NEXUS_H4_NUMEROLOGY_PROMOTED",
            lambda: oracle.classify_h4_relation("null_too_high", True, Fraction(0, 1), Fraction(101, 10000), promote_claim=True),
        )
        self._assert_refuses(
            "NEXUS_H4_NUMEROLOGY_PROMOTED",
            lambda: oracle.classify_h4_relation("nonzero_resid", True, Fraction(1, 1000), Fraction(0, 1), promote_claim=True),
        )
        self._assert_refuses(
            "NEXUS_H4_NUMEROLOGY_PROMOTED",
            lambda: oracle.classify_h4_relation("none_resid", True, None, Fraction(0, 1), promote_claim=True),
        )
        self._assert_refuses(
            "NEXUS_H4_NUMEROLOGY_PROMOTED",
            lambda: oracle.classify_h4_relation("not_stage_b", False, Fraction(0, 1), Fraction(0, 1), promote_claim=True),
        )
        self._assert_refuses(
            "NEXUS_STRICT_TYPE_REJECTED",
            lambda: oracle.classify_h4_relation("bad_bool", 1, Fraction(0, 1), Fraction(0, 1), promote_claim=False),
        )
        self._assert_refuses(
            "NEXUS_STRICT_TYPE_REJECTED",
            lambda: oracle.classify_h4_relation("bad_promote", True, Fraction(0, 1), Fraction(0, 1), promote_claim=1),
        )

        suite = oracle.verify_h4_anti_numerology_suite()
        self.assertEqual(suite["positive_controls"]["sinkhorn_pc_36_37"]["verdict"], "VERIFIED_EXACT_OPERATOR")
        self.assertEqual(suite["positive_controls"]["silver_pell_lucas"]["verdict"], "VERIFIED_EXACT_OPERATOR")
        self.assertEqual(suite["negative_controls"]["d64_65cubed_vs_wmax65"]["verdict"], "FALSIFIED_NUMEROLOGY")
        self.assertEqual(suite["negative_controls"]["riccati_042174_vs_small_alg"]["verdict"], "FALSIFIED_NUMEROLOGY")
        self.assertEqual(suite["negative_controls"]["fp32_31712x_vs_pi_sqrt10"]["verdict"], "FALSIFIED_NUMEROLOGY")

    def test_full_oracle_and_miner_integration(self) -> None:
        full = oracle.run_full_exact_oracle()
        self.assertTrue(full["zero_float_exact_q"])
        self.assertEqual(len(full["payload_sha256"]), 64)
        self.assertEqual(len(full["h3_thue_morse_orders"]), 18)

        ast_h = nexus_miner.check_oracle_zero_float_ast()
        self.assertTrue(ast_h["clean"])
        r5 = nexus_miner.run_r5_negative_controls()
        self.assertTrue(r5["all_killed"])
        self.assertEqual(r5["killed"], 16)

        with self.assertRaises(nexus_miner.MinerError) as ctx1:
            nexus_miner.loads_strict_json('{"a": 1, "a": 2}')
        self.assertEqual(ctx1.exception.code, "MINER_DUP_JSON_KEY")

        with self.assertRaises(nexus_miner.MinerError) as ctx2:
            nexus_miner.loads_strict_json('{"a": NaN}')
        self.assertEqual(ctx2.exception.code, "MINER_NONFINITE_JSON")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestExactQOracleR5AndBoundaries)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
