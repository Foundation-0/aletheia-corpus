# SPDX-License-Identifier: MIT
"""Independent witnesses, mutation probes, and projection checks."""

from fractions import Fraction
import itertools
import math
import unittest

import w4_cwc_siliquant as w


class CertificateTests(unittest.TestCase):
    def test_all_supports(self):
        masks = w.construct()
        rows = [set(w.coordinates(m)) for m in masks]
        self.assertEqual(len(rows), len(set(masks)))
        self.assertGreaterEqual(len(rows), 74)
        self.assertEqual(set(map(len, rows)), {6})
        self.assertEqual(set(w.verify_code(masks)["degrees"]), {19})
        for a, b in itertools.combinations(rows, 2):
            self.assertLessEqual(len(a & b), 2)
            self.assertGreaterEqual(len(a ^ b), 8)

    def test_literal_signed_distances(self):
        # Expand a two-support subbook literally, without the minimum reduction.
        first = w.construct()[0]
        second = next(m for m in w.construct() if (m ^ first).bit_count() == 8)
        for signs, expected in ((w.EVEN, 8), (range(64), 4)):
            book = []
            for mask in (first, second):
                ix = w.coordinates(mask)
                for s in signs:
                    row = [0]*24
                    for j, i in enumerate(ix):
                        row[i] = -1 if s >> j & 1 else 1
                    book.append(row)
            literal = min(sum((x-y)**2 for x, y in zip(a, b))
                          for a, b in itertools.combinations(book, 2))
            self.assertEqual(literal, expected)
            self.assertEqual(w.lift_minimum((first, second), signs, expected), literal)
        self.assertEqual(len(w.EVEN), 32)

    def test_exact_oracle_and_mutation(self):
        args = (w.construct(), w.hadamard24())
        evidence = w.exact_oracle(args[0], w.decode_even, args[1])
        self.assertEqual(evidence["decoder_cases"], 50)
        self.assertEqual(evidence["decoder_mismatches"], 0)
        self.assertEqual(Fraction(evidence["max_flat_cos2"]), Fraction(1, 4))
        self.assertEqual(Fraction(evidence["aligned_cos2"]), 1)
        self.assertEqual(evidence["identity_pairs"], math.comb(len(args[0]), 2))
        with self.assertRaisesRegex(ValueError, "^W4_ORACLE: decoder"):
            w.exact_oracle(args[0], lambda _: (0, 0), args[1])

    def test_decoder_ties_and_zero(self):
        for x, want in (((0,)*6, 0), ((-5, 1, 1, 1, 1, 1), 8),
                        ((0, -5, 2, 1, 2, 5), 15), ((-2,)*6, 12)):
            mask, score = w.decode_even(x)
            self.assertEqual(score, want)
            self.assertIn(mask, w.EVEN)
            self.assertEqual(sum(v*(-1 if mask & 1 << i else 1) for i, v in enumerate(x)), want)

    def test_controls(self):
        self.assertEqual(set(w.negative_controls(w.construct())), {
            "W4_WEIGHT_VIOLATION", "W4_OVERLAP_VIOLATION",
            "W4_SIGN_PARITY_VIOLATION", "W4_MIN_EUCLID_VIOLATION",
            "W4_CLIQUE_COVER_INVALID", "W4_DECODER_SUBOPTIMAL"})

    def test_cover_partition(self):
        candidates = [63, 119, 63 << 8]
        w.verify_cover(candidates, [candidates[:2], candidates[2:]])
        for groups in (([63, 119],), ([63, 119], [119, 63 << 8]), (candidates,)):
            with self.assertRaisesRegex(ValueError, "^W4_CLIQUE_COVER_INVALID:"):
                w.verify_cover(candidates, groups)


class ExperimentTests(unittest.TestCase):
    def test_sparse_search_vs_literal_scores(self):
        c = w.construct()
        ix = [(m, w.coordinates(m)) for m in c]
        for x in ((-1, 2, 5, -8, 13, -21, 0, 7)*3, (1,)*24, (0,)*24):
            neg = sum(1 << i for i, t in enumerate(x) if t < 0)
            observed = w.sparse_scores(tuple(map(abs, x)), neg, ix)
            def literal(signs):
                return max(sum((-1 if mask >> j & 1 else 1)*x[i] for j, i in enumerate(ids))
                           for _, ids in ix for mask in signs)
            self.assertEqual(observed, (literal(w.EVEN), literal(range(64))))

    def test_paired_rotation_and_flat_scope(self):
        h = w.hadamard24()
        sparse, _, _, rot = next(w.blocks(0, 1, h))
        self.assertAlmostEqual(sum(v*v for v in sparse), sum(v*v for v in rot), places=12)
        literal = [sum(a*b for a, b in zip(row, sparse))/math.sqrt(24) for row in h]
        for a, b in zip(literal, rot):
            self.assertAlmostEqual(a, b)
        self.assertGreater(max(map(abs, rot))-min(map(abs, rot)), 0.01)
        flat = [row[0] for row in h]  # H e_0, common normalization cancels
        c = w.construct()
        ix = [(m, w.coordinates(m)) for m in c]
        optimum, _ = w.sparse_scores(list(map(abs, flat)), 0, ix)
        self.assertEqual(Fraction(int(optimum)**2, 6*sum(v*v for v in flat)), Fraction(1, 4))

    def test_rate_budget(self):
        rates = w.rates(76)
        for q in (w.EV, w.SP, w.DENSE, w.TWO):
            self.assertEqual(rates[q]["bits_per_block"], 12+64)
        self.assertEqual(rates[w.RTN]["shape_bpw"], 1)
        self.assertEqual(rates[w.FULL]["shape_bits"], 13)
        for r in rates.values():
            self.assertEqual(r["shape_bits"], math.ceil(math.log2(r["directions"])))

    def test_reproducible_metrics(self):
        sample = w.benchmark(w.construct(), seeds=1, per_seed=3)
        self.assertEqual(sample, w.benchmark(w.construct(), seeds=1, per_seed=3))
        for scores in sample["metrics"].values():
            self.assertEqual(set(scores), set(w.METHODS))
            self.assertGreaterEqual(scores[w.FULL]["mean_cos2"], scores[w.EV]["mean_cos2"])
            for q in scores.values():
                self.assertTrue(0 < q["min_relative_distortion"] <= q["max_relative_distortion"] <= 1)
                self.assertLessEqual(q["min_squared_error"], q["max_squared_error"])


if __name__ == "__main__":
    unittest.main()
