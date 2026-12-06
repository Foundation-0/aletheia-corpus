"""Independent dense reference, algebra, retrieval, and failure-mode checks."""

from fractions import Fraction
import math
import os
import sys
import unittest

# -I excludes the script directory from the default import search path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import w6_ssm_lambda0 as w


class ExactTests(unittest.TestCase):
    def test_rational_laws(self):
        report = w.exact_oracle()
        for field in ("affine_matrix_residual", "affine_scalar_residual", "reset_residual",
                      "permutation_residual", "chain_distinguishability"):
            self.assertEqual(Fraction(report[field]), 0)
        self.assertEqual(report["tail_max_residual_by_lambda"], {"1": "0", "1/2": "0", "1/10": "0"})
        self.assertEqual(Fraction(report["bundle_readout_delta"]), 1)
        self.assertEqual(report["top_two_orders_checked"], 24)

    def test_changed_product_needs_incoming_state_term(self):
        # Both clean states vanish; replacing gain 1 by 3 still changes the
        # answer with nonzero h0. Both document boundaries attenuate it.
        f = Fraction
        v = tuple(f(0) for _ in range(8))
        def homogeneous(a):
            return ((f(a), f(0), v, v),)
        init = w._qmatrix(lambda i, j: i == j)
        l = f(1, 2)
        old = w._qcorpus(l, init, [homogeneous(1), homogeneous(5)])
        new = w._qcorpus(l, init, [homogeneous(3), homogeneous(5)])
        self.assertEqual(new[0][0] - old[0][0], f(5, 2))
        self.assertEqual(new[1][0] - old[1][0], 0)


class StateTests(unittest.TestCase):
    def test_codebook(self):
        codes = [w.walsh_code(i) for i in range(16)]
        for i, u in enumerate(codes):
            for j, v in enumerate(codes):
                self.assertEqual(sum(x * y for x, y in zip(u, v)), float(i == j))

    def test_compiled_scan_against_physical_outer_products(self):
        # Dense forward recurrence, not the reverse, sparse coefficient scan.
        d, lam = 4, 0.5
        basis = [w.walsh_code(i, d) for i in range(d)]
        steps = [[(0, 3, -1.5), (1, 2, 2.0), (0, 3, 0.5)], [(3, 1, -0.5)]]
        gains = (0.75, 1.5)
        initial = [0.5 if i % 5 == 0 else 0.0 for i in range(16)]
        physical = [[float(i == j) / 2 for j in range(d)] for i in range(d)]
        notes = []
        for n, writes in enumerate(steps):
            notes.append(w.Note(n, ("token",), writes, gains[n], d))
            physical = [[lam * x for x in row] for row in physical]
            for key, value, beta in writes:
                physical = [[gains[n] * physical[i][j] + beta * basis[value][i] * basis[key][j]
                             for j in range(d)] for i in range(d)]
        coeffs = w.scan(notes, lam, initial, dim=d)
        for i in range(d):
            for j in range(d):
                reconstructed = sum(basis[v][i] * coeffs[v * d + k] * basis[k][j]
                                    for k in range(d) for v in range(d))
                self.assertEqual(reconstructed, physical[i][j])
        self.assertAlmostEqual(math.hypot(*coeffs), math.hypot(*(x for row in physical for x in row)))

    def test_explosive_impulse(self):
        write = w.Note(0, ("edge",), [(1, 3, 1.0)], 2.0)
        later = w.Note(1, ("empty-input",), [(1, 3, 0.0)] * 12, 2.0)
        self.assertEqual(w.scan([write, later], 1.0)[49], 4096.0)
        self.assertEqual(w.scan([write, later], 0.0)[49], 0.0)


class RetrievalTests(unittest.TestCase):
    def test_bm25_length_frequency_rarity_and_ties(self):
        def order(texts, query):
            docs = [w.Note(i, t.split(), [(0, 0, 0.0)], 1.0) for i, t in enumerate(texts)]
            return [n.ident for n in w.bm25(docs[::-1], query.split())]
        self.assertEqual(order(["q q", "q x", "q x x", "q q", "x"], "q"), [0, 3, 1, 2, 4])
        self.assertEqual(order(["r x", "c c", "c x", "c x", "c x"], "c r")[0], 0)
        w._tie_probe(w.bm25)

    def test_pairing_order_and_chain_contrasts(self):
        config = ((7, 11), 3, (16,))
        a = w.benchmark(*config)
        self.assertEqual(a, w.benchmark(*config))
        for cell in a["single_doc"].values():
            full, null, _, clean, perm = [cell[arm] for arm in w.A_ARMS]
            self.assertEqual(clean, perm)
            self.assertEqual((clean["correct"], clean["max_logit_drift"]), (6, 0.0))
            self.assertGreater(full["max_logit_drift"], 0.0)
            self.assertLess(null["correct"], clean["correct"])
        cell = a["two_hop"]["K16_a1.015"]
        single, erased, full, bundle = [cell[arm] for arm in w.B_ARMS]
        self.assertEqual(single["null_reads"], 6)
        self.assertEqual(erased["null_reads"], 6)
        self.assertEqual(single["correct"], erased["correct"])
        self.assertEqual(bundle["correct"], 6)
        self.assertLess(full["correct"], bundle["correct"])


class ControlTests(unittest.TestCase):
    def test_all_six_injected_faults_fail_closed(self):
        self.assertCountEqual(w.negative_controls(), [
            "W6_NONZERO_LAMBDA_LEAK", "W6_PERMUTATION_DRIFT", "W6_STATE_OVERFLOW",
            "W6_DIM_MISMATCH", "W6_CHAIN_ERASURE_UNFLAGGED", "W6_NEGATIVE_STEP_DECAY_OR_EMPTY"])

    def test_malformed_and_nonfinite_inputs(self):
        for code, run in (
            ("W6_NEGATIVE_STEP_DECAY_OR_EMPTY", lambda: w.Note(0, (), [(0, 0, 1)], 1.0)),
            ("W6_NEGATIVE_STEP_DECAY_OR_EMPTY", lambda: w.Note(0, ("q",), [(0, 0, 1)], -0.1)),
            ("W6_DIM_MISMATCH", lambda: w.Note(0, ("q",), [(0, 16, 1)], 1.0)),
            ("W6_DIM_MISMATCH", lambda: w.scan([], 1.0, [0.0] * 255)),
            ("W6_STATE_OVERFLOW", lambda: w.scan([], 0.0, [math.nan] * 256)),
        ):
            with self.subTest(code=code), self.assertRaisesRegex(ValueError, "^" + code + ":"):
                run()


if __name__ == "__main__":
    unittest.main()
