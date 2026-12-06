"""Independent expected values, invariance tests and fail-closed controls."""

from fractions import Fraction as Q
import itertools
import os
import sys
import unittest

# Direct isolated script mode omits even the test file's own directory.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import w5_f4_holosphere as w


class AlgebraTests(unittest.TestCase):
    def test_basis_identities(self):
        for a, b, c in itertools.product(w.E, repeat=3):
            def assoc(x, y, z):
                return w.add(w.mul(w.mul(x, y), z), w.scale(-1, w.mul(x, w.mul(y, z))))
            # Polarized alternatives on a basis imply both laws on its whole span.
            v = assoc(a, b, c)
            self.assertEqual(v, w.scale(-1, assoc(b, a, c)))
            self.assertEqual(v, w.scale(-1, assoc(a, c, b)))
        self.assertEqual(w.jacobi(w.E[2], w.E[1], w.E[4]), w.scale(-12, w.E[7]))

    def test_composition_commutants_and_jordan(self):
        r = w.algebra_oracle()
        self.assertEqual(r["commutant_dimensions"], [4, 1])
        self.assertEqual(r["J3_rational_pairs"], 30)
        z = w.jordanator(*w.witness4())
        self.assertEqual(z[1][3], w.scale(Q(-1, 2), w.E[6]))
        self.assertEqual(z[3][1], w.scale(Q(1, 2), w.E[6]))
        self.assertEqual(sum(v != w.ZERO for row in z for v in row), 2)

    def test_intrinsic_hessian(self):
        r = w.geometry_oracle()
        self.assertEqual(r["root_unit_sphere_eigenvalues"], {"short": ["-2"]*3, "long": ["2"]*3})
        self.assertEqual(r["generic_rank"], 3)
        self.assertFalse(w.radial_certificate(w.J6, 6))
        for x in ((1, 0, 0, 0), (0, 1, -2, 3)):
            g, h, _ = w.spherical_jet(w.pmul(w.P2, w.P2), 4, x)
            self.assertFalse(any(g) or any(any(row) for row in h))

    def test_witness_controls(self):
        with self.assertRaisesRegex(ValueError, "^W5_J4_NON_JORDAN:"):
            w.verify_jordan(*w.witness4())
        with self.assertRaisesRegex(ValueError, "^W5_OCT_NON_ASSOC:"):
            w.verify_associative(w.E[1], w.E[2], w.E[4])
        w.verify_associative(w.E[1], w.E[2], w.E[3])
        with self.assertRaisesRegex(ValueError, "^W5_HESSIAN_ZERO_MODE:"):
            w.nondegenerate(w.P2, 2, (2, 0, 0, 0))
        w.nondegenerate(w.J6, 6, (2, 0, 0, 0))


class InvariantTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.groups, cls.moments, cls.series = w.group_oracle()

    def test_molien_against_weighted_monomial_counts(self):
        degrees = {"F4": (2, 6, 8, 12), "B4": (2, 4, 6, 8), "S3": (2, 3), "S3_even": (2, 6)}
        for name, weights in degrees.items():
            with self.subTest(name=name):
                h = [1]+[0]*8
                for k in weights:
                    for i in range(k, 9):
                        h[i] += h[i-k]
                self.assertEqual(h[1:], self.series["dimensions_1_to_8"][name])
                self.assertEqual(w.math.prod(weights), len(set(self.groups[name])))

    def test_separators_and_antipodes(self):
        a, b = (5, 0, 0, 0), (4, 3, 0, 0)
        self.assertEqual(w.dot(a, a), w.dot(b, b))
        self.assertEqual((w.value(w.J6, a), w.value(w.J6, b)), (0, -3600))
        self.assertEqual(w.value(w.J6, (2, 2, 0, 0)), -128)
        self.assertEqual([w.value(w.P4, x) for x in ((2, 0, 0, 0), (1, 1, 1, 1))], [16, 4])
        x = (2, -1)
        signed = w.feature_row(self.moments["S3"], x, False)
        self.assertEqual(signed[3], 2)
        self.assertEqual(w.feature_row(self.moments["S3"], w.scale(-1, x), False)[3], -2)
        even = self.moments["S3_even"]
        self.assertEqual(w.feature_row(even, x, False), w.feature_row(even, w.scale(-1, x), False))

    def test_projected_kernel_against_direct_group_average(self):
        for name, x in (("F4", (3, 4, 1, -1)), ("B4", (3, 4, 1, -1)),
                        ("S3", (3, 2)), ("S3_even", (3, 2))):
            group = self.groups[name]
            vals = [w.dot(g[0], x) for g in group]
            for d, p in enumerate(self.moments[name]):
                self.assertEqual(w.value(p, x), sum(z**d for z in vals) / len(group))

    def test_orbit_closure_and_phase_transitions(self):
        r = w.benchmark(self.groups, self.moments)
        orbit = {w.mv(g, (1, 1, 1, 0)) for g in self.groups["F4"]}
        self.assertEqual((sum(0 in x for x in orbit), len(orbit)), (32, 96))
        for task, cutoff, n in (("F4", 6, 3), ("B4", 4, 2), ("S3", 3, 2), ("S3_even", 6, 2)):
            records = r["tasks"][task]["seeds"]
            self.assertEqual([v["seed"] for v in records], list(range(8)))
            for v in records:
                self.assertEqual(v["hits_1_to_6"], [3]*(cutoff-1) + [3*n]*(7-cutoff))
                self.assertEqual([s == 0 for s in v["feature_std_1_to_6"]],
                                 [True]*(cutoff-1) + [False]*(7-cutoff))
                if task == "F4":
                    self.assertGreater(v["null_changed"], 0)

    def test_representation_and_table_controls(self):
        f4 = self.groups["F4"]
        with self.assertRaisesRegex(ValueError, "^W5_WF4_DEG4_NONINVARIANT:"):
            w.verify_invariant(w.P4, w.generators()["F4"], "W5_WF4_DEG4_NONINVARIANT")
        w.verify_table(f4, f4)
        for bad in (f4[1:], f4[:-1] + f4[:1]):
            with self.assertRaisesRegex(ValueError, "^W5_GROUP_CLOSURE_INCOMPLETE:"):
                w.verify_table(bad, f4)
        dims = self.series["dimensions_1_to_8"]
        with self.assertRaisesRegex(ValueError, "^W5_REP_CONFLATION:"):
            w.verify_cubic_claim(dims["S3"], 0)
        w.verify_cubic_claim(dims["F4"], 0)
        self.assertEqual(len(w.controls(self.groups, dims)), 6)


if __name__ == "__main__":
    unittest.main(testRunner=unittest.TextTestRunner(stream=sys.stdout, verbosity=2))
