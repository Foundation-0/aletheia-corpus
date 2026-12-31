import json
import math
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from verify_all import CRT_PRIMES, load_scheme, verify_exact_crt


class TestSchemeInput(unittest.TestCase):
    def load(self, row):
        data = {"format": [1, 1, 1], "rank": 1, "u_sparse": [row],
                "v_sparse": [[[0, 1]]], "w_sparse": [[[0, 1]]]}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "scalar.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            return load_scheme(path)

    def test_exact(self):
        _, _, u, v, w = self.load([[0, "3/3"]])
        self.assertEqual(u, [{0: Fraction(1)}])
        self.assertTrue(verify_exact_crt(u, v, w, 1, 1, 1)[0])

    def test_crt_bound_is_required_even_when_assertions_are_disabled(self):
        _, _, u, v, w = self.load([[0, 1 + math.prod(CRT_PRIMES)]])
        with self.assertRaises(ValueError):
            verify_exact_crt(u, v, w, 1, 1, 1)

    def test_invalid_sparse_rows(self):
        for row in ([[0, 17], [0, 1]], [[-1, 1]], [[1, 1]], [[0.4, 1]],
                    [[False, 1]], [[0, 1.0]], [[0, True]]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.load(row)


if __name__ == "__main__":
    unittest.main()
