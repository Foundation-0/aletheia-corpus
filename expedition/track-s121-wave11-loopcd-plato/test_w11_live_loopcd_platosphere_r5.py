#!/usr/bin/env python3
"""Pure-stdlib R5 test suite for `run_w11_live_loopcd_platosphere.py` (passes stock /usr/bin/python3 -I x3)."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import run_w11_live_loopcd_platosphere as w11  # noqa: E402


class TestW11LiveProbesStdlib(unittest.TestCase):
    def test_01_prereg_lock_and_subject_disjoint_suite(self) -> None:
        r1 = w11.run_stdlib_selftest()
        r2 = w11.run_stdlib_selftest()
        self.assertTrue(r1["passed"])
        self.assertGreaterEqual(r1["total_unique_facts"], 120)
        self.assertTrue(r1["subject_disjoint_pass"])
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])

    def test_02_answer_matcher_positive_and_negative_controls(self) -> None:
        self.assertTrue(w11._answer_matches(" Berlin, which is...", "Berlin"))
        self.assertTrue(w11._answer_matches(" William Shakespeare.", "William Shakespeare"))
        self.assertTrue(w11._answer_matches(" Shakespeare", "William Shakespeare"))
        self.assertTrue(w11._answer_matches(" Kiev", "Kyiv"))
        self.assertFalse(w11._answer_matches(" Paris", "Berlin"))
        self.assertFalse(w11._answer_matches("", "Berlin"))


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
