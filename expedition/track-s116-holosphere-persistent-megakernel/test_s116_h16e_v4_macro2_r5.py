#!/usr/bin/env python3
"""R5 Test Suite for `s116_h16e_v4_macro2.py` (Associative Prefix-First Post-Cayley `V_ring`)."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s116_h16e_v4_macro2 as m2  # noqa: E402


class TestS116H16eV4Macro2R5(unittest.TestCase):
    def test_01_stdlib_budget_parity(self) -> None:
        rep = m2.compute_macro2_budget_report(d_model=128, n_heads=4)
        self.assertTrue(rep["all_cs08_pass"])
        for tname in ("H16e_M_S3", "H16e_M_A5", "H16e_M2_A5", "H16e_W_A5"):
            self.assertTrue(rep["tasks"][tname]["cs08_pass"])
            self.assertLessEqual(rep["tasks"][tname]["cs08_max_delta_pct"], 0.5)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = m2.main(["--budget-json"])
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(buf.getvalue())["payload_sha256"], rep["payload_sha256"])

    def test_02_stdlib_fail_closed_invalid_inputs(self) -> None:
        with self.assertRaises(m2.S116H16eError):
            m2.analytical_non_embedding_params("BAD_ARM", 128, 4, 60)
        with self.assertRaises(m2.S116H16eError):
            m2.analytical_non_embedding_params("A5_Baseline", 125, 4, 60)

    @unittest.skipUnless(m2.HAS_TORCH, "PyTorch unavailable in stock stdlib Python")
    def test_03_torch_cpu_prefix_first_causality_du2_cs08_acute_and_smoke(self) -> None:
        res = m2.verify_macro2_cpu_invariants(d_model=128, n_heads=4)
        self.assertEqual(res["vring_causality_leak"], 0.0)
        self.assertEqual(res["logit_causality_leak"], 0.0)
        self.assertLessEqual(res["prefix_du2_so3_max_err"], 1e-4)
        self.assertEqual(res["acute_init"]["fraction_strictly_acute"], 1.0)
        self.assertLess(res["acute_init"]["max_init_w_norm"], m2.TAN_PI_5)
        for tname in ("H16e_M_S3", "H16e_M_A5", "H16e_M2_A5", "H16e_W_A5"):
            self.assertLessEqual(res["cs08_live"][tname]["max_delta_pct"], 0.5)
        for tname in ("H16e_M_A5", "H16e_M2_A5"):
            for arm in m2.MACRO2_ARMS:
                self.assertTrue(res["smoke_2step_cpu"][tname][arm]["all_grads_finite"])


if __name__ == "__main__":
    unittest.main()
