#!/usr/bin/env python3
"""R5 Test Suite for Track S116 `H16e-v4` (`s116_h16e_v4_orda_macro2.py`, `EXP-Q27a/b/c`).

Zero bare asserts. Pure-stdlib analytical budget tests run across `-I -B`, `-I -O -B`, and
`-I -B -W error` without PyTorch; PyTorch CPU tests (`CUDA_VISIBLE_DEVICES=""`) verify exact
`0.0` causality leak on post-Cayley `V_ring` and logits, exact `CS-08 <= 0.5%` param parity,
`100%` acute `||w|| < tan(pi/5)` under `tan(pi/10)` singular-value init, and finite 2-step CPU
AdamW smoke on `H16e_M_A5` and `H16e_M2_A5`.
"""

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

import s116_h16e_v4_orda_macro2 as v4  # noqa: E402


class TestS116H16eV4OrdaMacro2R5(unittest.TestCase):
    def test_01_stdlib_analytical_cs08_budget_and_cli(self) -> None:
        rep = v4.compute_v4_budget_report(d_model=128, n_heads=4)
        self.assertTrue(rep["all_cs08_pass"])
        self.assertLess(rep["theoretical_max_init_w_norm"], v4.TAN_PI_5)
        for tname in ("H16e_M_S3", "H16e_M_A5", "H16e_M2_A5", "H16e_W_A5"):
            self.assertIn(tname, rep["tasks"])
            self.assertTrue(rep["tasks"][tname]["cs08_pass"])
            self.assertLessEqual(rep["tasks"][tname]["cs08_max_delta_pct"], 0.5)

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = v4.main(["--budget-json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["payload_sha256"], rep["payload_sha256"])

    def test_02_stdlib_fail_closed_invalid_arm_and_dims(self) -> None:
        with self.assertRaises(v4.S116H16eError):
            v4.analytical_non_embedding_params("UNKNOWN_ARM", 128, 4, 60)
        with self.assertRaises(v4.S116H16eError):
            v4.analytical_non_embedding_params("A5_Baseline", 126, 4, 60)

    @unittest.skipUnless(v4.HAS_TORCH, "PyTorch unavailable in stock stdlib Python")
    def test_03_torch_cpu_causality_cs08_acute_init_and_2step_smoke(self) -> None:
        res = v4.verify_v4_cpu_invariants(d_model=128, n_heads=4)
        self.assertEqual(res["vring_causality_leak"], 0.0)
        self.assertEqual(res["logit_causality_leak"], 0.0)
        self.assertEqual(res["acute_init"]["fraction_strictly_acute"], 1.0)
        self.assertLess(res["acute_init"]["max_init_w_norm"], v4.TAN_PI_5)
        self.assertLessEqual(res["acute_init"]["max_sigma_err_vs_tan_pi_10"], 1e-5)
        for tname in ("H16e_M_S3", "H16e_M_A5", "H16e_M2_A5", "H16e_W_A5"):
            self.assertLessEqual(res["cs08_live"][tname]["max_delta_pct"], 0.5)
        for tname in ("H16e_M_A5", "H16e_M2_A5"):
            for arm in v4.H16E_V4_ARMS:
                self.assertTrue(res["smoke_2step_cpu"][tname][arm]["all_grads_finite"])
                self.assertEqual(len(res["smoke_2step_cpu"][tname][arm]["losses_2step"]), 2)


if __name__ == "__main__":
    unittest.main()
