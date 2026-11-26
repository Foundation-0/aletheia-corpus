#!/usr/bin/env python3
"""Pure-stdlib R5 tests for Track S116 H16e-v3 Relational Macro Holonomy (OBS-ORDA-26)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s116_h16e_v3_relational import (
    H16E_V3_ARMS,
    run_h16e_v3_cpu_preflight,
    verify_relational_holonomy_left_action_ref,
    verify_s3_tangent_ste_gradcheck_ref,
)
from s116_megakernel_ref import su2_cayley_unit


class TestS116H16eV3RelationalR5(unittest.TestCase):
    def test_01_left_action_relational_holonomy_exact_and_conjugation_fails(self) -> None:
        rel = verify_relational_holonomy_left_action_ref()
        self.assertLess(rel["delta_vs_direct_so3_err"], 1e-6)
        self.assertLess(rel["left_action_recon_err"], 1e-6)
        self.assertLess(rel["new_frame_transport_err"], 1e-6)
        # Wrong U_{tau0}^dag * U_{tau1} conjugation MUST fail on non-commuting new frame!
        self.assertGreater(rel["wrong_conjugation_error"], 0.25)

    def test_02_s3_4d_tangent_ste_fp64_gradcheck(self) -> None:
        scores = [0.4, -0.3, 1.1, 0.85, 0.05, -0.2]
        ring = [su2_cayley_unit(0.25 * (i - 2), 0.18 * i, -0.22 * (i % 3)) for i in range(6)]
        gc = verify_s3_tangent_ste_gradcheck_ref(scores, ring, (0.4, -0.5, 0.6, -0.1), beta=8.0, fd_eps=1e-6)
        self.assertLess(gc["max_score_grad_fd_err"], 1e-8)
        self.assertLess(gc["s3_radial_orthogonality_err"], 1e-14)

    def test_03_cpu_preflight_deterministic_manifest(self) -> None:
        r1 = run_h16e_v3_cpu_preflight()
        r2 = run_h16e_v3_cpu_preflight()
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        self.assertEqual(tuple(r1["arms"]), H16E_V3_ARMS)
        self.assertIn("A6_RelationalCellOp", H16E_V3_ARMS)


if __name__ == "__main__":
    unittest.main()
