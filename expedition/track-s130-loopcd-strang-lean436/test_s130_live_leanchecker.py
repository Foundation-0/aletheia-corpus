#!/usr/bin/env python3
"""
Live Cold `Lean 4.36.0` (`lake build` + `leanchecker --fresh LoopCDStrang` + `AxiomAudit.lean`)
End-to-End Verification Suite for Track S130 (`LoopCDStrang`).
"""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_s130_loopcd_strang as vmod


TRACK_DIR = Path(__file__).resolve().parent


class TestS130LiveLeanChecker(unittest.TestCase):
    def test_live_cold_lean436_and_leanchecker_fresh(self) -> None:
        live = vmod.run_verification(TRACK_DIR, run_live_lean=True)
        cached = vmod.run_verification(TRACK_DIR, run_live_lean=False)
        self.assertEqual(live["payload_sha256"], cached["payload_sha256"])
        self.assertEqual(live["lean_verification"]["public_theorems_audited"], 38)


if __name__ == "__main__":
    unittest.main()
