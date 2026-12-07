#!/usr/bin/env python3
"""Track S172 Stage-1 Verification & Negative-Control Suite (R4/R5 clean, zero bare asserts)."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s172_exp_q63b_pure_q_model as q63b  # noqa: E402


class TestS172Stage1(unittest.TestCase):
    def test_q63b_3x_isolated_determinism(self) -> None:
        script = TRACK_DIR / "s172_exp_q63b_pure_q_model.py"
        digests: set[str] = set()
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, str(script), "--json"],
                cwd=str(TRACK_DIR),
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace"))
            digests.add(hashlib.sha256(proc.stdout).hexdigest())
        self.assertEqual(len(digests), 1)

    def test_q63b_exact_recirculation_and_negative_controls(self) -> None:
        res = q63b.run_all()
        self.assertEqual(res["kill_gates"]["KG-B1"]["verdict"], "PASS")
        self.assertEqual(res["silicon_recirculation_re_sil"]["v4_re_sil_q"], "0/1")
        self.assertEqual(res["cmos_dissipative_laminarization"]["nominal_laminar"]["a16_classification"], "CLEAN")
        self.assertEqual(res["cmos_dissipative_laminarization"]["undervolt_cliff_s118_onset"]["a16_classification"], "DED")

        # Must-fail type confusion & boundary checks
        with self.assertRaises(q63b.S172Q63bError):
            q63b.silicon_recirculation_number_q(
                name="bad_bool",
                hbm_vocab_bounce_bytes=True,  # type: ignore[arg-type]
                eager_norm_bounce_bytes=0,
                spill_bytes=0,
                bank_conflict_bytes=0,
                payload_bytes=16896,
            )
        with self.assertRaises(q63b.S172Q63bError):
            q63b.silicon_recirculation_number_q(
                name="zero_payload",
                hbm_vocab_bounce_bytes=0,
                eager_norm_bounce_bytes=0,
                spill_bytes=0,
                bank_conflict_bytes=0,
                payload_bytes=0,
            )
        with self.assertRaises(q63b.S172Q63bError):
            q63b.cmos_inverter_q(Fraction(1, 2), Fraction(1, 1), Fraction(4, 1), 0.125)  # type: ignore[arg-type]

    def test_q63b_gurzhi_drude_boundaries(self) -> None:
        drude = q63b.gurzhi_regime_check_q(
            name="room_cu",
            l_ee_nm=Fraction(500, 1),
            l_mr_nm=Fraction(39, 1),
            width_nm=Fraction(1000, 1),
        )
        self.assertFalse(drude["is_gurzhi_hydrodynamic"])
        self.assertEqual(drude["regime"], "OHMIC_DRUDE_DIFFUSIVE")

        cryo = q63b.gurzhi_regime_check_q(
            name="cryo_2deg",
            l_ee_nm=Fraction(100, 1),
            l_mr_nm=Fraction(10000, 1),
            width_nm=Fraction(500, 1),
        )
        self.assertTrue(cryo["is_gurzhi_hydrodynamic"])
        self.assertEqual(cryo["regime"], "GURZHI_HYDRODYNAMIC_POISEUILLE")

    def test_stage1_artifacts_integrity_if_present(self) -> None:
        verdict_path = TRACK_DIR / "STAGE1_VERDICT.json"
        if not verdict_path.is_file():
            return
        verdict = json.loads(verdict_path.read_text(encoding="utf-8"))
        self.assertEqual(verdict["energy_power_status"], "UNCONTROLLED_LAPTOP_NOT_CLAIMED")
        self.assertEqual(verdict["weights_inside_expedition"], 0)
        self.assertTrue(verdict["cpu_only"])
        prereg_sha = hashlib.sha256((TRACK_DIR / "PREREG_W22_LAMINAR_FLOW.json").read_bytes()).hexdigest()
        self.assertEqual(verdict["prereg_sha256"], prereg_sha)

        q63a_path = TRACK_DIR / "exp_q63a_results.json"
        if q63a_path.is_file():
            q63a = json.loads(q63a_path.read_text(encoding="utf-8"))
            self.assertAlmostEqual(q63a["analytic_controls"]["straight_line"]["E_BB_mean"], 1.0, places=6)
            self.assertAlmostEqual(q63a["analytic_controls"]["straight_line"]["T_lam_mean"], 1.0, places=6)
            self.assertAlmostEqual(q63a["analytic_controls"]["straight_line"]["mean_dx_turn_interior"], 0.0, places=6)
            self.assertEqual(q63a["holosphere_v4_15m"]["a16_syndrome_check"]["syndrome_errors"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
