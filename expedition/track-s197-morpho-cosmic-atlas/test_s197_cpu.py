#!/usr/bin/env python3
"""Pure-stdlib CPU unit & adversarial test suite for Track S197 (EXP-Q93).

Runs deterministically under python3 -I -B, -I -O -B, and -I -B -W error with zero bare asserts.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import random
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s197_morpho_cosmic_probe as probe  # noqa: E402


class TestS197MorphoCosmicAtlas(unittest.TestCase):
    """Deterministic unit and adversarial tests for Track S197 operators."""

    def test_01_kg_mc_3_pure_q_oracles_and_r5_controls(self) -> None:
        res = probe.run_kg_mc_3_pure_q_oracles()
        self.assertTrue(res["passed"])
        self.assertTrue(res["pure_q_zero_float"])
        self.assertEqual(res["r5_must_fail_controls_caught"], 5)
        self.assertEqual(res["galilean_laplace_q"]["laplace_residual_q"], "0")
        self.assertEqual(res["galilean_laplace_q"]["phase_lock_turns_q"], "1/2")
        self.assertEqual(res["kirchhoff_loop_resilience_q"]["loop_cut_conductance_q"], "1/2")
        self.assertFalse(res["kirchhoff_loop_resilience_q"]["tree_cut_connected"])
        self.assertTrue(res["sop16_heritage_witnesses"]["al_biruni_within_1_cubit"])
        self.assertEqual(res["sop16_heritage_witnesses"]["ibn_al_haytham_rational_roots"], 0)
        self.assertEqual(res["sop16_heritage_witnesses"]["al_farabi_pythagorean_comma_q"], "531441/524288")

    def test_02_transforms_4bpw_budget_and_actgram_ef(self) -> None:
        names = (
            "T0_Identity",
            "T1_Walsh_Hadamard",
            "T2_DCT_II",
            "T3a_Haar",
            "T3b_Kozyrev_Haar",
            "T4_Slepian_DPSS",
        )
        for d in (16, 64):
            for name in names:
                mat = probe.build_ortho_transform(name, d)
                self.assertLess(probe.max_ortho_drift(mat), 1e-11)
        for d, target in ((16, 64), (64, 256)):
            n_sub = 4 if d == 16 else 8
            sub_w = d // n_sub
            bits, used_hdr = probe.allocate_4bpw_subband_bits([50.0] + [0.05] * (n_sub - 1), d)
            hdr = (2 * n_sub) if used_hdr else 0
            self.assertEqual(hdr + sub_w * sum(bits), target)

        rng = random.Random(197002)
        d = 16
        basis = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(32)]
        h_mat = [
            [sum(basis[n][i] * basis[n][j] for n in range(32)) / 32.0 + (0.01 if i == j else 0.0) for j in range(d)]
            for i in range(d)
        ]
        l_chol = probe.compute_reverse_actgram_lchol(h_mat, damp_rel=0.01)
        loss_n, loss_u = 0.0, 0.0
        for _ in range(50):
            z = [rng.gauss(0.0, 1.0) for _ in range(d)]
            qn = probe.quantize_4bpw_vector(z, l_chol=None)
            qu = probe.quantize_4bpw_vector(z, l_chol=l_chol)
            dn = [z[i] - qn[i] for i in range(d)]
            du = [z[i] - qu[i] for i in range(d)]
            loss_n += sum(dn[i] * h_mat[i][j] * dn[j] for i in range(d) for j in range(d))
            loss_u += sum(du[i] * h_mat[i][j] * du[j] for i in range(d) for j in range(d))
        self.assertLess(loss_u, loss_n)

    def test_03_turing_dispersion_and_spherical_polygon_equilibria(self) -> None:
        k2_gm = probe.turing_gierer_meinhardt_dispersion_peak(0.015, 0.35, 0.8, 0.9, 1.2)
        self.assertGreater(k2_gm, 0.0)
        k2_gs = probe.turing_gray_scott_dispersion_peak(0.16, 0.08, 0.042, 0.059)
        self.assertGreaterEqual(k2_gs, 0.0)
        # Regular 8+1 polar octagon vs clustered irregular points on cap at 84 deg N
        c84 = math.radians(6.0)
        reg8 = [(0.0, 0.0, 1.0)] + [
            (math.sin(c84) * math.cos(2.0 * math.pi * k / 8.0), math.sin(c84) * math.sin(2.0 * math.pi * k / 8.0), math.cos(c84))
            for k in range(8)
        ]
        clumped8 = [(0.0, 0.0, 1.0)] + [
            (math.sin(c84) * math.cos(0.12 * k), math.sin(c84) * math.sin(0.12 * k), math.cos(c84))
            for k in range(8)
        ]
        e_reg = probe.spherical_riesz_and_log_energies(reg8)
        e_clump = probe.spherical_riesz_and_log_energies(clumped8)
        self.assertLess(e_reg["riesz_s1"], e_clump["riesz_s1"])
        self.assertLess(e_reg["euler_log"], e_clump["euler_log"])

    def test_04_scale_invariance_and_iaaft(self) -> None:
        n = 1024
        sig = [math.sin(2.0 * math.pi * (8.0 + 48.0 * t / n) * t / n) for t in range(n)]
        f1 = probe.compute_s196_invariants_py(sig)
        f2 = probe.compute_s196_invariants_py([42.0 * v - 7.5 for v in sig])
        for key in ("spectral_slope_beta", "slepian_2wt_concentration", "harmonic_comb_ratio", "dispersive_chirp_curvature", "kurtosis_hoyer_sparsity", "multifractal_delta2_tau"):
            self.assertAlmostEqual(f1[key], f2[key], places=9)
        rng = random.Random(197004)
        surr = probe.iaaft_surrogate_1d(sig, rng, n_iter=20)
        f_surr = probe.compute_s196_invariants_py(surr)
        self.assertGreater(f1["dispersive_chirp_curvature"], f_surr["dispersive_chirp_curvature"])

    def test_05_parsers_and_safe_io_symlink_refusal(self) -> None:
        ells, dls, errs = probe.parse_planck_tt_text("# comment\n2.0 225.8 100.0 200.0\n220.0 5750.0 30.0 30.0\n")
        self.assertEqual(ells, [2, 220])
        self.assertAlmostEqual(dls[1], 5750.0)
        self.assertAlmostEqual(errs[0], 150.0)

        ndbc_line = "2026 11 28 20 20 0.16 " + " ".join(f"{1.0 / (k + 1):.3f} ({0.05 + 0.02 * k:.3f})" for k in range(24))
        ndbc_rows = probe.parse_ndbc_data_spec_text(ndbc_line)
        self.assertEqual(len(ndbc_rows), 1)
        self.assertEqual(len(ndbc_rows[0]["freqs"]), 24)

        rwl_txt = "\n".join(f"MWK001  {1000 + 10 * i} " + " ".join("15" for _ in range(10)) for i in range(4))
        rwl_vals = probe.parse_itrdb_rwl_text(rwl_txt)
        self.assertEqual(len(rwl_vals), 40)

        tab_txt = "1996-12-19T06:33:27.948 74.6 -143.0 -442.0 470.5 -2.64 3.52 -0.05\n"
        tab_rows = probe.parse_galileo_ephio_tab(tab_txt)
        self.assertEqual(len(tab_rows), 1)

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            real_f = td_p / "real.json"
            real_f.write_text('{"x": 1}\n', encoding="utf-8")
            link_f = td_p / "link.json"
            os.symlink(real_f, link_f)
            with self.assertRaises(probe.S197AtlasError) as ctx:
                probe.safe_read_bytes(link_f)
            self.assertEqual(ctx.exception.code, "SYMLINK_REFUSED")

            dup_f = td_p / "dup.json"
            dup_f.write_text('{"x": 1, "x": 2}\n', encoding="utf-8")
            with self.assertRaises(probe.S197AtlasError) as ctx_dup:
                probe.load_strict_json(dup_f)
            self.assertEqual(ctx_dup.exception.code, "DUP_JSON_KEY")

    def test_06_verdict_parity_if_present(self) -> None:
        if probe.VERDICT_PATH.is_file():
            chk = probe.check_verdict_file(probe.VERDICT_PATH)
            self.assertEqual(chk["check_status"], "PASS")
            self.assertTrue(chk["kg1_passed"])
            self.assertTrue(chk["kg2_passed"])
            self.assertTrue(chk["kg3_passed"])


def run_test_suite() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS197MorphoCosmicAtlas)
    runner = unittest.TextTestRunner(stream=sys.stderr, verbosity=1)
    result = runner.run(suite)
    payload = {
        "status": "PASS" if result.wasSuccessful() else "FAIL",
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": len(result.skipped),
    }
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(run_test_suite())
