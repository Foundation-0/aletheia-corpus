#!/usr/bin/env python3
"""Pure-stdlib CPU test suite for Track S196 (EXP-Q92) Natural Waveform Operator Atlas.

Runs deterministically under python3 -I -B, -I -O -B, and -I -B -W error with zero bare asserts.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import random
import struct
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s196_natural_wave_atlas as atlas  # noqa: E402


class TestS196NaturalWaveAtlas(unittest.TestCase):
    """Deterministic unit and adversarial tests for Track S196 operators."""

    def test_01_kg_wave_3_pure_q_oracles_and_r5_controls(self) -> None:
        res = atlas.run_kg_wave_3_pure_q_oracles()
        self.assertTrue(res["passed"])
        self.assertTrue(res["pure_q_zero_float"])
        self.assertEqual(res["kozyrev_vladimirov_eigenfunctions_verified"], 15)
        self.assertEqual(res["r5_must_fail_controls_caught"], 4)
        self.assertEqual(res["al_farabi_exact_q"]["pythagorean_comma"], "531441/524288")
        self.assertEqual(res["had16_3_vs_sylvester_t6_q"]["had16_3"], "3/7")
        self.assertEqual(res["had16_3_vs_sylvester_t6_q"]["sylvester_h16"], "1/3")

    def test_02_all_six_transforms_exact_orthogonality_d16_and_d64(self) -> None:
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
                mat = atlas.build_transform_matrix(name, d)
                self.assertEqual(len(mat), d)
                self.assertEqual(len(mat[0]), d)
                err = atlas.max_orthogonality_error(mat)
                self.assertLess(err, 1e-11, f"orthogonality drift in {name} d={d}: {err}")

    def test_03_4bpw_subband_budget_and_actgram_ef_gain(self) -> None:
        # Exact bit-budget invariant for both d=16 and d=64
        for d, target_bits in ((16, 64), (64, 256)):
            n_sub = 4 if d == 16 else 8
            sub_w = d // n_sub
            var_skewed = [100.0] + [0.01] * (n_sub - 1)
            bits, used_header = atlas.allocate_subband_bits_exact(var_skewed, d)
            hdr = (2 * n_sub) if used_header else 0
            total_bits = hdr + sub_w * sum(bits)
            self.assertEqual(total_bits, target_bits)

        # Synthetic correlated covariance H_cal: verify Zero-Perm ActGram-EF strictly beats naive H-loss
        rng = random.Random(196003)
        d = 16
        basis = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(32)]
        h_mat = [
            [sum(basis[n][i] * basis[n][j] for n in range(32)) / 32.0 + (0.01 if i == j else 0.0) for j in range(d)]
            for i in range(d)
        ]
        l_chol = atlas.compute_reverse_actgram_lchol_py(h_mat, damp_rel=0.01)
        loss_naive = 0.0
        loss_u1 = 0.0
        for _ in range(60):
            z = [rng.gauss(0.0, 1.0) for _ in range(d)]
            qn = atlas.quantize_4bpw_block_py(z, l_chol=None)
            qu = atlas.quantize_4bpw_block_py(z, l_chol=l_chol)
            dn = [z[i] - qn[i] for i in range(d)]
            du = [z[i] - qu[i] for i in range(d)]
            loss_naive += sum(dn[i] * h_mat[i][j] * dn[j] for i in range(d) for j in range(d))
            loss_u1 += sum(du[i] * h_mat[i][j] * du[j] for i in range(d) for j in range(d))
        self.assertLess(loss_u1, loss_naive)

    def test_04_scale_invariance_and_regime_discrimination_vs_iaaft(self) -> None:
        # Construct 4 synthetic canonical waveforms (dispersive chirp, impulse shock, harmonic comb, pink cascade)
        n = 1024
        chirp = [math.sin(2.0 * math.pi * (8.0 + 48.0 * (t / float(n))) * (t / float(n))) for t in range(n)]
        impulse = [0.02 * math.sin(0.3 * t) for t in range(n)]
        impulse[311] = 25.0
        impulse[720] = -18.0
        harm = [
            math.sin(2.0 * math.pi * 24.0 * t / n)
            + 0.6 * math.sin(2.0 * math.pi * 48.0 * t / n)
            + 0.4 * math.sin(2.0 * math.pi * 72.0 * t / n)
            for t in range(n)
        ]
        f_chirp = atlas.compute_six_invariants_py(chirp)
        f_chirp_scaled = atlas.compute_six_invariants_py([137.5 * v + 4.2 for v in chirp])
        for k in ("spectral_slope_beta", "slepian_2wt_concentration", "harmonic_comb_ratio", "dispersive_chirp_curvature", "kurtosis_hoyer_sparsity", "multifractal_delta2_tau"):
            self.assertAlmostEqual(f_chirp[k], f_chirp_scaled[k], places=9)
        f_imp = atlas.compute_six_invariants_py(impulse)
        f_harm = atlas.compute_six_invariants_py(harm)
        self.assertGreater(f_chirp["dispersive_chirp_curvature"], f_harm["dispersive_chirp_curvature"])
        self.assertGreater(f_harm["harmonic_comb_ratio"], f_imp["harmonic_comb_ratio"])
        self.assertGreater(f_imp["kurtosis_hoyer_sparsity"], f_harm["kurtosis_hoyer_sparsity"])

        rng = random.Random(196004)
        surr_chirp = atlas.iaaft_surrogate_py(chirp, rng, n_iter=20)
        f_surr = atlas.compute_six_invariants_py(surr_chirp)
        self.assertGreater(f_chirp["dispersive_chirp_curvature"], f_surr["dispersive_chirp_curvature"])

    def test_05_wav_geocsv_and_safe_io_symlink_refusal(self) -> None:
        # 1. Float32 WAV parser check
        vals_in = [0.25, -0.5, 0.75, -0.125] * 25
        pcm = struct.pack(f"<{len(vals_in)}f", *vals_in)
        fmt_chunk = struct.pack("<HHIIHH", 3, 1, 250000, 1000000, 4, 32)
        riff_body = b"WAVEfmt " + struct.pack("<I", len(fmt_chunk)) + fmt_chunk + b"data" + struct.pack("<I", len(pcm)) + pcm
        wav_bytes = b"RIFF" + struct.pack("<I", len(riff_body)) + riff_body
        sr, decoded = atlas.parse_wav_bytes(wav_bytes)
        self.assertEqual(sr, 250000)
        self.assertEqual(len(decoded), len(vals_in))
        self.assertAlmostEqual(decoded[1], -0.5, places=6)

        # 2. GeoCSV parser check
        geocsv = "\n".join(
            ["# dataset: GeoCSV 2.0", "# sample_rate_hz: 20", "Time,Sample"]
            + [f"2024-01-01T00:00:00,{i * 1.5}" for i in range(80)]
        )
        g_sr, g_vals = atlas.parse_geocsv_tspair(geocsv)
        self.assertEqual(g_sr, 20.0)
        self.assertEqual(len(g_vals), 80)

        # 3. Safe I/O O_NOFOLLOW symlink refusal + duplicate JSON key rejection
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            real_f = td_p / "real.json"
            real_f.write_text('{"a": 1}\n', encoding="utf-8")
            link_f = td_p / "link.json"
            os.symlink(real_f, link_f)
            with self.assertRaises(atlas.AtlasError) as ctx:
                atlas.safe_read_bytes(link_f)
            self.assertEqual(ctx.exception.code, "SYMLINK_REFUSED")

            dup_f = td_p / "dup.json"
            dup_f.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            with self.assertRaises(atlas.AtlasError) as ctx_dup:
                atlas.load_strict_json(dup_f)
            self.assertEqual(ctx_dup.exception.code, "DUP_JSON_KEY")

    def test_06_verdict_parity_if_present(self) -> None:
        if atlas.VERDICT_PATH.is_file():
            chk = atlas.check_verdict_file(atlas.VERDICT_PATH)
            self.assertEqual(chk["check_status"], "PASS")
            self.assertTrue(chk["kg3_passed"])


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS196NaturalWaveAtlas)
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
    raise SystemExit(main())
