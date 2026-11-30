#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure-CPU deterministic unit tests for Track S235 (SiliSphere-2.0 / HoloSphere-V6 15M)."""

from __future__ import annotations

import pathlib
import sys
import unittest

TRACK_DIR = pathlib.Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s235_silisphere_v2 as v235


class TestS235Cpu(unittest.TestCase):
    def setUp(self) -> None:
        self.prereg = v235.load_json_strict(v235.PREREG_PATH)

    def test_prereg_valid(self) -> None:
        v235.validate_prereg(self.prereg)

    def test_exact_q_provers(self) -> None:
        qh = v235.prove_had16_3_d_h16_exact_q(int(self.prereg["architecture"]["d16_sign_mask"]))
        qq = v235.prove_two_sided_quat_hopf_exact_q()
        qm = v235.prove_mesanet_2dca_exact_q()
        qi = v235.prove_h2_h256_bent4_260_exact_q()
        qs = v235.prove_secded72_exact_q()

        self.assertTrue(qh["had16_3_ortho_exact"])
        self.assertTrue(qh["h16_ortho_exact"])
        self.assertTrue(qh["q_had16_3_d_h16_ortho_exact"])
        self.assertEqual(qh["d16_sign_mask"], 26970)
        self.assertEqual((qh["ek_max_crest_sq_num"], qh["ek_max_crest_sq_den"]), (4, 1))
        self.assertEqual(qh["walsh_max_crest_sq"], 1)

        self.assertTrue(qq["so4_isometry_exact"])
        self.assertTrue(qq["two_sided_pL_q_pR_inverse_exact"])
        self.assertTrue(qq["hopf_s3_to_s2_norm_exact"])
        self.assertTrue(qq["hopf_left_s1_fiber_invariant"])
        self.assertTrue(qq["sign_swap_trap_detected"])

        self.assertTrue(qm["dca_non_bypass_exact"])
        self.assertEqual(qm["dca_k"], 2)
        self.assertEqual(qm["dca_slots"], 4)
        self.assertEqual((qm["dca_floor_num"], qm["dca_floor_den"]), (1, 20))
        self.assertEqual(qm["mesanet_kappa_ceiling"], 1601)

        self.assertEqual(qi["unique_input_vectors"], 260)
        self.assertEqual(qi["input_aliases"], 0)
        self.assertEqual(qi["max_offdiag_dot"], 0)

        self.assertEqual(qs["data_sec_healed"], 64)
        self.assertEqual(qs["ecc_sec_healed"], 8)
        self.assertEqual(qs["ded_pairs_detected"], 4)
        self.assertTrue(qs["odd_mbe_syn_gt_71_rejected"])

    def test_hygiene_and_ast(self) -> None:
        hy = v235.scan_track_hygiene(TRACK_DIR)
        self.assertEqual(hy["weights"], 0)
        self.assertEqual(hy["pycache"], 0)
        self.assertEqual(hy["elf"], 0)
        self.assertEqual(hy["symlinks"], 0)
        self.assertEqual(hy["cr_files"], 0)
        self.assertEqual(hy["home_leaks"], 0)
        self.assertEqual(hy["bare_asserts"], 0)
        self.assertEqual(hy["ast_syntax_errors"], 0)
        self.assertEqual(hy["ast_banned_calls"], 0)
        self.assertGreaterEqual(hy["ast_files_parsed"], 4)

    def test_r5_must_fail_probes_full(self) -> None:
        r5 = v235.run_r5_must_fail_probes(self.prereg)
        self.assertGreaterEqual(r5["total"], 50)
        self.assertEqual(r5["passed"], r5["total"])

    def test_verdict_report_and_staging_bundle(self) -> None:
        verdict = v235.load_json_strict(v235.VERDICT_PATH)
        report_md = v235._read_text_nofollow(v235.REPORT_PATH, reject_cr=True)
        rederived = v235.verify_verdict_and_report_bundle(verdict, report_md, self.prereg)
        self.assertEqual(rederived["decision"], verdict["decision"])
        self.assertEqual(rederived["overall_pass"], verdict["overall_pass"])
        staging_dir = v235._expand_home(self.prereg["governance"]["hf_staging_dir"])
        st = v235.verify_staging_bundle(staging_dir, verdict, self.prereg)
        self.assertTrue(st["root_config_json_ok"])
        self.assertTrue(st["receipt_parity_ok"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
