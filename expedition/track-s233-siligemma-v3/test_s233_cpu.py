#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure-CPU deterministic unit tests for Track S233 (SiliGemma-3.0)."""

from __future__ import annotations

import pathlib
import sys
import unittest

TRACK_DIR = pathlib.Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s233_siligemma_v3 as v233


class TestS233Cpu(unittest.TestCase):
    def setUp(self) -> None:
        self.prereg = v233.load_json_strict(v233.PREREG_PATH)

    def test_prereg_valid(self) -> None:
        v233.validate_prereg(self.prereg)

    def test_exact_q_provers(self) -> None:
        anc = self.prereg["immutable_anchors"]
        hm = v233.prove_hm_had163_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
        kv = v233.prove_kv_bpw_and_arena_exact_q()
        ec = v233.prove_secded72_exact_q()
        self.assertTrue(hm["had163_ortho_exact"])
        self.assertTrue(hm["h16_ortho_exact"])
        self.assertTrue(hm["h32_ortho_exact"])
        self.assertEqual(kv["bpw_num"], 49)
        self.assertEqual(kv["bpw_den"], 16)
        self.assertEqual(kv["compression_num"], 256)
        self.assertEqual(kv["compression_den"], 49)
        self.assertEqual(kv["kv_128k_bf16_bytes"], 2168455168)
        self.assertEqual(kv["kv_128k_3b3b_bytes"], 415055872)
        self.assertEqual(ec["data_sec_healed"], 64)
        self.assertEqual(ec["ecc_sec_healed"], 8)

    def test_memoized_signs_deterministic(self) -> None:
        anc = self.prereg["immutable_anchors"]
        a = v233.get_kv_signs_memoized(int(anc["d_seed_base"]), int(anc["s_seed_base"]), 5, 0, 512)
        b = v233.get_kv_signs_memoized(int(anc["d_seed_base"]), int(anc["s_seed_base"]), 5, 0, 512)
        self.assertEqual(a, b)
        self.assertEqual(len(a[0]), 512)
        self.assertEqual(len(a[1]), 512)

    def test_hygiene_and_ast(self) -> None:
        hy = v233.scan_track_hygiene(TRACK_DIR)
        self.assertEqual(hy["weights"], 0)
        self.assertEqual(hy["pycache"], 0)
        self.assertEqual(hy["elf"], 0)
        self.assertEqual(hy["symlinks"], 0)
        self.assertEqual(hy["cr_files"], 0)
        self.assertEqual(hy["home_leaks"], 0)
        self.assertEqual(hy["backprop_hits"], 0)

    def test_r5_must_fail_probes_full(self) -> None:
        r5 = v233.run_r5_must_fail_probes(self.prereg)
        self.assertGreaterEqual(r5["total"], 48)
        self.assertEqual(r5["passed"], r5["total"])

    def test_slgb_v4_header_and_344_shapes(self) -> None:
        slgb_p = v233._expand_home(self.prereg["reused_slgb_v4"]["slgb_path"])
        info = v233.verify_slgb_v4_cpu(
            slgb_p,
            expected_bytes=int(self.prereg["reused_slgb_v4"]["slgb_bytes"]),
            check_payload_crc=False,
        )
        self.assertEqual(info["num_linears"], 344)
        self.assertEqual(info["farkas_8b_linears"], 118)
        self.assertEqual(info["total_w64"], 305561600)


if __name__ == "__main__":
    unittest.main(verbosity=2)
