#!/usr/bin/env python3
"""CPU unit + R5 test suite for Track S242 (Silqing-2.1-Compact)."""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import hashlib
import math
from fractions import Fraction
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_s242_silqing_compact as s242


class TestS242Cpu(unittest.TestCase):
    def setUp(self) -> None:
        self.prereg = s242.strict_json_loads(s242._read_regular_bytes_nofollow(s242.PREREG_PATH))

    def test_prereg_clean_paths_and_hash(self) -> None:
        raw = s242._read_regular_bytes_nofollow(s242.PREREG_PATH)
        self.assertNotIn("/ho" + "me/", raw.decode("utf-8"))
        self.assertEqual(hashlib.sha256(raw).hexdigest(), s242._sha256_bytes_and_len(s242.PREREG_PATH)[0])
        self.assertEqual(set(self.prereg["kill_gates"]), {"KG-S242-1", "KG-S242-2", "KG-S242-3", "KG-S242-4", "KG-S242-5"})
        self.assertEqual(tuple(self.prereg["arms"]), s242.ARM_NAMES)

    def test_had163_exact(self) -> None:
        anc = self.prereg["immutable_anchors"]
        res = s242.prove_had163_exact_q(anc["had163_d_seed"], anc["had163_s_seed"])
        self.assertTrue(res["had163_exact_orthogonal"])
        self.assertEqual(res["ortho_max_err_q"], "0")

    def test_footprints_exact_gates(self) -> None:
        fps = {k: s242.compute_arm_footprint_exact_q(k) for k in s242.ARM_NAMES}
        a0 = fps["arm0_silqing20_ref"]["total_bytes"]
        a1 = fps["arm1_silqing21_compact"]["total_bytes"]
        a2 = fps["arm2_matched_byte_inverted_null"]["total_bytes"]
        a3 = fps["arm3_s240_2bit_early_ref"]["total_bytes"]
        self.assertLessEqual(a1, 9_500_000_000)
        self.assertLessEqual(Fraction(a1, a0), Fraction(4, 5))
        self.assertLessEqual(Fraction(abs(a2 - a1), a1), Fraction(1, 200))
        self.assertEqual(a1 - a3, 6 * (s242._quant_bytes_exact(1019215872, 3, 128) - s242._quant_bytes_exact(1019215872, 2, 256)))
        for fp in fps.values():
            self.assertEqual(fp["total_bytes"], fp["expert_bytes"] + fp["attn_bytes"] + fp["embed_bytes"] + fp["lm_head_bytes"] + fp["small_bytes"])
            self.assertLess(abs(float(Fraction(8 * fp["total_bytes"], fp["total_params"])) - fp["bpw_float"]), 1e-6)

    def test_arm_specs(self) -> None:
        s1 = s242.get_arm_quant_spec("arm1_silqing21_compact")
        s2 = s242.get_arm_quant_spec("arm2_matched_byte_inverted_null")
        s3 = s242.get_arm_quant_spec("arm3_s240_2bit_early_ref")
        self.assertTrue(all(s1["expert_bits"][l] == (3, 128) for l in range(6)))
        self.assertTrue(all(s3["expert_bits"][l] == (2, 256) for l in range(6)))
        self.assertEqual(s1["expert_bits"][18], (4, 128))
        self.assertEqual(s2["expert_bits"][18], (2, 256))
        self.assertEqual((s1["attn_bits"]["v_proj"], s1["attn_bits"]["o_proj"]), ((8, 32), (6, 32)))
        self.assertEqual((s2["attn_bits"]["v_proj"], s2["attn_bits"]["o_proj"]), ((3, 128), (3, 128)))
        self.assertEqual(s242.tier_bytes_exact(s242.FWD_TIERS), s242.tier_bytes_exact(s242.INV_TIERS))
        diff = [l for l in range(24) if s1["expert_bits"][l] != s3["expert_bits"][l]]
        self.assertEqual(diff, [0, 1, 2, 3, 4, 5])

    def test_strict_json_eq(self) -> None:
        self.assertFalse(s242._strict_json_eq(True, 1))
        self.assertFalse(s242._strict_json_eq(-0.0, 0.0))
        self.assertTrue(s242._strict_json_eq({"a": 1}, {"a": 1}))

    def test_r5_and_synthetic(self) -> None:
        syn = s242._make_synthetic_valid_verdict(self.prereg)
        self.assertTrue(s242._strict_json_eq(s242.rederive_kill_gates(syn, self.prereg), syn["kill_gates"]))
        self.assertTrue(syn["kill_gates"]["IN_SCRIPT_ALL_PASS"])
        self.assertGreaterEqual(s242.run_r5_must_fail_probes(self.prereg), 38)

    def test_kill_gates_fail_when_quality_bad(self) -> None:
        syn = s242._make_synthetic_valid_verdict(self.prereg)
        syn["quality"]["arm1_silqing21_compact"]["wt2_nll"] = syn["quality"]["arm0_silqing20_ref"]["wt2_nll"] + 0.2104
        syn["quality"]["arm1_silqing21_compact"]["wt2_ppl"] = math.exp(syn["quality"]["arm1_silqing21_compact"]["wt2_nll"])
        syn["quality"]["arm1_silqing21_compact"]["passkey_hits"] = 39
        red = s242.rederive_kill_gates(syn, self.prereg)
        self.assertFalse(red["KG-S242-2"])
        self.assertFalse(red["KG-S242-4"])
        self.assertFalse(red["IN_SCRIPT_ALL_PASS"])

    def test_cpu_selftest_flow(self) -> None:
        res = s242._cpu_selftest_flow(self.prereg)
        self.assertEqual(res["status"], "PASS")
        self.assertGreaterEqual(res["r5_probes_blocked"], 38)

    def test_hygiene_ast(self) -> None:
        hyg = s242.scan_track_hygiene(Path(s242.TRACK_DIR))
        self.assertEqual((hyg["weights_count"], hyg["home_leaks"], hyg["pycache_count"]), (0, 0, 0))
        self.assertEqual(s242.scan_python_ast_self(Path(s242.__file__))["bare_asserts"], 0)
        self.assertEqual(s242.scan_python_ast_self(Path(__file__))["bare_asserts"], 0)


if __name__ == "__main__":
    unittest.main()
