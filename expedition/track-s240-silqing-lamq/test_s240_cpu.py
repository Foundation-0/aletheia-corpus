#!/usr/bin/env python3
"""CPU unit test suite for Track S240 (LAMQ-Profile SiliQuant)."""

from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_s240_lamq_siliquant as s240


class TestS240Cpu(unittest.TestCase):
    def setUp(self) -> None:
        self.prereg = s240.strict_json_loads(s240._read_regular_bytes_nofollow(s240.PREREG_PATH))

    def test_had163_exact_q_orthogonal(self) -> None:
        anc = self.prereg["immutable_anchors"]
        res = s240.prove_had163_exact_q(anc["had163_d_seed"], anc["had163_s_seed"])
        self.assertTrue(res["had163_exact_orthogonal"])
        self.assertEqual(res["ortho_max_err_q"], "0")

    def test_small_backbone_and_footprints_matched_budget(self) -> None:
        sb = s240.compute_small_backbone_spec()
        self.assertEqual(sb["tensor_count"], 500)
        self.assertEqual(sb["small_backbone_params"], 38_797_824)
        self.assertEqual(sb["small_backbone_bytes"], 78_081_024)
        fp1 = s240.compute_arm_footprint_exact_q("arm1_uniform_siliquant")
        fp2 = s240.compute_arm_footprint_exact_q("arm2_lamq_siliquant")
        fp3_prereg = s240.compute_arm_footprint_exact_q("arm3_inverted_matched_null", legacy_executed=False)
        fp3_legacy = s240.compute_arm_footprint_exact_q("arm3_inverted_matched_null", legacy_executed=True)
        self.assertGreater(fp3_prereg["attn_bytes"], fp3_legacy["attn_bytes"])
        ratio = float(fp2["total_bytes"]) / float(fp1["total_bytes"])
        self.assertLessEqual(ratio, 0.70)
        rel_diff = abs(float(fp3_prereg["total_bytes"]) - float(fp2["total_bytes"])) / float(fp2["total_bytes"])
        self.assertLessEqual(rel_diff, 0.005)
        bpw_re = (8.0 * float(fp2["total_bytes"])) / float(fp2["total_params"])
        self.assertLess(abs(bpw_re - fp2["bpw_float"]), 1e-6)

    def test_arm3_prereg_spec_matches_preregistration(self) -> None:
        spec = s240.get_arm_quant_spec("arm3_inverted_matched_null", legacy_executed=False)
        self.assertEqual(spec["attn_bits"]["q_proj"], (8, 32))
        self.assertEqual(spec["attn_bits"]["k_proj"], (6, 32))
        self.assertEqual(spec["lm_head_tiers"][0], (0, 68986, 2, 256))
        self.assertEqual(spec["lm_head_tiers"][-1], (191866, s240.UNPADDED_VOCAB, 8, 32))

    def test_strict_json_eq_edge_cases(self) -> None:
        self.assertFalse(s240._strict_json_eq(True, 1))
        self.assertFalse(s240._strict_json_eq(False, 0))
        self.assertFalse(s240._strict_json_eq(-0.0, 0.0))
        self.assertTrue(s240._strict_json_eq({"a": 1, "b": [2.5]}, {"b": [2.5], "a": 1}))

    def test_r5_probes_and_synthetic_verdict(self) -> None:
        syn = s240._make_synthetic_valid_verdict(self.prereg)
        red = s240.rederive_kill_gates(syn, self.prereg)
        self.assertTrue(s240._strict_json_eq(red, syn["kill_gates"]))
        self.assertTrue(red["IN_SCRIPT_ALL_PASS"])
        cnt = s240.run_r5_must_fail_probes(self.prereg)
        self.assertGreaterEqual(cnt, 38)

    def test_check_flow_and_disk_artifacts(self) -> None:
        res = s240._check_flow(self.prereg)
        self.assertEqual(res["status"], "PASS")
        self.assertGreaterEqual(res["r5_probes_blocked"], 38)
        verdict = s240.strict_json_loads(s240._read_regular_bytes_nofollow(s240.VERDICT_PATH))
        self.assertIn("arm2_core_nvml_telemetry", verdict)
        self.assertEqual(verdict["arm2_core_nvml_telemetry"]["scope"], "arm2_core_only")
        self.assertIsNone(verdict["post_teardown_alloc_bytes"])
        self.assertFalse(verdict["kill_gates"]["KG-SL21-4_in_script"])
        self.assertEqual(len(verdict["protocol_deviations"]), 2)

    def test_hygiene_and_ast(self) -> None:
        hyg = s240.scan_track_hygiene(Path(s240.TRACK_DIR))
        self.assertEqual(hyg["weights_count"], 0)
        self.assertEqual(hyg["home_leaks"], 0)
        ast_res = s240.scan_python_ast_self(Path(s240.__file__))
        self.assertEqual(ast_res["bare_asserts"], 0)
        test_ast = s240.scan_python_ast_self(Path(__file__))
        self.assertEqual(test_ast["bare_asserts"], 0)


if __name__ == "__main__":
    unittest.main()
