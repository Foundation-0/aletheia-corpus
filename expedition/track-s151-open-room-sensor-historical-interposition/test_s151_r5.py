#!/usr/bin/env python3
"""Track S151 R5 Must-Fail & Full Mutation-Killing Verification Suite.

Covers every fail-closed invariant, exact pure-Z/Q operator, boundary condition,
Holm-Bonferroni step-down edge, privacy/shutoff guardrail, Law-4 verdict gate,
and CLI pathway of `verify_s151_sensor_interposition.py` with zero bare asserts.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import verify_s151_sensor_interposition as v151


def _resign(doc: dict) -> dict:
    payload = {k: doc[k] for k in doc if k not in ("payload_sha256", "results_sha256")}
    p_sha = hashlib.sha256(v151._canonical_json_bytes(payload)).hexdigest()
    out = dict(payload)
    out["payload_sha256"] = p_sha
    out["results_sha256"] = hashlib.sha256(v151._canonical_json_bytes(out)).hexdigest()
    return out


def _sync_holm_and_verdicts(doc: dict) -> dict:
    p_raws = {k: float(doc["hypotheses"][k]["p_raw"]) for k in v151.STOCHASTIC_KEYS}
    p_h = v151.holm_bonferroni(p_raws)
    doc["summary"]["holm_bonferroni_pvals"] = p_h
    for k in v151.STOCHASTIC_KEYS:
        doc["hypotheses"][k]["p_holm"] = p_h[k]
    exp_v = v151._expected_verdicts(doc["hypotheses"], p_h)
    doc["summary"]["verdicts"] = exp_v
    for k in v151.ALL_HYP_KEYS:
        doc["hypotheses"][k]["verdict"] = exp_v[k]
    return _resign(doc)


class TestS151VerifierR5(unittest.TestCase):
    def assertRaisesCode(self, expected_code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(v151.S151VerifyError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, expected_code)

    def test_01_ast_no_bare_asserts_and_selftest_pass(self) -> None:
        src = (SCRIPT_DIR / "verify_s151_sensor_interposition.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)

        fix = v151.build_selftest_fixture()
        res = v151.validate_results_document(fix)
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["results_sha256"], fix["results_sha256"])

    def test_02_parse_frac_and_json_tree_clean(self) -> None:
        self.assertEqual(v151._parse_frac_str("170/3", "f"), Fraction(170, 3))
        self.assertEqual(v151._parse_frac_str("-5/2", "f"), Fraction(-5, 2))
        self.assertRaisesCode("BAD_FRAC_STR", v151._parse_frac_str, 12, "f")
        self.assertRaisesCode("BAD_FRAC_STR", v151._parse_frac_str, "12", "f")
        self.assertRaisesCode("BAD_FRAC_STR", v151._parse_frac_str, "1/2/3", "f")
        self.assertRaisesCode("BAD_FRAC_STR", v151._parse_frac_str, "x/2", "f")
        self.assertRaisesCode("BAD_FRAC_DEN", v151._parse_frac_str, "1/0", "f")
        self.assertRaisesCode("BAD_FRAC_DEN", v151._parse_frac_str, "1/-3", "f")

        # Exact depth limit passes; +1 fails
        nested: object = 1
        for _ in range(v151.MAX_JSON_DEPTH):
            nested = [nested]
        v151.validate_json_tree_clean(nested)
        self.assertRaisesCode("JSON_DEPTH", v151.validate_json_tree_clean, [nested])

        v151.validate_json_tree_clean({"a": [1, True, None, 1.5, "ok"]})
        self.assertRaisesCode("NONFINITE_FLOAT", v151.validate_json_tree_clean, {"a": float("nan")})
        self.assertRaisesCode("NONFINITE_FLOAT", v151.validate_json_tree_clean, {"a": float("inf")})
        self.assertRaisesCode("BAD_KEY", v151.validate_json_tree_clean, {1: "v"})
        self.assertRaisesCode("BAD_JSON_TYPE", v151.validate_json_tree_clean, {"a": (1, 2)})
        for bad in ("/" + "home" + "/example", "1.2 mJ/tok", "BSSID=xx", "mac_addr_1"):
            self.assertRaisesCode("FORBIDDEN_LEAK", v151.validate_json_tree_clean, {"x": bad})
            self.assertRaisesCode("FORBIDDEN_LEAK", v151.validate_json_tree_clean, {bad: 1})

    def test_03_cmp_power_and_tet_step_z(self) -> None:
        self.assertEqual(v151.cmp_power(2, 1, 256, 1, 1, 8), 0)
        self.assertEqual(v151.cmp_power(3, 1, 256, 1, 1, 8), 1)
        self.assertEqual(v151.cmp_power(1, 1, 2, 1, 1, 2), -1)
        self.assertEqual(v151.cmp_power(2, 1, 1, 1, 0, 3), 1)
        self.assertEqual(v151.cmp_power(1, 1, 5, 1, 0, 3), 0)
        self.assertEqual(v151.cmp_power(1, 2, 5, 1, 0, 3), -1)
        # Negative exponent p < 0
        self.assertEqual(v151.cmp_power(1, 4, 2, 1, -2, 1), 0)
        self.assertEqual(v151.cmp_power(1, 3, 2, 1, -2, 1), 1)
        self.assertEqual(v151.cmp_power(1, 5, 2, 1, -2, 1), -1)
        for bad in ((0, 1, 1, 1, 1, 1), (1, 0, 1, 1, 1, 1), (1, 1, 0, 1, 1, 1), (1, 1, 1, 0, 1, 1), (1, 1, 1, 1, 1, 0)):
            self.assertRaisesCode("BAD_CMP_POWER", v151.cmp_power, *bad)

        # Octave reduction > 2 and < 1 plus exact steps
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(3, 2), 53), 31)
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(3, 1), 53), 31)
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(3, 4), 53), 31)
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(4, 3), 12), 5)
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(1, 1), 53), 0)
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(2, 1), 53), 0)
        self.assertEqual(v151.exact_nearest_tet_step_z(Fraction(1999, 1000), 53), 53)
        self.assertRaisesCode("BAD_TET_ARG", v151.exact_nearest_tet_step_z, Fraction(0, 1), 53)
        self.assertRaisesCode("BAD_TET_ARG", v151.exact_nearest_tet_step_z, Fraction(3, 2), 0)

    def test_04_holm_bonferroni_exact_and_monotonic(self) -> None:
        # Triggers running_max enforcement AND 1.0 capping AND exact 0.0 / 1.0 bounds
        res = v151.holm_bonferroni({"a": 0.0, "b": 0.1, "c": 0.11, "d": 1.0})
        self.assertEqual(res["a"], 0.0)
        self.assertEqual(res["b"], 0.3)
        self.assertEqual(res["c"], 0.3)
        self.assertEqual(res["d"], 1.0)
        self.assertRaisesCode("BAD_PVAL", v151.holm_bonferroni, {"a": -0.001})
        self.assertRaisesCode("BAD_PVAL", v151.holm_bonferroni, {"a": 1.001})

    def test_05_privacy_and_shutoff_guards(self) -> None:
        base = v151.build_selftest_fixture()["privacy_and_shutoff_receipt"]
        v151.verify_privacy_and_shutoff(base)
        self.assertRaisesCode("BAD_RECEIPT", v151.verify_privacy_and_shutoff, [])

        # Exact boundaries pass
        b_ok = copy.deepcopy(base)
        b_ok["stop_epoch_s"] = b_ok["start_epoch_s"]
        v151.verify_privacy_and_shutoff(b_ok)
        b_ok2 = copy.deepcopy(base)
        b_ok2["stop_epoch_s"] = float(v151.PREREG_SHUTOFF_CEILING_EPOCH)
        b_ok2["stopped_before_hard_stop"] = False
        v151.verify_privacy_and_shutoff(b_ok2)

        mutations = [
            ("hard_stop_epoch_s", v151.ABSOLUTE_HARD_STOP_EPOCH + 1, "HARD_STOP_EXCEEDED"),
            ("hard_stop_epoch_s", float(v151.ABSOLUTE_HARD_STOP_EPOCH), "HARD_STOP_EXCEEDED"),
            ("stop_epoch_s", base["start_epoch_s"] - 1.0, "BAD_EPOCHS"),
            ("start_epoch_s", "bad", "BAD_EPOCHS"),
            ("stop_epoch_s", float(v151.PREREG_SHUTOFF_CEILING_EPOCH) + 0.1, "PAST_HARD_STOP"),
            ("stopped_before_hard_stop", "yes", "STOP_FLAG_TYPE"),
            ("video_handles_after_close", 1, "LEAKED_VIDEO_HANDLE"),
            ("raw_media_files_count", 1, "RAW_MEDIA_LEAK"),
            ("passive_zero_output_enforced", False, "NOT_PASSIVE"),
            ("zero_power_energy_reads", False, "POWER_READ_LEAK"),
            ("zero_ssid_mac_reads", False, "SSID_MAC_LEAK"),
        ]
        for key, val, code in mutations:
            bad = copy.deepcopy(base)
            bad[key] = val
            self.assertRaisesCode(code, v151.verify_privacy_and_shutoff, bad)

    def test_06_exact_operator_rejections(self) -> None:
        fix = v151.build_selftest_fixture()

        # H20-A2 Haynsworth
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A2"]["inertia_full_12x12"] = [12, 0]
        self.assertRaisesCode("BAD_INERTIA_FMT", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A2"]["inertia_full_12x12"] = [11, 0, 1]
        d["hypotheses"]["H20-A2"]["inertia_schur_boundary_8x8"] = [7, 0, 1]
        self.assertRaisesCode("HAYNSWORTH_MISMATCH", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A2"]["inertia_full_12x12"] = [11, 1, 0]
        self.assertRaisesCode("HAYNSWORTH_MISMATCH", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A2"]["exact_q_haynsworth_inertia_additivity"] = False
        self.assertRaisesCode("HAYNSWORTH_FLAG", v151.verify_exact_operators, d["hypotheses"])

        # H20-B1 Qin/Maya CRT
        for field, val, code in (
            ("rpm1", 0, "BAD_RPM"),
            ("rpm2", 3300.0, "BAD_RPM"),
            ("f1_hz_q", "171/3", "CRT_F1_MISMATCH"),
            ("f2_hz_q", "56/1", "CRT_F2_MISMATCH"),
            ("beat_hz_q", "4/3", "CRT_BEAT_MISMATCH"),
            ("crt_phase_sync_s_q", "2/5", "CRT_SYNC_MISMATCH"),
        ):
            d = copy.deepcopy(fix)
            d["hypotheses"]["H20-B1"]["qin_maya_crt_beat_witnesses"][0][field] = val
            self.assertRaisesCode(code, v151.verify_exact_operators, d["hypotheses"])

        # H20-B2 cmpPower k53 / k12
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B2"]["stratum_all_peaks"]["sample_pairs_exact_cmpPower"][0]["k53"] = 30
        self.assertRaisesCode("CMPPOWER_K53_MISMATCH", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B2"]["stratum_mains_excluded"]["sample_pairs_exact_cmpPower"][0]["k12"] = 6
        self.assertRaisesCode("CMPPOWER_K12_MISMATCH", v151.verify_exact_operators, d["hypotheses"])

        # H20-B3 Hermitian PSD
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B3"]["exact_q_session_mean_fan_hermitian_inertia"] = [2, 0, 1]
        self.assertRaisesCode("HERMITIAN_NEG_EIG", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B3"]["exact_q_session_mean_fan_hermitian_inertia"] = [3, 0]
        self.assertRaisesCode("HERMITIAN_NEG_EIG", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B3"]["psd_violations"] = 1
        self.assertRaisesCode("PSD_VIOLATION", v151.verify_exact_operators, d["hypotheses"])

        # H20-C2 Khipu & Panini C1P
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-C2"]["khipu_tree_checksum"]["tamper_escapes"] = 1
        self.assertRaisesCode("KHIPU_COUNT_MISMATCH", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-C2"]["panini_c1p_live_replay"]["monotone_thermal_regimes"]["naive_bitset_bits"] = 127
        self.assertRaisesCode("PANINI_NAIVE_MISMATCH", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-C2"]["panini_c1p_live_replay"]["monotone_thermal_regimes"]["c1p_descriptor_bits"] = 41
        self.assertRaisesCode("PANINI_C1P_MISMATCH", v151.verify_exact_operators, d["hypotheses"])
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-C2"]["panini_c1p_live_replay"]["monotone_thermal_regimes"]["compression_ratio_q"] = "15/5"
        self.assertRaisesCode("PANINI_RATIO_MISMATCH", v151.verify_exact_operators, d["hypotheses"])

        # INSUFFICIENT_DATA bypass paths
        d = copy.deepcopy(fix)
        for hk in ("H20-A2", "H20-B1", "H20-B2", "H20-B3", "H20-C2"):
            d["hypotheses"][hk]["verdict"] = "INSUFFICIENT_DATA"
        v151.verify_exact_operators(d["hypotheses"])

    def test_07_law4_verdict_boundaries_all_seven(self) -> None:
        fix = v151.build_selftest_fixture()

        # H20-A1: CONFIRMED boundary (ratio=2.0, auroc=0.90), PARTIAL (ratio=1.99), FALSIFIED (auroc=0.89 or p_holm>=0.01)
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A1"]["primary_stability_ratio"] = 2.0
        d["hypotheses"]["H20-A1"]["auroc_ir_real_vs_noise"] = 0.90
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-A1"], "CONFIRMED")
        d["hypotheses"]["H20-A1"]["primary_stability_ratio"] = 1.99
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-A1"], "PARTIAL")
        d["hypotheses"]["H20-A1"]["auroc_ir_real_vs_noise"] = 0.89
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-A1"], "FALSIFIED")

        # H20-A2: CONFIRMED, PARTIAL, NULL_STATIC_ROOM, FALSIFIED
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A2"]["p_raw_spatial_null"] = 0.005
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-A2"], "CONFIRMED")
        d["hypotheses"]["H20-A2"]["heldout_schur_r2"] = 0.05
        d["hypotheses"]["H20-A2"]["interior_temporal_snr_ratio"] = 1.24
        d["hypotheses"]["H20-A2"]["interior_mean_lag1_acorr"] = 0.24
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-A2"], "NULL_STATIC_ROOM")
        d["hypotheses"]["H20-A2"]["interior_temporal_snr_ratio"] = 1.25
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-A2"], "FALSIFIED")

        # H20-B1: FALSIFIED when p_holm >= 0.01
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B1"]["p_raw"] = 0.05
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B1"], "FALSIFIED")

        # H20-B2: CONFIRMED when p_holm < 0.01 and 53tet < 12tet; FALSIFIED if 53tet >= 12tet or None
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B2"]["p_raw"] = 0.0005
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B2"], "CONFIRMED")
        d["hypotheses"]["H20-B2"]["stratum_mains_excluded"]["mean_53tet_cents_cmpPower"] = 24.5
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B2"], "FALSIFIED")
        d["hypotheses"]["H20-B2"]["stratum_mains_excluded"]["mean_53tet_cents_cmpPower"] = None
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B2"], "FALSIFIED")

        # H20-B3: CONFIRMED (n_tr==5, p_tr<0.01), PARTIAL (p_tr==0.01), FALSIFIED (gap==0.2)
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B3"]["n_transients_fitted"] = 5
        d["hypotheses"]["H20-B3"]["p_raw_transient_damping_diff"] = 0.005
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B3"], "CONFIRMED")
        d["hypotheses"]["H20-B3"]["p_raw_transient_damping_diff"] = 0.01
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B3"], "PARTIAL")
        d["hypotheses"]["H20-B3"]["directional_vs_diffuse_reff_gap"] = 0.2
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-B3"], "FALSIFIED")

        # H20-C1: CONFIRMED, PARTIAL (h1==0), FALSIFIED (n_surv==0)
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-C1"]["cech_h1_nonzero_holonomy_count"] = 0
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-C1"], "PARTIAL")
        d["hypotheses"]["H20-C1"]["n_pairs_surviving_both_nulls_holm_001"] = 0
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-C1"], "FALSIFIED")

        # H20-C2: CONFIRMED (red==5.0), PARTIAL (all None or <5.0), FALSIFIED (escapes>0 or ratio<=1.0)
        d = copy.deepcopy(fix)
        for k in ("default_70_78_85_ladder", "operating_band_2c_deadband", "operating_band_5c_deadband"):
            d["hypotheses"]["H20-C2"]["thermal_governor_live_replay"][k]["reduction_ratio"] = 5.0
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-C2"], "CONFIRMED")
        for k in ("default_70_78_85_ladder", "operating_band_2c_deadband", "operating_band_5c_deadband"):
            d["hypotheses"]["H20-C2"]["thermal_governor_live_replay"][k]["reduction_ratio"] = None
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-C2"], "PARTIAL")
        d["hypotheses"]["H20-C2"]["panini_c1p_live_replay"]["monotone_thermal_regimes"]["compression_ratio_float"] = 1.0
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-C2"], "FALSIFIED")
        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-C2"]["khipu_tree_checksum"]["tamper_detected"] = 199
        d["hypotheses"]["H20-C2"]["khipu_tree_checksum"]["tamper_escapes"] = 1
        d = _sync_holm_and_verdicts(d)
        self.assertEqual(d["summary"]["verdicts"]["H20-C2"], "FALSIFIED")

    def test_08_document_envelope_sha_and_cli_paths(self) -> None:
        fix = v151.build_selftest_fixture()
        self.assertRaisesCode("BAD_ROOT", v151.validate_results_document, [])

        # Missing required top-level key
        d = copy.deepcopy(fix)
        del d["seed"]
        self.assertRaisesCode("MISSING_KEY", v151.validate_results_document, d)

        # Schema, prereg, energy, n_nulls exact boundary
        d_ok = copy.deepcopy(fix)
        d_ok["n_nulls"] = 100
        self.assertEqual(v151.validate_results_document(_resign(d_ok))["status"], "PASS")

        for field, bad_val, code in (
            ("schema", "wrong", "BAD_SCHEMA"),
            ("prereg_w20_sha256", "0" * 64, "BAD_PREREG"),
            ("energy_power_status", "CLAIMED", "BAD_ENERGY_STATUS"),
            ("n_nulls", 99, "TOO_FEW_NULLS"),
            ("n_nulls", 100.0, "TOO_FEW_NULLS"),
            ("hypotheses", [], "BAD_HYPS"),
            ("summary", [], "BAD_SUMMARY"),
        ):
            d = copy.deepcopy(fix)
            d[field] = bad_val
            self.assertRaisesCode(code, v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        del d["hypotheses"]["H20-C2"]
        self.assertRaisesCode("MISSING_HYP", v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        d["summary"]["holm_bonferroni_pvals"] = []
        self.assertRaisesCode("BAD_HOLM", v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        d["summary"]["holm_bonferroni_pvals"]["H20-A1"] = 0.5
        self.assertRaisesCode("HOLM_MISMATCH", v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-A1"]["p_holm"] = 0.5
        self.assertRaisesCode("HOLM_MISMATCH", v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        d["summary"]["verdicts"] = []
        self.assertRaisesCode("BAD_VERDICTS", v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        d["summary"]["verdicts"]["H20-B2"] = "CONFIRMED"
        self.assertRaisesCode("VERDICT_MISMATCH", v151.validate_results_document, d)

        d = copy.deepcopy(fix)
        d["hypotheses"]["H20-B2"]["verdict"] = "CONFIRMED"
        self.assertRaisesCode("VERDICT_MISMATCH", v151.validate_results_document, d)

        # Dual SHA tamper checks
        d = copy.deepcopy(fix)
        d["payload_sha256"] = "0" * 64
        self.assertRaisesCode("PAYLOAD_SHA_MISMATCH", v151.validate_results_document, d)
        d = copy.deepcopy(fix)
        d["results_sha256"] = "0" * 64
        self.assertRaisesCode("RESULTS_SHA_MISMATCH", v151.validate_results_document, d)

        # File check & CLI main()
        with tempfile.TemporaryDirectory() as td:
            p_ok = Path(td) / "ok.json"
            p_ok.write_text(json.dumps(fix), encoding="utf-8")
            p_bad = Path(td) / "bad.json"
            p_bad.write_text("{not json", encoding="utf-8")
            p_missing = Path(td) / "missing.json"

            self.assertEqual(v151.check_results_file(p_ok)["status"], "PASS")
            self.assertRaisesCode("READ_OR_JSON_ERR", v151.check_results_file, p_bad)
            self.assertRaisesCode("READ_OR_JSON_ERR", v151.check_results_file, p_missing)

            buf = io.StringIO()
            with mock.patch.object(sys, "stdout", buf):
                self.assertEqual(v151.main([]), 0)
            self.assertEqual(json.loads(buf.getvalue())["status"], "PASS")

            buf2 = io.StringIO()
            with mock.patch.object(sys, "stdout", buf2):
                self.assertEqual(v151.main(["--check", str(p_ok)]), 0)
            self.assertEqual(json.loads(buf2.getvalue())["status"], "PASS")

            err = io.StringIO()
            with mock.patch.object(sys, "stderr", err):
                self.assertEqual(v151.main(["--check", str(p_missing)]), 2)
            self.assertIn("READ_OR_JSON_ERR", err.getvalue())


if __name__ == "__main__":
    unittest.main()
