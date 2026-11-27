#!/usr/bin/env python3
"""Unit and fail-closed governance tests for Track S179 CPU tomography prep (`WEIGHTS = 0`)."""
from __future__ import annotations

import io
import json
import math
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import s179_cpu_tomography_prep as mod


class S179CpuPrepTests(unittest.TestCase):
    def test_selftest_bit_identical_and_snr_identities(self) -> None:
        r1 = mod.run_selftest()
        r2 = mod.run_selftest()
        self.assertEqual(r1["status"], "PASS")
        self.assertEqual(r1, r2)
        self.assertEqual(mod.canonical_json_bytes(r1), mod.canonical_json_bytes(r2))
        self.assertAlmostEqual(r1["d_over_p_b1"], 1089536.0 / 6.0, places=9)
        self.assertAlmostEqual(r1["d_over_p_b2"], 544768.0 / 6.0, places=9)
        self.assertAlmostEqual(r1["snr_ratio_b2_over_b1"], math.sqrt(2.0), places=5)
        self.assertEqual(r1["n_countdown_train_prompts"], 16)

    def test_inverse_curvature_weights_properties_and_fail_closed(self) -> None:
        snr = [18.9, 1.68, 0.35, 0.30, 0.96]
        w = mod.compute_inverse_curvature_weights(snr, clip_ratio=4.0)
        self.assertEqual(len(w), len(snr))
        self.assertAlmostEqual(sum(w) / float(len(w)), 1.0, places=12)
        self.assertGreater(w[3], w[0])
        self.assertGreater(w[3], w[4])
        # Clipping caps max/min at clip_ratio^2
        self.assertLessEqual(max(w) / min(w), 16.0 + 1e-9)

        with self.assertRaises(mod.S179Error) as ctx_bad:
            mod.compute_inverse_curvature_weights([1.0, 0.0], clip_ratio=4.0)
        self.assertEqual(ctx_bad.exception.code, "BAD_SNR_VAL")

        with self.assertRaises(mod.S179Error) as ctx_dims:
            mod.compute_es_snr_and_variance_stats(0, 6)
        self.assertEqual(ctx_dims.exception.code, "BAD_ES_DIMS")

    def test_countdown_prompts_disjoint_from_demos_and_deterministic(self) -> None:
        p1 = mod.build_countdown_train_prompts(seed=mod.TRAIN_SPLIT_SEED, n_items=16)
        p2 = mod.build_countdown_train_prompts(seed=mod.TRAIN_SPLIT_SEED, n_items=16)
        self.assertEqual(p1, p2)
        self.assertEqual(len(set(p1)), 16)
        for p in p1:
            self.assertNotIn("Target: 13 ->", p.split("\n")[-1])
            self.assertNotIn("Target: 30 ->", p.split("\n")[-1])
            self.assertNotIn("Target: 11 ->", p.split("\n")[-1])

    def test_strict_json_parser_fail_closed(self) -> None:
        with self.assertRaises(mod.S179Error) as ctx_bom:
            mod.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(ctx_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S179Error) as ctx_crlf:
            mod.parse_json_bytes_strict(b'{"a":1}\r\n', "crlf")
        self.assertEqual(ctx_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S179Error) as ctx_dup:
            mod.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup")
        self.assertEqual(ctx_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S179Error) as ctx_nan:
            mod.parse_json_bytes_strict(b'{"a":NaN}', "nan")
        self.assertEqual(ctx_nan.exception.code, "JSON_NONFINITE")

    def test_check_measurements_rejects_tampered_and_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad = root / "bad.json"
            bad.write_text(
                json.dumps(
                    {
                        "schema": mod.SCHEMA_MEASURE,
                        "siliquant_a16_residual_tomography": {
                            "total_quantized_layers": 196,
                            "total_syndrome_errors": 1,
                        },
                        "qwen15b_laminar_profile_general_8x256": {
                            "trajectory": {"per_layer": {"step_norm_rel": [0.5] * 28}}
                        },
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(mod.S179Error) as ctx_syn:
                mod.check_measurements_file(bad)
            self.assertEqual(ctx_syn.exception.code, "NONZERO_SYNDROME")

            link = root / "sym.json"
            link.symlink_to(bad)
            with self.assertRaises(mod.S179Error) as ctx_sym:
                mod.check_measurements_file(link)
            self.assertEqual(ctx_sym.exception.code, "SYMLINK_FORBIDDEN")

    def test_cli_selftest_and_unknown_flag_fail_closed(self) -> None:
        buf_out = io.StringIO()
        buf_err = io.StringIO()
        with redirect_stdout(buf_out), redirect_stderr(buf_err):
            rc_ok = mod.main(["--selftest"])
            rc_bad = mod.main(["--bogus-flag"])
        self.assertEqual(rc_ok, 0)
        self.assertEqual(json.loads(buf_out.getvalue())["status"], "PASS")
        self.assertNotEqual(rc_bad, 0)

    def test_live_measurements_artifact_if_present(self) -> None:
        meas = mod.TRACK_DIR / "cpu_prep_measurements.json"
        if meas.is_file():
            res = mod.check_measurements_file(meas)
            self.assertEqual(res["status"], "PASS")
            self.assertEqual(res["layers"], 28)
            self.assertEqual(res["syndrome_errors"], 0)


if __name__ == "__main__":
    unittest.main()
