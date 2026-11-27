#!/usr/bin/env python3
"""Unit and fail-closed R5 governance tests for Track S182 Gemma-4 CPU prep (`WEIGHTS = 0`)."""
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

import s182_gemma4_prep as mod


class S182Gemma4PrepTests(unittest.TestCase):
    def test_selftest_bit_identical_and_codeword_syndrome(self) -> None:
        r1 = mod.run_selftest()
        r2 = mod.run_selftest()
        self.assertEqual(r1["status"], "PASS")
        self.assertEqual(r1, r2)
        self.assertEqual(mod.canonical_json_bytes(r1), mod.canonical_json_bytes(r2))
        self.assertEqual(r1["a16_codewords_verified"], 2048)
        self.assertEqual(r1["gemma4_layers"], 35)
        self.assertEqual(r1["gemma4_live_layer_2d_linears"], 275)
        self.assertLess(r1["vram_cpu_ple_a16_mib"], 6656.0)
        self.assertAlmostEqual((r1["phi4_qmc_root"] ** 5) - r1["phi4_qmc_root"] - 1.0, 0.0, places=9)

    def test_arch_spec_kv_sharing_and_double_mlp_boundaries(self) -> None:
        arch = mod.build_gemma4_35layer_arch_spec()
        layers = arch["layers"]
        self.assertEqual(len(layers), 35)
        # L0..14: independent/store, 4 attn projs, mlp=6144
        for i in range(15):
            self.assertFalse(layers[i]["is_kv_shared_layer"])
            self.assertEqual(layers[i]["live_attn_projs"], ["q_proj", "k_proj", "v_proj", "o_proj"])
            self.assertEqual(layers[i]["mlp_intermediate_size"], 6144)
        self.assertEqual(layers[13]["kv_sharing_mode"], "store")
        self.assertEqual(layers[14]["kv_sharing_mode"], "store")
        # L15..34: reuse, only q_proj and o_proj, mlp=12288
        for i in range(15, 35):
            self.assertTrue(layers[i]["is_kv_shared_layer"])
            self.assertEqual(layers[i]["kv_sharing_mode"], "reuse")
            self.assertEqual(layers[i]["live_attn_projs"], ["q_proj", "o_proj"])
            self.assertEqual(layers[i]["mlp_intermediate_size"], 12288)
        # Full attention every 5th layer (4, 9, 14, 19, 24, 29, 34) has head_dim=512
        for i in range(35):
            expected_hd = 512 if ((i + 1) % 5 == 0) else 256
            self.assertEqual(layers[i]["head_dim"], expected_hd)

    def test_fail_closed_controls(self) -> None:
        with self.assertRaises(mod.S182Error) as ctx_bom:
            mod.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(ctx_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S182Error) as ctx_crlf:
            mod.parse_json_bytes_strict(b'{"a":1}\r\n', "crlf")
        self.assertEqual(ctx_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S182Error) as ctx_syn_j:
            mod.parse_json_bytes_strict(b"{", "syn")
        self.assertEqual(ctx_syn_j.exception.code, "JSON_SYNTAX")

        with self.assertRaises(mod.S182Error) as ctx_dup:
            mod.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup")
        self.assertEqual(ctx_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S182Error) as ctx_nan:
            mod.parse_json_bytes_strict(b'{"a":NaN}', "nan")
        self.assertEqual(ctx_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S182Error) as ctx_a16:
            mod.check_a16_syndrome_py([0] * 15)
        self.assertEqual(ctx_a16.exception.code, "BAD_A16_LEN")

        with self.assertRaises(mod.S182Error) as ctx_phi:
            mod.plastic_ratio_float(0)
        self.assertEqual(ctx_phi.exception.code, "BAD_PLASTIC_DIM")

        with self.assertRaises(mod.S182Error) as ctx_es:
            mod.compute_es_snr_and_variance_stats(0, 6)
        self.assertEqual(ctx_es.exception.code, "BAD_ES_DIMS")

        with self.assertRaises(mod.S182Error) as ctx_curv:
            mod.compute_inverse_curvature_weights([1.0], clip_ratio=4.0)
        self.assertEqual(ctx_curv.exception.code, "BAD_CURV_ARGS")

        with self.assertRaises(mod.S182Error) as ctx_snr:
            mod.compute_inverse_curvature_weights([1.0, 0.0])
        self.assertEqual(ctx_snr.exception.code, "BAD_SNR_VAL")

        with self.assertRaises(mod.S182Error) as ctx_lay:
            mod.build_gemma4_35layer_arch_spec(num_layers=28)
        self.assertEqual(ctx_lay.exception.code, "BAD_GEMMA4_LAYERS")

        with self.assertRaises(mod.S182Error) as ctx_lt:
            mod.build_gemma4_35layer_arch_spec(layer_types=["sliding_attention"])
        self.assertEqual(ctx_lt.exception.code, "BAD_LAYER_TYPES")

    def test_check_artifact_rejects_symlinks_and_nonzero_syndrome(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad = root / "bad.json"
            bad.write_text(
                json.dumps(
                    {
                        "schema": mod.SCHEMA_MEASURE,
                        "representative_5layer_siliquant_a16_check": {
                            "total_syndrome_errors": 1,
                            "total_oob_groups": 0,
                        },
                        "architecture_35layer_map": {"all_layer_linears_compatible": True},
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(mod.S182Error) as ctx_syn:
                mod.check_json_artifact(bad)
            self.assertEqual(ctx_syn.exception.code, "NONZERO_SYNDROME")

            link = root / "sym.json"
            link.symlink_to(bad)
            with self.assertRaises(mod.S182Error) as ctx_sym:
                mod.check_json_artifact(link)
            self.assertEqual(ctx_sym.exception.code, "SYMLINK_FORBIDDEN")

            with self.assertRaises(mod.S182Error) as ctx_miss:
                mod.check_json_artifact(root / "missing.json")
            self.assertEqual(ctx_miss.exception.code, "MISSING_FILE")

            bad_schema = root / "unk.json"
            bad_schema.write_text('{"schema": "bad.v1"}\n', encoding="utf-8")
            with self.assertRaises(mod.S182Error) as ctx_unk:
                mod.check_json_artifact(bad_schema)
            self.assertEqual(ctx_unk.exception.code, "UNKNOWN_SCHEMA")

            bad_prereg = root / "prereg_bad.json"
            bad_prereg.write_text(
                json.dumps(
                    {
                        "schema": "aletheia.w22.preregistration.v2",
                        "kill_gates": {"KG-GM1": {}, "KG-GM2": {}, "KG-GM3": {}},
                        "hardware_and_governance_invariants": {
                            "weights_stored_in_expedition": 1,
                            "backprop_bytes": 0,
                            "secded_syndrome_tolerance": 0,
                        },
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(mod.S182Error) as ctx_w:
                mod.check_json_artifact(bad_prereg)
            self.assertEqual(ctx_w.exception.code, "BAD_WEIGHTS_INV")

    def test_cli_selftest_and_unknown_flag_fail_closed(self) -> None:
        buf_out = io.StringIO()
        buf_err = io.StringIO()
        with redirect_stdout(buf_out), redirect_stderr(buf_err):
            rc_ok = mod.main(["--selftest"])
            rc_bad = mod.main(["--bogus"])
        self.assertEqual(rc_ok, 0)
        self.assertEqual(json.loads(buf_out.getvalue())["status"], "PASS")
        self.assertNotEqual(rc_bad, 0)

    def test_live_artifacts_if_present(self) -> None:
        meas = mod.TRACK_DIR / "gemma4_cpu_prep_measurements.json"
        if meas.is_file():
            res = mod.check_json_artifact(meas)
            self.assertEqual(res["status"], "PASS")
        prereg = mod.TRACK_DIR / "PREREG_W22_GEMMA4_SILIQUANT.json"
        if prereg.is_file():
            res = mod.check_json_artifact(prereg)
            self.assertEqual(res["status"], "PASS")


if __name__ == "__main__":
    unittest.main(verbosity=2)
