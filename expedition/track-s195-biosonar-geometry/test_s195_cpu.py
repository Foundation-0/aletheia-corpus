#!/usr/bin/env python3
"""Track S195 (`EXP-Q91`) R1-R5 Verification & Must-Fail Test Suite.

Strictly CPU-only, zero PyTorch, zero Claude, zero bare asserts, zero unseeded RNG,
deterministic across python3 -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import ast
import copy
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import numpy as np  # noqa: E402
import s195_biosonar_probe as mod  # noqa: E402


class TestS195BiosonarCpu(unittest.TestCase):
    """Fail-closed R1-R5 tests for Track S195 Biosonar Tomography Probe."""

    def test_01_ast_purity_zero_torch_zero_asserts_zero_leaks(self) -> None:
        slash = chr(47)
        home_pat = re.compile(r"(?:" + slash + "ho" + "me" + slash + r"|" + slash + "Us" + "ers" + slash + r")[A-Za-z0-9._-]+")
        tilde_pat = re.compile(r"(?:^|[\s(`\"'])~" + slash + r"[A-Za-z0-9._/-]+")
        top_defs_by_file: dict[str, set[str]] = {}

        for fname in ("s195_biosonar_probe.py", "test_s195_cpu.py"):
            raw = (TRACK_DIR / fname).read_bytes()
            self.assertNotIn(b"\r", raw, f"CRLF in {fname}")
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {fname}")
            src = raw.decode("utf-8")
            self.assertIsNone(home_pat.search(src), f"home leak in {fname}")
            self.assertIsNone(tilde_pat.search(src), f"tilde path in {fname}")
            tree = ast.parse(src, filename=fname)
            top_defs_by_file[fname] = {
                n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))
            }
            for node in ast.walk(tree):
                self.assertFalse(isinstance(node, ast.Assert), f"bare assert in {fname}")
                if isinstance(node, ast.Import):
                    for al in node.names:
                        self.assertNotEqual(al.name.split(".")[0], "torch", f"torch import in {fname}")
                elif isinstance(node, ast.ImportFrom):
                    self.assertNotEqual((node.module or "").split(".")[0], "torch", f"torch import in {fname}")
                elif isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Attribute) and node.func.attr == "default_rng":
                        self.assertGreater(len(node.args) + len(node.keywords), 0, f"unseeded default_rng in {fname}")

        cross_dups = top_defs_by_file["s195_biosonar_probe.py"] & top_defs_by_file["test_s195_cpu.py"]
        self.assertEqual(cross_dups, set(), f"cross-file AST_DUP_DEF: {cross_dups}")

        prereg_raw = mod.read_regular_bytes_nofollow(mod.PREREG_PATH)
        prereg_txt = prereg_raw.decode("utf-8")
        self.assertNotIn(b"\r", prereg_raw)
        self.assertIsNone(home_pat.search(prereg_txt))
        self.assertIsNone(tilde_pat.search(prereg_txt))

    def test_02_kg_sonar_4_pure_q_oracles_and_r5_controls(self) -> None:
        ex = mod.verify_kg_sonar_4_exact_q(run_tamper_controls=True)
        self.assertTrue(ex["pure_q_zero_floats"])
        self.assertEqual(ex["c16_codewords"], 2048)
        self.assertEqual(ex["c16_weight4"], 140)
        self.assertEqual(
            ex["a16_theta_ball_bounds"],
            {"40": 59, "44": 83, "48": 117, "52": 167, "56": 235, "60": 333},
        )
        self.assertEqual(ex["had16_3_minimax_t6_q"], "-3/7")
        self.assertEqual(ex["sylvester_h16_t6_q"], "-1/3")
        self.assertEqual(ex["kozyrev_vladimirov_2adic_eigenfunctions_verified"], 78)
        self.assertEqual(ex["sop16_al_farabi_exact_q"]["zalzal_product_q"], "27/22")
        self.assertEqual(ex["sop16_al_farabi_exact_q"]["farabi_tetrachord_q"], "4/3")
        self.assertEqual(ex["sop16_al_farabi_exact_q"]["pythagorean_comma_q"], "531441/524288")
        self.assertTrue(ex["sop16_al_farabi_exact_q"]["all_six_intervals_outside_12tet_grid"])
        self.assertEqual(ex["sop16_ibn_al_haytham_vs_grin_exact_q"]["homogeneous_spherical_aberration_delta_q"], "3/8")
        self.assertEqual(ex["sop16_ibn_al_haytham_vs_grin_exact_q"]["grin_symplectic_det_q"], "1")
        self.assertEqual(ex["sop16_ibn_al_haytham_vs_grin_exact_q"]["grin_16step_invariant_drift_q"], "0")
        self.assertEqual(len(ex["r5_tamper_controls_killed"]), 4)

    def test_03_r5_strict_parsers_cli_nofollow_and_a16_integrity(self) -> None:
        with self.assertRaises(mod.S195Error) as c_bom:
            mod.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S195Error) as c_crlf:
            mod.parse_json_bytes_strict(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S195Error) as c_dup:
            mod.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S195Error) as c_nan:
            mod.parse_json_bytes_strict(b'{"a":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S195Error) as c_cli:
            mod.main_s195_probe(["--selftest", "--run-live"])
        self.assertEqual(c_cli.exception.code, "BAD_CLI_MODES")

        with tempfile.TemporaryDirectory(prefix="s195_r5_") as td:
            root = Path(td)
            real_f = root / "real.json"
            real_f.write_text('{"a": 1}\n', encoding="utf-8")
            sym_f = root / "sym.json"
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S195Error) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertEqual(c_sym.exception.code, "SYMLINK_FORBIDDEN")

            with self.assertRaises(mod.S195Error) as c_dir:
                mod.read_regular_bytes_nofollow(root)
            self.assertEqual(c_dir.exception.code, "NON_REGULAR_FILE")

        rng = np.random.default_rng(19577)
        x64 = rng.standard_normal((64, 64))
        for op in ("OpA_Identity", "OpB_Global_Had16_3_and_H64", "OpC_Haar", "OpC_Kozyrev_Haar", "OpC_Daubechies4", "OpC_Slepian_Packet_4x16"):
            res = mod.eval_operator_4bpw(x64, op, adaptive=True)
            self.assertEqual(res["syndrome_errors"], 0)
            self.assertEqual(res["oob_groups"], 0)
            self.assertGreater(res["sqnr_db"], 15.0)

    def test_04_selftest_determinism_and_rss(self) -> None:
        r1 = mod.run_selftest()
        r2 = mod.run_selftest()
        self.assertEqual(r1["deterministic_sha256"], r2["deterministic_sha256"])
        self.assertLess(r1["payload"]["max_ortho_f64_err"], 1e-12)
        self.assertGreater(r1["payload"]["synthetic_slepian_vs_iaaft_gain"], 0.05)
        self.assertGreater(
            r1["payload"]["synthetic_kv_slepian_pkt64_db"],
            r1["payload"]["synthetic_kv_had64_db"] + 1.5,
        )
        self.assertLess(mod._read_vmhwm_mib(), mod.RSS_LIMIT_MIB)

    def test_05_live_verdict_check_and_r5_tamper_controls(self) -> None:
        self.assertTrue(mod.VERDICT_PATH.is_file(), "STAGE1_VERDICT.json missing")
        self.assertTrue(mod.REPORT_PATH.is_file(), "STAGE1_REPORT.md missing")
        chk = mod.verify_verdict_file(mod.VERDICT_PATH)
        self.assertTrue(chk["verified"])
        self.assertEqual(chk["overall_disposition"], "STAGE1_COMPLETE_VERIFIED")

        live_obj = mod.parse_json_bytes_strict(mod.read_regular_bytes_nofollow(mod.VERDICT_PATH), "LIVE")

        def _expect_tamper(code: str, mut_fn: object) -> None:
            bad = copy.deepcopy(live_obj)
            mut_fn(bad)  # type: ignore[operator]
            with tempfile.TemporaryDirectory(prefix="s195_vt_") as td:
                vp = Path(td) / "v.json"
                mod.write_json_strict(vp, bad)
                with self.assertRaises(mod.S195Error) as exc:
                    mod.verify_verdict_file(vp)
                self.assertEqual(exc.exception.code, code)

        # Tamper 1: mutate disposition without updating deterministic_payload_sha256
        _expect_tamper("PAYLOAD_SHA_MISMATCH", lambda d: d["payload"].__setitem__("overall_disposition", "FORGED"))

        # Tamper 2: mutate disposition AND recompute sha -> caught by Kill-Gate re-derivation
        def _mut_disp_rehash(d: dict) -> None:
            d["payload"]["overall_disposition"] = "FORGED"
            d["deterministic_payload_sha256"] = mod._sha256_bytes(mod.canonical_json_bytes(d["payload"]))

        _expect_tamper("DISPOSITION_MISMATCH", _mut_disp_rehash)

        # Tamper 3: nonzero syndrome error -> caught
        def _mut_syn(d: dict) -> None:
            d["payload"]["kg_sonar_2"]["total_a16_syndrome_errors"] = 1
            d["deterministic_payload_sha256"] = mod._sha256_bytes(mod.canonical_json_bytes(d["payload"]))

        _expect_tamper("SYN_ERR_NONZERO", _mut_syn)

        # Tamper 4: mutate pure-Q value -> caught by live KG-SONAR-4 recompute
        def _mut_q(d: dict) -> None:
            d["payload"]["exact_q_kg_sonar_4"]["c16_weight4"] = 999
            d["deterministic_payload_sha256"] = mod._sha256_bytes(mod.canonical_json_bytes(d["payload"]))

        _expect_tamper("KG4_EXACT_Q_MISMATCH", _mut_q)

        # Tamper 5: mutate execution policy -> caught
        def _mut_exec(d: dict) -> None:
            d["payload"]["execution_policy"]["zero_pytorch"] = False
            d["deterministic_payload_sha256"] = mod._sha256_bytes(mod.canonical_json_bytes(d["payload"]))

        _expect_tamper("EXEC_POLICY_MISMATCH", _mut_exec)


def main_test_s195_cpu() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS195BiosonarCpu)
    res = unittest.TextTestRunner(stream=sys.stderr, verbosity=2).run(suite)
    if res.wasSuccessful():
        sys.stdout.write("S195_TEST_SUITE_OK 5/5\n")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main_test_s195_cpu())
