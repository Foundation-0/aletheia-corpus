#!/usr/bin/env python3
"""Track S188 (`EXP-Q88`) R1-R5 Verification & Must-Fail Suite.

Strictly CPU-only, zero PyTorch, zero bare asserts, zero unseeded RNG,
deterministic across python3 -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s188_cloud_geom_probe as mod  # noqa: E402


class TestS188CloudGeom(unittest.TestCase):
    """Fail-closed R1-R5 tests for Track S188 Cellular Weight Cloud Probe."""

    def test_01_ast_purity_zero_torch_zero_asserts_zero_home_leaks(self) -> None:
        slash = chr(47)
        home_pat = re.compile(r"(?:" + slash + "ho" + "me" + slash + r"|" + slash + "Us" + "ers" + slash + r")[A-Za-z0-9._-]+")
        for fname in ("s188_cloud_geom_probe.py", "test_s188_cloud_geom.py"):
            raw = (TRACK_DIR / fname).read_bytes()
            self.assertNotIn(b"\r", raw, f"CRLF in {fname}")
            src = raw.decode("utf-8")
            self.assertIsNone(home_pat.search(src), f"home leak in {fname}")
            tree = ast.parse(src, filename=fname)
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

    def test_02_exact_foundations_theta_hadamard_and_sop16(self) -> None:
        ex = mod.verify_exact_foundations()
        self.assertEqual(ex["c16_codewords"], 2048)
        self.assertEqual(ex["c16_weight4"], 140)
        self.assertEqual(ex["orthogonal_rotations_verified"], 3)
        self.assertEqual(
            ex["a16_theta_ball_bounds"],
            {"40": 59, "44": 83, "48": 117, "52": 167, "56": 235, "60": 333},
        )
        self.assertEqual(ex["sop16_isoperimetric_ratios_q"]["hex_over_square_area_p2_sq"], "4/3")
        self.assertEqual(ex["sop16_isoperimetric_ratios_q"]["hex_over_triangle_area_p2_sq"], "9/4")

    def test_03_r5_strict_parsers_and_file_guards(self) -> None:
        with self.assertRaises(mod.S188Error) as c_bom:
            mod.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S188Error) as c_crlf:
            mod.parse_json_bytes_strict(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S188Error) as c_dup:
            mod.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S188Error) as c_nan:
            mod.parse_json_bytes_strict(b'{"a":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S188Error) as c_cli:
            mod.main(["--selftest", "--run-live"])
        self.assertEqual(c_cli.exception.code, "BAD_CLI_MODES")

        with tempfile.TemporaryDirectory(prefix="s188_r5_") as td:
            root = Path(td)
            real_f = root / "real.json"
            real_f.write_text('{"a": 1}\n', encoding="utf-8")
            sym_f = root / "sym.json"
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S188Error) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertEqual(c_sym.exception.code, "SYMLINK_FORBIDDEN")

            with self.assertRaises(mod.S188Error) as c_dir:
                mod.read_regular_bytes_nofollow(root)
            self.assertEqual(c_dir.exception.code, "NON_REGULAR_FILE")

    def test_04_selftest_determinism_permutation_invariance_and_rss(self) -> None:
        r1 = mod.run_selftest()
        r2 = mod.run_selftest()
        self.assertEqual(r1["deterministic_sha256"], r2["deterministic_sha256"])
        self.assertLess(r1["max_sm_sn_permutation_diff"], 1e-5)
        self.assertGreater(r1["synthetic_r_cell_var_ratio"], 2.0)
        self.assertGreater(r1["synthetic_test3_d1_bh4_fp16_db"], r1["synthetic_test3_a_bh4_fp16_db"])
        self.assertLess(mod._read_vmhwm_mib(), mod.RSS_LIMIT_MIB)

        # Exercise 2-regime varying m_bounds + OOB scale-bump loop explicitly (n_bisect=0 forces OOB branches)
        import numpy as np
        rng_o = np.random.default_rng(999)
        W_o = rng_o.standard_normal((128, 64), dtype=np.float32) * 0.2
        W_o[:, :16] *= 5.0
        perm_o = np.arange(64, dtype=np.int32)
        m_2reg_o = np.array([235, 235, 59, 59], dtype=np.int32)
        res_o = mod.quantize_a16_matrix(W_o, perm_o, "bh4", m_2reg_o, n_bisect=0, chunk_rows=32)
        self.assertEqual(res_o["syndrome_errors"], 0)
        self.assertEqual(res_o["oob_groups"], 0)
        self.assertGreater(res_o["sqnr_fp16_db"], 10.0)

    def test_05_r5_verdict_tamper_must_fail(self) -> None:
        prereg = mod.parse_json_bytes_strict(mod.read_regular_bytes_nofollow(mod.PREREG_PATH), "PREREG")
        prereg_sha = mod._sha256_file(mod.PREREG_PATH)
        inter_sha = mod._sha256_file(mod.INTERPOS_PATH)
        ex = mod.verify_exact_foundations()
        selftest_res = mod.run_selftest()
        self.assertIsNotNone(selftest_res)

        # Build a valid synthetic 29-matrix verdict object in temp file and test tamper rejections
        import numpy as np
        rng = np.random.default_rng(123)
        W = rng.standard_normal((32, 64), dtype=np.float32) * 0.05
        cn = np.linalg.norm(W, axis=0).astype(np.float64)
        Wn = W / np.maximum(cn, 1e-12).astype(np.float32)
        g = mod.analyze_matrix_geometry(Wn, cn, 32, n_label_perms=10, label_perm_seed=7, return_manifold=True)
        man = g.pop("_manifold")
        t3 = mod.run_test3_strategies(W, cn, man["p1"], man["p2"], man["cells16_angular"], 77)
        p_map = {k: 0.0099 for k in g if isinstance(g[k], float)}
        base_rec = {
            "model": "qwen25_1p5b",
            "layer": 1,
            "tensor_name": "t",
            "shape": [32, 64],
            "fro_norm": 1.0,
            "col_norm_cv": 0.1,
            "real_geometry": g,
            "vs_wishart": {"n_seeds": 100, "p_two_sided": p_map, "z_score": {}, "null_mean": {}, "null_std": {}},
            "vs_element_shuffled": {"n_seeds": 100, "p_two_sided": p_map, "z_score": {}, "null_mean": {}, "null_std": {}},
            "vs_row_shuffled": {"n_seeds": 25, "p_two_sided": p_map, "z_score": {}, "null_mean": {}, "null_std": {}},
            "test3_a16_arms": t3,
            "peak_rss_mib_so_far": 100.0,
            "elapsed_s": 0.1,
        }
        mats = []
        for idx in range(29):
            rc = copy.deepcopy(base_rec)
            rc["model"] = "qwen25_1p5b" if idx < 15 else "gemma4_e2b_it"
            rc["layer"] = [1, 14, 26][idx % 3] if idx < 15 else [1, 14, 34][idx % 3]
            mats.append(rc)

        v_ok = mod.evaluate_kill_gates(
            prereg=prereg,
            prereg_sha=prereg_sha,
            inter_sha=inter_sha,
            exact_foundations=ex,
            matrix_results=mats,
            total_elapsed_s=1.0,
        )

        with tempfile.TemporaryDirectory(prefix="s188_v_") as td:
            vp = Path(td) / "v.json"
            mod.write_json_strict(vp, v_ok)
            chk = mod.verify_verdict_file(vp)
            self.assertTrue(chk["verified"])

            # Tamper 1: mutate payload without updating sha
            v_bad1 = copy.deepcopy(v_ok)
            v_bad1["payload"]["overall_disposition"] = "TAMPERED"
            mod.write_json_strict(vp, v_bad1)
            with self.assertRaises(mod.S188Error) as e1:
                mod.verify_verdict_file(vp)
            self.assertEqual(e1.exception.code, "PAYLOAD_SHA_MISMATCH")

            # Tamper 2: mutate disposition AND recompute payload sha -> caught by KG re-derivation
            v_bad2 = copy.deepcopy(v_ok)
            v_bad2["payload"]["overall_disposition"] = "TAMPERED"
            v_bad2["deterministic_payload_sha256"] = mod._sha256_bytes(mod.canonical_json_bytes(v_bad2["payload"]))
            mod.write_json_strict(vp, v_bad2)
            with self.assertRaises(mod.S188Error) as e2:
                mod.verify_verdict_file(vp)
            self.assertEqual(e2.exception.code, "DISPOSITION_MISMATCH")

            # Tamper 3: nonzero syndrome error -> caught
            v_bad3 = copy.deepcopy(v_ok)
            v_bad3["payload"]["execution_policy"]["total_a16_syndrome_errors"] = 1
            v_bad3["deterministic_payload_sha256"] = mod._sha256_bytes(mod.canonical_json_bytes(v_bad3["payload"]))
            mod.write_json_strict(vp, v_bad3)
            with self.assertRaises(mod.S188Error) as e3:
                mod.verify_verdict_file(vp)
            self.assertEqual(e3.exception.code, "SYN_ERR_NONZERO")


if __name__ == "__main__":
    unittest.main(verbosity=2)
