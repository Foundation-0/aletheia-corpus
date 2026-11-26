#!/usr/bin/env python3
"""Track S117 V3 Frontier R5 Verification & Adversarial Refusal Suite (100% Pure Stdlib)."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

V3_DIR = Path(__file__).resolve().parent
if str(V3_DIR) not in sys.path:
    sys.path.insert(0, str(V3_DIR))

import s117_v3_frontier_cpu_ref as v3  # noqa: E402


class TestS117V3FrontierR5(unittest.TestCase):
    """R5 tests for 0-POPC dual-SWAR SECDED, W10-OBS-61 Double-Woodbury HMMA, & ptxas receipt."""

    def test_01_dual_swar_secded_exhaustive_65536_words_zero_fp_fn(self) -> None:
        res = v3.verify_dual_swar_secded_exhaustive()
        self.assertEqual(res["words_exhaustively_checked"], 65536)
        self.assertEqual(res["valid_codewords"], 2048)
        self.assertEqual(res["false_positives"], 0)
        self.assertEqual(res["false_negatives"], 0)
        self.assertEqual(res["pair_errors"], 0)

    def test_02_w10_obs_61_double_woodbury_symmetric_gram_t64_fp64(self) -> None:
        res = v3.verify_w10_obs_61_double_woodbury_gram_stdlib()
        self.assertEqual(res["seq_len"], 64)
        self.assertTrue(res["symmetric_gram_verified"])
        self.assertLess(res["worst_diff_vs_ref"], 1e-13)

    def test_03_ptxas_v3_zero_spill_receipt_and_refusal_controls(self) -> None:
        res = v3.verify_v3_ptxas_receipt(V3_DIR)
        self.assertEqual(res["total_kernels"], 2)
        self.assertEqual(res["zero_spill_kernels"], 2)
        self.assertLessEqual(res["v3_d512_registers"], 80)
        self.assertGreaterEqual(res["v3_d512_idp4a"], 16)
        self.assertEqual(res["v3_d512_red_sys"], 1)
        self.assertLessEqual(res["chunk32_bwd_wmma_registers"], 128)
        self.assertEqual(res["chunk32_bwd_wmma_smem_bytes"], 6336)
        self.assertGreaterEqual(res["chunk32_bwd_wmma_hmma_16816"], 28)
        self.assertLessEqual(res["chunk32_bwd_wmma_shfl"], 100)
        self.assertEqual(res["sass_LDL"], 0)
        self.assertEqual(res["sass_STL"], 0)
        self.assertEqual(res["sass_ATOMG_GPU"], 0)
        self.assertEqual(res["sass_MEMBAR_GL"], 0)

        td = Path(tempfile.mkdtemp(prefix="s117_v3_r5_"))
        self.addCleanup(lambda: shutil.rmtree(td, ignore_errors=True))
        shutil.copy2(V3_DIR / v3.CU_FILENAME, td / v3.CU_FILENAME)
        rec_src = json.loads((V3_DIR / v3.PTXAS_FILENAME).read_text(encoding="utf-8"))

        for code, mut in (
            ("V3_PTXAS_SHA", lambda r: r.__setitem__("cu_sha256", "0" * 64)),
            ("V3_NONZERO_SPILL", lambda r: r.__setitem__("nonzero_spill_kernels", 1)),
            ("V3_SPILL", lambda r: r["kernels"][0].__setitem__("spill_store_bytes", 8)),
            ("V3_SASS_LOCAL", lambda r: r["sass_instruction_counts"].__setitem__("LDL", 1)),
            ("V3_SASS_L2BAR", lambda r: r["sass_instruction_counts"].__setitem__("MEMBAR_GL", 1)),
        ):
            rec = json.loads(json.dumps(rec_src))
            mut(rec)
            (td / v3.PTXAS_FILENAME).write_text(json.dumps(rec), encoding="utf-8")
            with self.assertRaises(v3.S117V3Error) as ctx:
                v3.verify_v3_ptxas_receipt(td)
            self.assertEqual(ctx.exception.code, code)

    def test_04_hygiene_zero_weights_zero_elf_zero_crlf_zero_leaks(self) -> None:
        bad = ("/" + "home/", "~" + "/", "/" + "dev/" + "null", "4" + "-mode")
        for p in sorted(V3_DIR.iterdir()):
            if not p.is_file():
                continue
            self.assertNotIn(p.suffix.lower(), (".so", ".o", ".a", ".pt", ".pth", ".ckpt", ".safetensors", ".bin"))
            raw = p.read_bytes()
            self.assertNotEqual(raw[:4], b"\x7fELF", p.name)
            self.assertNotIn(b"\r", raw, p.name)
            low = raw.decode("utf-8").lower()
            for tok in bad:
                self.assertNotIn(tok, low, f"forbidden token {tok!r} in {p.name}")


if __name__ == "__main__":
    unittest.main()
