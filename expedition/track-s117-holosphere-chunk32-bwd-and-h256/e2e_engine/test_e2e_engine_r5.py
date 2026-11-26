#!/usr/bin/env python3
"""Track S117 E2E Engine R5 Verification & Adversarial Refusal Suite (100% Pure Stdlib)."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

E2E_DIR = Path(__file__).resolve().parent
if str(E2E_DIR) not in sys.path:
    sys.path.insert(0, str(E2E_DIR))

import holosphere_v3_cuda_engine as v3_eng  # noqa: E402
import run_e2e_v3_inference as v3_inf  # noqa: E402


class TestHoloSphereV3E2EEngineR5(unittest.TestCase):
    """Pure-stdlib R5 gates for fused V3 training ext, real-weight A_16 inference, Razor, & Weft."""

    def test_01_ptxas_zero_spill_receipt_and_six_refusal_controls(self) -> None:
        res = v3_eng.verify_e2e_ptxas_receipt(E2E_DIR)
        self.assertGreaterEqual(res["total_kernels"], 12)
        self.assertEqual(res["zero_spill_kernels"], res["total_kernels"])
        self.assertGreaterEqual(res["units"]["training_ext"]["HMMA_16816"], 28)
        self.assertGreaterEqual(res["units"]["inference_runtime"]["RED_SYS"], 2)
        self.assertEqual(res["units"]["training_ext"]["LDL"], 0)
        self.assertEqual(res["units"]["inference_runtime"]["LDL"], 0)

        td = Path(tempfile.mkdtemp(prefix="s117_e2e_r5_"))
        self.addCleanup(lambda: shutil.rmtree(td, ignore_errors=True))
        shutil.copy2(E2E_DIR / v3_eng.EXT_CU_FILENAME, td / v3_eng.EXT_CU_FILENAME)
        shutil.copy2(E2E_DIR / v3_eng.INFER_CU_FILENAME, td / v3_eng.INFER_CU_FILENAME)
        rec_src = json.loads((E2E_DIR / v3_eng.PTXAS_RECEIPT_FILENAME).read_text(encoding="utf-8"))

        for code, mut in (
            ("E2E_PTXAS_ARCH", lambda r: r.__setitem__("arch", "sm_75")),
            ("E2E_NONZERO_SPILL", lambda r: r.__setitem__("nonzero_spill_kernels", 1)),
            ("E2E_CU_SHA_MISMATCH", lambda r: r["units"]["training_ext"].__setitem__("cu_sha256", "0" * 64)),
            ("E2E_KERNEL_SPILL", lambda r: r["units"]["training_ext"]["kernels"][0].__setitem__("spill_load_bytes", 4)),
            ("E2E_SASS_LOCAL", lambda r: r["units"]["inference_runtime"]["kernels"][0]["sass"].__setitem__("STL", 1)),
            ("E2E_SASS_L2BAR", lambda r: r["units"]["training_ext"]["sass_instruction_counts"].__setitem__("MEMBAR_GL", 1)),
        ):
            rec = json.loads(json.dumps(rec_src))
            mut(rec)
            (td / v3_eng.PTXAS_RECEIPT_FILENAME).write_text(json.dumps(rec), encoding="utf-8")
            with self.assertRaises(v3_eng.HoloSphereV3EngineError) as ctx:
                v3_eng.verify_e2e_ptxas_receipt(td)
            self.assertEqual(ctx.exception.code, code)

    def test_02_stdlib_a16_secded_razor_and_weft_pi16_rollback(self) -> None:
        res = v3_inf.run_stdlib_e2e_self_test()
        self.assertEqual(res["a16_clean_syndrome_errors"], 0)
        self.assertTrue(res["a16_sec_bit_exact_healed"])
        self.assertTrue(res["a16_ded_detected"])
        self.assertEqual(res["weft_pi16_bytes"], 16)
        self.assertEqual(res["razor_tier1_action"], "TIER1_SEC_INLINE_HEALED_MARGIN_UP")
        self.assertEqual(res["razor_tier2_action"], "TIER2_DED_ROLLBACK_AND_MARGIN_UP")
        self.assertEqual(res["razor_ded_latch_epochs"], 64)
        self.assertEqual(res["weft_rollback_receipt"]["rollback_token_u32"], 32)
        self.assertEqual(res["weft_rollback_receipt"]["rewound_tokens"], 8)

    def test_03_hygiene_zero_weights_zero_elf_zero_crlf_zero_leaks(self) -> None:
        bad = ("/" + "home/", "~" + "/", "/" + "dev/" + "null", "4" + "-mode")
        for p in sorted(E2E_DIR.iterdir()):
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
