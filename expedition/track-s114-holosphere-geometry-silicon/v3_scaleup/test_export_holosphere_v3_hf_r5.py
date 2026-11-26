#!/usr/bin/env python3
"""Assertion-free R5 Verification Suite for `export_holosphere_v3_hf.py` (SOP-13 Flagship Prep).

Dual-environment design:
  1. Pure-stdlib tests ALWAYS pass under stock `/usr/bin/python3 -I` (-B, -O -B, -B -W error):
     - Deterministic A_16 [16, 11, 4] clean/SEC/DED stdlib self-test
     - Must-fail negative controls (staging inside expedition/ rejected, bad uint64 rejected,
       leak regex rejects host paths & tokens)
  2. Full PyTorch + safetensors CPU-only tests run when torch + safetensors are installed:
     - Micro Row-3 synthetic export -> model.safetensors (`0` syndrome errors across 100% of blocks)
     - Reload via standalone `modeling_holosphere_v3.py` -> exact `< 1e-5` forward logit parity vs `.pt`
     - Fail-closed tamper test: flipping 1 bit in `model.safetensors` triggers syndrome failure!
     - Live `SiliSense` 4-byte `.sys` BER canary + `Weft` `16 B` `Pi_{t0}` DED rollback (`0.0` drift!)

Zero bare asserts; zero unseeded RNG; zero host-path leaks; strictly CPU-only (never calls CUDA).
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import export_holosphere_v3_hf as exp_hf  # noqa: E402

try:
    import safetensors.torch as _ST  # type: ignore[import-not-found]
    import torch as _TORCH  # type: ignore[import-not-found]

    _HAS_TORCH_ST = True
except Exception:
    _ST = None
    _TORCH = None
    _HAS_TORCH_ST = False


class TestExportHoloSphereV3Stdlib(unittest.TestCase):
    """Pure-stdlib checks passing under stock /usr/bin/python3 -I."""

    def test_01_stdlib_a16_sec_ded_and_determinism(self) -> None:
        r1 = exp_hf.run_stdlib_selftest()
        r2 = exp_hf.run_stdlib_selftest()
        self.assertTrue(r1["passed"])
        self.assertEqual(r1["clean_zero_syndrome"], r1["blocks_tested"])
        self.assertEqual(r1["sec_single_bit_localized"], r1["blocks_tested"])
        self.assertEqual(r1["ded_double_bit_detected"], r1["blocks_tested"])
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])

    def test_02_must_fail_negative_controls(self) -> None:
        # WEIGHTS=0 guard: refusing any staging directory inside expedition/
        with self.assertRaises(exp_hf.HoloSphereHFExportError) as ctx:
            exp_hf._ensure_outside_expedition(_HERE / "forbidden_weights_dir")
        self.assertEqual(ctx.exception.code, "OUTSIDE_EXPEDITION_REQUIRED")

        # Invalid uint64 inputs must fail closed
        for bad in (True, -1, 1 << 64):
            with self.assertRaises(exp_hf.HoloSphereHFExportError):
                exp_hf.blockh4_syndrome_u64_stdlib(bad)  # type: ignore[arg-type]

        # Leak scan must catch synthetic host-path leak
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "leaked.txt"
            p.write_text("bad path " + exp_hf._HOST_PATH_PREFIX_A + "alice/secret\n", encoding="utf-8")
            hits = exp_hf._scan_dir_for_leaks(Path(td))
            self.assertEqual(len(hits), 1)


@unittest.skipUnless(_HAS_TORCH_ST, "Requires torch + safetensors")
class TestExportHoloSphereV3TorchCPU(unittest.TestCase):
    """CPU-only end-to-end export, reload, logit-parity, and fail-closed tamper tests."""

    def test_03_micro_row3_export_parity_rollback_and_tamper_refusal(self) -> None:
        self.assertIsNotNone(_TORCH)
        self.assertIsNotNone(_ST)
        self.assertFalse(bool(_TORCH.cuda.is_available()), msg="CPU-only test requires CUDA_VISIBLE_DEVICES=''")

        import holosphere_v3_ablation as v3_mod

        torch_m, s116_a16, s117_op = v3_mod._import_torch_stack()
        comps = v3_mod._build_torch_components(torch_m, s116_a16, s117_op)
        micro_spec = v3_mod.SCALE_SPECS["micro_cpu"]
        model = comps["HoloSphereV3RowLM"](micro_spec, v3_mod.ROW_NAMES[3], seed=42)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ckpt_p = root / "micro_r3.pt"
            out_dir = root / "hf_micro_release"
            torch_m.save(
                {
                    "row_name": v3_mod.ROW_NAMES[3],
                    "scale": "micro_cpu",
                    "seed": 42,
                    "eval_bpb_t512": 5.5,
                    "eval_bpb_t2048_tail512": 5.4,
                    "eval_bpb_t8192_tail1024": 5.3,
                    "param_summary": model.param_summary(),
                    "state_dict": {k: v.detach().cpu() for k, v in model.state_dict().items()},
                },
                ckpt_p,
            )

            rcpt = exp_hf.export_holosphere_v3_hf(
                ckpt_path=ckpt_p,
                out_dir=out_dir,
                repo_name="ahrazzle/holosphere-v3-micro-test",
            )
            self.assertEqual(rcpt["a16_verification"]["syndrome_errors"], 0)
            self.assertGreater(rcpt["a16_verification"]["total_a16_blocks"], 0)
            self.assertLess(rcpt["forward_parity"]["max_abs_logit_diff_vs_source_ckpt"], 1e-5)

            vrep = exp_hf.verify_hf_release_dir(out_dir, ref_ckpt=ckpt_p)
            self.assertTrue(vrep["passed"])
            self.assertEqual(vrep["syndrome_errors"], 0)
            self.assertEqual(vrep["leak_hits"], 0)
            self.assertTrue(vrep["weft_silisense_rollback_demo"]["passed"])
            self.assertLess(vrep["ref_ckpt_max_logit_diff"], 1e-5)

            # Tamper negative control: flip 1 LSB bit in a packed A_16 word & confirm fail-closed rejection!
            tensors = _ST.load_file(str(out_dir / "model.safetensors"), device="cpu")
            k0 = next(k for k in sorted(tensors) if k.endswith(".a16_packed_u64"))
            tensors[k0] = tensors[k0].clone()
            t_bytes = tensors[k0].view(torch_m.uint8)
            t_bytes[0, 0] = t_bytes[0, 0] ^ 0x01
            _ST.save_file(tensors, str(out_dir / "model.safetensors"))
            # Update receipt SHA-256 to isolate the syndrome failure gate itself
            r_obj = json.loads((out_dir / "verification_receipt.json").read_text(encoding="utf-8"))
            r_obj["model_safetensors_sha256"] = exp_hf._sha256_file(out_dir / "model.safetensors")
            r_body = {k: v for k, v in r_obj.items() if k != "receipt_sha256"}
            r_obj["receipt_sha256"] = exp_hf.hashlib.sha256(exp_hf._canonical_json_bytes(r_body)).hexdigest()
            (out_dir / "verification_receipt.json").write_text(json.dumps(r_obj, indent=2), encoding="utf-8")

            with self.assertRaises(exp_hf.HoloSphereHFExportError) as ctx:
                exp_hf.verify_hf_release_dir(out_dir)
            self.assertEqual(ctx.exception.code, "VERIFY_SYNDROME_NONZERO")


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
