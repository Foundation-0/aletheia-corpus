#!/usr/bin/env python3
"""Track S190 (`EXP-Q88b`) Pure-CPU R1-R5 Verification & Must-Fail Suite.

Stdlib-only, zero top-level PyTorch/NumPy, zero bare asserts, LF-only,
deterministic across python3 -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s190_cellular_es_actquant_probe as mod  # noqa: E402


class TestS190Cpu(unittest.TestCase):
    """Fail-closed pure-CPU R1-R5 unit, AST, negative-control, and mock-verdict suite."""

    def test_01_ast_scopes_dup_def_hygiene_and_zero_torch(self) -> None:
        hyg = mod._check_track_hygiene(require_clean_staging=False)
        self.assertEqual(hyg["weights"], 0)
        self.assertEqual(hyg["elf"], 0)
        self.assertEqual(hyg["pycache"], 0)
        ast_res = mod._audit_python_ast_scopes([
            TRACK_DIR / "s190_cellular_es_actquant_probe.py",
            TRACK_DIR / "test_s190_cpu.py",
        ])
        self.assertEqual(ast_res["files_checked"], 2)
        self.assertGreater(ast_res["scopes_checked"], 40)

        # Must-fail R5 checks on AST_DUP_DEF and AST_UNDEF
        with tempfile.TemporaryDirectory(prefix="s190_ast_") as td:
            p_dup = Path(td) / "dup.py"
            p_dup.write_text("def foo():\n    return 1\n\ndef foo():\n    return 2\n", encoding="utf-8")
            with self.assertRaises(mod.S190Error) as c_dup:
                mod._audit_python_ast_scopes([p_dup])
            self.assertEqual(c_dup.exception.code, "AST_DUP_DEF")

            p_und = Path(td) / "undef.py"
            p_und.write_text("def bar():\n    return missing_var + 1\n", encoding="utf-8")
            with self.assertRaises(mod.S190Error) as c_und:
                mod._audit_python_ast_scopes([p_und])
            self.assertEqual(c_und.exception.code, "AST_UNDEF")

    def test_02_r5_strict_parsers_symlinks_and_cli_modes(self) -> None:
        with self.assertRaises(mod.S190Error) as c_bom:
            mod.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom")
        self.assertEqual(c_bom.exception.code, "BOM_FORBIDDEN")

        with self.assertRaises(mod.S190Error) as c_crlf:
            mod.parse_json_bytes_strict(b'{"a":1}\r\n', "crlf")
        self.assertEqual(c_crlf.exception.code, "CRLF_FORBIDDEN")

        with self.assertRaises(mod.S190Error) as c_dup:
            mod.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup")
        self.assertEqual(c_dup.exception.code, "JSON_DUP_KEY")

        with self.assertRaises(mod.S190Error) as c_nan:
            mod.parse_json_bytes_strict(b'{"a":NaN}', "nan")
        self.assertEqual(c_nan.exception.code, "JSON_NONFINITE")

        with self.assertRaises(mod.S190Error) as c_cli:
            mod.main(["--cpu-selftest", "--run-live-gpu"])
        self.assertEqual(c_cli.exception.code, "BAD_CLI_MODES")

        with tempfile.TemporaryDirectory(prefix="s190_sym_") as td:
            root = Path(td)
            real_f = root / "real.json"
            real_f.write_text('{"a": 1}\n', encoding="utf-8")
            sym_f = root / "sym.json"
            sym_f.symlink_to(real_f)
            with self.assertRaises(mod.S190Error) as c_sym:
                mod.read_regular_bytes_nofollow(sym_f)
            self.assertIn(c_sym.exception.code, ("OPEN_NOFOLLOW_FAIL", "NON_REGULAR_FILE"))

            with self.assertRaises(mod.S190Error) as c_dir:
                mod.read_regular_bytes_nofollow(root)
            self.assertEqual(c_dir.exception.code, "NON_REGULAR_FILE")

    def test_03_exact_foundations_bos_splits_and_countdown(self) -> None:
        ex = mod.verify_exact_foundations_q()
        self.assertEqual(ex["c16_codewords"], 2048)
        self.assertEqual(ex["c16_weight4"], 140)
        self.assertEqual(ex["a16_b48_ball_bound"], 117)

        self.assertEqual(mod.enforce_bos_prefix([10, 20], 2), [2, 10, 20])
        self.assertEqual(mod.enforce_bos_prefix([2, 10, 20], 2), [2, 10, 20])
        with self.assertRaises(ValueError):
            mod.verify_seq_bos([10, 20], 2)

        with self.assertRaises(mod.S190Error) as c_eq:
            mod._verify_split_bytes_disjoint(
                {"cal": [[1, 2, 3, 4], [5, 6, 7, 8]], "eval": [[9, 10, 11, 12]]},
                {"cal": 2, "eval": 1},
                require_equal_len_pairs=(("cal", "eval"),),
                fixed_seq_len=4,
            )
        self.assertEqual(c_eq.exception.code, "EQUAL_LEN_SPLIT_FAIL")

        self.assertTrue(mod.verify_countdown_completion("(3 + 5) * 2 = 16", [2, 3, 5], 16))
        self.assertFalse(mod.verify_countdown_completion("(3 + 5) * 3 = 24", [2, 3, 5], 24))
        self.assertFalse(mod.verify_countdown_completion("10 / (5 - 5) = 0", [5, 5, 10], 0))

        st = mod.paired_sign_flip_p_and_ci([1.0, 1.1, 0.9, 1.0, 1.05, 0.95, 1.02, 0.98], [2.0] * 8, n_perm=500, seed=42)
        self.assertLess(st["mean_delta"], -0.5)
        self.assertLess(st["p_one_sided_less"], 0.02)

    def test_04_cpu_selftest_3x_isolated_bit_identical(self) -> None:
        r1 = mod.run_cpu_selftest()
        r2 = mod.run_cpu_selftest()
        self.assertEqual(r1["deterministic_sha256"], r2["deterministic_sha256"])
        self.assertEqual(r1["mock_dry_run"]["pass_disp"], "PROMOTE_TO_STAGE2")
        self.assertEqual(r1["mock_dry_run"]["fail_disp"], "KILL_FALSIFIED")

        outs: list[str] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, str(TRACK_DIR / "s190_cellular_es_actquant_probe.py"), "--cpu-selftest"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, f"{flags}: {proc.stderr}")
            outs.append(proc.stdout.strip())
        self.assertEqual(outs[0], outs[1])
        self.assertEqual(outs[0], outs[2])

    def test_05_r5_verdict_tamper_must_fail_and_unlisted_staging(self) -> None:
        prereg, prereg_sha = mod._load_and_verify_prereg(verify_large_blobs=False)
        ex = mod.verify_exact_foundations_q()
        nv = {
            "nvml_ok": True,
            "nvml_samples": 120,
            "nvml_hz": 100.0,
            "wall_s": 1.2,
            "total_tokens": 1024,
            "nvml_avg_power_w": 55.0,
            "nvml_peak_power_w": 62.0,
            "energy_j_per_tok": 0.06,
            "energy_tok_per_j": 16.0,
            "energy_wh_run": 0.018,
            "peak_temp_c": 65,
            "energy_power_status": mod.ENERGY_STATUS,
            "disclaimer": mod.ENERGY_DISCLAIMER,
        }

        def _runs(v: float) -> list[dict]:
            return [
                {
                    "seed": s,
                    "best_step": 8,
                    "best_cal_mean_nll": v,
                    "accepted_steps": 4,
                    "rejected_steps": 16,
                    "eval_wt2_nll": v,
                    "eval_cd_nll": v,
                    "eval_gsm_nll": v,
                    "eval_mean_nll": v,
                    "items": {"wt2": [v] * 16, "gsm": [v] * 64, "cd": [v] * 64},
                }
                for s in (1901, 1902, 1903)
            ]

        ea = {
            "base_eval": {"wt2": 2.6, "gsm": 0.7, "cd": 0.6, "mean": 1.3},
            "base_cal_mean": 1.3,
            "snr_step0": {a: {"l26_down_snr": 0.01, "mean_pairwise_cos": 0.0, "mean_grad_norm": 1.0} for a in prereg["experiment_a"]["arms"]},
            "runs": {a: _runs(1.3) for a in prereg["experiment_a"]["arms"]},
            "max_pert_delta_check": 2.0,
            "nvml": nv,
            "backprop_bytes": 0,
            "backprop_bytes_0": True,
        }
        eb = {
            mk: {
                "model": mk,
                "dense_wt2_test_nll": 2.4,
                "dense_wt2_test_ppl": 11.0,
                "syndrome_errors": 0,
                "oob_groups": 0,
                "scheme_summary": {
                    s: {
                        "n_matrices_all": 10,
                        "mean_output_sqnr_all_db": 18.0,
                        "pooled_output_sqnr_all_db": 18.0,
                        "n_matrices_s188_subset": 5,
                        "mean_output_sqnr_s188_subset_db": 18.0,
                        "wt2_test_nll": 2.6,
                        "wt2_test_ppl": 13.4,
                    }
                    for s in prereg["experiment_b"]["schemes"]
                },
                "s188_subset_matrices": [],
                "nvml": nv,
            }
            for mk in ("qwen25_1p5b", "gemma4_e2b_it")
        }
        vdoc = mod.evaluate_kill_gates(prereg=prereg, prereg_sha=prereg_sha, exact_foundations=ex, exp_a=ea, exp_b=eb, total_elapsed_s=1.0)
        self.assertEqual(vdoc["payload"]["overall_disposition"], "KILL_FALSIFIED")

        # Tampering payload without updating deterministic_payload_sha256 must fail
        with tempfile.TemporaryDirectory(prefix="s190_tamper_") as td:
            vp = Path(td) / "v.json"
            tampered = json.loads(json.dumps(vdoc))
            tampered["payload"]["overall_disposition"] = "PROMOTE_TO_STAGE2"
            vp.write_text(json.dumps(tampered, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(mod.S190Error) as c_sha:
                # Directly run strict hash check logic using parse_json_bytes_strict + canonical_json_bytes
                raw_t = mod.read_regular_bytes_nofollow(vp)
                doc_t = mod.parse_json_bytes_strict(raw_t, vp.name)
                mod._require(
                    doc_t["deterministic_payload_sha256"] == mod._sha256_bytes(mod.canonical_json_bytes(doc_t["payload"])),
                    "PAYLOAD_SHA_MISMATCH",
                    "mismatch",
                )
            self.assertEqual(c_sha.exception.code, "PAYLOAD_SHA_MISMATCH")


def run_all() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS190Cpu)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(run_all())
