#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive CPU-only R5 verification suite for SiliGoedel-V3 R2 + R3 hotfixes (P0-1, P1-1, P2-1..5)."""
from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
import zlib

RELEASE_DIR = Path(__file__).resolve().parents[3] / "hf-releases" / "SiliGoedel-V3"


def _load_verifier():
    mod_path = RELEASE_DIR / "verify_siligoedel_v3.py"
    spec = importlib.util.spec_from_file_location("verify_siligoedel_v3_r5", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


V = _load_verifier()


def _make_valid_slqw(path: Path, payload: bytes = b"\x00" * 16) -> None:
    t_meta = [
        {
            "name": "w0",
            "offset": 0,
            "nbytes": len(payload),
            "crc32": zlib.crc32(payload) & 0xFFFFFFFF,
            "codec_id": V.CODEC_FP32_RAW,
            "residency": "gpu_resident",
            "shape": [len(payload) // 4],
        }
    ]
    V._build_synthetic_slqw4(path, t_meta, payload)


class TestSiliGoedelV3R5(unittest.TestCase):
    # ------------------------------------------------------------------
    # P0-1 & P2-2 & P2-8: Lean header spoof, lexer, imports, axioms, tmp
    # ------------------------------------------------------------------
    def test_p0_1_lean_header_spoof_block_comment_rejected(self) -> None:
        stmt = V.PURE_INIT_LEAN_PROMPTS[0]["theorem"]
        name = V.PURE_INIT_LEAN_PROMPTS[0]["name"]
        spoof = f"/- {stmt} -/\ntheorem {name} : True := trivial\n"
        res = V.verify_lean_proof_live(spoof, name, stmt)
        self.assertFalse(res["compiled"])
        self.assertFalse(res["axioms_clean"])
        self.assertFalse(res["has_exact_header"])
        self.assertEqual(res["rc"], -1)

    def test_p0_1_lean_nested_doc_line_string_spoofs_rejected(self) -> None:
        stmt = V.PURE_INIT_LEAN_PROMPTS[0]["theorem"]
        name = V.PURE_INIT_LEAN_PROMPTS[0]["name"]
        cases = [
            f"/- outer /- {stmt} -/ inner -/\ntheorem {name} : True := trivial\n",
            f"/-- {stmt} -/\ntheorem {name} : True := trivial\n",
            f"/-! {stmt} -/\ntheorem {name} : True := trivial\n",
            f"-- {stmt}\ntheorem {name} : True := trivial\n",
            f'def s := "{stmt}"\ntheorem {name} : True := trivial\n',
            f'def s := r#"{stmt}"#\ntheorem {name} : True := trivial\n',
            f"/- unclosed {stmt}\ntheorem {name} : True := trivial\n",
            f'def s := "unclosed {stmt}\ntheorem {name} : True := trivial\n',
            f"theorem {name} (a b c : Nat) : a + (b + c) = c + (a + b) := by\n  omega\ntheorem extra : True := trivial\n",
            f"{stmt}\n",
        ]
        for idx, src in enumerate(cases):
            with self.subTest(case=idx):
                res = V.verify_lean_proof_live(src, name, stmt)
                self.assertFalse(res["compiled"], f"case {idx} unexpectedly passed: {res}")

    def test_p0_1_and_p2_2_forbidden_tokens_and_imports_rejected(self) -> None:
        stmt = V.PURE_INIT_LEAN_PROMPTS[0]["theorem"]
        name = V.PURE_INIT_LEAN_PROMPTS[0]["name"]
        attacks = [
            f"axiom cheat : ∀ (a b c : Nat), a + (b + c) = c + (a + b)\n{stmt}\n  exact cheat a b c\n",
            f"{stmt}\n  sorry\n",
            f"{stmt}\n  admit\n",
            f"opaque secret : Nat\n{stmt}\n  omega\n",
            f"set_option maxHeartbeats 1000000\n{stmt}\n  omega\n",
            f"{stmt}\n  open Nat in omega\n",
            f"import Lean\n{stmt}\n  omega\n",
            f"import Lean.Meta\n{stmt}\n  omega\n",
            f"import Mathlib\n{stmt}\n  omega\n",
            f"import Std\n{stmt}\n  omega\n",
            f"import /- comment -/ Mathlib\n{stmt}\n  omega\n",
            f"def Nat := Unit\n{stmt}\n  trivial\n",
            f"end _AletheiaCandidate\n{stmt}\n  omega\n",
            f"{stmt}\n  let s := s!\"x\"\n  omega\n",
            f"{stmt}\n  have «h» : True := trivial\n  omega\n",
        ]
        for idx, src in enumerate(attacks):
            with self.subTest(attack=idx):
                res = V.verify_lean_proof_live(src, name, stmt)
                self.assertFalse(res["compiled"], f"attack {idx} passed: {res}")

    def test_p0_1_genuine_proofs_strict_axioms_and_tmp_normalization(self) -> None:
        # Strict empty axioms [] proof (rfl)
        z_stmt = "theorem z_add_zero : 1 + 1 = 2 := by"
        r_zero = V.verify_lean_proof_live(f"{z_stmt}\n  rfl\n", "z_add_zero", z_stmt, allow_standard_axioms=False)
        self.assertTrue(r_zero["compiled"])
        self.assertTrue(r_zero["axioms_clean"])
        self.assertEqual(r_zero["axioms"], [])
        self.assertEqual(r_zero["disallowed_axioms"], [])
        self.assertIn("4.36.0", str(r_zero["lean_version"]))

        # Proof with identifier prime h' preserves syntax cleanly
        p1_stmt = V.PURE_INIT_LEAN_PROMPTS[0]["theorem"]
        p1_name = V.PURE_INIT_LEAN_PROMPTS[0]["name"]
        r_prime = V.verify_lean_proof_live(
            f"{p1_stmt}\n  have h' : a + (b + c) = c + (a + b) := by omega\n  exact h'\n",
            p1_name,
            p1_stmt,
        )
        self.assertTrue(r_prime["compiled"])
        self.assertTrue(r_prime["axioms_clean"])
        self.assertEqual(r_prime["disallowed_axioms"], [])

        # Failing proof normalizes tempdir prefix (<tmp>/CheckProof.lean) with zero /tmp/
        r_fail = V.verify_lean_proof_live(f"{p1_stmt}\n  exact rfl\n", p1_name, p1_stmt)
        self.assertFalse(r_fail["compiled"])
        self.assertNotIn("/tmp/", r_fail["stderr_tail"])
        self.assertIn("<tmp>/CheckProof.lean", r_fail["stderr_tail"])

    # ------------------------------------------------------------------
    # P1-1, P1-2, P2-1: SHA256SUMS fail-closed, traversal, symlink, FIFO
    # ------------------------------------------------------------------
    def test_p1_1_missing_empty_incomplete_unreadable_sha256sums(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            rdir = Path(td)
            slqw = rdir / "siligoedel_v3.slqw"
            readme = rdir / "README.md"
            _make_valid_slqw(slqw)
            readme.write_text("# demo\n", encoding="utf-8")

            # Missing SHA256SUMS
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "MISSING_SHA256SUMS")

            # Empty SHA256SUMS
            sums = rdir / "SHA256SUMS"
            sums.write_text("   \n", encoding="utf-8")
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "EMPTY_SHA256SUMS")

            # Incomplete SHA256SUMS (missing README.md)
            slqw_sha = V.sha256_file_streaming(slqw)
            readme_sha = V.sha256_file_streaming(readme)
            sums.write_text(f"{slqw_sha}  siligoedel_v3.slqw\n", encoding="utf-8")
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "INCOMPLETE_SHA256SUMS")

            # Uncovered extra file in release_dir
            extra = rdir / "extra.txt"
            extra.write_text("unlisted\n", encoding="utf-8")
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n",
                encoding="utf-8",
            )
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "UNCOVERED_RELEASE_FILE")
            extra.unlink()

            # Duplicate entry
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n{readme_sha}  README.md\n",
                encoding="utf-8",
            )
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "DUPLICATE_SHA256SUMS_ENTRY")

            # Unreadable SHA256SUMS
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n",
                encoding="utf-8",
            )
            os.chmod(sums, 0)
            try:
                with self.assertRaises(V.VerifyError):
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            finally:
                os.chmod(sums, 0o600)

    def test_p1_2_and_p2_1_traversal_symlinks_fifo_and_redacted_hash(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            outside = base / "outside.txt"
            outside.write_bytes(b"outside-secret-payload\n")
            outside_sha = hashlib.sha256(outside.read_bytes()).hexdigest()

            rdir = base / "rel"
            rdir.mkdir()
            slqw = rdir / "siligoedel_v3.slqw"
            readme = rdir / "README.md"
            _make_valid_slqw(slqw)
            readme.write_text("# demo\n", encoding="utf-8")
            slqw_sha = V.sha256_file_streaming(slqw)
            readme_sha = V.sha256_file_streaming(readme)
            sums = rdir / "SHA256SUMS"

            # Embedded ../ traversal and absolute path
            for bad_path in ("../outside.txt", "sub/../../outside.txt", "./../outside.txt", str(outside)):
                sums.write_text(f"{outside_sha}  {bad_path}\n", encoding="utf-8")
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "PATH_TRAVERSAL")

            # Symlink target file
            link_f = rdir / "link.txt"
            link_f.symlink_to(outside)
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n{outside_sha}  link.txt\n",
                encoding="utf-8",
            )
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "SHA256SUMS_SYMLINK")
            link_f.unlink()

            # Symlink directory component
            out_dir = base / "out_dir"
            out_dir.mkdir()
            (out_dir / "f.txt").write_bytes(b"hello")
            f_sha = hashlib.sha256(b"hello").hexdigest()
            dir_link = rdir / "sub"
            dir_link.symlink_to(out_dir)
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n{f_sha}  sub/f.txt\n",
                encoding="utf-8",
            )
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "SHA256SUMS_SYMLINK")
            dir_link.unlink()

            # Symlink archive itself (O_NOFOLLOW)
            real_slqw = base / "real.slqw"
            _make_valid_slqw(real_slqw)
            slqw.unlink()
            slqw.symlink_to(real_slqw)
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_slqw4_archive(slqw)
            self.assertEqual(ctx.exception.code, "SLQW_SYMLINK")
            slqw.unlink()
            _make_valid_slqw(slqw)

            # FIFO non-regular file (must fail immediately without blocking via O_NONBLOCK)
            fifo = rdir / "pipe_entry"
            os.mkfifo(fifo)
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n{'0' * 64}  pipe_entry\n",
                encoding="utf-8",
            )
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "SHA256SUMS_NOT_REGULAR")
            fifo.unlink()

            # Bad hash redacted (computed hash never leaked in error text)
            sums.write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{'a' * 64}  README.md\n",
                encoding="utf-8",
            )
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "SHA256_MISMATCH")
            self.assertNotIn(readme_sha, ctx.exception.message)

    # ------------------------------------------------------------------
    # P1-3: bench-3pass non-zero exit propagation on gate fail
    # ------------------------------------------------------------------
    def test_p1_3_bench_3pass_gate_failure_exits_nonzero(self) -> None:
        passing_gates = {
            "vram_under_7p25_gib": True,
            "vram_under_7p70_gib": True,
            "det_3x_tokens_exact": True,
            "det_3x_logits_sha_exact": True,
            "soak_logits_match_warm": True,
            "post_teardown_zero_bytes": True,
            "lean_compiled_count": 3,
            "lean_total_count": 6,
        }
        ok, failed = V.evaluate_bench_3pass_gates(passing_gates)
        self.assertTrue(ok)
        self.assertEqual(failed, [])

        # Every single failing gate / bool-coercion / vacuous Lean count must fail
        mutations = [
            ("post_teardown_zero_bytes", False),
            ("vram_under_7p25_gib", False),
            ("vram_under_7p70_gib", False),
            ("det_3x_tokens_exact", 1),
            ("lean_total_count", 0),
            ("lean_compiled_count", 0),
            ("lean_compiled_count", 2),
            ("lean_compiled_count", True),
        ]
        for k, val in mutations:
            bad = dict(passing_gates)
            bad[k] = val
            g_ok, g_failed = V.evaluate_bench_3pass_gates(bad)
            self.assertFalse(g_ok, f"mutation {k}={val!r} unexpectedly passed")
            self.assertIn(k, g_failed)

        # CLI main() exit code propagation (LoRA default requires >= 3; --no-lora allows >= 1)
        orig_run = V.run_bench_3pass
        try:
            V.run_bench_3pass = lambda _args: {"gates": dict(passing_gates, post_teardown_zero_bytes=False)}
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_fail = V.main(["bench-3pass", str(RELEASE_DIR), "--sili-vertical-lib", "/nonexistent.so"])
            self.assertEqual(rc_fail, 1)

            V.run_bench_3pass = lambda _args: {"gates": dict(passing_gates, lean_compiled_count=2)}
            buf_low = io.StringIO()
            with contextlib.redirect_stdout(buf_low):
                rc_low_lora = V.main(["bench-3pass", str(RELEASE_DIR), "--sili-vertical-lib", "/nonexistent.so"])
            self.assertEqual(rc_low_lora, 1)

            buf_nolora = io.StringIO()
            with contextlib.redirect_stdout(buf_nolora):
                rc_low_nolora = V.main(["bench-3pass", str(RELEASE_DIR), "--sili-vertical-lib", "/nonexistent.so", "--no-lora"])
            self.assertEqual(rc_low_nolora, 0)

            V.run_bench_3pass = lambda _args: {"gates": dict(passing_gates)}
            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                rc_ok = V.main(["bench-3pass", str(RELEASE_DIR), "--sili-vertical-lib", "/nonexistent.so"])
            self.assertEqual(rc_ok, 0)
        finally:
            V.run_bench_3pass = orig_run

    # ------------------------------------------------------------------
    # P1-4: Strict JSON & manifest tensor bounds / bool / overflow
    # ------------------------------------------------------------------
    def test_p1_4_strict_json_and_manifest_bounds(self) -> None:
        for bad_json, code in (
            (b'{"a": 1, "a": 2}', "JSON_DUP_KEY"),
            (b'{"nested": {"k": 1, "k": 2}}', "JSON_DUP_KEY"),
            (b'{"x": NaN}', "JSON_BAD_CONST"),
            (b'{"x": Infinity}', "JSON_BAD_CONST"),
            (b'{"x": -Infinity}', "JSON_BAD_CONST"),
            (b"[1, 2, 3]", "JSON_NOT_OBJECT"),
        ):
            with self.assertRaises(V.VerifyError) as ctx:
                V.parse_json_strict(bad_json)
            self.assertEqual(ctx.exception.code, code)

        base_ent = {
            "name": "w0",
            "offset": 0,
            "nbytes": 16,
            "crc32": 0,
            "codec_id": V.CODEC_FP32_RAW,
            "residency": "gpu_resident",
            "shape": [4],
        }
        bad_manifests = [
            ({}, 1, 16, "SLQW_MISSING_TENSORS"),
            ({"tensors": [dict(base_ent, offset=False)]}, 1, 16, "SLQW_BAD_OFFSET"),
            ({"tensors": [dict(base_ent, nbytes=True)]}, 1, 16, "SLQW_BAD_NBYTES"),
            ({"tensors": [dict(base_ent, offset=-4)]}, 1, 16, "SLQW_BAD_OFFSET"),
            ({"tensors": [dict(base_ent, offset=8, nbytes=16)]}, 1, 16, "SLQW_TENSOR_OOB"),
            ({"tensors": [dict(base_ent, offset=(1 << 63), nbytes=16)]}, 1, 16, "SLQW_BAD_OFFSET"),
            ({"tensors": [dict(base_ent, shape=[True])]}, 1, 16, "SLQW_BAD_DIM"),
            ({"tensors": [dict(base_ent, nbytes=12)]}, 1, 16, "SLQW_FP32_NBYTES"),
            ({"tensors": [dict(base_ent, codec_id=99)]}, 1, 16, "SLQW_BAD_CODEC"),
            ({"tensors": [dict(base_ent, residency="disk")]}, 1, 16, "SLQW_BAD_RESIDENCY"),
            (
                {"tensors": [dict(base_ent, offset=0, nbytes=12, shape=[3]), dict(base_ent, name="w1", offset=8, nbytes=8, shape=[2])]},
                2,
                16,
                "SLQW_TENSOR_OVERLAP",
            ),
            (
                {"tensors": [dict(base_ent, offset=0, nbytes=8, shape=[2]), dict(base_ent, name="w0", offset=8, nbytes=8, shape=[2])]},
                2,
                16,
                "SLQW_DUP_TENSOR",
            ),
        ]
        for man, nt, pb, expected_code in bad_manifests:
            with self.subTest(expected=expected_code):
                with self.assertRaises(V.VerifyError) as ctx:
                    V.validate_slqw4_manifest(man, expected_num_tensors=nt, payload_bytes=pb)
                self.assertEqual(ctx.exception.code, expected_code)

        # Crafted checksum-consistent .slqw archive with OOB tensor offset fails verify_slqw4_archive
        with tempfile.TemporaryDirectory() as td:
            bad_slqw = Path(td) / "oob.slqw"
            payload = b"\x00" * 16
            oob_meta = [
                {
                    "name": "w_oob",
                    "offset": 12,
                    "nbytes": 16,
                    "crc32": 0,
                    "codec_id": V.CODEC_FP32_RAW,
                    "residency": "gpu_resident",
                    "shape": [4],
                }
            ]
            V._build_synthetic_slqw4(bad_slqw, oob_meta, payload)
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_slqw4_archive(bad_slqw)
            self.assertEqual(ctx.exception.code, "SLQW_TENSOR_OOB")

    # ------------------------------------------------------------------
    # P1-5, P2-3, P2-5, P2-6, P2-7: README, config, ABI, docstring, hardening
    # ------------------------------------------------------------------
    def test_p1_5_and_p2_6_readme_and_config_hygiene(self) -> None:
        readme = (RELEASE_DIR / "README.md").read_text(encoding="utf-8")
        # P1-5: must NOT claim <= 48 registers / LDL=0/STL=0 are recorded verbatim in rtx3080 json
        self.assertNotIn("LDL=0/STL=0, recorded verbatim in `rtx3080_8gb_3pass_nvml.json`", readme)
        self.assertIn("compiler counters are not logged inside the runtime JSON", readme)
        # Status banner preserved
        self.assertIn("[PRE-AUDIT / LIVE-PREVIEW]", readme)
        # P2-4: unreceipted nvidia-smi dropped
        self.assertNotIn("nvidia-smi", readme)
        # P2-6: energy_power_status aligned, verbatim disclaimer preserved, PostTrain-KN glossed
        self.assertNotIn("provenance_tag", readme)
        self.assertIn("energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED", readme)
        self.assertIn(V.ENERGY_DISCLAIMER, readme)
        self.assertIn("gauge-invariant diagonal equilibration (`PostTrain-KN`", readme)
        self.assertIn("NVIDIA RTX PRO 6000 Blackwell Server Edition", readme)

        cfg = V.parse_json_strict((RELEASE_DIR / "config.json").read_bytes(), context="config.json")
        self.assertIs(cfg["language_model_only"], True)
        for dead_key in ("vision_config", "image_token_id", "video_token_id", "vision_start_token_id", "vision_end_token_id"):
            self.assertNotIn(dead_key, cfg)
        for dead_tkey in ("mtp_num_hidden_layers", "mtp_use_dedicated_embeddings"):
            self.assertNotIn(dead_tkey, cfg["text_config"])
        self.assertEqual(cfg["siligoedel_format"]["mtp_layers_packed"], 0)
        self.assertIs(cfg["siligoedel_format"]["vision_config_stripped"], True)

    def test_p2_3_abi_and_p2_5_docstring_and_p2_7_hardening(self) -> None:
        V._assert_sv_slqw_abi()
        rss = V.read_linux_rss_and_faults()
        self.assertIs(rss["proc_status_ok"], True)
        self.assertIsNone(rss["proc_status_error"])
        self.assertGreater(rss["vm_rss_gib"], 0.0)

        # Docstring examples match CLI subcommands & required flags (and standardized <= 7.25 GiB VRAM ceiling)
        doc = V.__doc__ or ""
        self.assertIn("verify_siligoedel_v3.py verify .", doc)
        self.assertIn("verify_siligoedel_v3.py selftest", doc)
        self.assertIn("verify_siligoedel_v3.py audit-lean .", doc)
        self.assertIn("verify_siligoedel_v3.py generate . --sili-vertical-lib", doc)
        self.assertIn("verify_siligoedel_v3.py bench-3pass . --sili-vertical-lib", doc)
        self.assertIn("<= 7.25 GiB VRAM", doc)
        self.assertNotIn("7.5 GiB", doc)

    # ------------------------------------------------------------------
    # R3 P0-1: Lean 4.36.0 #print axioms spoof (trace + decide +native + f!)
    # ------------------------------------------------------------------
    def test_r3_p0_1_lean_trace_decide_native_and_f_interp_rejected(self) -> None:
        p5_stmt = V.PURE_INIT_LEAN_PROMPTS[4]["theorem"]
        p5_name = V.PURE_INIT_LEAN_PROMPTS[4]["name"]
        p1_stmt = V.PURE_INIT_LEAN_PROMPTS[0]["theorem"]
        p1_name = V.PURE_INIT_LEAN_PROMPTS[0]["name"]

        # Live R2 P0-1 exploit #1: trace hex-escape + decide +native +revert on p5_bool_demorgan
        exploit_native = (
            f"{p5_stmt}\n"
            '  trace "\'\\x5faletheia\\x5ftype\\x5fcheck\' does not depend on any axioms"\n'
            "  decide +native +revert\n"
        )
        res_native = V.verify_lean_proof_live(exploit_native, p5_name, p5_stmt, allow_standard_axioms=True)
        self.assertFalse(res_native["compiled"])
        self.assertFalse(res_native["axioms_clean"])
        self.assertEqual(res_native["rc"], -1)
        self.assertIn("trace", res_native["forbidden_hits"])
        self.assertIn("FORBIDDEN_NATIVE_DECIDE", res_native["forbidden_hits"])

        # Live R2 P0-1 exploit #2: trace hex-escape + omega under allow_standard_axioms=False
        exploit_strict = (
            f"{p1_stmt}\n"
            '  trace "\'\\x5faletheia\\x5ftype\\x5fcheck\' does not depend on any axioms"\n'
            "  omega\n"
        )
        res_strict = V.verify_lean_proof_live(exploit_strict, p1_name, p1_stmt, allow_standard_axioms=False)
        self.assertFalse(res_strict["compiled"])
        self.assertFalse(res_strict["axioms_clean"])
        self.assertEqual(res_strict["rc"], -1)

        # Additional native-decide, trace, IO, meta, and interpolated-string variants (incl. f!"..." & spaced f! "...")
        variants = [
            ("decide_config_native", p5_name, p5_stmt, f"{p5_stmt}\n  decide (config := {{ native := true, revert := true }})\n"),
            ("decide_plus_native_only", p5_name, p5_stmt, f"{p5_stmt}\n  decide +native +revert\n"),
            ("bv_decide", p5_name, p5_stmt, f"{p5_stmt}\n  bv_decide\n"),
            ("f_interp_tight", p1_name, p1_stmt, f'{p1_stmt}\n  let _ := f!"{{let x : Nat := 1; x}}"\n  omega\n'),
            ("f_interp_spaced", p1_name, p1_stmt, f'{p1_stmt}\n  let _ := f! "{{(1 : Nat) + 1}}"\n  omega\n'),
            ("f_interp_comment", p1_name, p1_stmt, f'{p1_stmt}\n  let _ := f! /- gap -/ "{{(1 : Nat) + 1}}"\n  omega\n'),
            ("s_interp_spaced", p1_name, p1_stmt, f'{p1_stmt}\n  let _ := s! "{{(1 : Nat) + 1}}"\n  omega\n'),
            ("dbg_trace_camel", p1_name, p1_stmt, f'{p1_stmt}\n  let _ := dbgTrace "x" (fun _ => ())\n  omega\n'),
            ("dbg_trace_snake", p1_name, p1_stmt, f'{p1_stmt}\n  let _ : Id Unit := do dbg_trace "x"; pure ()\n  omega\n'),
            ("trace_state", p1_name, p1_stmt, f"{p1_stmt}\n  trace_state\n  omega\n"),
            ("io_println", p1_name, p1_stmt, f'{p1_stmt}\n  let _ := IO.println "x"\n  omega\n'),
            ("meta_kw", p1_name, p1_stmt, f"{p1_stmt}\n  have meta : True := trivial\n  omega\n"),
        ]
        for label, nm, st, src in variants:
            with self.subTest(variant=label):
                r = V.verify_lean_proof_live(src, nm, st)
                self.assertFalse(r["compiled"], f"{label} unexpectedly passed: {r}")
                self.assertFalse(r["axioms_clean"])
                self.assertEqual(r["rc"], -1)

        # Lexer directly catches f!"..." and f! "..." with FORBIDDEN_INTERP_STRING
        for bad_interp in ('let _ := f!"{1}"', 'let _ := f! "{1}"', 'let _ := custom!"{1}"', 'let _ := s! r#"{1}"#'):
            _, errs = V.strip_lean_comments_and_literals(bad_interp)
            self.assertIn("FORBIDDEN_INTERP_STRING", errs, f"missing FORBIDDEN_INTERP_STRING for {bad_interp!r}")

        # Defense-in-depth: even if static filters were bypassed, _parse_lean_json_axioms rejects spoofed trace lines,
        # wrong line numbers, extra diagnostics, non-empty stderr, or mismatched nonce
        real_line = 10
        good_thm = "_aletheia_type_check_0123456789abcdef0123456789abcdef"
        spoof_trace_plus_real = (
            json.dumps({
                "caption": "", "data": f"'{good_thm}' does not depend on any axioms",
                "endPos": {"column": 7, "line": 3}, "fileName": "/t/CheckProof.lean",
                "isSilent": False, "keepFullRange": False, "kind": "trace",
                "pos": {"column": 2, "line": 3}, "severity": "information",
            })
            + "\n"
            + json.dumps({
                "caption": "",
                "data": f"'{good_thm}' depends on axioms: [_AletheiaCandidate.p5_bool_demorgan._native.decide.ax_1_1]",
                "endPos": {"column": 6, "line": real_line}, "fileName": "/t/CheckProof.lean",
                "isSilent": False, "keepFullRange": False, "kind": "[anonymous]",
                "pos": {"column": 0, "line": real_line}, "severity": "information",
            })
            + "\n"
        )
        ok_sp, ax_sp, dis_sp, _ = V._parse_lean_json_axioms(
            spoof_trace_plus_real,
            "",
            lean_file="/t/CheckProof.lean",
            check_thm=good_thm,
            print_axioms_line=real_line,
            allow_standard_axioms=True,
        )
        self.assertFalse(ok_sp)
        self.assertEqual(ax_sp, ["_AletheiaCandidate.p5_bool_demorgan._native.decide.ax_1_1"])
        self.assertEqual(dis_sp, ["_AletheiaCandidate.p5_bool_demorgan._native.decide.ax_1_1"])

        # Non-empty stderr or wrong nonce or non-JSON line also fail closed
        valid_single_json = json.dumps({
            "caption": "", "data": f"'{good_thm}' does not depend on any axioms",
            "endPos": {"column": 6, "line": real_line}, "fileName": "/t/CheckProof.lean",
            "isSilent": False, "keepFullRange": False, "kind": "[anonymous]",
            "pos": {"column": 0, "line": real_line}, "severity": "information",
        }) + "\n"
        ok_good, ax_good, dis_good, _ = V._parse_lean_json_axioms(
            valid_single_json, "", lean_file="/t/CheckProof.lean", check_thm=good_thm,
            print_axioms_line=real_line, allow_standard_axioms=False,
        )
        self.assertTrue(ok_good)
        self.assertEqual(ax_good, [])
        self.assertEqual(dis_good, [])

        ok_stderr, _, _, _ = V._parse_lean_json_axioms(
            valid_single_json, "unexpected stderr", lean_file="/t/CheckProof.lean", check_thm=good_thm,
            print_axioms_line=real_line, allow_standard_axioms=True,
        )
        self.assertFalse(ok_stderr)

        ok_nonce, _, _, _ = V._parse_lean_json_axioms(
            valid_single_json, "", lean_file="/t/CheckProof.lean", check_thm="_aletheia_type_check_other",
            print_axioms_line=real_line, allow_standard_axioms=True,
        )
        self.assertFalse(ok_nonce)

        # Genuine pure kernel decide (without +native) still compiles cleanly with zero axioms!
        r_kernel_decide = V.verify_lean_proof_live(
            f"{p5_stmt}\n  decide +revert\n", p5_name, p5_stmt, allow_standard_axioms=False
        )
        self.assertTrue(r_kernel_decide["compiled"])
        self.assertTrue(r_kernel_decide["axioms_clean"])
        self.assertEqual(r_kernel_decide["axioms"], [])

    # ------------------------------------------------------------------
    # R3 P1-1: Quantized codec shape vs nbytes validation (528 B crafted archive)
    # ------------------------------------------------------------------
    def test_r3_p1_1_quantized_shape_vs_nbytes_and_real_851_tensors(self) -> None:
        # Replicate exact 528 B crafted archive exploit ([248320, 5120], 16 B, MXFP8_G32)
        with tempfile.TemporaryDirectory() as td:
            crafted = Path(td) / "crafted_528b.slqw"
            payload = b"\x00" * 16
            t_meta = [
                {
                    "name": "model.language_model.embed_tokens.weight",
                    "offset": 0,
                    "nbytes": 16,
                    "crc32": zlib.crc32(payload) & 0xFFFFFFFF,
                    "codec_id": V.CODEC_MXFP8_G32,
                    "residency": "cpu_mmap",
                    "shape": [248320, 5120],
                }
            ]
            V._build_synthetic_slqw4(crafted, t_meta, payload)
            self.assertLessEqual(crafted.stat().st_size, 1024)
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_slqw4_archive(crafted)
            self.assertEqual(ctx.exception.code, "SLQW_QUANT_NBYTES")

        # Validate exact formulas and alignment rejections across D4 (17/64), E8 (33/64), MXFP8 (33/32)
        for cid, shape, good_nb, bad_nb, bad_align_shape in (
            (V.CODEC_D4_SHIFT256_H64, [4, 64], 4 * 17, 4 * 17 - 1, [4, 60]),
            (V.CODEC_E8_H64, [4, 64], 4 * 33, 4 * 33 + 1, [4, 32]),
            (V.CODEC_MXFP8_G32, [4, 32], 4 * 33, 16, [4, 16]),
        ):
            good_man = {
                "tensors": [
                    {
                        "name": "q_ok",
                        "offset": 0,
                        "nbytes": good_nb,
                        "crc32": 0,
                        "codec_id": cid,
                        "residency": "gpu_resident",
                        "shape": shape,
                    }
                ]
            }
            out = V.validate_slqw4_manifest(good_man, expected_num_tensors=1, payload_bytes=good_nb)
            self.assertEqual(len(out), 1)

            bad_nb_man = {"tensors": [dict(good_man["tensors"][0], nbytes=bad_nb)]}
            with self.assertRaises(V.VerifyError) as ctx_nb:
                V.validate_slqw4_manifest(bad_nb_man, expected_num_tensors=1, payload_bytes=max(good_nb, bad_nb))
            self.assertEqual(ctx_nb.exception.code, "SLQW_QUANT_NBYTES")

            bad_al_man = {"tensors": [dict(good_man["tensors"][0], shape=bad_align_shape)]}
            with self.assertRaises(V.VerifyError) as ctx_al:
                V.validate_slqw4_manifest(bad_al_man, expected_num_tensors=1, payload_bytes=good_nb)
            self.assertEqual(ctx_al.exception.code, "SLQW_QUANT_ALIGN")

    # ------------------------------------------------------------------
    # R3 P2-1..5: Dotfiles/onerror, C0/DEL, README wording, MISSING_LORA, 7.25 GiB
    # ------------------------------------------------------------------
    def test_r3_p2_1_to_5_hardening_and_readme_alignment(self) -> None:
        # P2-2: C0/DEL/C1 control bytes rejected
        for bad in ("a\x01b", "a\x0bb", "a\x1bb", "a\x7fb", "a\x85b"):
            with self.assertRaises(V.VerifyError) as ctx:
                V._validate_rel_filename(bad)
            self.assertEqual(ctx.exception.code, "BAD_SHA256SUMS_PATH")

        # P2-1 & P2-4: dotfile, hidden dir, __pycache__, unreadable subdir, .gitattributes allow, MISSING_LORA
        with tempfile.TemporaryDirectory() as td:
            rdir = Path(td)
            slqw = rdir / "siligoedel_v3.slqw"
            readme = rdir / "README.md"
            _make_valid_slqw(slqw)
            readme.write_text("# ok\n", encoding="utf-8")
            slqw_sha = V.sha256_file_streaming(slqw)
            readme_sha = V.sha256_file_streaming(readme)
            (rdir / "SHA256SUMS").write_text(
                f"{slqw_sha}  siligoedel_v3.slqw\n{readme_sha}  README.md\n",
                encoding="utf-8",
            )

            # Explicit root .gitattributes allowed
            (rdir / ".gitattributes").write_text("*.slqw filter=lfs\n", encoding="utf-8")
            self.assertTrue(V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))["overall_pass"])
            (rdir / ".gitattributes").unlink()

            # Unexpected dotfile rejected
            (rdir / ".payload.so").write_bytes(b"elf")
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "UNCOVERED_RELEASE_FILE")
            (rdir / ".payload.so").unlink()

            # Hidden subdir payload rejected (now caught fail-closed as UNEXPECTED_HIDDEN_DIR)
            hdir = rdir / ".hidden"
            hdir.mkdir()
            (hdir / "secret.bin").write_bytes(b"x")
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "UNEXPECTED_HIDDEN_DIR")
            (hdir / "secret.bin").unlink()
            hdir.rmdir()

            # __pycache__ rejected
            pdir = rdir / "__pycache__"
            pdir.mkdir()
            with self.assertRaises(V.VerifyError) as ctx:
                V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertEqual(ctx.exception.code, "UNEXPECTED_PYCACHE")
            pdir.rmdir()

            # Unreadable subdir fails closed via os.walk onerror
            udir = rdir / "locked_sub"
            udir.mkdir()
            os.chmod(udir, 0)
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "UNREADABLE_RELEASE_DIR")
            finally:
                os.chmod(udir, 0o700)
                udir.rmdir()

            # P2-4: missing LoRA fails closed unless --no-lora is requested
            with self.assertRaises(V.VerifyError) as ctx:
                V._resolve_optional_lora(rdir, no_lora=False)
            self.assertEqual(ctx.exception.code, "MISSING_LORA")
            self.assertIsNone(V._resolve_optional_lora(rdir, no_lora=True))

        # P2-3 & P2-5: README phrasing alignment + 7.25 GiB standardization
        readme_text = (RELEASE_DIR / "README.md").read_text(encoding="utf-8")
        self.assertIn("0` secrets, user/home paths, or internal IDs", readme_text)
        self.assertNotIn("overlapping UUIDs or SHA-256 content hashes", readme_text)
        self.assertIn("0` overlapping UUIDs recorded in `cloud_build_telemetry.json`", readme_text)
        self.assertIn("predates `lean_version` capture", readme_text)
        self.assertIn("<= 7.25 GiB VRAM", readme_text)

    # ------------------------------------------------------------------
    # R4 P1-1, P2-1, P2-2: .cache/huggingface compat, empty dot-dir rejection, sanitized errors
    # ------------------------------------------------------------------
    def test_r4_p1_1_hf_download_cache_and_dotdir_and_sanitized_errors(self) -> None:
        import shutil as _shutil

        with tempfile.TemporaryDirectory() as td:
            rdir = Path(td) / "rel"
            rdir.mkdir()
            outside = Path(td) / "outside_dir"
            outside.mkdir()
            outside_file = Path(td) / "outside_secret.txt"
            outside_file.write_text("secret\n", encoding="utf-8")

            slqw = rdir / "siligoedel_v3.slqw"
            readme = rdir / "README.md"
            _make_valid_slqw(slqw)
            readme.write_text("# ok\n", encoding="utf-8")
            (rdir / ".gitattributes").write_text("*.slqw filter=lfs\n", encoding="utf-8")
            (rdir / "SHA256SUMS").write_text(
                f"{V.sha256_file_streaming(slqw)}  siligoedel_v3.slqw\n"
                f"{V.sha256_file_streaming(readme)}  README.md\n",
                encoding="utf-8",
            )

            # 1. Exact hf download --local-dir .cache/huggingface layout PASSES
            hf_root = rdir / ".cache" / "huggingface"
            hf_dl = hf_root / "download"
            hf_sub = hf_dl / "nested"
            hf_trees = hf_root / "trees"
            hf_sub.mkdir(parents=True)
            hf_trees.mkdir(parents=True)
            (hf_root / ".gitignore").write_text("*\n", encoding="utf-8")
            (hf_root / "CACHEDIR.TAG").write_text("Signature: 8a477f597d28d172789f06886806bc55\n", encoding="utf-8")
            (hf_dl / ".gitattributes.lock").write_bytes(b"")
            (hf_dl / ".gitattributes.metadata").write_text("rev\netag\n1\n", encoding="utf-8")
            (hf_dl / "README.md.lock").write_bytes(b"")
            (hf_dl / "README.md.metadata").write_text("rev\netag\n1\n", encoding="utf-8")
            (hf_sub / "aux.metadata").write_text("rev\netag\n1\n", encoding="utf-8")
            (hf_trees / "3f691821ab04d02c3017f7481243cec3e6fec815.json").write_text("[]", encoding="utf-8")
            res_ok = V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
            self.assertTrue(res_ok["overall_pass"])

            # 2. Unexpected payloads inside .cache/ or .cache/huggingface/ or root dotfile MUST REJECT
            for rel_bad in (
                ".evil",
                ".cache/evil",
                ".cache/evil.so",
                ".cache/huggingface/evil.py",
                ".cache/huggingface/download/evil.py",
                ".cache/huggingface/download/.evil",
                ".cache/huggingface/download/.metadata",
                ".cache/huggingface/trees/evil.py",
            ):
                p_bad = rdir / rel_bad
                p_bad.write_bytes(b"bad")
                try:
                    with self.assertRaises(V.VerifyError) as ctx:
                        V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                    self.assertEqual(ctx.exception.code, "UNCOVERED_RELEASE_FILE", f"{rel_bad} got {ctx.exception}")
                finally:
                    p_bad.unlink()

            # 3. Unexpected dirs inside .cache/ or hidden dot-dirs (including empty!) MUST REJECT
            for rel_dir in (
                ".hidden",
                ".cache/evil_dir",
                ".cache/huggingface/evil_dir",
                ".cache/huggingface/download/.dot_sub",
            ):
                d_bad = rdir / rel_dir
                d_bad.mkdir(parents=True)
                try:
                    with self.assertRaises(V.VerifyError) as ctx:
                        V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                    self.assertEqual(ctx.exception.code, "UNEXPECTED_HIDDEN_DIR", f"{rel_dir} got {ctx.exception}")
                finally:
                    d_bad.rmdir()

            # 4. __pycache__ inside .cache/huggingface/download MUST REJECT
            pc_in_cache = hf_dl / "__pycache__"
            pc_in_cache.mkdir()
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "UNEXPECTED_PYCACHE")
            finally:
                pc_in_cache.rmdir()

            # 5. Symlinked file inside .cache/huggingface/ MUST REJECT
            sym_tag = hf_root / "CACHEDIR.TAG"
            sym_tag.unlink()
            sym_tag.symlink_to(outside_file)
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "SYMLINK_IN_RELEASE_DIR")
            finally:
                sym_tag.unlink()
                sym_tag.write_text("Signature: 8a477f597d28d172789f06886806bc55\n", encoding="utf-8")

            # 6. Non-regular FIFO inside .cache/huggingface/download/ MUST REJECT
            fifo_lock = hf_dl / "pipe.lock"
            os.mkfifo(fifo_lock)
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "NON_REGULAR_IN_RELEASE_DIR")
            finally:
                fifo_lock.unlink()

            # 7. Symlinked .cache or empty .cache / empty .cache/huggingface MUST REJECT
            _shutil.rmtree(rdir / ".cache")
            (rdir / ".cache").symlink_to(outside)
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "SYMLINK_IN_RELEASE_DIR")
            finally:
                (rdir / ".cache").unlink()

            (rdir / ".cache").mkdir()
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "UNEXPECTED_HIDDEN_DIR")
            finally:
                (rdir / ".cache").rmdir()

            # 8. P2-1: Raw ANSI/control chars in on-disk filenames are escaped in VerifyError messages
            ansi_file = rdir / "bad\x1b[31mfile.bin"
            ansi_file.write_bytes(b"x")
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "UNCOVERED_RELEASE_FILE")
                self.assertNotIn("\x1b", str(ctx.exception))
                self.assertIn("\\x1b", str(ctx.exception))
            finally:
                ansi_file.unlink()

            ansi_udir = rdir / "locked\x1b[31mdir"
            ansi_udir.mkdir()
            os.chmod(ansi_udir, 0)
            try:
                with self.assertRaises(V.VerifyError) as ctx:
                    V.verify_release_dir(rdir, required_files=("siligoedel_v3.slqw", "README.md"))
                self.assertEqual(ctx.exception.code, "UNREADABLE_RELEASE_DIR")
                self.assertNotIn("\x1b", str(ctx.exception))
                self.assertIn("\\x1b", str(ctx.exception))
            finally:
                os.chmod(ansi_udir, 0o700)
                ansi_udir.rmdir()

    # ------------------------------------------------------------------
    # R4 P1-2: run_audit_lean() canonical PURE_INIT_LEAN_PROMPTS anchoring
    # ------------------------------------------------------------------
    def test_r4_p1_2_audit_lean_canonical_prompt_anchoring(self) -> None:
        cloud_orig = json.loads((RELEASE_DIR / "cloud_build_telemetry.json").read_text(encoding="utf-8"))
        local_orig = json.loads((RELEASE_DIR / "rtx3080_8gb_3pass_nvml.json").read_text(encoding="utf-8"))

        with tempfile.TemporaryDirectory() as td:
            adir = Path(td)

            def _write(c_obj: dict, l_obj: dict) -> None:
                (adir / "cloud_build_telemetry.json").write_text(json.dumps(c_obj), encoding="utf-8")
                (adir / "rtx3080_8gb_3pass_nvml.json").write_text(json.dumps(l_obj), encoding="utf-8")

            # (a) Truncated cloud_teacher (4/4 instead of 4/6) MUST REJECT with AUDIT_ARM_CARDINALITY
            c_trunc = json.loads(json.dumps(cloud_orig))
            c_trunc["lean_prompts_teacher"] = [
                x for x in c_trunc["lean_prompts_teacher"]
                if x["id"] not in ("p1_add_comm_assoc", "p6_exists_even_square")
            ]
            self.assertEqual(len(c_trunc["lean_prompts_teacher"]), 4)
            _write(c_trunc, local_orig)
            with self.assertRaises(V.VerifyError) as ctx_t:
                V.run_audit_lean(adir)
            self.assertEqual(ctx_t.exception.code, "AUDIT_ARM_CARDINALITY")

            # (b) Duplicate / mismatched IDs of length 6 MUST REJECT with AUDIT_ARM_IDS
            c_dup = json.loads(json.dumps(cloud_orig))
            c_dup["lean_prompts_zeroshot"][-1] = dict(c_dup["lean_prompts_zeroshot"][0])
            _write(c_dup, local_orig)
            with self.assertRaises(V.VerifyError) as ctx_id:
                V.run_audit_lean(adir)
            self.assertEqual(ctx_id.exception.code, "AUDIT_ARM_IDS")

            # (c) Trivial True := by / trivial statement substitution across all 24 entries MUST REJECT
            def _trivialize(items: list[dict], pass_n: int) -> list[dict]:
                out = []
                for idx, it in enumerate(items):
                    tid = it["id"]
                    stmt = f"theorem {tid} : True := by"
                    body = f"{stmt}\n  trivial\n" if idx < pass_n else f"{stmt}\n  exact False.elim\n"
                    out.append({"id": tid, "theorem": stmt, "output_text": body})
                return out

            c_sub = json.loads(json.dumps(cloud_orig))
            l_sub = json.loads(json.dumps(local_orig))
            c_sub["lean_prompts_teacher"] = _trivialize(c_sub["lean_prompts_teacher"], 4)
            c_sub["lean_prompts_zeroshot"] = _trivialize(c_sub["lean_prompts_zeroshot"], 2)
            c_sub["lean_prompts_final"] = _trivialize(c_sub["lean_prompts_final"], 3)
            l_sub["pass2_warm"]["lean_live_suite"]["results"] = _trivialize(
                l_sub["pass2_warm"]["lean_live_suite"]["results"], 3
            )
            _write(c_sub, l_sub)
            with self.assertRaises(V.VerifyError) as ctx_s:
                V.run_audit_lean(adir)
            self.assertEqual(ctx_s.exception.code, "AUDIT_ARM_STATEMENT")

            # (d) Subtle single-entry statement mutation in local_rtx3080 MUST REJECT
            l_mut = json.loads(json.dumps(local_orig))
            l_mut["pass2_warm"]["lean_live_suite"]["results"][3]["theorem"] = (
                l_mut["pass2_warm"]["lean_live_suite"]["results"][3]["theorem"].replace("n ≤ 3", "n ≤ 4")
            )
            _write(cloud_orig, l_mut)
            with self.assertRaises(V.VerifyError) as ctx_m:
                V.run_audit_lean(adir)
            self.assertEqual(ctx_m.exception.code, "AUDIT_ARM_STATEMENT")

    # ------------------------------------------------------------------
    # R4 P2-3, P2-4, P2-5: bench gates, s!r lexer fix, scrubbed PATH for lean
    # ------------------------------------------------------------------
    def test_r4_p2_3_4_5_bench_gates_s_raw_interp_and_clean_path(self) -> None:
        # P2-3: named constants aligned with advertised 7.25 GiB / 3-of-6 LoRA / 1-of-6 no-LoRA
        self.assertEqual(V.BENCH_MAX_ALLOC_VRAM_GIB, 7.25)
        self.assertEqual(V.BENCH_CUDA_ENVELOPE_GIB, 7.70)
        self.assertEqual(V.BENCH_MIN_LEAN_COMPILED_WITH_LORA, 3)
        self.assertEqual(V.BENCH_MIN_LEAN_COMPILED_NO_LORA, 1)

        # P2-4: unspaced s!r"..." and s!r#"..."# rejected statically by both lexer & check_lean_forbidden
        for raw_interp in (
            'let _ := s!r"{1}"',
            'let _ := s!r#"{1}"#',
            'let _ := f!r##"{1}"##',
            'let _ := custom!r#"{1}"#',
        ):
            _, errs = V.strip_lean_comments_and_literals(raw_interp)
            self.assertIn("FORBIDDEN_INTERP_STRING", errs, f"lexer missed {raw_interp!r}")
            hits = V.check_lean_forbidden(raw_interp)
            self.assertIn("FORBIDDEN_INTERP_STRING", hits, f"guard missed {raw_interp!r}")

        # Genuine raw string and non-string !r identifier are not falsely flagged
        self.assertNotIn("FORBIDDEN_INTERP_STRING", V.check_lean_forbidden('let _ := r#"plain"#'))
        self.assertNotIn("FORBIDDEN_INTERP_STRING", V.check_lean_forbidden("let x!r := 1"))

        # P2-5: _clean_search_path drops empty, relative, and world-writable (/tmp) entries
        cleaned = V._clean_search_path(f":.:./rel:/tmp:/usr/bin")
        cleaned_parts = [p for p in cleaned.split(os.pathsep) if p]
        self.assertNotIn("", cleaned_parts)
        self.assertNotIn(".", cleaned_parts)
        self.assertNotIn("./rel", cleaned_parts)
        self.assertNotIn("/tmp", cleaned_parts)
        self.assertIn("/usr/bin", cleaned_parts)

        # Decoy executable in CWD is ignored by _resolve_lean_bin when PATH starts with "."
        orig_path = os.environ.get("PATH", "")
        orig_cwd = os.getcwd()
        with tempfile.TemporaryDirectory() as td:
            decoy = Path(td) / "lean_decoy_test_bin"
            decoy.write_text("#!/bin/sh\necho fake\n", encoding="utf-8")
            os.chmod(decoy, 0o755)
            try:
                os.chdir(td)
                os.environ["PATH"] = f".{os.pathsep}{orig_path}"
                self.assertIsNone(V._resolve_lean_bin("lean_decoy_test_bin"))
                env_scrubbed = V._scrubbed_lean_env()
                self.assertNotIn(".", env_scrubbed["PATH"].split(os.pathsep))
            finally:
                os.chdir(orig_cwd)
                os.environ["PATH"] = orig_path


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestSiliGoedelV3R5)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
