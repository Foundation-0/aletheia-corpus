#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure-CPU deterministic unit tests for Track S234 (SiliQwen-3.0)."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import os
import pathlib
import struct
import sys
import tempfile
import unittest
import zlib

TRACK_DIR = pathlib.Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s234_siliqwen_v3 as v234


class TestS234Cpu(unittest.TestCase):
    def setUp(self) -> None:
        self.prereg = v234.load_json_strict(v234.PREREG_PATH)

    def test_prereg_valid(self) -> None:
        v234.validate_prereg(self.prereg)

    def test_exact_q_provers(self) -> None:
        anc = self.prereg["immutable_anchors"]
        hm = v234.prove_h8_had163_and_kbias_exact_q(int(anc["d_seed_base"]), int(anc["s_seed_base"]))
        kv = v234.prove_kv_bpw_and_arena_exact_q()
        ec = v234.prove_secded72_exact_q()
        self.assertTrue(hm["had163_ortho_exact"])
        self.assertTrue(hm["h8_ortho_exact"])
        self.assertTrue(hm["h8_had163_128d_ortho_exact"])
        self.assertEqual(hm["crest_sq_num"], 1)
        self.assertEqual(hm["crest_sq_den"], 1)
        self.assertTrue(hm["k_bias_rope_linearity_exact_q"])
        self.assertEqual(hm["k_bias_extra_bpw_num"], 0)
        self.assertEqual(hm["k_bias_extra_bpw_den"], 1)

        p33 = kv["profiles"]["h8_had163_k3v3"]
        p32 = kv["profiles"]["h8_had163_k3v2"]
        pv7 = kv["profiles"]["v720_64b"]
        pbf = kv["profiles"]["bf16"]
        self.assertEqual((p33["bpw_num"], p33["bpw_den"]), (49, 16))
        self.assertEqual((p33["compression_num"], p33["compression_den"]), (256, 49))
        self.assertEqual((p32["bpw_num"], p32["bpw_den"]), (41, 16))
        self.assertEqual((p32["compression_num"], p32["compression_den"]), (256, 41))
        self.assertEqual((pv7["bpw_num"], pv7["bpw_den"]), (4, 1))
        self.assertLess(p33["kv_128k_b1_bytes"], pbf["kv_128k_b1_bytes"])
        self.assertEqual(ec["data_sec_healed"], 64)
        self.assertEqual(ec["ecc_sec_healed"], 8)
        self.assertEqual(ec["ded_pairs_detected"], 4)

    def test_bartleby_config_parity_and_drift(self) -> None:
        up_dir = v234._upstream_qwen_snapshot_dir()
        up_cfg = v234.load_json_strict(v234._resolve_hf_blob_regular(up_dir / "config.json"))
        fields = self.prereg["bartleby_config_guard_fields"]
        res = v234.verify_bartleby_config_parity(copy.deepcopy(up_cfg), up_cfg, fields)
        self.assertTrue(res["bartleby_parity_ok"])

        for bad_key, bad_val in (
            ("rope_theta", 10000.0),
            ("max_position_embeddings", 2048),
            ("eos_token_id", None),
        ):
            drifted = copy.deepcopy(up_cfg)
            drifted[bad_key] = bad_val
            with self.assertRaises(v234.VerificationError):
                v234.verify_bartleby_config_parity(drifted, up_cfg, fields)

    def test_slqw_v2_header_and_197_shapes(self) -> None:
        slqw_p = v234._expand_home(self.prereg["reused_slqw_v2"]["slqw_path"])
        info = v234.inspect_slqw_v2_header(slqw_p, verify_payload_crc=False)
        self.assertEqual(info["bytes"], int(self.prereg["reused_slqw_v2"]["slqw_bytes"]))
        self.assertEqual(info["num_linears"], 197)
        self.assertEqual(info["w_emb_shape"], [151936, 1536])
        self.assertEqual(info["iris_step_device_fmix32"], self.prereg["reused_slqw_v2"]["iris_step_device_fmix32"])
        self.assertEqual(info["iris_full_device_fmix32"], self.prereg["reused_slqw_v2"]["iris_full_device_fmix32"])
        self.assertEqual(info["iris_golden_crc32"], self.prereg["reused_slqw_v2"]["iris_golden_crc32"])
        self.assertTrue(info["header_crc_ok"])

    def test_hygiene_and_ast(self) -> None:
        hy = v234.scan_track_hygiene(TRACK_DIR)
        self.assertEqual(hy["weights"], 0)
        self.assertEqual(hy["pycache"], 0)
        self.assertEqual(hy["elf"], 0)
        self.assertEqual(hy["symlinks"], 0)
        self.assertEqual(hy["cr_files"], 0)
        self.assertEqual(hy["home_leaks"], 0)
        self.assertEqual(hy["backprop_hits"], 0)

    def test_r5_must_fail_probes_full(self) -> None:
        r5 = v234.run_r5_must_fail_probes(self.prereg)
        self.assertGreaterEqual(r5["total"], 62)
        self.assertEqual(r5["passed"], r5["total"])

    def test_staging_bundle_and_verdict(self) -> None:
        verdict = v234.load_json_strict(v234.VERDICT_PATH)
        report_md = v234._read_text_nofollow(v234.REPORT_PATH, reject_cr=True)
        rederived = v234.verify_verdict_and_report_bundle(verdict, report_md, self.prereg)
        stg_dir = v234._expand_home(self.prereg["governance"]["hf_staging_dir"])
        res = v234.verify_staging_bundle(stg_dir, rederived, self.prereg)
        self.assertEqual(res["staging_files_verified"], 12)
        self.assertTrue(res["bartleby_parity_ok"])
        self.assertTrue(res["receipt_bound"])
        runner = self._load_runner_module()
        r_res = runner.verify_bundle(stg_dir)
        self.assertEqual(r_res["verify"], "PASS")
        self.assertEqual(r_res["files_verified"], 12)

    def _load_runner_module(self) -> object:
        stg_dir = v234._expand_home(self.prereg["governance"]["hf_staging_dir"])
        runner_p = stg_dir / "run_siliqwen3_inference.py"
        mod_name = "run_siliqwen3_inference"
        spec = importlib.util.spec_from_file_location(mod_name, str(runner_p))
        self.assertIsNotNone(spec)
        if spec is None or spec.loader is None:
            raise AssertionError("Failed to load run_siliqwen3_inference spec")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
        return mod

    def test_runner_h8_had163_and_rht_bit_exact(self) -> None:
        import torch
        runner = self._load_runner_module()
        dev = torch.device("cpu")
        anc = self.prereg["immutable_anchors"]
        d_base = int(anc["d_seed_base"])
        s_base = int(anc["s_seed_base"])
        for l_idx in (0, 1, 14, 27):
            for off in (0, 1):
                got = runner._kv_h8_had163_matrix(d_base + 2 * l_idx + off, s_base + 2 * l_idx + off, dev)
                ref = v234._build_h8_had163_matrix_torch(d_base + 2 * l_idx + off, s_base + 2 * l_idx + off, dev)
                self.assertTrue(torch.equal(got, ref), f"H8xHad163 mismatch at layer={l_idx} off={off}")
        # Verify 2-bit E5M2 scale floor (2^-16 vs stale 1e-4) parity
        c2 = torch.tensor(self.prereg["kv_compression_spec"]["lloyd_max_2b_init"], dtype=torch.float32)
        t2 = 0.5 * (c2[:-1] + c2[1:])
        r_mat = runner._kv_h8_had163_matrix(d_base, s_base, dev)
        x = torch.linspace(-5e-5, 5e-5, 128, dtype=torch.float32).unsqueeze(0)
        got_q = runner._quant_dequant_scalar_rht(x, r_mat, c2, t2, bits=2)
        ref_q = v234._quant_dequant_scalar_rht(x, r_mat, c2, t2, bits=2)
        self.assertTrue(torch.equal(got_q, ref_q))

    def test_runner_slqw_u1_mxfp8_layer_header_parity_and_tamper(self) -> None:
        import numpy as np
        import torch
        runner = self._load_runner_module()
        self.assertEqual(len(runner.EXPECTED_CONFIG_PARITY), 19)
        self.assertIn("rope_scaling", runner.EXPECTED_CONFIG_PARITY)

        slqw_p = v234._expand_home(self.prereg["reused_slqw_v2"]["slqw_path"])
        dev = torch.device("cpu")
        fd = v234._open_reg_nofollow(slqw_p)
        try:
            hdr = struct.unpack("<12I4Q2f10I", v234._pread_exact(fd, 128, 0))
            num_layers, _, _, _, _, _, head_dim = hdr[2:9]
            num_linears = hdr[9]
            total_u4, total_mx, total_nb = int(hdr[12]), int(hdr[13]), int(hdr[14])
            meta_bytes = num_linears * 32 + num_layers * 88 + (head_dim // 2) * 4
            meta = v234._pread_exact(fd, meta_bytes, 128)
            linears = [struct.unpack_from("<6IQ", meta, i * 32) for i in range(num_linears)]
            layers_d = [struct.unpack_from("<10I6Q", meta, num_linears * 32 + l * 88) for l in range(num_layers)]
            self.assertEqual(layers_d[0][0], 0)
            self.assertEqual(layers_d[0][1], 1)
            self.assertEqual(layers_d[1][0], 1)
            self.assertEqual(layers_d[1][1], 0)
            self.assertEqual(layers_d[27][0], 27)
            self.assertEqual(layers_d[27][1], 1)

            nb_base = 128 + meta_bytes
            u4_base = nb_base + total_nb * 4
            sc_base = u4_base + total_u4 * 16
            mx_w_base = sc_base + total_u4 * 2
            mx_s_base = mx_w_base + total_mx * 32

            rot_runner = runner._rot_h163_torch(dev, torch.bfloat16)
            rot_ref = v234._rot_h163_torch(dev, torch.bfloat16)
            self.assertTrue(torch.equal(rot_runner, rot_ref))

            # Layer 0 q_proj (MXFP8) & Layer 1 q_proj (U-1 ^8) bit-exact parity
            for desc in (linears[layers_d[0][2]], linears[layers_d[1][2]]):
                w_run = runner._dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, total_u4, total_mx, desc, rot_runner, dev)
                w_ref = v234._dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, desc, rot_ref, dev)
                self.assertTrue(torch.equal(w_run, w_ref), f"Dequant mismatch on desc={desc}")

            # Explicit bit-for-bit C++ decode8_to_h2 ((nib ^ 8) - 8) + Had.16.3 verification on Layer 1 q_proj row 0
            u1_desc = linears[layers_d[1][2]]
            _, _, qfmt, out_f, in_f, _, grp_off = u1_desc
            self.assertEqual(qfmt, runner.SLQW_FMT_U1_G32)
            row0_grps = in_f // 32
            raw_u4 = v234._pread_exact(fd, row0_grps * 16, u4_base + grp_off * 16)
            raw_sc = np.frombuffer(v234._pread_exact(fd, row0_grps * 2, sc_base + grp_off * 2), dtype=np.float16)
            cpp_row0 = torch.zeros(in_f, dtype=torch.bfloat16)
            for g in range(row0_grps):
                sc_val = float(raw_sc[g])
                vals = []
                for bi in range(16):
                    byte = raw_u4[g * 16 + bi]
                    vals.append(float(((byte & 0x0F) ^ 8) - 8) * sc_val)
                    vals.append(float((((byte >> 4) & 0x0F) ^ 8) - 8) * sc_val)
                t_grp = torch.tensor(vals, dtype=torch.float32).to(torch.bfloat16).view(2, 16) @ rot_ref
                cpp_row0[g * 32 : (g + 1) * 32] = t_grp.view(-1)
            w_u1 = runner._dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, total_u4, total_mx, u1_desc, rot_runner, dev)
            self.assertTrue(torch.equal(w_u1[0], cpp_row0))

            # R5 tamper: corrupt 1 nibble in synthetic single-group U-1 buffer must change dequantized output
            with tempfile.TemporaryDirectory() as td:
                tp = pathlib.Path(td)
                tamper_p = tp / "tamper_u1.bin"
                tamper_bytes = bytearray(raw_u4)
                tamper_bytes[0] ^= 0x01
                sc_bytes = v234._pread_exact(fd, row0_grps * 2, sc_base + grp_off * 2)
                tamper_p.write_bytes(bytes(tamper_bytes) + sc_bytes)
                tfd = v234._open_reg_nofollow(tamper_p)
                try:
                    tamper_desc = (1, 0, runner.SLQW_FMT_U1_G32, 1, in_f, 0, 0)
                    w_bad = runner._dequant_slqw_linear(tfd, 0, len(tamper_bytes), 0, 0, row0_grps, 0, tamper_desc, rot_runner, dev)
                    self.assertFalse(torch.equal(w_bad[0], cpp_row0))
                finally:
                    os.close(tfd)

                # R5 tamper: bad header CRC / bad magic / symlinked config.json must fail closed
                bad_hdr = bytearray(v234._pread_exact(fd, 128, 0))
                bad_hdr[0] = 0
                bad_slqw = tp / "bad_hdr.slqw"
                bad_slqw.write_bytes(bytes(bad_hdr))
                with self.assertRaises(RuntimeError):
                    runner.load_slqw_weights(bad_slqw, dev)

                crc_hdr = bytearray(v234._pread_exact(fd, 128, 0))
                crc_hdr[12] ^= 1
                bad_crc_slqw = tp / "bad_crc.slqw"
                bad_crc_slqw.write_bytes(bytes(crc_hdr))
                with self.assertRaises(RuntimeError):
                    runner.load_slqw_weights(bad_crc_slqw, dev)

                sym_dir = tp / "sym_bundle"
                sym_dir.mkdir()
                real_cfg = tp / "real_config.json"
                real_cfg.write_text('{"siliqwen_slqw_file": "x.slqw"}\n', encoding="utf-8")
                os.symlink(real_cfg, sym_dir / "config.json")
                with self.assertRaises((OSError, RuntimeError)):
                    runner.verify_bundle(sym_dir)
                with self.assertRaises((OSError, RuntimeError)):
                    runner.run_generate(sym_dir, "hi", "bf16", 1, "cpu")
                with self.assertRaises(ValueError):
                    runner.run_generate(sym_dir, "hi", "v720_64b", 1, "cpu")
                trav_dir = tp / "trav_bundle"
                trav_dir.mkdir()
                (trav_dir / "config.json").write_text('{"siliqwen_slqw_file": "../evil.slqw"}\n', encoding="utf-8")
                with self.assertRaises(RuntimeError):
                    runner.run_generate(trav_dir, "hi", "bf16", 1, "cpu")

                # R5 tamper: verify_bundle must reject absolute paths and '..' traversal in SHA256SUMS & siliqwen_slqw_file
                up_dir = v234._upstream_qwen_snapshot_dir()
                up_cfg = v234.load_json_strict(v234._resolve_hf_blob_regular(up_dir / "config.json"))
                for bad_fname in ("/etc/passwd", "../outside.txt", "sub/../../outside.txt"):
                    bad_dir = tp / f"bad_sum_{abs(hash(bad_fname))}"
                    bad_dir.mkdir()
                    (bad_dir / "config.json").write_bytes(v234._canonical_json_bytes(up_cfg))
                    (bad_dir / "SHA256SUMS").write_text(f"{'0' * 64}  {bad_fname}\n", encoding="utf-8")
                    with self.assertRaises(RuntimeError):
                        runner.verify_bundle(bad_dir)

                for bad_slqw_name in ("/tmp/evil.slqw", "../evil.slqw"):
                    bad_cfg_dir = tp / f"bad_slqw_cfg_{abs(hash(bad_slqw_name))}"
                    bad_cfg_dir.mkdir()
                    cfg_obj = {**up_cfg, "siliqwen_slqw_file": bad_slqw_name}
                    (bad_cfg_dir / "config.json").write_bytes(v234._canonical_json_bytes(cfg_obj))
                    rcpt_obj = {
                        "schema": "siliqwen.v3.verification_receipt.v1",
                        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                        "file_sha256": {},
                    }
                    rcpt_raw = v234._canonical_json_bytes(rcpt_obj)
                    (bad_cfg_dir / "verification_receipt.json").write_bytes(rcpt_raw)
                    rcpt_sha = hashlib.sha256(rcpt_raw).hexdigest()
                    (bad_cfg_dir / "SHA256SUMS").write_text(f"{rcpt_sha}  verification_receipt.json\n", encoding="utf-8")
                    with self.assertRaises(RuntimeError):
                        runner.verify_bundle(bad_cfg_dir)

                # R5 tamper: verify_bundle must reject swapped .slqw even when SHA256SUMS & receipt.file_sha256 match
                swap_dir = tp / "swap_slqw_bundle"
                swap_dir.mkdir()
                swap_slqw = b"SWAPPED_SLQW_BYTES"
                swap_sha = hashlib.sha256(swap_slqw).hexdigest()
                (swap_dir / "config.json").write_bytes(v234._canonical_json_bytes(up_cfg))
                (swap_dir / "siliqwen_2.0_u1_mxfp8.slqw").write_bytes(swap_slqw)
                cfg_sha = hashlib.sha256((swap_dir / "config.json").read_bytes()).hexdigest()
                swap_rcpt = {
                    "schema": "siliqwen.v3.verification_receipt.v1",
                    "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                    "slqw_v2_artifact": {
                        "slqw_filename": "siliqwen_2.0_u1_mxfp8.slqw",
                        "slqw_sha256": "0" * 64,
                        "slqw_bytes": len(swap_slqw),
                    },
                    "file_sha256": {
                        "config.json": cfg_sha,
                        "siliqwen_2.0_u1_mxfp8.slqw": swap_sha,
                    },
                }
                swap_rcpt_raw = v234._canonical_json_bytes(swap_rcpt)
                (swap_dir / "verification_receipt.json").write_bytes(swap_rcpt_raw)
                swap_rcpt_sha = hashlib.sha256(swap_rcpt_raw).hexdigest()
                (swap_dir / "SHA256SUMS").write_text(
                    f"{cfg_sha}  config.json\n{swap_sha}  siliqwen_2.0_u1_mxfp8.slqw\n{swap_rcpt_sha}  verification_receipt.json\n",
                    encoding="utf-8",
                )
                with self.assertRaises(RuntimeError):
                    runner.verify_bundle(swap_dir)
        finally:
            os.close(fd)


if __name__ == "__main__":
    unittest.main(verbosity=2)
