#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S194 CPU Unit, Security & Hygiene Regression Suite (3x -I safe, 0 GPU/PyTorch)."""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import zlib

_TDIR = Path(__file__).resolve().parent
_PROBE_PATH = _TDIR / "s194_siliqwen_v2_probe.py"
_SPEC = importlib.util.spec_from_file_location("s194_siliqwen_v2_probe", _PROBE_PATH)
if _SPEC is None or _SPEC.loader is None:
    raise RuntimeError(f"Failed to load probe module spec from {_PROBE_PATH}")
probe = importlib.util.module_from_spec(_SPEC)
sys.modules["s194_siliqwen_v2_probe"] = probe
_SPEC.loader.exec_module(probe)

_INF_PATH = _TDIR / "run_siliqwen2_inference.py"
_INF_SPEC = importlib.util.spec_from_file_location("run_siliqwen2_inference", _INF_PATH)
if _INF_SPEC is None or _INF_SPEC.loader is None:
    raise RuntimeError(f"Failed to load inference CLI spec from {_INF_PATH}")
inf_cli = importlib.util.module_from_spec(_INF_SPEC)
sys.modules["run_siliqwen2_inference"] = inf_cli
_INF_SPEC.loader.exec_module(inf_cli)


def _must_raise(exc_type: type[Exception], fn: object, label: str) -> None:
    try:
        fn()  # type: ignore[operator]
    except exc_type:
        return
    raise RuntimeError(f"Expected {exc_type.__name__} for negative test: {label}")


def test_ast_and_hygiene_negative_controls() -> None:
    probe.scan_track_text_hygiene(_TDIR)

    with tempfile.TemporaryDirectory(prefix="s194_hyg_") as tmp_s:
        td = Path(tmp_s)

        bad_assert = td / "bad_assert.py"
        bad_assert.write_text("x = 1\nassert x == 1\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_assert), "bare assert")

        bad_dup = td / "bad_dup.py"
        bad_dup.write_text("def dup_fn():\n    return 1\ndef dup_fn():\n    return 2\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_dup), "dup def")

        bad_nested_dup = td / "bad_nested_dup.py"
        bad_nested_dup.write_text(
            "def outer():\n    def inner():\n        return 1\n    def inner():\n        return 2\n",
            encoding="utf-8",
        )
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_nested_dup), "nested dup def")

        bad_getattr = td / "bad_getattr.py"
        ga = "get" + "attr"
        bw = "back" + "ward"
        bad_getattr.write_text(f"fn = {ga}(object, '{bw}')\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_getattr), "folded backward getattr")

        bad_leak = td / "bad_leak.py"
        leak_str = chr(47) + "ho" + "me" + chr(47) + "nobody" + chr(47) + "leak"
        bad_leak.write_text(f"VAL = '{leak_str}'\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_leak), "path leak")

        bad_crlf = td / "bad_crlf.py"
        bad_crlf.write_bytes(b"X = 1\r\n")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_crlf), "crlf")


def test_strict_json_symlink_and_fifo_controls() -> None:
    with tempfile.TemporaryDirectory(prefix="s194_json_") as tmp_s:
        td = Path(tmp_s)

        nan_p = td / "nan.json"
        nan_p.write_text('{"x": NaN}\n', encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(nan_p), "NaN JSON")

        dup_p = td / "dup.json"
        dup_p.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(dup_p), "duplicate JSON key")
        _must_raise(
            inf_cli.SiliQwen2VerifyPreloadError,
            lambda: inf_cli._load_json_strict(b'{"a": 1, "a": 2}', "dup"),
            "inf_cli duplicate JSON key",
        )

        tgt = td / "real.json"
        tgt.write_text('{"ok": 1}\n', encoding="utf-8")
        sym = td / "link.json"
        os.symlink(tgt, sym)
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(sym), "symlink JSON")

        fifo = td / "pipe.json"
        os.mkfifo(fifo)
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(fifo), "FIFO JSON")


def test_pure_q_secded_fmix32_and_bos_invariants() -> None:
    probe.verify_orthogonal_q(probe.block_h4_matrix_q(), "Block-H4")
    probe.verify_orthogonal_q(probe.had163_matrix_q(), "Sloane Had.16.3")

    w64 = 0x13579BDF02468ACE
    ecc = probe.secded72_encode_u64(w64)
    for b in (0, 17, 31, 32, 47, 63):
        healed, st = probe.secded72_decode_heal_u64(w64 ^ (1 << b), ecc)
        probe._require(st == 1 and healed == w64, f"SEC heal failed at bit {b}")
    _, ded_st = probe.secded72_decode_heal_u64(w64 ^ (1 << 5) ^ (1 << 41), ecc)
    probe._require(ded_st == 2, "DED failed")

    s0, x0 = probe.iris_accum_word_py(0, 0x12345678, 0, 0)
    d0 = probe.iris_finalize_fmix32_py(s0, x0)
    probe._require(d0 == 0xBA36B39D, f"Murmur3-fmix32 mismatch: 0x{d0:08x}")

    if importlib.util.find_spec("numpy") is not None:
        import numpy as np

        words_u64 = [w64 ^ (i * 0x9E3779B97F4A7C15 & 0xFFFFFFFFFFFFFFFF) for i in range(16)]
        np_w64 = np.asarray(words_u64, dtype=np.uint64).reshape(-1, 2)
        np_ecc0 = probe.secded72_encode_u64_array_np(np_w64[:, 0])
        np_ecc1 = probe.secded72_encode_u64_array_np(np_w64[:, 1])
        for idx in range(8):
            probe._require(int(np_ecc0[idx]) == probe.secded72_encode_u64(words_u64[idx * 2]), "Vectorized SECDED col0 mismatch")
            probe._require(int(np_ecc1[idx]) == probe.secded72_encode_u64(words_u64[idx * 2 + 1]), "Vectorized SECDED col1 mismatch")

        words_u32 = [(0x12345678 + i * 0x01010101) & 0xFFFFFFFF for i in range(64)]
        ps, px = 0, 0
        for idx, wv in enumerate(words_u32):
            ps, px = probe.iris_accum_word_py(17 + idx, wv, ps, px)
        ns, nx = probe.iris_accum_u32_np(17, np.asarray(words_u32, dtype=np.uint32), 0, 0)
        probe._require((ps, px) == (ns, nx), f"Vectorized IRIS mismatch: {(ps, px)} != {(ns, nx)}")

    _must_raise(probe.BosContractError, lambda: probe.verify_bos_sequences([], "empty"), "empty seq")
    _must_raise(probe.BosContractError, lambda: probe.verify_bos_sequences([[0, 10, 20]], "wrong_bos"), "wrong bos")
    probe.verify_bos_sequences([[probe.QWEN2_BOS_TOKEN_ID, 10, 20]], "valid")

    mon = probe.NvmlEnergyMonitor()
    _must_raise(probe.GateFailureError, lambda: mon.summary(10), "nvml summary before exit")


def _build_valid_qwen2_meta_fixture() -> tuple[bytes, bytes, int, int, int]:
    """Build valid 128B header + 9,024B metadata prefix (197 linears, 28 layers, inv_freq) for Qwen2.5-1.5B."""
    shapes = [
        (probe.QWEN2_Q_DIM, probe.QWEN2_HIDDEN_SIZE),
        (probe.QWEN2_KV_DIM, probe.QWEN2_HIDDEN_SIZE),
        (probe.QWEN2_KV_DIM, probe.QWEN2_HIDDEN_SIZE),
        (probe.QWEN2_HIDDEN_SIZE, probe.QWEN2_Q_DIM),
        (probe.QWEN2_INTERM_SIZE, probe.QWEN2_HIDDEN_SIZE),
        (probe.QWEN2_INTERM_SIZE, probe.QWEN2_HIDDEN_SIZE),
        (probe.QWEN2_HIDDEN_SIZE, probe.QWEN2_INTERM_SIZE),
    ]
    lin_chunks: list[bytes] = []
    lay_chunks: list[bytes] = []
    u4_off = 0
    mx_off = 0
    nb_off = 0
    for l_idx in range(probe.QWEN2_NUM_LAYERS):
        is_mx = 1 if l_idx in (0, probe.QWEN2_NUM_LAYERS - 1) else 0
        qfmt = probe.SLQW_FMT_MXFP8_G32 if is_mx else probe.SLQW_FMT_U1_G32
        idxs: list[int] = []
        for kind, (out_f, in_f) in enumerate(shapes):
            n_grp = (out_f * in_f) // 32
            lin_idx = len(lin_chunks)
            idxs.append(lin_idx)
            if is_mx:
                lin_chunks.append(struct.pack("<6IQ", l_idx, kind, qfmt, out_f, in_f, 0, mx_off))
                mx_off += n_grp
            else:
                lin_chunks.append(struct.pack("<6IQ", l_idx, kind, qfmt, out_f, in_f, 0, u4_off))
                u4_off += n_grp
        o_in = nb_off; nb_off += probe.QWEN2_HIDDEN_SIZE
        o_pa = nb_off; nb_off += probe.QWEN2_HIDDEN_SIZE
        o_bq = nb_off; nb_off += probe.QWEN2_Q_DIM
        o_bk = nb_off; nb_off += probe.QWEN2_KV_DIM
        o_bv = nb_off; nb_off += probe.QWEN2_KV_DIM
        lay_chunks.append(struct.pack("<10I6Q", l_idx, is_mx, *idxs, 0, o_in, o_pa, o_bq, o_bk, o_bv, 0))
    # Tied lm_head_g32
    lm_grps = (probe.QWEN2_VOCAB_SIZE * probe.QWEN2_HIDDEN_SIZE) // 32
    lin_chunks.append(struct.pack("<6IQ", 0, 7, probe.SLQW_FMT_U1_G32, probe.QWEN2_VOCAB_SIZE, probe.QWEN2_HIDDEN_SIZE, 0, u4_off))
    u4_off += lm_grps
    nb_off += probe.QWEN2_HIDDEN_SIZE
    probe._require(nb_off == probe.QWEN2_NORM_BIAS_F32_COUNT, "fixture norm/bias count")

    inv_vals = [1.0 / (probe.QWEN2_ROPE_THETA ** (float(2 * i) / float(probe.QWEN2_HEAD_DIM))) for i in range(probe.QWEN2_HEAD_DIM // 2)]
    inv_b = struct.pack(f"<{probe.QWEN2_HEAD_DIM // 2}f", *inv_vals)
    meta_prefix = b"".join(lin_chunks) + b"".join(lay_chunks) + inv_b
    payload_bytes = (len(meta_prefix) + nb_off * 4) + (u4_off * 18) + (mx_off * 33)
    return meta_prefix, inv_b, u4_off, mx_off, payload_bytes


def test_slqw_preload_verify_and_check_roundtrip() -> None:
    meta_prefix, _, u4_off, mx_off, payload_bytes = _build_valid_qwen2_meta_fixture()
    iris_step = 0xBA36B39D
    iris_full = 0xCAFEBABE

    # Compute exact payload CRC-32 of meta_prefix followed by (payload_bytes - len(meta_prefix)) zero bytes
    pcrc = zlib.crc32(meta_prefix, 0)
    zero_1m = b"\x00" * (1 << 20)
    rem_z = payload_bytes - len(meta_prefix)
    while rem_z > 0:
        take = min(rem_z, len(zero_1m))
        pcrc = zlib.crc32(zero_1m[:take] if take < len(zero_1m) else zero_1m, pcrc)
        rem_z -= take
    pcrc &= 0xFFFFFFFF

    hdr_base = struct.pack(
        "<12I4Q2f10I",
        probe.SLQW_MAGIC, probe.SLQW_VERSION_V2, probe.QWEN2_NUM_LAYERS,
        probe.QWEN2_HIDDEN_SIZE, probe.QWEN2_INTERM_SIZE, probe.QWEN2_VOCAB_SIZE,
        probe.QWEN2_NUM_ATTN_HEADS, probe.QWEN2_NUM_KV_HEADS, probe.QWEN2_HEAD_DIM,
        probe.QWEN2_TOTAL_LINEARS, 1, 1, u4_off, mx_off, probe.QWEN2_NORM_BIAS_F32_COUNT,
        payload_bytes, probe.QWEN2_RMS_NORM_EPS, probe.QWEN2_ROPE_THETA,
        iris_step, iris_full, pcrc, 0, 0, 0, 0, 0, 0, 0,
    )
    hcrc = probe.compute_slqw_header_crc32(hdr_base)
    hdr = hdr_base[:100] + struct.pack("<I", hcrc) + hdr_base[104:]
    slqw_total = 128 + payload_bytes

    # Positive & negative metadata validator unit controls (H2)
    meta_ok = inf_cli.validate_slqw_header_and_metadata(hdr, meta_prefix, slqw_total)
    probe._require(meta_ok["total_u4_groups"] == u4_off and meta_ok["total_mxfp8_groups"] == mx_off, "meta check")

    bad_hdr_dim = bytearray(hdr)
    struct.pack_into("<I", bad_hdr_dim, 12, 768)  # corrupt hidden_size
    bad_hcrc = probe.compute_slqw_header_crc32(bytes(bad_hdr_dim))
    struct.pack_into("<I", bad_hdr_dim, 100, bad_hcrc)
    _must_raise(
        inf_cli.SiliQwen2VerifyPreloadError,
        lambda: inf_cli.validate_slqw_header_and_metadata(bytes(bad_hdr_dim), meta_prefix, slqw_total),
        "bad hidden_size",
    )

    bad_meta_fmt = bytearray(meta_prefix)
    struct.pack_into("<I", bad_meta_fmt, (196 * 32) + 8, 2)  # corrupt lm_head quant_fmt -> MXFP8
    _must_raise(
        inf_cli.SiliQwen2VerifyPreloadError,
        lambda: inf_cli.validate_slqw_header_and_metadata(hdr, bytes(bad_meta_fmt), slqw_total),
        "bad lm_head quant_fmt",
    )

    with tempfile.TemporaryDirectory(prefix="s194_rel_") as tmp_s:
        rd = Path(tmp_s)
        slqw_p = rd / probe.SLQW_FILENAME
        with open(slqw_p, "wb") as f:
            f.write(hdr)
            f.write(meta_prefix)
            f.truncate(slqw_total)
        slqw_sha = probe.file_sha256(slqw_p)

        (rd / "config.json").write_text(
            json.dumps({
                "hidden_size": probe.QWEN2_HIDDEN_SIZE,
                "intermediate_size": probe.QWEN2_INTERM_SIZE,
                "num_hidden_layers": probe.QWEN2_NUM_LAYERS,
                "num_attention_heads": probe.QWEN2_NUM_ATTN_HEADS,
                "num_key_value_heads": probe.QWEN2_NUM_KV_HEADS,
                "vocab_size": probe.QWEN2_VOCAB_SIZE,
                "bos_token_id": probe.QWEN2_BOS_TOKEN_ID,
                "tie_word_embeddings": True,
                "iris_golden_crc32": f"0x{hcrc:08x}",
                "iris_step_device_fmix32": f"0x{iris_step:08x}",
                "iris_full_device_fmix32": f"0x{iris_full:08x}",
            }),
            encoding="utf-8",
        )
        rcpt_base = {
            "schema": "aletheia.s194.release_receipt.v1",
            "status": "PROMOTE_U1",
            "overall_pass": True,
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "gates": {"KG-SQ2-1": True, "KG-SQ2-2": True, "overall_pass": True},
            "slqw_filename": probe.SLQW_FILENAME,
            "slqw_bytes": slqw_total,
            "slqw_sha256": slqw_sha,
            "iris_golden_crc32": f"0x{hcrc:08x}",
            "iris_step_device_fmix32": f"0x{iris_step:08x}",
            "iris_full_device_fmix32": f"0x{iris_full:08x}",
        }
        rcpt_p = rd / "verification_receipt.json"
        rcpt_p.write_text(json.dumps(rcpt_base), encoding="utf-8")

        ok = inf_cli.verify_release_bundle_pre_load(rd)
        probe._require(ok["slqw_header_crc32_ok"] and ok["slqw_payload_crc32_ok"] and ok["descriptors_verified"], "pre-load verify failed")

        # Negative control H2: KG-SQ2-1=False while overall_pass=True MUST fail closed!
        rcpt_bad_kg1 = {**rcpt_base, "gates": {"KG-SQ2-1": False, "KG-SQ2-2": True, "overall_pass": True}}
        rcpt_p.write_text(json.dumps(rcpt_bad_kg1), encoding="utf-8")
        _must_raise(inf_cli.SiliQwen2VerifyPreloadError, lambda: inf_cli.verify_release_bundle_pre_load(rd), "KG-SQ2-1 false")

        rcpt_bad_kg2 = {**rcpt_base, "gates": {"KG-SQ2-1": True, "KG-SQ2-2": False, "overall_pass": True}}
        rcpt_p.write_text(json.dumps(rcpt_bad_kg2), encoding="utf-8")
        _must_raise(inf_cli.SiliQwen2VerifyPreloadError, lambda: inf_cli.verify_release_bundle_pre_load(rd), "KG-SQ2-2 false")

        rcpt_bad_bytes = {**rcpt_base, "slqw_bytes": True}
        rcpt_p.write_text(json.dumps(rcpt_bad_bytes), encoding="utf-8")
        _must_raise(inf_cli.SiliQwen2VerifyPreloadError, lambda: inf_cli.verify_release_bundle_pre_load(rd), "bool slqw_bytes")

        rcpt_p.write_text(json.dumps(rcpt_base), encoding="utf-8")
        # Tamper 1 payload byte -> must fail closed!
        with open(slqw_p, "r+b") as f:
            f.seek(slqw_total - 1)
            f.write(b"\x01")
        _must_raise(inf_cli.SiliQwen2VerifyPreloadError, lambda: inf_cli.verify_release_bundle_pre_load(rd), "tampered slqw")


def main() -> int:
    test_ast_and_hygiene_negative_controls()
    test_strict_json_symlink_and_fifo_controls()
    test_pure_q_secded_fmix32_and_bos_invariants()
    test_slqw_preload_verify_and_check_roundtrip()
    print(json.dumps({"status": "S194_CPU_TESTS_PASS", "tests": 4}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
