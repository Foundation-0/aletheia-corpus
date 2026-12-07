#!/usr/bin/env python3
"""Track S193 CPU Unit & Hygiene Regression Suite.

Designed for 3x -I execution under CUDA_VISIBLE_DEVICES="" with strict AST,
symlink, non-finite JSON, pure-Q rotation, Hamming(72,64)/[16,11,4] SECDED,
BOS=2 fail-closed, and .slgb v3 header roundtrip coverage.
"""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import struct
import sys
import tempfile

_PROBE_PATH = Path(__file__).resolve().parent / "s193_gemma4_e4b_probe.py"
_SPEC = importlib.util.spec_from_file_location("s193_gemma4_e4b_probe", _PROBE_PATH)
if _SPEC is None or _SPEC.loader is None:
    raise RuntimeError(f"Failed to load probe module spec from {_PROBE_PATH}")
probe = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(probe)


def _must_raise(exc_type: type[Exception], fn: object, label: str) -> None:
    try:
        fn()  # type: ignore[operator]
    except exc_type:
        return
    raise AssertionError(f"Expected {exc_type.__name__} for negative test: {label}")


def test_ast_and_hygiene_negative_controls() -> None:
    """Verify AST scanner catches bare assert, AST_DUP_DEF, CRLF, and path leaks."""
    probe.scan_python_ast_and_hygiene(Path(probe.__file__).resolve())
    probe.scan_python_ast_and_hygiene(Path(__file__).resolve())

    with tempfile.TemporaryDirectory(prefix="s193_hyg_") as tmp_s:
        td = Path(tmp_s)

        bad_assert = td / "bad_assert.py"
        bad_assert.write_text("x = 1\nassert x == 1\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_assert), "bare assert")

        bad_dup = td / "bad_dup.py"
        bad_dup.write_text("def dup_fn():\n    return 1\ndef dup_fn():\n    return 2\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_dup), "dup def")

        bad_leak = td / "bad_leak.py"
        leak_str = chr(47) + "home" + chr(47) + "nobody" + chr(47) + "leak"
        bad_leak.write_text(f"VAL = '{leak_str}'\n", encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_leak), "path leak")

        bad_crlf = td / "bad_crlf.py"
        bad_crlf.write_bytes(b"X = 1\r\n")
        _must_raise(probe.HygieneError, lambda: probe.scan_python_ast_and_hygiene(bad_crlf), "crlf")


def test_strict_json_and_symlink_negative_controls() -> None:
    """Verify O_NOFOLLOW symlink rejection and NaN/Infinity JSON rejection."""
    with tempfile.TemporaryDirectory(prefix="s193_json_") as tmp_s:
        td = Path(tmp_s)

        nan_p = td / "nan.json"
        nan_p.write_text('{"x": NaN}\n', encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(nan_p), "NaN JSON")

        inf_p = td / "inf.json"
        inf_p.write_text('{"x": Infinity}\n', encoding="utf-8")
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(inf_p), "Infinity JSON")

        tgt = td / "real.json"
        tgt.write_text('{"ok": 1}\n', encoding="utf-8")
        sym = td / "link.json"
        os.symlink(tgt, sym)
        _must_raise(probe.HygieneError, lambda: probe.read_json_strict(sym), "symlink JSON")


def test_pure_q_and_secded_and_bos_invariants() -> None:
    """Verify pure-Q Block-H4 / Had.16.3, [16,11,4], SECDED72, NVML order guard, and BOS."""
    probe.verify_orthogonal_q(probe.block_h4_matrix_q(), "Block-H4")
    probe.verify_orthogonal_q(probe.had163_matrix_q(), "Sloane Had.16.3")
    probe._require(probe.verify_ext_hamming_16_11_4_distance() == 4, "d_min != 4")

    # Verify nibble quantization bit identity matches C++ (nib ^ 8) - 8
    for q in range(-8, 8):
        nib = q & 0xF
        reconstructed = (nib ^ 8) - 8
        probe._require(reconstructed == q, f"Nibble mismatch for q={q}")

    # Verify BOS=2 rejection on missing/wrong BOS
    _must_raise(probe.BosContractError, lambda: probe.verify_bos_sequences([], "empty"), "empty seq")
    _must_raise(probe.BosContractError, lambda: probe.verify_bos_sequences([[0, 10, 20]], "pad"), "pad bos")
    probe.verify_bos_sequences([[2, 10, 20]], "valid")

    # Verify pure-Python vectorized parity helper matches scalar secded72_encode_u64 across 64 words
    for idx_w in range(64):
        w0 = (0x9E3779B9 * (idx_w + 1)) & 0xFFFFFFFF
        w1 = (0x85EBCA6B * (idx_w + 3)) & 0xFFFFFFFF
        w64 = w0 | (w1 << 32)
        p7 = 0
        for k in range(7):
            pk = probe._parity_u32_torch((w0 & probe.SECDED72_MASK_LO[k]) ^ (w1 & probe.SECDED72_MASK_HI[k]))
            p7 |= pk << k
        pall = probe._parity_u32_torch(w0 ^ w1 ^ p7)
        probe._require((p7 | (pall << 7)) == probe.secded72_encode_u64(w64), f"SECDED parity helper mismatch at {idx_w}")

    # Verify NvmlEnergyMonitor raises if summary() is called before exiting context
    mon = probe.NvmlEnergyMonitor()
    _must_raise(probe.GateFailureError, lambda: mon.summary(10), "nvml summary before exit")


def test_slgb_v3_header_and_check_dry_run() -> None:
    """Verify 136-byte .slgb v3 header struct layout, CRC32, and Verdict --check roundtrip."""
    hdr = struct.pack(
        "<12I4Q4f4i2I3fI",
        probe.SLGB_MAGIC,
        probe.SLGB_VERSION_V3,
        probe.GEMMA4_NUM_LAYERS,
        probe.GEMMA4_NUM_KV_LAYERS,
        probe.GEMMA4_HIDDEN_SIZE,
        probe.GEMMA4_VOCAB_SIZE,
        probe.GEMMA4_PLE_DIM,
        probe.LIVE_LINEAR_COUNT + 1,
        1,
        0,
        1,
        0,
        100,
        100,
        probe.NORM_SCALAR_PARAMS_FP32,
        0,
        50.59644,
        0.0197642,
        0.70710678,
        probe.GEMMA4_FINAL_SOFTCAP,
        0,
        1,
        2,
        3,
        probe.U4_LOOP_START,
        probe.U4_LOOP_END,
        0.0,
        0.0,
        1.0,
        0,
    )
    probe._require(len(hdr) == 136, f"Header pack size {len(hdr)} != 136")
    crc = probe.compute_slgb_v3_header_crc32(hdr)
    hdr_signed = hdr[:44] + struct.pack("<I", crc) + hdr[48:]
    probe._require(probe.compute_slgb_v3_header_crc32(hdr_signed) == crc, "CRC32 roundtrip mismatch")

    rc = probe.run_cpu_selftest()
    probe._require(rc == 0, f"run_cpu_selftest returned {rc}")


def main() -> int:
    """Execute all Track S193 CPU regression checks deterministically."""
    test_ast_and_hygiene_negative_controls()
    test_strict_json_and_symlink_negative_controls()
    test_pure_q_and_secded_and_bos_invariants()
    test_slgb_v3_header_and_check_dry_run()
    print("TEST_S193_CPU_ALL_PASS=1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
