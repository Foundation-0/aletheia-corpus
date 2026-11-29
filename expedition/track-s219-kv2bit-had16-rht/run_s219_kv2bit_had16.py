#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S219 (EXP-Q105b + S216 U-1): 2.0625 bpw Sloane Had.16.3 * D * H_16 KV-Cache.

Tests 2.0625 bpw (7.7576x vs BF16, exact bit-packed 33 B per 128-dim KV head vector:
32 B packed 2-bit Lloyd-Max codes + 1 B float8_e5m2 optimal scale) KV-cache quantization
across all 28 layers of live RTX 3080 Qwen2.5-1.5B-Instruct (BF16) and SiliQwen 2.0:
  - Phase 1 (BF16 Qwen2.5-1.5B): bf16_kv, unrot_2bit_kv, sylvester_h128_2bit_kv,
    sylvester_rht_2bit_kv, had163_rht_2bit_kv, r5_decoy_2bit_kv
  - Phase 2 (SiliQwen 2.0): slqw_bf16_kv, slqw_unrot_2bit_kv, slqw_had163_2bit_kv

Evaluates long-context WikiText-2 test PPL (L=2048), incremental bit-packed KV-cache
Needle-in-a-Haystack / Passkey Retrieval (N=40 across 5 depths at L=1024..2048),
real 28-layer K/V SQNR + Adversarial Walsh-Coherent KV Stress Probe, and held-out
ARC-Challenge (N=300) acc_norm & L_ans.

MANDATORY K-06 LIVE GPU WRAPPER:
  time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    python3 -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/Projects/expedition/track-s219-kv2bit-had16-rht/run_s219_kv2bit_had16.py" \
    --run-live-gpu
"""

from __future__ import annotations

import argparse
import ast
import ctypes
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import stat
import struct
import sys
import tempfile
import threading
import time
from typing import Any, Sequence
import zlib

TRACK_NAME = "S219"
EXPERIMENT_ID = "EXP-Q105b"
PREREG_FILENAME = "PREREGISTRATION.md"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "f16fbeea47bc864d6bf54f198a8da17eb0278911328992f96aa214e50b21cd42"

MODEL_KEY = "models--Qwen--Qwen2.5-1.5B-Instruct"
MODEL_SNAPSHOT_SHA = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
ARC_DATASET_KEY = "datasets--allenai--ai2_arc"
ARC_DATASET_REV = "210d026faf9955653af8916fad021475a3f00453"
WT2_DATASET_KEY = "datasets--Salesforce--wikitext"
WT2_DATASET_REV = "b08601e04326c79dfdd32d625aee71d232d685c3"
SLQW_FILENAME = "siliqwen_2.0_u1_mxfp8.slqw"

SLQW_MAGIC = 0x534C5157
SLQW_VERSION_V2 = 2
SLQW_FMT_U1_G32 = 1
SLQW_FMT_MXFP8_G32 = 2

QWEN2_BOS_TOKEN_ID = 151643
QWEN2_PAD_TOKEN_ID = 151643
QWEN2_EOS_TOKEN_ID = 151645
QWEN2_VOCAB_SIZE = 151936
QWEN2_HIDDEN_SIZE = 1536
QWEN2_INTERM_SIZE = 8960
QWEN2_NUM_LAYERS = 28
QWEN2_NUM_ATTN_HEADS = 12
QWEN2_NUM_KV_HEADS = 2
QWEN2_HEAD_DIM = 128
QWEN2_Q_DIM = 1536
QWEN2_KV_DIM = 256
QWEN2_RMS_NORM_EPS = 1e-6
QWEN2_ROPE_THETA = 1000000.0
QWEN2_LAYER_LINEARS = 196
QWEN2_TOTAL_LINEARS = 197

# Exact Sloane Had.16.3 matrix (Track S216 verify_s216_exact.py)
SLOANE_HAD_16_3_STRINGS: tuple[str, ...] = (
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
)

SLOANE_HAD_16_3_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ch == "+" else -1 for ch in row) for row in SLOANE_HAD_16_3_STRINGS
)

SYLVESTER_H16_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ((r & c).bit_count() & 1) == 0 else -1 for c in range(16)) for r in range(16)
)

SYLVESTER_H8_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ((r & c).bit_count() & 1) == 0 else -1 for c in range(8)) for r in range(8)
)

# Exact S210 .slqw rot_mode=1 row negative bitmasks for Sloane Had.16.3 weight dequant
HAD163_ROW_NEG_MASKS = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

MAX_JSON_BYTES = 32 * 1024 * 1024
MAX_SAFETENSORS_HDR_BYTES = 16 * 1024 * 1024

DISTRACTOR_SENTENCES: tuple[str, ...] = (
    "The grass is green. The sky is blue. The sun is yellow. Here we go. There and back again.",
    "Autumn leaves drift slowly across the quiet stone courtyard beneath pale gray clouds.",
    "A wooden sailboat glides past the harbor lighthouse as seagulls circle above the pier.",
    "Morning fog settles over the valley orchard before a gentle breeze clears the hillside.",
    "The library clock ticks softly while rain taps against tall arched windows.",
    "Freshly baked bread cools beside copper kettles on a wide oak kitchen counter.",
    "Small silver minnows dart between smooth pebbles in the shallow mountain creek.",
    "Lantern light flickers along the winding cobble path near the old botanical garden.",
    "Distant thunder rolls across the western ridge while swallows skim above the meadow.",
    "A ceramic teapot rests beside folded maps and brass compasses on the study desk.",
    "Pine needles carpet the narrow forest trail leading toward the northern overlook.",
    "Soft snow falls steadily over cedar rooftops under a calm winter twilight.",
)


class GateFailureError(RuntimeError):
    """Raised when a preregistered contract, check, or gate fails."""


class HygieneError(RuntimeError):
    """Raised when file, AST, path, or serialization hygiene fails."""


class BosContractError(ValueError):
    """Raised when explicit BOS token enforcement fails."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _require_finite(val: float, label: str) -> float:
    if type(val) is bool or not isinstance(val, (int, float)):
        raise GateFailureError(f"Non-numeric value for {label}: {type(val).__name__}")
    fval = float(val)
    if not math.isfinite(fval):
        raise GateFailureError(f"Non-finite value for {label}: {val!r}")
    return fval


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        return a == b
    return a == b


def _track_dir() -> Path:
    return Path(__file__).resolve().parent


def _hf_hub_root() -> Path:
    return Path.home() / ".cache" / "huggingface" / "hub"


def _model_snapshot_dir() -> Path:
    return _hf_hub_root() / MODEL_KEY / "snapshots" / MODEL_SNAPSHOT_SHA


def _arc_snapshot_dir() -> Path:
    return _hf_hub_root() / ARC_DATASET_KEY / "snapshots" / ARC_DATASET_REV


def _wt2_snapshot_dir() -> Path:
    return _hf_hub_root() / WT2_DATASET_KEY / "snapshots" / WT2_DATASET_REV


def _siliqwen2_slqw_path() -> Path:
    return Path.home() / "hf-releases" / "SiliQwen-2.0" / SLQW_FILENAME


def _sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _open_dir_nofollow(dir_path: Path) -> int:
    flags = os.O_RDONLY | os.O_DIRECTORY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_CLOEXEC"):
        flags |= os.O_CLOEXEC
    fd = os.open(str(dir_path), flags)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISDIR(st.st_mode), f"Not a directory: {dir_path}", HygieneError)
        return fd
    except Exception:
        os.close(fd)
        raise


def _open_regular_nofollow(path: Path, flags: int) -> int:
    parent_fd = _open_dir_nofollow(path.parent)
    try:
        open_flags = flags
        if hasattr(os, "O_NOFOLLOW"):
            open_flags |= os.O_NOFOLLOW
        if hasattr(os, "O_CLOEXEC"):
            open_flags |= os.O_CLOEXEC
        fd = os.open(path.name, open_flags, dir_fd=parent_fd)
        try:
            st = os.fstat(fd)
            _require(stat.S_ISREG(st.st_mode), f"Not a regular file: {path}", HygieneError)
            return fd
        except Exception:
            os.close(fd)
            raise
    finally:
        os.close(parent_fd)


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        st = os.fstat(fd)
        _require(st.st_size <= max_bytes, f"File too large: {path.name} ({st.st_size} B)", HygieneError)
        chunks: list[bytes] = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _file_sha256(path: Path) -> str:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        h = hashlib.sha256()
        while True:
            chunk = os.read(fd, 4 << 20)
            if not chunk:
                break
            h.update(chunk)
        return h.hexdigest()
    finally:
        os.close(fd)


def _resolve_hf_blob_regular(path: Path) -> Path:
    resolved = path.resolve(strict=True)
    _require(resolved.is_file() and not resolved.is_symlink(), f"Invalid HF blob target: {path.name}", HygieneError)
    return resolved


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(k not in out, f"Duplicate JSON key: {k}", HygieneError)
        out[k] = v
    return out


def _reject_nonfinite_const(tok: str) -> Any:
    raise HygieneError(f"Non-finite JSON constant rejected: {tok}")


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    try:
        return json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
        )
    except Exception as exc:
        raise HygieneError(f"Strict JSON parse failed for {label}: {exc}") from exc


def read_json_strict(path: Path) -> Any:
    return parse_json_bytes_strict(_read_regular_bytes_nofollow(path), path.name)


def load_prereg_from_markdown(md_path: Path) -> tuple[dict[str, Any], str]:
    raw = _read_regular_bytes_nofollow(md_path)
    _require(b"\r" not in raw, f"CR byte in {md_path.name}", HygieneError)
    sha = _sha256_bytes(raw)
    _require(sha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {sha} != {PINNED_PREREG_SHA256}")
    text = raw.decode("utf-8")
    blocks = re.findall(r"```json\n(.*?)\n```", text, flags=re.DOTALL)
    _require(len(blocks) == 1, f"Expected 1 JSON block in {md_path.name}, got {len(blocks)}")
    cfg = parse_json_bytes_strict(blocks[0].encode("utf-8"), md_path.name)
    return cfg, sha


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"
    return txt.encode("utf-8")


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    parent = path.parent
    parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(parent))
    tmp_path = Path(tmp_name)
    try:
        mv = memoryview(payload)
        off = 0
        while off < len(mv):
            wrote = os.write(fd, mv[off:])
            _require(wrote > 0, f"Short write to {tmp_path.name}", HygieneError)
            off += wrote
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.chmod(str(tmp_path), 0o644)
        os.replace(str(tmp_path), str(path))
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_path.exists():
            tmp_path.unlink()


def write_json_atomic(path: Path, obj: Any) -> None:
    atomic_write_bytes(path, canonical_json_bytes(obj))


def write_text_atomic(path: Path, text: str) -> None:
    _require("\r" not in text, f"CR byte forbidden in {path.name}", HygieneError)
    atomic_write_bytes(path, text.encode("utf-8"))


# ---------------------------------------------------------------------------
# AST & Text Hygiene Scanners
# ---------------------------------------------------------------------------

def _leak_needles() -> tuple[str, ...]:
    user_name = Path.home().name
    return (
        "/ho" + "me/" + user_name,
        "/Us" + "ers/" + user_name,
    )


def _backprop_needles() -> tuple[str, ...]:
    return ("back" + "ward(", "auto" + "grad.grad(")


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    raw = _read_regular_bytes_nofollow(py_path)
    _require(b"\r" not in raw, f"CR byte detected in {py_path.name}", HygieneError)
    text = raw.decode("utf-8")
    for needle in _leak_needles():
        _require(needle not in text, f"Home path leak in {py_path.name}", HygieneError)
    for bneedle in _backprop_needles():
        _require(bneedle not in text, f"Forbidden backprop call literal in {py_path.name}", HygieneError)

    tree = ast.parse(text, filename=py_path.name)
    bare_asserts = 0
    bad_calls = 0
    dup_defs: list[str] = []

    def _check_scope(stmts: Sequence[ast.stmt], scope_prefix: str) -> None:
        seen: set[str] = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if st.name in seen:
                    dup_defs.append(f"{scope_prefix}{st.name}")
                seen.add(st.name)
                _check_scope(st.body, f"{scope_prefix}{st.name}.")

    _check_scope(tree.body, "")

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Attribute) and fn.attr in ("back" + "ward", "grad"):
                bad_calls += 1
    _require(bare_asserts == 0, f"Bare assert detected in {py_path.name}: {bare_asserts}", HygieneError)
    _require(bad_calls == 0, f"Backprop AST call detected in {py_path.name}: {bad_calls}", HygieneError)
    _require(not dup_defs, f"AST_DUP_DEF detected in {py_path.name}: {dup_defs}", HygieneError)
    return {
        "py_ast_clean": True,
        "ast_dup_def_count": 0,
        "zero_bare_asserts": True,
        "zero_backprop_calls": True,
        "zero_home_leaks_py": True,
        "zero_crlf_py": True,
    }


def scan_track_text_hygiene(tdir: Path) -> dict[str, Any]:
    weight_exts = {".slgb", ".slqw", ".safetensors", ".bin", ".pt", ".pth", ".gguf", ".slqi"}
    text_exts = {".py", ".json", ".md", ".sh"}
    needles = _leak_needles()
    for p in sorted(tdir.iterdir()):
        if p.name == "__pycache__" or p.name.endswith(".pyc"):
            raise HygieneError(f"Forbidden pycache artifact in track dir: {p.name}")
        _require(not p.is_symlink(), f"Symlink forbidden in track dir: {p.name}", HygieneError)
        if p.is_file():
            _require(p.suffix not in weight_exts, f"Weight binary forbidden in track dir: {p.name}", HygieneError)
            if p.suffix in text_exts:
                raw = _read_regular_bytes_nofollow(p)
                _require(b"\r" not in raw, f"CR byte found in {p.name}", HygieneError)
                txt = raw.decode("utf-8")
                for needle in needles:
                    _require(needle not in txt, f"Home path leak found in {p.name}", HygieneError)
    return {
        "zero_home_leaks_dir": True,
        "zero_crlf_dir": True,
        "zero_weight_files_in_track": True,
        "zero_pycache": True,
    }


# ---------------------------------------------------------------------------
# Exact S216 Sloane Had.16.3 Integer Algebra, SplitMix64, Bitwidth & Stats
# ---------------------------------------------------------------------------

def splitmix64_next(state: int) -> tuple[int, int]:
    s = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = s
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
    return s, z


def make_rademacher_diag(seed: int, n: int) -> list[int]:
    rng = int(seed) & 0xFFFFFFFFFFFFFFFF
    out: list[int] = []
    for _ in range(n):
        rng, r = splitmix64_next(rng)
        out.append(1 if (r & 1) == 0 else -1)
    return out


def verify_exact_had163_and_bpw_algebra(d_seed: int = 219100) -> dict[str, Any]:
    """Verify exact integer orthogonality of Had.16.3, H_16, H_8, 128D lift, bit-packing & bpw."""
    # 1. Verify SLOANE_HAD_16_3_INT matches HAD163_ROW_NEG_MASKS verbatim
    for r in range(16):
        mask = HAD163_ROW_NEG_MASKS[r]
        for c in range(16):
            expected = -1 if ((mask >> c) & 1) else 1
            _require(SLOANE_HAD_16_3_INT[r][c] == expected, f"Had.16.3 mask mismatch at ({r},{c})")

    # 2. Verify exact integer orthogonality of H_8, H_16, and Sloane Had.16.3
    for label, mat, dim in (
        ("SYLVESTER_H8", SYLVESTER_H8_INT, 8),
        ("SYLVESTER_H16", SYLVESTER_H16_INT, 16),
        ("SLOANE_HAD_16_3", SLOANE_HAD_16_3_INT, 16),
    ):
        _require(len(mat) == dim and all(len(row) == dim for row in mat), f"Bad shape for {label}")
        for r in range(dim):
            for c in range(dim):
                v = mat[r][c]
                _require(v == 1 or v == -1, f"Non +-1 entry in {label}")
        for i in range(dim):
            for j in range(dim):
                dot_rr = sum(mat[i][k] * mat[j][k] for k in range(dim))
                dot_cc = sum(mat[k][i] * mat[k][j] for k in range(dim))
                tgt = dim if i == j else 0
                _require(dot_rr == tgt and dot_cc == tgt, f"Orthogonality failed for {label} at ({i},{j})")

    # 3. Verify exact 128D integer lift M = (H_8 x Had.16.3) * D_128 * (I_8 x H_16): M^T M = 2048 * I_128
    d128 = make_rademacher_diag(d_seed, 128)
    _require(len(d128) == 128 and all(x in (-1, 1) for x in d128), "Invalid D_128")
    # Build integer M[128][128] where row (r8, r16), col (c8, c16) is:
    # sum_{k=0..15} H_8[r8][c8] * Had163[r16][k] * d128[c8*16 + k] * H_16[k][c16]
    m128: list[list[int]] = [[0] * 128 for _ in range(128)]
    for c8 in range(8):
        off = c8 * 16
        # Compute 16x16 block B_{c8}[r16][c16] = sum_k Had163[r16][k] * d128[off+k] * H16[k][c16]
        blk = [
            [
                sum(SLOANE_HAD_16_3_INT[r16][k] * d128[off + k] * SYLVESTER_H16_INT[k][c16] for k in range(16))
                for c16 in range(16)
            ]
            for r16 in range(16)
        ]
        for r8 in range(8):
            h8_val = SYLVESTER_H8_INT[r8][c8]
            r_off = r8 * 16
            for r16 in range(16):
                row_dst = m128[r_off + r16]
                row_src = blk[r16]
                for c16 in range(16):
                    row_dst[off + c16] = h8_val * row_src[c16]

    # Exact Parseval & orthogonality check on all 128 rows (M M^T = 2048 I_128)
    for i in range(128):
        ri = m128[i]
        diag_dot = sum(x * x for x in ri)
        _require(diag_dot == 2048, f"128D Had.16.3 norm mismatch at row {i}: {diag_dot}")
        for j in range(i + 1, 128):
            rj = m128[j]
            off_dot = sum(a * b for a, b in zip(ri, rj))
            _require(off_dot == 0, f"128D Had.16.3 non-orthogonal rows ({i},{j}): {off_dot}")

    # 4. Verify lossless 4 x 2-bit -> uint8 bit-packing across all 256 possible 4-tuples
    for b_val in range(256):
        q0 = b_val & 3
        q1 = (b_val >> 2) & 3
        q2 = (b_val >> 4) & 3
        q3 = (b_val >> 6) & 3
        repacked = q0 | (q1 << 2) | (q2 << 4) | (q3 << 6)
        _require(repacked == b_val, f"2-bit pack round-trip failed at {b_val}")

    # 5. Exact Fraction bpw accounting
    bpw_q = Fraction(128 * 2 + 8, 128)
    comp_q = Fraction(16, 1) / bpw_q
    _require(bpw_q == Fraction(33, 16), f"Unexpected bpw fraction: {bpw_q}")
    _require(comp_q == Fraction(256, 33), f"Unexpected compression fraction: {comp_q}")

    return {
        "had163_int_ortho_exact": True,
        "h16_int_ortho_exact": True,
        "h8_int_ortho_exact": True,
        "had163_128d_int_ortho_2048_exact": True,
        "pack_2bit_all_256_roundtrip_exact": True,
        "exact_bpw_fraction": f"{bpw_q.numerator}/{bpw_q.denominator}",
        "exact_bpw_float": float(bpw_q),
        "exact_compression_fraction": f"{comp_q.numerator}/{comp_q.denominator}",
        "exact_compression_float": float(comp_q),
    }


def exact_mcnemar_one_sided_gt(a_bits: Sequence[int], b_bits: Sequence[int]) -> dict[str, Any]:
    """Exact one-sided McNemar binomial test for H1: P(A=1,B=0) > P(A=0,B=1)."""
    _require(len(a_bits) == len(b_bits) and len(a_bits) > 0, "Mismatched binary outcome lengths")
    n = len(a_bits)
    b_cnt = 0
    c_cnt = 0
    for a, b in zip(a_bits, b_bits):
        ai = int(a)
        bi = int(b)
        _require(ai in (0, 1) and bi in (0, 1), "Non-binary McNemar value")
        if ai == 1 and bi == 0:
            b_cnt += 1
        elif ai == 0 and bi == 1:
            c_cnt += 1
    n_disc = b_cnt + c_cnt
    if n_disc == 0:
        p_val = 1.0
    else:
        tail = sum(math.comb(n_disc, k) for k in range(b_cnt, n_disc + 1))
        p_val = float(Fraction(tail, 1 << n_disc))
    mean_a = sum(int(x) for x in a_bits) / float(n)
    mean_b = sum(int(x) for x in b_bits) / float(n)
    return {
        "n": n,
        "b_a_wins": b_cnt,
        "c_b_wins": c_cnt,
        "n_discordant": n_disc,
        "mean_a": mean_a,
        "mean_b": mean_b,
        "mean_delta": mean_a - mean_b,
        "p_one_sided": _require_finite(p_val, "mcnemar_p"),
    }


def paired_sign_flip_p(
    a_vals: Sequence[float],
    b_vals: Sequence[float],
    *,
    seed: int,
    n_perm: int = 10000,
) -> dict[str, Any]:
    """Deterministic one-sided paired sign-flip permutation test for mean(A - B) > 0."""
    _require(len(a_vals) == len(b_vals) and len(a_vals) > 0, "Mismatched paired lengths")
    diffs = [float(a) - float(b) for a, b in zip(a_vals, b_vals)]
    obs_sum = sum(diffs)
    n = len(diffs)
    nz = [d for d in diffs if d != 0.0]
    rng = random.Random(int(seed))
    ge_cnt = 0
    for _ in range(int(n_perm)):
        s = 0.0
        for d in nz:
            if rng.getrandbits(1):
                s += d
            else:
                s -= d
        if s >= obs_sum - 1e-12:
            ge_cnt += 1
    p_val = float(ge_cnt + 1) / float(int(n_perm) + 1)
    return {
        "n": n,
        "n_nonzero": len(nz),
        "mean_a": sum(float(x) for x in a_vals) / float(n),
        "mean_b": sum(float(x) for x in b_vals) / float(n),
        "mean_delta": obs_sum / float(n),
        "n_perm": int(n_perm),
        "seed": int(seed),
        "p_one_sided": _require_finite(p_val, "perm_p"),
    }


# ---------------------------------------------------------------------------
# Live NVML Energy Telemetry Monitor
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler whose summary() is safely called strictly after __exit__."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
        self.t_start: float | None = None
        self.t_end: float | None = None
        self._stop = False
        self._thread: Any = None
        self._lib: Any = None
        self._handle = ctypes.c_void_p()
        self._exited = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed")
        rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
        _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed")
        self._lib = lib
        self._stop = False
        self.samples_mw.clear()
        self.temps_c.clear()
        self._exited = False
        self.t_start = time.monotonic()

        def _poll() -> None:
            pw = ctypes.c_uint()
            tp = ctypes.c_uint()
            period = 1.0 / self.sample_hz
            while not self._stop:
                if lib.nvmlDeviceGetPowerUsage(self._handle, ctypes.byref(pw)) == 0:
                    self.samples_mw.append(int(pw.value))
                if lib.nvmlDeviceGetTemperature(self._handle, ctypes.c_uint(0), ctypes.byref(tp)) == 0:
                    self.temps_c.append(int(tp.value))
                time.sleep(period)

        self._thread = threading.Thread(target=_poll, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop = True
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        self.t_end = time.monotonic()
        if self._lib is not None:
            self._lib.nvmlShutdown()
        self._exited = True

    def summary(self, tokens: int) -> dict[str, Any]:
        _require(self._exited, "NvmlEnergyMonitor.summary() must run strictly AFTER __exit__")
        _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps")
        dur = max(1e-6, float(self.t_end - self.t_start))
        n_samp = len(self.samples_mw)
        _require(n_samp >= 1, "Zero NVML samples captured")
        avg_w = (sum(self.samples_mw) / float(n_samp)) * 1e-3
        energy_j = avg_w * dur
        tok = max(1, int(tokens))
        peak_t = float(max(self.temps_c) if self.temps_c else 0.0)
        mean_t = float(sum(self.temps_c) / float(len(self.temps_c)) if self.temps_c else 0.0)
        return {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": dur,
            "tokens_processed": tok,
            "nvml_samples": n_samp,
            "nvml_hz": float(n_samp) / dur,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / max(energy_j, 1e-12),
            "energy_wh_run": energy_j / 3600.0,
            "gpu_temp_c": peak_t,
            "gpu_temp_mean_c": mean_t,
        }


# ---------------------------------------------------------------------------
# SafeTensors Reader & Exact .slqw v2 Dequant Loader (from Track S210)
# ---------------------------------------------------------------------------

class SafeTensorsPreReader:
    """Zero-load pread safetensors reader resolving HF snapshot->blob safely."""

    def __init__(self, sf_path: Path) -> None:
        self.path = _resolve_hf_blob_regular(sf_path)
        self.fd = _open_regular_nofollow(self.path, os.O_RDONLY)
        try:
            hdr_len_b = os.pread(self.fd, 8, 0)
            _require(len(hdr_len_b) == 8, "Truncated safetensors header length")
            self.hlen = int(struct.unpack("<Q", hdr_len_b)[0])
            _require(0 < self.hlen <= MAX_SAFETENSORS_HDR_BYTES, "Invalid safetensors header size")
            self.hbytes = os.pread(self.fd, self.hlen, 8)
            _require(len(self.hbytes) == self.hlen, "Truncated safetensors header JSON")
            self.header = parse_json_bytes_strict(self.hbytes, "safetensors_header")
            self.data_base = 8 + self.hlen
            self.file_bytes = int(os.fstat(self.fd).st_size)
            self.header_sha256 = _sha256_bytes(self.hbytes)
        except Exception:
            os.close(self.fd)
            self.fd = -1
            raise

    def __enter__(self) -> "SafeTensorsPreReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def get_tensor(self, name: str) -> Any:
        import numpy as np
        import torch

        meta = self.header[name]
        _require(meta.get("dtype") == "BF16", f"Expected BF16 tensor for {name}, got {meta.get('dtype')}")
        off0, off1 = int(meta["data_offsets"][0]), int(meta["data_offsets"][1])
        nbytes = off1 - off0
        _require(nbytes > 0 and self.data_base + off1 <= self.file_bytes, f"Invalid offsets for {name}")
        raw = bytearray(nbytes)
        mv = memoryview(raw)
        got = 0
        while got < nbytes:
            chunk = os.pread(self.fd, min(nbytes - got, 16 << 20), self.data_base + off0 + got)
            _require(bool(chunk), f"Short pread on {name}")
            mv[got : got + len(chunk)] = chunk
            got += len(chunk)
        arr = np.frombuffer(raw, dtype=np.uint16).reshape(tuple(meta["shape"]))
        return torch.from_numpy(arr.copy()).view(torch.bfloat16)


def had163_matrix_q() -> list[list[Fraction]]:
    scale = Fraction(1, 4)
    return [[(-scale if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else scale) for c in range(16)] for r in range(16)]


def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    f_mat = [[float(x) for x in row] for row in had163_matrix_q()]
    return torch.tensor(f_mat, device=device, dtype=dtype)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    orig_shape = x_rot.shape
    k = int(orig_shape[-1])
    _require(k % 16 == 0, f"Dimension {k} must be multiple of 16")
    return (x_rot.reshape(-1, k // 16, 16) @ rot_mat).reshape(orig_shape)


def _compute_slqw_header_crc32(hdr_bytes: bytes) -> int:
    _require(len(hdr_bytes) == 128, "SLQW header must be 128 bytes")
    return zlib.crc32(hdr_bytes[104:128], zlib.crc32(hdr_bytes[:100], 0)) & 0xFFFFFFFF


def inspect_slqw_v2_header(slqw_path: Path, *, verify_payload_crc: bool = False) -> dict[str, Any]:
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        st_size = int(os.fstat(fd).st_size)
        _require(st_size >= 128, "Truncated .slqw file")
        hdr_bytes = os.pread(fd, 128, 0)
        _require(len(hdr_bytes) == 128, "Short .slqw header read")
        hdr = struct.unpack("<12I4Q2f10I", hdr_bytes)
        (
            magic, version, num_layers, hidden_size, interm_size, vocab_size,
            num_attn_heads, num_kv_heads, head_dim, num_linears, rot_mode, flags,
            total_u4, total_mx, total_nb, total_payload_bytes,
            _rms_eps, _rope_theta, _iris_step, _iris_full,
            payload_crc, hdr_crc,
        ) = hdr[:22]
        _require(magic == SLQW_MAGIC and version == SLQW_VERSION_V2, f"Bad SLQW magic/version: 0x{magic:08x}/{version}")
        _require(
            num_layers == QWEN2_NUM_LAYERS
            and hidden_size == QWEN2_HIDDEN_SIZE
            and interm_size == QWEN2_INTERM_SIZE
            and vocab_size == QWEN2_VOCAB_SIZE
            and num_attn_heads == QWEN2_NUM_ATTN_HEADS
            and num_kv_heads == QWEN2_NUM_KV_HEADS
            and head_dim == QWEN2_HEAD_DIM
            and num_linears == QWEN2_TOTAL_LINEARS,
            "SLQW geometry mismatch",
        )
        _require(rot_mode == 1 and flags == 1, f"Expected rot_mode=1/flags=1, got {rot_mode}/{flags}")
        calc_hdr_crc = _compute_slqw_header_crc32(hdr_bytes)
        _require(hdr_crc == calc_hdr_crc, f"SLQW header CRC mismatch: 0x{hdr_crc:08x} != 0x{calc_hdr_crc:08x}")
        meta_bytes = QWEN2_TOTAL_LINEARS * 32 + QWEN2_NUM_LAYERS * 88 + (QWEN2_HEAD_DIM // 2) * 4 + total_nb * 4
        expected_payload = meta_bytes + total_u4 * 18 + total_mx * 33
        _require(total_payload_bytes == expected_payload, f"SLQW payload mismatch: {total_payload_bytes} != {expected_payload}")
        _require(st_size == 128 + expected_payload, f"SLQW byte size mismatch: {st_size} != {128 + expected_payload}")
        info: dict[str, Any] = {
            "bytes": st_size,
            "rot_mode": int(rot_mode),
            "total_u4_groups": int(total_u4),
            "total_mxfp8_groups": int(total_mx),
            "total_nb_f32": int(total_nb),
            "header_crc32": f"0x{hdr_crc:08x}",
            "payload_crc32": f"0x{payload_crc:08x}",
        }
        if verify_payload_crc:
            h = hashlib.sha256()
            h.update(hdr_bytes)
            crc = 0
            pos = 128
            while pos < st_size:
                chunk = os.pread(fd, min(4 << 20, st_size - pos), pos)
                _require(bool(chunk), "Short read during SLQW CRC check")
                h.update(chunk)
                crc = zlib.crc32(chunk, crc)
                pos += len(chunk)
            _require((crc & 0xFFFFFFFF) == payload_crc, "SLQW payload CRC32 mismatch")
            info["sha256"] = h.hexdigest()
        return info
    finally:
        os.close(fd)


def _pread_exact(fd: int, size: int, offset: int) -> bytes:
    buf = bytearray(size)
    mv = memoryview(buf)
    got = 0
    while got < size:
        chunk = os.pread(fd, size - got, offset + got)
        _require(bool(chunk), f"Short pread at offset={offset + got}")
        mv[got : got + len(chunk)] = chunk
        got += len(chunk)
    return bytes(buf)


def _dequant_slqw_linear(
    fd: int,
    u4_base: int,
    sc_base: int,
    mx_w_base: int,
    mx_s_base: int,
    desc: tuple[Any, ...],
    rot_h163: Any,
    dev: Any,
) -> Any:
    import numpy as np
    import torch

    _, _, qfmt, out_f, in_f, _, goff = desc
    n_grp = (out_f * in_f) // 32
    if qfmt == SLQW_FMT_MXFP8_G32:
        e4m3_np = np.frombuffer(_pread_exact(fd, out_f * in_f, mx_w_base + goff * 32), dtype=np.uint8).copy()
        ue8m0_np = np.frombuffer(_pread_exact(fd, n_grp, mx_s_base + goff), dtype=np.uint8).copy()
        q_t = torch.from_numpy(e4m3_np).to(dev).view(torch.float8_e4m3fn).to(torch.float32).reshape(out_f, in_f // 32, 32)
        s_t = torch.pow(2.0, torch.from_numpy(ue8m0_np).to(dev).to(torch.int32) - 127).reshape(out_f, in_f // 32, 1)
        out = (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)
        del q_t, s_t
        return out

    _require(qfmt == SLQW_FMT_U1_G32, f"Unsupported SLQW quant format: {qfmt}")
    u4_np = np.frombuffer(_pread_exact(fd, n_grp * 16, u4_base + goff * 16), dtype=np.uint8).reshape(out_f, in_f // 32, 4, 4).copy()
    sc_np = np.frombuffer(_pread_exact(fd, n_grp * 2, sc_base + goff * 2), dtype=np.uint16).copy()
    u_t = torch.from_numpy(u4_np).to(dev)
    lo = ((u_t & 0xF).to(torch.int16) ^ 8) - 8
    hi = (((u_t >> 4) & 0xF).to(torch.int16) ^ 8) - 8
    q_i8 = torch.stack((lo, hi), dim=-1).reshape(out_f, in_f // 32, 32).to(torch.float32)
    sc_t = torch.from_numpy(sc_np.view(np.float16)).to(dev).to(torch.float32).reshape(out_f, in_f // 32, 1)
    out = unrotate_last_dim((q_i8 * sc_t).reshape(out_f, in_f), rot_h163).to(torch.bfloat16)
    del u_t, lo, hi, q_i8, sc_t
    return out


def build_qwen2_rope_inv_freq(head_dim: int = QWEN2_HEAD_DIM, theta: float = QWEN2_ROPE_THETA) -> Any:
    import torch

    idx = torch.arange(0, head_dim, 2, dtype=torch.float32)
    return 1.0 / (float(theta) ** (idx / float(head_dim)))


def _load_bf16_layer_from_sf(sf: SafeTensorsPreReader, l_idx: int, dev: Any) -> dict[str, Any]:
    pfx = f"model.layers.{l_idx}"
    return {
        "in_nw": sf.get_tensor(f"{pfx}.input_layernorm.weight").to(dev),
        "pa_nw": sf.get_tensor(f"{pfx}.post_attention_layernorm.weight").to(dev),
        "q_proj": sf.get_tensor(f"{pfx}.self_attn.q_proj.weight").to(dev),
        "q_bias": sf.get_tensor(f"{pfx}.self_attn.q_proj.bias").to(dev),
        "k_proj": sf.get_tensor(f"{pfx}.self_attn.k_proj.weight").to(dev),
        "k_bias": sf.get_tensor(f"{pfx}.self_attn.k_proj.bias").to(dev),
        "v_proj": sf.get_tensor(f"{pfx}.self_attn.v_proj.weight").to(dev),
        "v_bias": sf.get_tensor(f"{pfx}.self_attn.v_proj.bias").to(dev),
        "o_proj": sf.get_tensor(f"{pfx}.self_attn.o_proj.weight").to(dev),
        "gate_proj": sf.get_tensor(f"{pfx}.mlp.gate_proj.weight").to(dev),
        "up_proj": sf.get_tensor(f"{pfx}.mlp.up_proj.weight").to(dev),
        "down_proj": sf.get_tensor(f"{pfx}.mlp.down_proj.weight").to(dev),
    }


def load_all_bf16_weights(sf_path: Path, dev: Any, prereg: dict[str, Any]) -> dict[str, Any]:
    with SafeTensorsPreReader(sf_path) as sf:
        _require(sf.file_bytes == int(prereg["safetensors_bytes"]), f"Safetensors bytes mismatch: {sf.file_bytes}")
        _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "Safetensors header sha256 mismatch")
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev)
        final_nw = sf.get_tensor("model.norm.weight").to(dev)
        layers = [_load_bf16_layer_from_sf(sf, l_i, dev) for l_i in range(QWEN2_NUM_LAYERS)]
        inv_freq = build_qwen2_rope_inv_freq().to(dev)
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "hdr_sha": sf.header_sha256}


def load_all_slqw_weights(slqw_path: Path, dev: Any, prereg: dict[str, Any]) -> dict[str, Any]:
    import torch

    slqw_info = inspect_slqw_v2_header(slqw_path, verify_payload_crc=True)
    _require(int(slqw_info["bytes"]) == int(prereg["siliqwen2_slqw_bytes"]), "SLQW byte size mismatch")
    _require(str(slqw_info["sha256"]) == str(prereg["siliqwen2_slqw_sha256"]), "SLQW sha256 mismatch")
    rot_h163 = _rot_matrix_torch(dev, torch.float32)
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        hdr = struct.unpack("<12I4Q2f10I", _pread_exact(fd, 128, 0))
        num_linears, total_u4, total_mx, total_nb = hdr[9], hdr[12], hdr[13], hdr[14]
        off = 128
        lin_raw = _pread_exact(fd, num_linears * 32, off)
        off += num_linears * 32
        linears = [struct.unpack_from("<6IQ", lin_raw, i * 32) for i in range(num_linears)]
        lay_raw = _pread_exact(fd, QWEN2_NUM_LAYERS * 88, off)
        off += QWEN2_NUM_LAYERS * 88
        layers_meta = [struct.unpack_from("<10I6Q", lay_raw, i * 88) for i in range(QWEN2_NUM_LAYERS)]
        inv_bytes = (QWEN2_HEAD_DIM // 2) * 4
        inv_freq = torch.frombuffer(bytearray(_pread_exact(fd, inv_bytes, off)), dtype=torch.float32).to(dev)
        off += inv_bytes
        nb_bytes = total_nb * 4
        nb_f32 = torch.frombuffer(bytearray(_pread_exact(fd, nb_bytes, off)), dtype=torch.float32).to(dev)
        off += nb_bytes

        u4_base = off
        sc_base = u4_base + total_u4 * 16
        mx_w_base = sc_base + total_u4 * 2
        mx_s_base = mx_w_base + total_mx * 32

        w_emb = _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[QWEN2_LAYER_LINEARS], rot_h163, dev)
        if dev.type == "cuda":
            torch.cuda.empty_cache()
        layers: list[dict[str, Any]] = []
        for l_idx in range(QWEN2_NUM_LAYERS):
            lay = layers_meta[l_idx]
            layers.append(
                {
                    "in_nw": nb_f32[lay[10] : lay[10] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "pa_nw": nb_f32[lay[11] : lay[11] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "q_bias": nb_f32[lay[12] : lay[12] + QWEN2_Q_DIM].to(torch.bfloat16),
                    "k_bias": nb_f32[lay[13] : lay[13] + QWEN2_KV_DIM].to(torch.bfloat16),
                    "v_bias": nb_f32[lay[14] : lay[14] + QWEN2_KV_DIM].to(torch.bfloat16),
                    "q_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[2]], rot_h163, dev),
                    "k_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[3]], rot_h163, dev),
                    "v_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[4]], rot_h163, dev),
                    "o_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[5]], rot_h163, dev),
                    "gate_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[6]], rot_h163, dev),
                    "up_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[7]], rot_h163, dev),
                    "down_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[8]], rot_h163, dev),
                }
            )
        final_nw = nb_f32[total_nb - QWEN2_HIDDEN_SIZE :].to(torch.bfloat16)
        del rot_h163, nb_f32
        if dev.type == "cuda":
            torch.cuda.empty_cache()
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "slqw_info": slqw_info}
    finally:
        os.close(fd)


def release_model_weights(weights: dict[str, Any], dev: Any) -> int:
    import torch

    weights.clear()
    gc.collect()
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        return int(torch.cuda.memory_allocated(dev))
    return 0


# ---------------------------------------------------------------------------
# 128-D Hadamard / Sloane Had.16.3 * D * H_16 Transforms & True 2-Bit KV Pack
# ---------------------------------------------------------------------------

def _build_base_hadamard_tensors_f64() -> tuple[Any, Any, Any, Any, Any]:
    import torch

    h8 = torch.tensor(SYLVESTER_H8_INT, dtype=torch.float64) / math.sqrt(8.0)
    h16 = torch.tensor(SYLVESTER_H16_INT, dtype=torch.float64) / 4.0
    had163 = torch.tensor(SLOANE_HAD_16_3_INT, dtype=torch.float64) / 4.0
    h128 = torch.kron(h8, h16)
    outer_had163_128 = torch.kron(h8, had163)
    inner_blk_h16 = torch.kron(torch.eye(8, dtype=torch.float64), h16)
    return h128, outer_had163_128, inner_blk_h16, h8, h16


def build_arm_kv_spec(
    arm_name: str,
    *,
    num_layers: int,
    dev: Any,
    d_seed_base: int,
    r5_seed: int,
    lloyd_init: Sequence[float],
    opt_scale_iters: int = 2,
) -> dict[str, Any]:
    """Construct exact per-layer K/V rotation operators & 2-bit quantizer spec for an arm."""
    import torch

    if arm_name in ("bf16_kv", "slqw_bf16_kv"):
        return {"arm_name": arm_name, "mode": "bf16", "quant_calls": 0}

    h128, outer_had163_128, inner_blk_h16, _, _ = _build_base_hadamard_tensors_f64()
    eye128 = torch.eye(128, dtype=torch.float64)

    k_fwd: list[Any] = []
    k_inv: list[Any] = []
    v_fwd: list[Any] = []
    v_inv: list[Any] = []
    max_ortho_err = 0.0
    max_inv_err = 0.0

    for l_idx in range(num_layers):
        for kind_i, (fwd_list, inv_list) in enumerate(((k_fwd, k_inv), (v_fwd, v_inv))):
            seed = int(d_seed_base) + l_idx * 2 + kind_i
            if arm_name in ("unrot_2bit_kv", "slqw_unrot_2bit_kv"):
                fwd_list.append(None)
                inv_list.append(None)
                continue
            elif arm_name == "sylvester_h128_2bit_kv":
                r_f64 = h128
                r_inv_f64 = h128
            elif arm_name == "sylvester_rht_2bit_kv":
                d_vec = torch.tensor(make_rademacher_diag(seed, 128), dtype=torch.float64)
                r_f64 = h128 * d_vec.unsqueeze(0)
                r_inv_f64 = r_f64
            elif arm_name in ("had163_rht_2bit_kv", "slqw_had163_2bit_kv"):
                d_vec = torch.tensor(make_rademacher_diag(seed, 128), dtype=torch.float64)
                r_f64 = (outer_had163_128 * d_vec.unsqueeze(0)) @ inner_blk_h16
                r_inv_f64 = r_f64
            elif arm_name == "r5_decoy_2bit_kv":
                # Deliberately broken non-orthogonal forward + wrong row-permuted inverse!
                d_vec = torch.tensor(make_rademacher_diag(seed, 128), dtype=torch.float64)
                base_r = (outer_had163_128 * d_vec.unsqueeze(0)) @ inner_blk_h16
                r_f64 = base_r.clone()
                r_f64[:32, :] = base_r[0:1, :].expand(32, 128)
                r_f64[:, :16] = -r_f64[:, :16]
                rng_r5 = random.Random(int(r5_seed) + l_idx * 2 + kind_i)
                perm = list(range(128))
                rng_r5.shuffle(perm)
                if perm == list(range(128)):
                    perm[0], perm[1] = perm[1], perm[0]
                r_inv_f64 = base_r[perm, :].contiguous()
            else:
                raise GateFailureError(f"Unknown arm_name: {arm_name}")

            o_err = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
            i_err = float(torch.linalg.matrix_norm(r_f64.T @ r_inv_f64 - eye128, ord="fro").item())
            max_ortho_err = max(max_ortho_err, o_err)
            max_inv_err = max(max_inv_err, i_err)
            fwd_list.append(r_f64.to(device=dev, dtype=torch.float32).contiguous())
            inv_list.append(r_inv_f64.to(device=dev, dtype=torch.float32).contiguous())

    if arm_name == "r5_decoy_2bit_kv":
        _require(max_ortho_err > 5.0 and max_inv_err > 5.0, f"R5 decoy unexpectedly orthogonal: {max_ortho_err}/{max_inv_err}")
    elif arm_name not in ("unrot_2bit_kv", "slqw_unrot_2bit_kv"):
        _require(max_ortho_err < 1e-12 and max_inv_err < 1e-12, f"Orthogonality violation for {arm_name}: {max_ortho_err}/{max_inv_err}")

    c_init = [float(x) for x in lloyd_init]
    c_t = torch.tensor(c_init, device=dev, dtype=torch.float32)
    return {
        "arm_name": arm_name,
        "mode": "kv_2bit",
        "k_fwd": k_fwd,
        "k_inv": k_inv,
        "v_fwd": v_fwd,
        "v_inv": v_inv,
        "k_centroids": c_t.clone(),
        "v_centroids": c_t.clone(),
        "k_centroids_list": list(c_init),
        "v_centroids_list": list(c_init),
        "opt_scale_iters": int(opt_scale_iters),
        "max_ortho_err_f64": max_ortho_err,
        "max_inv_err_f64": max_inv_err,
        "quant_calls": 0,
    }


def pack_2bit_kv_tensor(
    x: Any,
    r_fwd: Any | None,
    centroids: Any,
    *,
    opt_scale_iters: int = 2,
) -> tuple[Any, Any]:
    """Rotate, 2-bit Lloyd-Max quantize, and bit-pack KV tensor to exact 33 B per 128-dim head."""
    import torch

    y = x.float() if r_fwd is None else (x.float() @ r_fwd.T)
    c_lo = float(centroids[2].item())
    c_hi = float(centroids[3].item())
    t_mid = 0.5 * (c_lo + c_hi)

    s = y.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
    q = None
    for _ in range(int(opt_scale_iters)):
        yn = y / s.clamp_min(1e-8)
        q = (yn >= -t_mid).to(torch.uint8) + (yn >= 0.0).to(torch.uint8) + (yn >= t_mid).to(torch.uint8)
        c = centroids[q.long()]
        denom = c.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
        s = (y * c).sum(dim=-1, keepdim=True) / denom

    _require(q is not None, "opt_scale_iters must be >= 1")
    scale_e5m2_u8 = s.clamp(0.0, 57344.0).to(torch.float8_e5m2).view(torch.uint8).contiguous()
    q4 = q.reshape(*q.shape[:-1], 32, 4)
    packed_u8 = (q4[..., 0] | (q4[..., 1] << 2) | (q4[..., 2] << 4) | (q4[..., 3] << 6)).contiguous()
    return packed_u8, scale_e5m2_u8


def unpack_2bit_kv_tensor(
    packed_u8: Any,
    scale_e5m2_u8: Any,
    r_inv: Any | None,
    centroids: Any,
    out_dtype: Any,
) -> Any:
    """Unpack 2-bit uint8 payload + FP8 E5M2 scale and apply exact inverse rotation."""
    import torch

    q_unp = torch.stack(
        (packed_u8 & 3, (packed_u8 >> 2) & 3, (packed_u8 >> 4) & 3, (packed_u8 >> 6) & 3),
        dim=-1,
    ).reshape(*packed_u8.shape[:-1], 128)
    s_deq = scale_e5m2_u8.view(torch.float8_e5m2).to(torch.float32)
    y_hat = centroids[q_unp.long()] * s_deq
    x_hat = y_hat if r_inv is None else (y_hat @ r_inv)
    return x_hat.to(out_dtype)


def roundtrip_2bit_kv_layer(x: Any, kv_spec: dict[str, Any], layer_idx: int, kind: str) -> Any:
    """Apply full pack->unpack 2-bit KV round-trip for layer_idx and kind ('K' or 'V')."""
    if kv_spec["mode"] == "bf16":
        return x
    kv_spec["quant_calls"] = int(kv_spec.get("quant_calls", 0)) + 1
    if kind == "K":
        r_fwd, r_inv, centroids = kv_spec["k_fwd"][layer_idx], kv_spec["k_inv"][layer_idx], kv_spec["k_centroids"]
    else:
        r_fwd, r_inv, centroids = kv_spec["v_fwd"][layer_idx], kv_spec["v_inv"][layer_idx], kv_spec["v_centroids"]
    packed_u8, scale_u8 = pack_2bit_kv_tensor(x, r_fwd, centroids, opt_scale_iters=int(kv_spec["opt_scale_iters"]))
    return unpack_2bit_kv_tensor(packed_u8, scale_u8, r_inv, centroids, x.dtype)


class PackedKVCache:
    """Live incremental KV cache storing real bit-packed uint8 (33 B / 128-dim head) or BF16."""

    def __init__(self, num_layers: int, kv_spec: dict[str, Any]) -> None:
        self.num_layers = int(num_layers)
        self.kv_spec = kv_spec
        self.mode = str(kv_spec["mode"])
        self.seq_len = 0
        self.k_store: list[Any] = [None] * self.num_layers
        self.v_store: list[Any] = [None] * self.num_layers

    def append_and_get(self, layer_idx: int, k_new: Any, v_new: Any) -> tuple[Any, Any]:
        import torch

        if layer_idx == 0:
            self.seq_len += int(k_new.shape[2])

        if self.mode == "bf16":
            if self.k_store[layer_idx] is None:
                self.k_store[layer_idx] = k_new.contiguous()
                self.v_store[layer_idx] = v_new.contiguous()
            else:
                self.k_store[layer_idx] = torch.cat((self.k_store[layer_idx], k_new), dim=2)
                self.v_store[layer_idx] = torch.cat((self.v_store[layer_idx], v_new), dim=2)
            return self.k_store[layer_idx], self.v_store[layer_idx]

        spec = self.kv_spec
        spec["quant_calls"] = int(spec.get("quant_calls", 0)) + 2
        kp, ks = pack_2bit_kv_tensor(k_new, spec["k_fwd"][layer_idx], spec["k_centroids"], opt_scale_iters=int(spec["opt_scale_iters"]))
        vp, vs = pack_2bit_kv_tensor(v_new, spec["v_fwd"][layer_idx], spec["v_centroids"], opt_scale_iters=int(spec["opt_scale_iters"]))
        if self.k_store[layer_idx] is None:
            self.k_store[layer_idx] = (kp, ks)
            self.v_store[layer_idx] = (vp, vs)
        else:
            okp, oks = self.k_store[layer_idx]
            ovp, ovs = self.v_store[layer_idx]
            self.k_store[layer_idx] = (torch.cat((okp, kp), dim=2), torch.cat((oks, ks), dim=2))
            self.v_store[layer_idx] = (torch.cat((ovp, vp), dim=2), torch.cat((ovs, vs), dim=2))
        akp, aks = self.k_store[layer_idx]
        avp, avs = self.v_store[layer_idx]
        k_hat = unpack_2bit_kv_tensor(akp, aks, spec["k_inv"][layer_idx], spec["k_centroids"], k_new.dtype)
        v_hat = unpack_2bit_kv_tensor(avp, avs, spec["v_inv"][layer_idx], spec["v_centroids"], v_new.dtype)
        return k_hat, v_hat

    def memory_bytes(self) -> int:
        total = 0
        for item in self.k_store:
            if item is None:
                continue
            if isinstance(item, tuple):
                total += int(item[0].numel() * item[0].element_size() + item[1].numel() * item[1].element_size())
            else:
                total += int(item.numel() * item.element_size())
        for item in self.v_store:
            if item is None:
                continue
            if isinstance(item, tuple):
                total += int(item[0].numel() * item[0].element_size() + item[1].numel() * item[1].element_size())
            else:
                total += int(item.numel() * item.element_size())
        return total


# ---------------------------------------------------------------------------
# Core Qwen2 Forward (Prefill & Incremental KV-Cached Decode)
# ---------------------------------------------------------------------------

def rms_norm_exact(x: Any, weight: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    inv_rms = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + float(eps))
    return (xf * inv_rms * weight.float()).to(x.dtype)


def apply_rope_qwen2(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    half = int(x.shape[-1]) // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    return (x.float() * cos.float() + rot.float() * sin.float()).to(x.dtype)


def _rope_cos_sin_range(pos_start: int, seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(pos_start, pos_start + seq_len, device=inv_freq.device, dtype=torch.float32)
    freqs = torch.outer(pos, inv_freq.float())
    emb = torch.cat((freqs, freqs), dim=-1)
    cos = emb.cos().unsqueeze(0).expand(batch_sz, -1, -1)
    sin = emb.sin().unsqueeze(0).expand(batch_sz, -1, -1)
    return cos, sin


def eval_qwen2_layer_kv(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    layer_idx: int,
    kv_spec: dict[str, Any],
    *,
    cache: PackedKVCache | None = None,
    capture_kv_hook: Any | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))

    if capture_kv_hook is not None:
        capture_kv_hook(layer_idx, k, v)

    if cache is not None:
        is_prefill = (cache.k_store[layer_idx] is None) and (t_len > 1)
        k_use, v_use = cache.append_and_get(layer_idx, k, v)
        ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=is_prefill, enable_gqa=True)
    else:
        k_use = roundtrip_2bit_kv_layer(k, kv_spec, layer_idx, "K")
        v_use = roundtrip_2bit_kv_layer(v, kv_spec, layer_idx, "V")
        ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=True, enable_gqa=True)

    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    h_mid = h_in.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, lw["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    return (h_mid + f_nn.linear(down_in, lw["down_proj"]).float()).to(h_in.dtype)


def forward_qwen2_hidden(
    token_ids: Any,
    weights: dict[str, Any],
    kv_spec: dict[str, Any],
    *,
    pos_start: int = 0,
    cache: PackedKVCache | None = None,
    capture_kv_hook: Any | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    b_sz, t_len = token_ids.shape
    h = weights["w_emb"][token_ids]
    cos, sin = _rope_cos_sin_range(pos_start, t_len, weights["inv_freq"], b_sz)
    for l_idx, lw in enumerate(weights["layers"]):
        h = eval_qwen2_layer_kv(
            h, lw, cos, sin, l_idx, kv_spec,
            cache=cache,
            capture_kv_hook=capture_kv_hook,
            num_attn_heads=num_attn_heads,
            num_kv_heads=num_kv_heads,
            head_dim=head_dim,
        )
    return rms_norm_exact(h, weights["final_nw"])


# ---------------------------------------------------------------------------
# Strict WT2_cal Calibration (Zero Eval Peeking)
# ---------------------------------------------------------------------------

def calibrate_arm_centroids_from_wt2_cal(
    weights: dict[str, Any],
    wt_cal_seqs: Sequence[list[int]],
    kv_specs: Sequence[dict[str, Any]],
    dev: Any,
    *,
    lloyd_iters: int = 16,
    tokens_per_seq: int = 256,
) -> dict[str, dict[str, list[float]]]:
    """Capture clean BF16/SLQW K,V on WT2_cal once and run symmetric 1D Lloyd-Max per arm."""
    import torch

    n_layers = len(weights["layers"])
    bf16_ref_spec = {"arm_name": "cal_capture", "mode": "bf16", "quant_calls": 0}
    captured_k: list[list[Any]] = [[] for _ in range(n_layers)]
    captured_v: list[list[Any]] = [[] for _ in range(n_layers)]

    # Deterministic stride subsample from each WT2_cal sequence (zero eval peeking)
    with torch.inference_mode():
        for seq in wt_cal_seqs:
            t_len = len(seq)
            stride = max(1, t_len // int(tokens_per_seq))
            keep_idx = list(range(0, t_len, stride))[: int(tokens_per_seq)]

            def _hook(l_idx: int, k_t: Any, v_t: Any, kidx: list[int] = keep_idx) -> None:
                captured_k[l_idx].append(k_t[0, :, kidx, :].detach().to(device="cpu", dtype=torch.bfloat16))
                captured_v[l_idx].append(v_t[0, :, kidx, :].detach().to(device="cpu", dtype=torch.bfloat16))

            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            _ = forward_qwen2_hidden(in_t, weights, bf16_ref_spec, capture_kv_hook=_hook)
            del in_t

    k_layers_cpu = [torch.cat(chunks, dim=1).reshape(-1, QWEN2_HEAD_DIM) for chunks in captured_k]
    v_layers_cpu = [torch.cat(chunks, dim=1).reshape(-1, QWEN2_HEAD_DIM) for chunks in captured_v]
    del captured_k, captured_v

    cal_summary: dict[str, dict[str, list[float]]] = {}
    with torch.inference_mode():
        for spec in kv_specs:
            if spec["mode"] != "kv_2bit":
                continue
            aname = str(spec["arm_name"])
            if aname == "r5_decoy_2bit_kv":
                continue
            for kind, layers_cpu, fwd_list, c_key, clist_key in (
                ("K", k_layers_cpu, spec["k_fwd"], "k_centroids", "k_centroids_list"),
                ("V", v_layers_cpu, spec["v_fwd"], "v_centroids", "v_centroids_list"),
            ):
                c_lo = float(spec[c_key][2].item())
                c_hi = float(spec[c_key][3].item())
                # Pre-rotate and normalize all 28 layers' WT2_cal vectors onto CPU float32
                abs_chunks: list[Any] = []
                for l_idx in range(n_layers):
                    x_gpu = layers_cpu[l_idx].to(device=dev, dtype=torch.float32)
                    r_fwd = fwd_list[l_idx]
                    y_gpu = x_gpu if r_fwd is None else (x_gpu @ r_fwd.T)
                    rms = y_gpu.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
                    abs_chunks.append((y_gpu / rms).abs().reshape(-1).cpu())
                    del x_gpu, y_gpu, rms
                all_abs = torch.cat(abs_chunks, dim=0).to(dev)
                del abs_chunks
                for _ in range(int(lloyd_iters)):
                    t_mid = 0.5 * (c_lo + c_hi)
                    mask_hi = all_abs >= t_mid
                    cnt_hi = int(mask_hi.sum().item())
                    cnt_lo = int(all_abs.numel()) - cnt_hi
                    if cnt_lo > 0:
                        c_lo = float(all_abs[~mask_hi].double().mean().item())
                    if cnt_hi > 0:
                        c_hi = float(all_abs[mask_hi].double().mean().item())
                    if c_hi <= c_lo + 1e-4:
                        c_hi = c_lo + 0.5
                del all_abs
                c_list = [-c_hi, -c_lo, c_lo, c_hi]
                spec[c_key] = torch.tensor(c_list, device=dev, dtype=torch.float32)
                spec[clist_key] = c_list
            cal_summary[aname] = {
                "K": list(spec["k_centroids_list"]),
                "V": list(spec["v_centroids_list"]),
            }

        # Copy had163_rht centroids to r5_decoy so R5 tests ONLY broken rotation + wrong inverse
        had_spec = next((s for s in kv_specs if s["arm_name"] == "had163_rht_2bit_kv"), None)
        r5_spec = next((s for s in kv_specs if s["arm_name"] == "r5_decoy_2bit_kv"), None)
        if had_spec is not None and r5_spec is not None:
            r5_spec["k_centroids"] = had_spec["k_centroids"].clone()
            r5_spec["v_centroids"] = had_spec["v_centroids"].clone()
            r5_spec["k_centroids_list"] = list(had_spec["k_centroids_list"])
            r5_spec["v_centroids_list"] = list(had_spec["v_centroids_list"])
            cal_summary["r5_decoy_2bit_kv"] = {
                "K": list(r5_spec["k_centroids_list"]),
                "V": list(r5_spec["v_centroids_list"]),
            }

    del k_layers_cpu, v_layers_cpu
    if dev.type == "cuda":
        torch.cuda.empty_cache()
    return cal_summary


# ---------------------------------------------------------------------------
# Datasets, Explicit BOS Contract & Passkey NIAH Benchmark Builder
# ---------------------------------------------------------------------------

def verify_tokenizer_bos_contract(tok: Any, expected_bos_id: int = QWEN2_BOS_TOKEN_ID) -> None:
    cfg_bos = getattr(tok, "bos_token_id", None)
    if cfg_bos is not None:
        _require(int(cfg_bos) == expected_bos_id, f"Tokenizer bos_token_id mismatch: {cfg_bos}", BosContractError)
    eos_id = getattr(tok, "eos_token_id", None)
    _require(eos_id is not None and int(eos_id) == QWEN2_EOS_TOKEN_ID, f"Unexpected eos_token_id: {eos_id}", BosContractError)


def encode_with_explicit_bos(tok: Any, text: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> list[int]:
    ids = [int(x) for x in tok.encode(text, add_special_tokens=False)]
    _require(len(ids) > 0, "Empty token sequence", BosContractError)
    if ids[0] != bos_id:
        ids = [int(bos_id), *ids]
    return ids


def encode_prompt_and_suffix(tok: Any, prompt: str, answer: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> tuple[list[int], list[int]]:
    p_ids = encode_with_explicit_bos(tok, prompt, bos_id=bos_id)
    a_ids = [int(x) for x in tok.encode(" " + answer.strip(), add_special_tokens=False)]
    _require(len(a_ids) > 0, f"Empty answer encoding for {answer!r}", BosContractError)
    return p_ids, a_ids


def _verify_and_read_parquet(parquet_path: Path, expected_bytes: int, expected_sha256: str) -> list[dict[str, Any]]:
    import pyarrow.parquet as pq

    resolved = _resolve_hf_blob_regular(parquet_path)
    actual_bytes = int(resolved.stat().st_size)
    _require(actual_bytes == expected_bytes, f"Parquet byte mismatch for {parquet_path.name}: {actual_bytes} != {expected_bytes}")
    actual_sha = _file_sha256(resolved)
    _require(actual_sha == expected_sha256, f"Parquet sha256 mismatch for {parquet_path.name}")
    return pq.read_table(str(resolved)).to_pylist()


def load_wt2_sequences(
    parquet_path: Path,
    *,
    expected_bytes: int,
    expected_sha256: str,
    tok: Any,
    num_seqs: int,
    seq_len: int,
    seed: int,
) -> list[list[int]]:
    rows = _verify_and_read_parquet(parquet_path, expected_bytes, expected_sha256)
    non_empty = [str(r["text"]).strip() for r in rows if str(r["text"]).strip() and not str(r["text"]).strip().startswith("=")]
    all_ids: list[int] = []
    need_toks = (num_seqs * 3) * seq_len
    for txt in non_empty:
        all_ids.extend(int(x) for x in tok.encode(txt + "\n", add_special_tokens=False))
        if len(all_ids) >= need_toks:
            break
    stride = seq_len - 1
    chunks = [all_ids[i : i + stride] for i in range(0, len(all_ids) - stride, stride)]
    _require(len(chunks) >= num_seqs, f"Insufficient WT2 chunks: {len(chunks)} < {num_seqs}")
    picks = sorted(random.Random(int(seed)).sample(range(len(chunks)), int(num_seqs)))
    return [[QWEN2_BOS_TOKEN_ID, *chunks[i]] for i in picks]


def load_arc_challenge_eval(prereg: dict[str, Any], tok: Any) -> list[dict[str, Any]]:
    ac = prereg["benchmarks"]["arc_challenge"]
    parquet_path = _arc_snapshot_dir() / "ARC-Challenge" / "test-00000-of-00001.parquet"
    rows = _verify_and_read_parquet(parquet_path, int(ac["test_parquet_bytes"]), str(ac["test_parquet_sha256"]))
    n_items = int(ac["eval_items"])
    indices = sorted(random.Random(int(ac["eval_seed"])).sample(range(len(rows)), n_items))
    tasks: list[dict[str, Any]] = []
    for idx in indices:
        r = rows[idx]
        labels = list(r["choices"]["label"])
        texts = [str(t) for t in r["choices"]["text"]]
        ak = str(r["answerKey"])
        _require(ak in labels, f"Missing answerKey {ak!r} in ARC labels")
        g_idx = labels.index(ak)
        prompt = f"Question: {r['question']}\nAnswer:"
        p_ids = encode_with_explicit_bos(tok, prompt)
        opt_a_ids: list[list[int]] = []
        opt_chars: list[int] = []
        for opt in texts:
            _, a_ids = encode_prompt_and_suffix(tok, prompt, opt)
            opt_a_ids.append(a_ids)
            opt_chars.append(max(len(opt), 1))
        tasks.append(
            {
                "item_id": f"arc_challenge_eval_{idx}",
                "gold_idx": int(g_idx),
                "p_ids": p_ids,
                "opt_a_ids": opt_a_ids,
                "opt_chars": opt_chars,
            }
        )
    return tasks


def build_passkey_niah_items(prereg: dict[str, Any], tok: Any) -> list[dict[str, Any]]:
    """Build exact-length L in {1024, 2048} held-out Passkey NIAH items across 5 depths."""
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    lengths = [int(x) for x in pk_cfg["context_lengths"]]
    depths = [int(x) for x in pk_cfg["depths_pct"]]
    per_cell = int(pk_cfg["items_per_depth_per_len"])
    digits = int(pk_cfg["passkey_digits"])
    rng = random.Random(int(pk_cfg["seed"]))

    header_txt = (
        "There is an important info hidden inside a lot of irrelevant text. "
        "Find it and memorize it. I will quiz you about the important information there.\n\n"
    )
    question_txt = "\n\nWhat is the pass key? The pass key is"
    header_ids = encode_with_explicit_bos(tok, header_txt)
    question_ids = [int(x) for x in tok.encode(question_txt, add_special_tokens=False)]
    sent_tok_pool = [[int(x) for x in tok.encode(s + "\n", add_special_tokens=False)] for s in DISTRACTOR_SENTENCES]

    lo_pk = 10 ** (digits - 1)
    hi_pk = (10 ** digits) - 1
    used_keys: set[str] = set()
    items: list[dict[str, Any]] = []
    item_num = 0

    for ctx_len in lengths:
        for depth_pct in depths:
            for rep in range(per_cell):
                while True:
                    key_str = str(rng.randint(lo_pk, hi_pk))
                    if key_str not in used_keys:
                        used_keys.add(key_str)
                        break
                needle_txt = f"\nThe pass key is {key_str}. Remember it. {key_str} is the pass key.\n"
                needle_ids = [int(x) for x in tok.encode(needle_txt, add_special_tokens=False)]
                avail = ctx_len - len(header_ids) - len(needle_ids) - len(question_ids)
                _require(avail >= 64, f"Insufficient haystack space for L={ctx_len}: {avail}")
                n_pre = int(round(avail * (float(depth_pct) / 100.0)))
                n_post = avail - n_pre

                pre_ids: list[int] = []
                while len(pre_ids) < n_pre:
                    pre_ids.extend(sent_tok_pool[rng.randrange(len(sent_tok_pool))])
                pre_ids = pre_ids[:n_pre]

                post_ids: list[int] = []
                while len(post_ids) < n_post:
                    post_ids.extend(sent_tok_pool[rng.randrange(len(sent_tok_pool))])
                post_ids = post_ids[:n_post]

                full_ids = [*header_ids, *pre_ids, *needle_ids, *post_ids, *question_ids]
                _require(len(full_ids) == ctx_len, f"Passkey length mismatch: {len(full_ids)} != {ctx_len}")
                _require(full_ids[0] == QWEN2_BOS_TOKEN_ID, "Passkey missing explicit BOS", BosContractError)
                items.append(
                    {
                        "item_id": f"pk_L{ctx_len}_d{depth_pct:02d}_r{rep}",
                        "idx": item_num,
                        "context_len": ctx_len,
                        "depth_pct": depth_pct,
                        "passkey": key_str,
                        "input_ids": full_ids,
                    }
                )
                item_num += 1

    _require(len(items) == int(pk_cfg["total_items"]), f"Passkey item count mismatch: {len(items)}")
    return items


# ---------------------------------------------------------------------------
# Evaluation Suites (WT2 L=2048, Passkey Live Packed KV, Real SQNR + Walsh, ARC)
# ---------------------------------------------------------------------------

def eval_wt2_long_context(
    weights: dict[str, Any],
    wt_eval_seqs: Sequence[list[int]],
    kv_spec: dict[str, Any],
    dev: Any,
    *,
    logit_chunk: int = 512,
) -> dict[str, Any]:
    """Compute exact held-out WT2 test PPL across L=2048 windows with full 28-layer KV quant."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    nll_sum_total = 0.0
    tok_count_total = 0
    seq_nlls: list[float] = []
    tokens_processed = 0

    with torch.inference_mode():
        for seq in wt_eval_seqs:
            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            h_final = forward_qwen2_hidden(in_t, weights, kv_spec)
            t_len = len(seq)
            tokens_processed += t_len
            seq_nll = 0.0
            seq_toks = t_len - 1
            for st in range(0, seq_toks, int(logit_chunk)):
                ed = min(seq_toks, st + int(logit_chunk))
                logits = f_nn.linear(h_final[0, st:ed, :], w_emb).float()
                targets = in_t[0, st + 1 : ed + 1]
                loss_sum = float(f_nn.cross_entropy(logits, targets, reduction="sum").item())
                seq_nll += loss_sum
                del logits
            del in_t, h_final
            nll_sum_total += seq_nll
            tok_count_total += seq_toks
            seq_nlls.append(_require_finite(seq_nll / float(seq_toks), "wt2_seq_nll"))

    mean_nll = _require_finite(nll_sum_total / float(tok_count_total), "wt2_mean_nll")
    ppl = _require_finite(math.exp(min(mean_nll, 80.0)), "wt2_ppl")
    return {
        "wt2_mean_nll": mean_nll,
        "wt2_ppl": ppl,
        "wt2_eval_tokens": tok_count_total,
        "wt2_seq_nlls": seq_nlls,
        "tokens_processed": tokens_processed,
    }


def eval_passkey_niah_live_cache(
    weights: dict[str, Any],
    passkey_items: Sequence[dict[str, Any]],
    kv_spec: dict[str, Any],
    tok: Any,
    dev: Any,
    *,
    max_new_tokens: int = 12,
    passkey_digits: int = 6,
) -> dict[str, Any]:
    """Run TRUE prefill + incremental bit-packed PackedKVCache greedy decode on Passkey NIAH."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    n_layers = len(weights["layers"])
    by_len: dict[int, list[dict[str, Any]]] = {}
    for item in passkey_items:
        by_len.setdefault(int(item["context_len"]), []).append(item)

    results_by_idx: dict[int, dict[str, Any]] = {}
    tokens_processed = 0
    observed_cache_bytes_l2048: int | None = None
    observed_bf16_equiv_bytes_l2048: int | None = None
    digit_re = re.compile(r"\d{" + str(int(passkey_digits)) + r"}")

    with torch.inference_mode():
        for ctx_len in sorted(by_len.keys()):
            group = by_len[ctx_len]
            bsz_max = 4 if ctx_len <= 1024 else 2
            for start in range(0, len(group), bsz_max):
                batch = group[start : start + bsz_max]
                bsz = len(batch)
                in_t = torch.tensor([it["input_ids"] for it in batch], device=dev, dtype=torch.long)
                cache = PackedKVCache(n_layers, kv_spec)

                # Step 1: Prefill full prompt into live bit-packed KV cache
                h_pre = forward_qwen2_hidden(in_t, weights, kv_spec, pos_start=0, cache=cache)
                tokens_processed += bsz * ctx_len
                last_h = h_pre[:, -1:, :]
                del in_t, h_pre

                logits = f_nn.linear(last_h[:, 0, :], w_emb).float()
                next_tok = torch.argmax(logits, dim=-1, keepdim=True)
                del logits, last_h

                gen_ids: list[list[int]] = [[int(next_tok[b, 0].item())] for b in range(bsz)]

                # Step 2: Incremental autoregressive decode appending 1 token at a time to live cache
                for step in range(1, int(max_new_tokens)):
                    h_step = forward_qwen2_hidden(next_tok, weights, kv_spec, pos_start=ctx_len + step - 1, cache=cache)
                    tokens_processed += bsz
                    logits = f_nn.linear(h_step[:, 0, :], w_emb).float()
                    next_tok = torch.argmax(logits, dim=-1, keepdim=True)
                    for b in range(bsz):
                        gen_ids[b].append(int(next_tok[b, 0].item()))
                    del h_step, logits

                if ctx_len == 2048 and observed_cache_bytes_l2048 is None:
                    observed_cache_bytes_l2048 = cache.memory_bytes()
                    total_t = cache.seq_len
                    # BF16 reference: 28 layers * 2 (K+V) * bsz * 2 kv_heads * total_t * 128 * 2 B
                    observed_bf16_equiv_bytes_l2048 = n_layers * 2 * bsz * QWEN2_NUM_KV_HEADS * total_t * QWEN2_HEAD_DIM * 2

                del cache, next_tok

                for b, item in enumerate(batch):
                    gen_text = tok.decode(gen_ids[b], skip_special_tokens=True)
                    m = digit_re.search(gen_text)
                    extracted = m.group(0) if m is not None else ""
                    correct = 1 if extracted == str(item["passkey"]) else 0
                    results_by_idx[int(item["idx"])] = {
                        "item_id": item["item_id"],
                        "context_len": ctx_len,
                        "depth_pct": int(item["depth_pct"]),
                        "correct": correct,
                        "target": str(item["passkey"]),
                        "extracted": extracted,
                    }

    ordered = [results_by_idx[i] for i in range(len(passkey_items))]
    hits = [int(r["correct"]) for r in ordered]
    acc = sum(hits) / float(len(hits))

    by_depth: dict[str, float] = {}
    for d_pct in sorted({int(r["depth_pct"]) for r in ordered}):
        sub = [int(r["correct"]) for r in ordered if int(r["depth_pct"]) == d_pct]
        by_depth[str(d_pct)] = sum(sub) / float(len(sub))

    by_ctx: dict[str, float] = {}
    for cl in sorted({int(r["context_len"]) for r in ordered}):
        sub = [int(r["correct"]) for r in ordered if int(r["context_len"]) == cl]
        by_ctx[str(cl)] = sum(sub) / float(len(sub))

    cache_comp_ratio = (
        float(observed_bf16_equiv_bytes_l2048) / float(observed_cache_bytes_l2048)
        if observed_cache_bytes_l2048 and observed_bf16_equiv_bytes_l2048
        else 1.0
    )
    return {
        "passkey_acc": acc,
        "passkey_correct_count": sum(hits),
        "passkey_total": len(hits),
        "passkey_hits": hits,
        "passkey_by_depth": by_depth,
        "passkey_by_len": by_ctx,
        "live_cache_bytes_l2048": int(observed_cache_bytes_l2048 or 0),
        "bf16_equiv_bytes_l2048": int(observed_bf16_equiv_bytes_l2048 or 0),
        "live_cache_compression_ratio": _require_finite(cache_comp_ratio, "live_cache_compression_ratio"),
        "tokens_processed": tokens_processed,
    }


def eval_arc_challenge_kv(
    weights: dict[str, Any],
    arc_tasks: Sequence[dict[str, Any]],
    kv_spec: dict[str, Any],
    dev: Any,
    *,
    batch_seqs: int = 32,
) -> dict[str, Any]:
    """Evaluate held-out ARC-Challenge (N=300) acc_norm & L_ans with full 28-layer KV quant."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    seq_jobs: list[tuple[int, int, int, list[int]]] = []
    for t_idx, t in enumerate(arc_tasks):
        p_ids = t["p_ids"]
        for o_idx, a_ids in enumerate(t["opt_a_ids"]):
            seq_jobs.append((t_idx, o_idx, len(p_ids), [*p_ids, *a_ids]))

    order = sorted(range(len(seq_jobs)), key=lambda idx: (len(seq_jobs[idx][3]), seq_jobs[idx][0], seq_jobs[idx][1]))
    task_opt_ll = [[0.0] * len(t["opt_a_ids"]) for t in arc_tasks]
    tokens_processed = 0

    with torch.inference_mode():
        for start in range(0, len(order), int(batch_seqs)):
            chunk = order[start : start + int(batch_seqs)]
            bsz = len(chunk)
            max_len = max(len(seq_jobs[j][3]) for j in chunk)
            in_mat = torch.full((bsz, max_len), QWEN2_PAD_TOKEN_ID, device=dev, dtype=torch.long)
            for row_i, j in enumerate(chunk):
                seq = seq_jobs[j][3]
                in_mat[row_i, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                tokens_processed += len(seq)

            h_final = forward_qwen2_hidden(in_mat, weights, kv_spec)
            h_flat = h_final.reshape(bsz * max_len, QWEN2_HIDDEN_SIZE)

            flat_pos: list[int] = []
            flat_tgt: list[int] = []
            spans: list[tuple[int, int, int, int]] = []
            off = 0
            for row_i, j in enumerate(chunk):
                t_idx, o_idx, lp, full = seq_jobs[j]
                la = len(full) - lp
                base = row_i * max_len
                for k_pos in range(lp - 1, lp + la - 1):
                    flat_pos.append(base + k_pos)
                    flat_tgt.append(full[k_pos + 1])
                spans.append((t_idx, o_idx, off, la))
                off += la

            h_sel = h_flat[torch.tensor(flat_pos, device=dev, dtype=torch.long)]
            tgt_t = torch.tensor(flat_tgt, device=dev, dtype=torch.long)
            logits = f_nn.linear(h_sel, w_emb).float()
            nll_vec = f_nn.cross_entropy(logits, tgt_t, reduction="none").cpu().tolist()
            for t_idx, o_idx, st_off, slen in spans:
                task_opt_ll[t_idx][o_idx] = -sum(nll_vec[st_off : st_off + slen])

            del in_mat, h_final, h_flat, h_sel, tgt_t, logits

    acc_norm_vec: list[int] = []
    l_ans_vec: list[float] = []
    for t_idx, t in enumerate(arc_tasks):
        lls = task_opt_ll[t_idx]
        chars = t["opt_chars"]
        a_lens = [len(a) for a in t["opt_a_ids"]]
        g_i = int(t["gold_idx"])
        norm_char = [ll / float(ch) for ll, ch in zip(lls, chars)]
        norm_tok = [ll / float(al) for ll, al in zip(lls, a_lens)]
        acc_norm_vec.append(1 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0)
        l_ans_vec.append(_require_finite(norm_tok[g_i], "arc_l_ans"))

    n = len(arc_tasks)
    return {
        "arc_acc_norm": sum(acc_norm_vec) / float(n),
        "arc_L_ans": sum(l_ans_vec) / float(n),
        "arc_n": n,
        "arc_acc_norm_vec": acc_norm_vec,
        "arc_L_ans_vec": l_ans_vec,
        "tokens_processed": tokens_processed,
    }


def eval_real_kv_sqnr_and_walsh_stress(
    weights: dict[str, Any],
    wt_sqnr_seqs: Sequence[list[int]],
    kv_specs: Sequence[dict[str, Any]],
    dev: Any,
    *,
    walsh_n: int = 512,
    walsh_seed: int = 219601,
    real_walsh_alpha: float = 2.0,
) -> dict[str, Any]:
    """Measure 28-layer real KV SQNR (K & V separately) + Adversarial Walsh-Coherent KV Stress Probe."""
    import torch

    n_layers = len(weights["layers"])
    bf16_spec = {"arm_name": "sqnr_capture", "mode": "bf16", "quant_calls": 0}
    quant_specs = [s for s in kv_specs if s["mode"] == "kv_2bit"]

    # Accumulators in exact FP64 per arm, per kind (K/V), and per layer
    acc: dict[str, dict[str, dict[str, list[float]]]] = {}
    for s in quant_specs:
        an = str(s["arm_name"])
        acc[an] = {
            "K": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "crest_sum": [0.0] * n_layers, "crest_cnt": [0.0] * n_layers},
            "V": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "crest_sum": [0.0] * n_layers, "crest_cnt": [0.0] * n_layers},
        }

    # Also grab real K sample from layer 0 (first 512 tokens) for hybrid real_kv_plus_walsh_outlier probe
    real_k_sample_l0: list[Any] = []
    tokens_processed = 0

    with torch.inference_mode():
        for seq in wt_sqnr_seqs:
            def _hook(l_idx: int, k_t: Any, v_t: Any) -> None:
                if l_idx == 0 and sum(int(t.shape[0]) for t in real_k_sample_l0) < int(walsh_n):
                    real_k_sample_l0.append(k_t[0].reshape(-1, QWEN2_HEAD_DIM).detach().float().cpu())
                for s in quant_specs:
                    an = str(s["arm_name"])
                    for kind, x_t, fwd_list in (("K", k_t, s["k_fwd"]), ("V", v_t, s["v_fwd"])):
                        xf = x_t.float()
                        r_fwd = fwd_list[l_idx]
                        yf = xf if r_fwd is None else (xf @ r_fwd.T)
                        rms = yf.pow(2).mean(dim=-1).sqrt().clamp_min(1e-8)
                        crest = yf.abs().amax(dim=-1) / rms
                        x_hat = roundtrip_2bit_kv_layer(x_t, s, l_idx, kind).float()
                        sig_v = float(xf.double().pow(2).sum().item())
                        err_v = float((xf.double() - x_hat.double()).pow(2).sum().item())
                        a_k = acc[an][kind]
                        a_k["sig"][l_idx] += sig_v
                        a_k["err"][l_idx] += err_v
                        a_k["crest_sum"][l_idx] += float(crest.double().sum().item())
                        a_k["crest_cnt"][l_idx] += float(crest.numel())

            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            _ = forward_qwen2_hidden(in_t, weights, bf16_spec, capture_kv_hook=_hook)
            tokens_processed += len(seq)
            del in_t

    real_kv_metrics: dict[str, Any] = {}
    for s in quant_specs:
        an = str(s["arm_name"])
        arm_m: dict[str, Any] = {}
        for kind in ("K", "V"):
            a_k = acc[an][kind]
            tot_sig = sum(a_k["sig"])
            tot_err = sum(a_k["err"])
            tot_sqnr = 10.0 * math.log10(max(tot_sig, 1e-30) / max(tot_err, 1e-30))
            layer_sqnrs = [
                10.0 * math.log10(max(a_k["sig"][l], 1e-30) / max(a_k["err"][l], 1e-30))
                for l in range(n_layers)
            ]
            mean_crest = sum(a_k["crest_sum"]) / max(sum(a_k["crest_cnt"]), 1.0)
            arm_m[kind] = {
                "pooled_sqnr_db": _require_finite(tot_sqnr, f"{an}_{kind}_sqnr"),
                "layer_mean_sqnr_db": _require_finite(sum(layer_sqnrs) / float(n_layers), f"{an}_{kind}_layer_mean"),
                "layer_min_sqnr_db": _require_finite(min(layer_sqnrs), f"{an}_{kind}_min"),
                "layer_max_sqnr_db": _require_finite(max(layer_sqnrs), f"{an}_{kind}_max"),
                "mean_crest_factor": _require_finite(mean_crest, f"{an}_{kind}_crest"),
            }
        real_kv_metrics[an] = arm_m

    # Build Adversarial Walsh-Coherent KV Stress Probes (transform-agnostic, exact seeded)
    h128_f64, outer_had163_f64, inner_blk_h16_f64, _, h16_f64 = _build_base_hadamard_tensors_f64()
    gen = torch.Generator(device="cpu").manual_seed(int(walsh_seed))

    # Probe 1: Global Walsh-128 spikes (exact H_128 basis rows + tiny noise)
    x_w128 = 0.05 * torch.randn((int(walsh_n), 128), generator=gen, dtype=torch.float64)
    for i in range(int(walsh_n)):
        x_w128[i] += 10.0 * h128_f64[i % 128]

    # Probe 2: Block-16 Walsh spikes (exact 16D S216 Walsh rows inside 16-blocks + tiny noise)
    x_bw16 = 0.05 * torch.randn((int(walsh_n), 128), generator=gen, dtype=torch.float64)
    for i in range(int(walsh_n)):
        blk = i % 8
        row = (i // 8) % 16
        x_bw16[i, blk * 16 : (blk + 1) * 16] += 10.0 * h16_f64[row]

    # Probe 3: Real Qwen2.5 Layer-0 Key vectors + Walsh-Coherent Interference (alpha * ||k||_2 * H_128[r])
    real_k_mat = torch.cat(real_k_sample_l0, dim=0)[: int(walsh_n)].double()
    k_norms = torch.linalg.vector_norm(real_k_mat, dim=-1, keepdim=True).clamp_min(1e-6)
    x_real_walsh = real_k_mat.clone()
    for i in range(int(real_k_mat.shape[0])):
        x_real_walsh[i] += float(real_walsh_alpha) * k_norms[i, 0] * h128_f64[i % 128]

    # Probe 4: S216 Unsigned 2-Stage Sylvester Collapse Trap (strided Walsh w_p x e_q)
    # Under unsigned H_128 @ (I_8 x H_16) = 4 * (H_8 x I_16), w_p x e_q collapses to 1 coordinate (crest=11.31)!
    r_sylv_2stage_unsig = (h128_f64 @ inner_blk_h16_f64).to(device=dev, dtype=torch.float32)

    walsh_stress: dict[str, dict[str, Any]] = {}
    probes = (
        ("global_walsh_128", x_w128.to(device=dev, dtype=torch.bfloat16)),
        ("block_walsh_16", x_bw16.to(device=dev, dtype=torch.bfloat16)),
        ("real_kv_plus_walsh_outlier", x_real_walsh.to(device=dev, dtype=torch.bfloat16)),
    )

    with torch.inference_mode():
        for s in quant_specs:
            an = str(s["arm_name"])
            if an == "r5_decoy_2bit_kv":
                continue
            p_res: dict[str, Any] = {}
            sqnr_list: list[float] = []
            for p_name, x_probe in probes:
                xf = x_probe.float()
                # Evaluate at layer 0 K operator (and verify exact consistency)
                r_fwd = s["k_fwd"][0]
                yf = xf if r_fwd is None else (xf @ r_fwd.T)
                rms = yf.pow(2).mean(dim=-1).sqrt().clamp_min(1e-8)
                crest = float((yf.abs().amax(dim=-1) / rms).double().mean().item())
                x_hat = roundtrip_2bit_kv_layer(x_probe, s, 0, "K").float()
                sig_v = float(xf.double().pow(2).sum().item())
                err_v = float((xf.double() - x_hat.double()).pow(2).sum().item())
                db = 10.0 * math.log10(max(sig_v, 1e-30) / max(err_v, 1e-30))
                sqnr_list.append(db)
                p_res[p_name] = {
                    "sqnr_db": _require_finite(db, f"walsh_{an}_{p_name}"),
                    "mean_crest": _require_finite(crest, f"walsh_crest_{an}_{p_name}"),
                }
            p_res["composite_mean_sqnr_db"] = _require_finite(sum(sqnr_list) / float(len(sqnr_list)), f"walsh_comp_{an}")
            walsh_stress[an] = p_res

        # Record S216 unsigned 2-stage collapse diagnostic (coordinate spikes e_k)
        eye_probes = torch.eye(128, device=dev, dtype=torch.bfloat16)
        y_u2 = eye_probes.float() @ r_sylv_2stage_unsig.T
        crest_u2 = float((y_u2.abs().amax(dim=-1) / y_u2.pow(2).mean(dim=-1).sqrt()).double().mean().item())
        had_spec = next((s for s in quant_specs if s["arm_name"] == "had163_rht_2bit_kv"), None)
        crest_had_ek = 0.0
        if had_spec is not None:
            y_h = eye_probes.float() @ had_spec["k_fwd"][0].T
            crest_had_ek = float((y_h.abs().amax(dim=-1) / y_h.pow(2).mean(dim=-1).sqrt()).double().mean().item())

    return {
        "real_kv_metrics": real_kv_metrics,
        "walsh_stress": walsh_stress,
        "s216_unsigned_2stage_ek_crest": _require_finite(crest_u2, "crest_u2"),
        "had163_rht_ek_crest": _require_finite(crest_had_ek, "crest_had_ek"),
        "tokens_processed": tokens_processed,
    }


# ---------------------------------------------------------------------------
# Pure-Stdlib Verdict & Report Derivation (--check & --run-live-gpu Shared)
# ---------------------------------------------------------------------------

def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    tdir: Path,
) -> dict[str, Any]:
    """Deterministically compute KG-1..KG-4, paired stats, and verdict in pure stdlib."""
    py_hyg = scan_python_ast_and_hygiene(Path(__file__).resolve())
    dir_hyg = scan_track_text_hygiene(tdir)
    exact_alg = verify_exact_had163_and_bpw_algebra(int(prereg["kv_quant_config"]["d_seed_base"]))

    arms_req = list(prereg["arms"]["all"])
    arm_data = outcomes["arms"]
    for an in arms_req:
        _require(an in arm_data, f"Missing arm in paired_outcomes.json: {an}")

    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    anch = prereg["immutable_anchors"]
    qcfg = prereg["kv_quant_config"]

    bf16 = arm_data["bf16_kv"]
    unrot = arm_data["unrot_2bit_kv"]
    sylv_h128 = arm_data["sylvester_h128_2bit_kv"]
    sylv_rht = arm_data["sylvester_rht_2bit_kv"]
    had163 = arm_data["had163_rht_2bit_kv"]
    r5 = arm_data["r5_decoy_2bit_kv"]
    slqw_bf16 = arm_data["slqw_bf16_kv"]
    slqw_unrot = arm_data["slqw_unrot_2bit_kv"]
    slqw_had163 = arm_data["slqw_had163_2bit_kv"]

    # Exact bitwidth & live packed cache ratio verification
    exact_bpw = float(exact_alg["exact_bpw_float"])
    exact_comp = float(exact_alg["exact_compression_float"])
    live_comp_had163 = float(had163["live_cache_compression_ratio"])
    live_comp_slqw = float(slqw_had163["live_cache_compression_ratio"])
    _require(abs(live_comp_had163 - exact_comp) < 1e-6, f"Live cache compression mismatch: {live_comp_had163} != {exact_comp}")
    _require(abs(live_comp_slqw - exact_comp) < 1e-6, f"SiliQwen live cache compression mismatch: {live_comp_slqw} != {exact_comp}")

    # KG-1: 2-Bit RHT rescues KV collapse & destroys R5 decoy
    bf16_ppl = float(bf16["wt2_ppl"])
    unrot_ppl = float(unrot["wt2_ppl"])
    had163_ppl = float(had163["wt2_ppl"])
    sylv_h128_ppl = float(sylv_h128["wt2_ppl"])
    sylv_rht_ppl = float(sylv_rht["wt2_ppl"])
    r5_ppl = float(r5["wt2_ppl"])

    unrot_ppl_deg = unrot_ppl - bf16_ppl
    had163_ppl_deg = had163_ppl - bf16_ppl
    wt2_deg_cut_frac = (1.0 - (had163_ppl_deg / unrot_ppl_deg)) if unrot_ppl_deg > 1e-12 else 0.0

    n_perm = int(kg1_cfg["n_perm"])
    pseed = int(kg1_cfg["perm_seed_base"])

    pk_had_vs_unrot_mcnemar = exact_mcnemar_one_sided_gt(had163["passkey_hits"], unrot["passkey_hits"])
    pk_had_vs_unrot_perm = paired_sign_flip_p(had163["passkey_hits"], unrot["passkey_hits"], seed=pseed + 1, n_perm=n_perm)
    pk_had_vs_r5_mcnemar = exact_mcnemar_one_sided_gt(had163["passkey_hits"], r5["passkey_hits"])
    pk_had_vs_r5_perm = paired_sign_flip_p(had163["passkey_hits"], r5["passkey_hits"], seed=pseed + 2, n_perm=n_perm)
    pk_had_vs_sylv_h128_perm = paired_sign_flip_p(had163["passkey_hits"], sylv_h128["passkey_hits"], seed=pseed + 3, n_perm=n_perm)
    pk_had_vs_sylv_rht_perm = paired_sign_flip_p(had163["passkey_hits"], sylv_rht["passkey_hits"], seed=pseed + 4, n_perm=n_perm)
    pk_slqw_had_vs_unrot_mcnemar = exact_mcnemar_one_sided_gt(slqw_had163["passkey_hits"], slqw_unrot["passkey_hits"])

    arc_had_vs_unrot_perm = paired_sign_flip_p(had163["arc_acc_norm_vec"], unrot["arc_acc_norm_vec"], seed=pseed + 10, n_perm=n_perm)
    arc_had_vs_unrot_lans_perm = paired_sign_flip_p(had163["arc_L_ans_vec"], unrot["arc_L_ans_vec"], seed=pseed + 11, n_perm=n_perm)
    arc_had_vs_sylv_h128_perm = paired_sign_flip_p(had163["arc_acc_norm_vec"], sylv_h128["arc_acc_norm_vec"], seed=pseed + 12, n_perm=n_perm)
    arc_had_vs_sylv_rht_perm = paired_sign_flip_p(had163["arc_acc_norm_vec"], sylv_rht["arc_acc_norm_vec"], seed=pseed + 13, n_perm=n_perm)

    kg1_checks = {
        "bpw_le_max": exact_bpw <= float(kg1_cfg["max_bpw"]),
        "compression_ge_min": exact_comp >= float(kg1_cfg["min_compression_vs_bf16"]),
        "unrot_degrades_wt2": unrot_ppl_deg > 0.0,
        "wt2_deg_cut_ge_50pct": wt2_deg_cut_frac >= float(kg1_cfg["min_wt2_degradation_cut_frac"]),
        "passkey_gain_vs_unrot_ge_20pp": (float(had163["passkey_acc"]) - float(unrot["passkey_acc"])) * 100.0 >= float(kg1_cfg["min_passkey_gain_vs_unrot_pp"]),
        "passkey_vs_unrot_mcnemar_sig": float(pk_had_vs_unrot_mcnemar["p_one_sided"]) < float(kg1_cfg["p_threshold"]),
        "passkey_vs_unrot_perm_sig": float(pk_had_vs_unrot_perm["p_one_sided"]) < float(kg1_cfg["p_threshold"]),
        "r5_wt2_collapse": r5_ppl >= float(kg1_cfg["min_r5_wt2_ppl"]),
        "r5_passkey_collapse": float(r5["passkey_acc"]) <= float(kg1_cfg["max_r5_passkey_acc"]),
        "had163_beats_r5_ge_50pp": (float(had163["passkey_acc"]) - float(r5["passkey_acc"])) * 100.0 >= float(kg1_cfg["min_passkey_gain_vs_r5_pp"]),
        "had163_beats_r5_mcnemar_sig": float(pk_had_vs_r5_mcnemar["p_one_sided"]) < float(kg1_cfg["p_r5_threshold"]),
    }
    kg1_pass = all(kg1_checks.values())

    # KG-2: Sloane Had.16.3 * D * H_16 vs Sylvester H_128 (and honest delta vs Sylvester RHT)
    walsh_bf16 = outcomes["sqnr_and_walsh_bf16"]["walsh_stress"]
    real_sqnr_bf16 = outcomes["sqnr_and_walsh_bf16"]["real_kv_metrics"]
    walsh_had_comp = float(walsh_bf16["had163_rht_2bit_kv"]["composite_mean_sqnr_db"])
    walsh_sylv_h128_comp = float(walsh_bf16["sylvester_h128_2bit_kv"]["composite_mean_sqnr_db"])
    walsh_sylv_rht_comp = float(walsh_bf16["sylvester_rht_2bit_kv"]["composite_mean_sqnr_db"])
    walsh_gain_vs_sylv_h128 = walsh_had_comp - walsh_sylv_h128_comp
    walsh_gain_vs_sylv_rht = walsh_had_comp - walsh_sylv_rht_comp

    ppl_delta_vs_sylv_h128 = had163_ppl - sylv_h128_ppl
    ppl_delta_vs_sylv_rht = had163_ppl - sylv_rht_ppl
    pk_delta_vs_sylv_h128 = float(had163["passkey_acc"]) - float(sylv_h128["passkey_acc"])
    pk_delta_vs_sylv_rht = float(had163["passkey_acc"]) - float(sylv_rht["passkey_acc"])

    kg2_checks = {
        "real_wt2_ppl_le_sylv_h128_plus_015": ppl_delta_vs_sylv_h128 <= float(kg2_cfg["max_ppl_above_sylvester_h128"]),
        "real_passkey_ge_sylv_h128": pk_delta_vs_sylv_h128 >= float(kg2_cfg["min_passkey_delta_vs_sylvester_h128"]),
        "walsh_stress_sqnr_gain_ge_5db": walsh_gain_vs_sylv_h128 >= float(kg2_cfg["min_walsh_stress_sqnr_gain_db"]),
    }
    kg2_pass = all(kg2_checks.values())

    # KG-3: SiliQwen 2.0 full weight + 2-bit KV composition
    slqw_bf16_pk = float(slqw_bf16["passkey_acc"])
    slqw_had_pk = float(slqw_had163["passkey_acc"])
    slqw_pk_retention = (slqw_had_pk / slqw_bf16_pk) if slqw_bf16_pk > 0.0 else 0.0
    slqw_wt2_overhead = float(slqw_had163["wt2_ppl"]) - float(slqw_bf16["wt2_ppl"])
    rt = outcomes["runtime_stats"]
    slqw_peak_vram = float(rt["phase2_slqw_peak_vram_gib"])

    kg3_checks = {
        "slqw_bf16_passkey_valid_anchor": slqw_bf16_pk >= float(kg3_cfg["min_slqw_bf16_passkey_anchor"]),
        "slqw_passkey_retention_ge_80pct": slqw_pk_retention >= float(kg3_cfg["min_slqw_passkey_retention"]),
        "slqw_wt2_ppl_overhead_le_150": slqw_wt2_overhead <= float(kg3_cfg["max_slqw_wt2_ppl_overhead"]),
        "slqw_peak_vram_lt_55_gib": slqw_peak_vram < float(kg3_cfg["max_slqw_vram_gib"]),
    }
    kg3_pass = all(kg3_checks.values())

    # KG-4: VRAM / Live NVML / Clean Teardown / Hygiene
    nvml = outcomes["nvml_telemetry"]
    overall_peak_vram = float(rt["overall_peak_vram_gib"])
    kg4_checks = {
        "overall_peak_vram_lt_70_gib": overall_peak_vram < float(kg4_cfg["max_vram_gib"]),
        "zero_backprop_bytes": int(rt["backprop_bytes"]) == 0,
        "phase1_teardown_zero_bytes": int(rt["cuda_alloc_after_phase1_bytes"]) == 0,
        "final_teardown_zero_bytes": int(rt["cuda_alloc_after_bytes"]) == 0,
        "nvml_samples_ge_min": int(nvml["nvml_samples"]) >= int(anch["nvml_min_samples"]),
        "nvml_hz_ge_min": float(nvml["nvml_hz"]) >= float(anch["nvml_min_hz"]),
        "nvml_power_positive": float(nvml["nvml_avg_power_w"]) > 0.0,
        "nvml_energy_positive": float(nvml["energy_j_per_tok"]) > 0.0 and float(nvml["energy_tok_per_j"]) > 0.0 and float(nvml["energy_wh_run"]) > 0.0,
        "nvml_provenance_tag": str(nvml["provenance_tag"]) == str(anch["energy_power_status"]),
        "nvml_disclaimer_exact": str(nvml["disclaimer"]) == NVML_DISCLAIMER,
        "py_ast_clean": bool(py_hyg["py_ast_clean"]),
        "dir_hygiene_clean": bool(dir_hyg["zero_home_leaks_dir"] and dir_hyg["zero_pycache"] and dir_hyg["zero_weight_files_in_track"]),
    }
    kg4_pass = all(kg4_checks.values())

    if kg1_pass and kg2_pass and kg3_pass and kg4_pass:
        decision = "PROMOTE_TO_STAGE2"
        overall_pass = True
    elif kg4_pass and kg1_pass:
        decision = "PARTIAL_UNLOCK"
        overall_pass = False
    else:
        decision = "FALSIFIED"
        overall_pass = False

    arm_summaries: dict[str, Any] = {}
    for an in arms_req:
        ad = arm_data[an]
        sq_src = real_sqnr_bf16 if an in real_sqnr_bf16 else outcomes["sqnr_and_walsh_slqw"]["real_kv_metrics"]
        sq_entry = sq_src.get(an)
        arm_summaries[an] = {
            "bpw": 16.0 if an in ("bf16_kv", "slqw_bf16_kv") else exact_bpw,
            "compression_vs_bf16": 1.0 if an in ("bf16_kv", "slqw_bf16_kv") else exact_comp,
            "live_cache_compression_ratio": float(ad["live_cache_compression_ratio"]),
            "wt2_ppl": float(ad["wt2_ppl"]),
            "wt2_mean_nll": float(ad["wt2_mean_nll"]),
            "passkey_acc": float(ad["passkey_acc"]),
            "passkey_correct": int(ad["passkey_correct_count"]),
            "passkey_total": int(ad["passkey_total"]),
            "passkey_by_depth": dict(ad["passkey_by_depth"]),
            "passkey_by_len": dict(ad["passkey_by_len"]),
            "arc_acc_norm": float(ad["arc_acc_norm"]),
            "arc_L_ans": float(ad["arc_L_ans"]),
            "real_k_sqnr_db": float(sq_entry["K"]["pooled_sqnr_db"]) if sq_entry else None,
            "real_v_sqnr_db": float(sq_entry["V"]["pooled_sqnr_db"]) if sq_entry else None,
            "real_k_crest": float(sq_entry["K"]["mean_crest_factor"]) if sq_entry else None,
            "real_v_crest": float(sq_entry["V"]["mean_crest_factor"]) if sq_entry else None,
            "quant_calls": int(ad["quant_calls"]),
        }

    return {
        "schema": "aletheia.verdict.w26.s219_kv2bit_had16_rht.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "model": str(prereg["model"]),
        "model_snapshot": str(prereg["model_snapshot"]),
        "siliqwen2_slqw_filename": str(prereg["siliqwen2_slqw_filename"]),
        "siliqwen2_slqw_sha256": str(prereg["siliqwen2_slqw_sha256"]),
        "prereg_sha256": prereg_sha,
        "paired_outcomes_sha256": outcomes_sha,
        "decision": decision,
        "overall_pass": overall_pass,
        "exact_algebra": exact_alg,
        "kv_quant_accounting": {
            "group_size": int(qcfg["group_size"]),
            "bits_per_elem": int(qcfg["bits_per_elem"]),
            "scale_format": str(qcfg["scale_format"]),
            "scale_bits": int(qcfg["scale_bits"]),
            "exact_bytes_per_head_vec": int(qcfg["exact_bytes_per_head_vec"]),
            "bf16_bytes_per_head_vec": int(qcfg["bf16_bytes_per_head_vec"]),
            "exact_bpw": exact_bpw,
            "exact_compression_vs_bf16": exact_comp,
            "quantize_all_tokens_incl_bos": bool(qcfg["quantize_all_tokens_incl_bos"]),
        },
        "kill_gates": {
            "KG-1": {
                "pass": kg1_pass,
                "checks": kg1_checks,
                "wt2_unrot_degradation": unrot_ppl_deg,
                "wt2_had163_degradation": had163_ppl_deg,
                "wt2_degradation_cut_frac": wt2_deg_cut_frac,
                "passkey_had163_vs_unrot_mcnemar": pk_had_vs_unrot_mcnemar,
                "passkey_had163_vs_unrot_perm": pk_had_vs_unrot_perm,
                "passkey_had163_vs_r5_mcnemar": pk_had_vs_r5_mcnemar,
                "passkey_had163_vs_r5_perm": pk_had_vs_r5_perm,
            },
            "KG-2": {
                "pass": kg2_pass,
                "checks": kg2_checks,
                "wt2_ppl_delta_vs_sylvester_h128": ppl_delta_vs_sylv_h128,
                "wt2_ppl_delta_vs_sylvester_rht": ppl_delta_vs_sylv_rht,
                "passkey_delta_vs_sylvester_h128": pk_delta_vs_sylv_h128,
                "passkey_delta_vs_sylvester_rht": pk_delta_vs_sylv_rht,
                "passkey_had163_vs_sylv_h128_perm": pk_had_vs_sylv_h128_perm,
                "passkey_had163_vs_sylv_rht_perm": pk_had_vs_sylv_rht_perm,
                "real_k_sqnr_delta_vs_sylvester_h128_db": float(real_sqnr_bf16["had163_rht_2bit_kv"]["K"]["pooled_sqnr_db"]) - float(real_sqnr_bf16["sylvester_h128_2bit_kv"]["K"]["pooled_sqnr_db"]),
                "real_v_sqnr_delta_vs_sylvester_h128_db": float(real_sqnr_bf16["had163_rht_2bit_kv"]["V"]["pooled_sqnr_db"]) - float(real_sqnr_bf16["sylvester_h128_2bit_kv"]["V"]["pooled_sqnr_db"]),
                "real_k_sqnr_delta_vs_sylvester_rht_db": float(real_sqnr_bf16["had163_rht_2bit_kv"]["K"]["pooled_sqnr_db"]) - float(real_sqnr_bf16["sylvester_rht_2bit_kv"]["K"]["pooled_sqnr_db"]),
                "real_v_sqnr_delta_vs_sylvester_rht_db": float(real_sqnr_bf16["had163_rht_2bit_kv"]["V"]["pooled_sqnr_db"]) - float(real_sqnr_bf16["sylvester_rht_2bit_kv"]["V"]["pooled_sqnr_db"]),
                "walsh_composite_sqnr_had163_db": walsh_had_comp,
                "walsh_composite_sqnr_sylv_h128_db": walsh_sylv_h128_comp,
                "walsh_composite_sqnr_sylv_rht_db": walsh_sylv_rht_comp,
                "walsh_stress_gain_vs_sylv_h128_db": walsh_gain_vs_sylv_h128,
                "walsh_stress_gain_vs_sylv_rht_db": walsh_gain_vs_sylv_rht,
            },
            "KG-3": {
                "pass": kg3_pass,
                "checks": kg3_checks,
                "slqw_bf16_passkey_acc": slqw_bf16_pk,
                "slqw_had163_passkey_acc": slqw_had_pk,
                "slqw_unrot_passkey_acc": float(slqw_unrot["passkey_acc"]),
                "slqw_passkey_retention_ratio": slqw_pk_retention,
                "slqw_passkey_had_vs_unrot_mcnemar": pk_slqw_had_vs_unrot_mcnemar,
                "slqw_wt2_ppl_overhead": slqw_wt2_overhead,
                "phase2_slqw_peak_vram_gib": slqw_peak_vram,
            },
            "KG-4": {
                "pass": kg4_pass,
                "checks": kg4_checks,
            },
        },
        "arm_summaries": arm_summaries,
        "paired_arc_stats": {
            "had163_vs_unrot_acc_norm": arc_had_vs_unrot_perm,
            "had163_vs_unrot_L_ans": arc_had_vs_unrot_lans_perm,
            "had163_vs_sylv_h128_acc_norm": arc_had_vs_sylv_h128_perm,
            "had163_vs_sylv_rht_acc_norm": arc_had_vs_sylv_rht_perm,
        },
        "walsh_stress_bf16": walsh_bf16,
        "s216_unsigned_2stage_ek_crest": float(outcomes["sqnr_and_walsh_bf16"]["s216_unsigned_2stage_ek_crest"]),
        "had163_rht_ek_crest": float(outcomes["sqnr_and_walsh_bf16"]["had163_rht_ek_crest"]),
        "calibration_centroids_bf16": outcomes["calibration_centroids_bf16"],
        "calibration_centroids_slqw": outcomes["calibration_centroids_slqw"],
        "runtime_stats": rt,
        "nvml_telemetry": nvml,
        "hygiene": {**py_hyg, **dir_hyg},
        "gate_verification_scope": {
            "offline_deterministic_check": [
                "PREREGISTRATION.md SHA-256 & locked JSON schema",
                "Exact integer orthogonality of Sloane Had.16.3, H_16, H_8, and 128D Had.16.3 * D * H_16 (M M^T = 2048 I)",
                "Exact 2-bit bit-packing round-trip across all 256 4-tuples & Fraction 33/16 = 2.0625 bpw (256/33 = 7.7576x)",
                "paired_outcomes.json SHA-256, 9-arm completeness, exact McNemar + 10,000-perm paired tests for KG-1..KG-3",
                "KG-4 NVML/VRAM/0-backprop/0B-teardown schema checks, STAGE1_REPORT.md exact parity, and AST/text hygiene",
            ],
            "immutable_live_gpu_measurements": [
                "WT2_cal Lloyd-Max centroid calibration (validation split only) on BF16 Qwen2.5-1.5B & SiliQwen 2.0",
                "Held-out WT2 test PPL (16x2048 = 32,768 tokens), live bit-packed PackedKVCache Passkey NIAH (N=40, L=1024..2048), 28-layer real K/V SQNR, Walsh-coherent stress SQNR, and ARC-Challenge (N=300)",
                "Phase-1 BF16 & Phase-2 SiliQwen 2.0 peak VRAM, 0 B teardown checks, and 100 Hz live NVML power/energy telemetry",
            ],
        },
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    kg1 = verdict["kill_gates"]["KG-1"]
    kg2 = verdict["kill_gates"]["KG-2"]
    kg3 = verdict["kill_gates"]["KG-3"]
    kg4 = verdict["kill_gates"]["KG-4"]
    rt = verdict["runtime_stats"]
    nv = verdict["nvml_telemetry"]
    sums = verdict["arm_summaries"]
    wb = verdict["walsh_stress_bf16"]

    lines: list[str] = [
        f"# Track {TRACK_NAME} Stage-1 Report (`{EXPERIMENT_ID}` + `S216` `U-1`: `2.0625 bpw` `Sloane Had.16.3 * D * H_16` KV-Cache on `Qwen2.5-1.5B` & `SiliQwen 2.0`)",
        "",
        f"- **Models:** `Qwen/Qwen2.5-1.5B-Instruct` (BF16) & `SiliQwen 2.0` (`{verdict['siliqwen2_slqw_filename']}`, `4.7304 bpw`, SHA-256 `{verdict['siliqwen2_slqw_sha256'][:16]}...`)",
        f"- **PREREGISTRATION.md SHA-256:** `{verdict['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{verdict['paired_outcomes_sha256']}`",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg1['pass']}`, `KG-2={kg2['pass']}`, `KG-3={kg3['pass']}`, `KG-4={kg4['pass']}`",
        f"- **Exact Bitwidth Accounting:** `g=128`, `2-bit` Lloyd-Max codes (`32 B`) + `1` `float8_e5m2` scale (`1 B`) = **`33 B`** per `128`-dim KV head vector vs `256 B` BF16 -> **`{verdict['kv_quant_accounting']['exact_bpw']:.4f} bpw`** (**`{verdict['kv_quant_accounting']['exact_compression_vs_bf16']:.4f}x`** verified live bit-packed KV compression across 100% of tokens including BOS).",
        "",
        "## 1. Held-Out Benchmark Summary (`WT2 L=2048`, `Passkey N=40`, `ARC-Challenge N=300`, `28-Layer Real KV SQNR`)",
        "",
        "| Arm | `bpw` | `WT2 PPL (L=2048)` | `Passkey (N=40)` | `L=1024 / L=2048` | `ARC acc_norm` | `ARC L_ans` | `Real K SQNR (dB)` | `Real V SQNR (dB)` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]

    for an, s in sums.items():
        k_sq = f"{s['real_k_sqnr_db']:.2f}" if s["real_k_sqnr_db"] is not None else "--"
        v_sq = f"{s['real_v_sqnr_db']:.2f}" if s["real_v_sqnr_db"] is not None else "--"
        pk_str = f"{s['passkey_acc'] * 100.0:.1f}% ({s['passkey_correct']}/{s['passkey_total']})"
        len_str = f"{s['passkey_by_len']['1024'] * 100.0:.0f}% / {s['passkey_by_len']['2048'] * 100.0:.0f}%"
        label = f"**{an}**" if an in ("had163_rht_2bit_kv", "slqw_had163_2bit_kv") else an
        lines.append(
            f"| `{label}` | `{s['bpw']:.4f}` | `{s['wt2_ppl']:.3f}` | `{pk_str}` | `{len_str}` | "
            f"`{s['arc_acc_norm']:.4f}` | `{s['arc_L_ans']:.4f}` | `{k_sq}` | `{v_sq}` |"
        )

    lines.extend([
        "",
        "## 2. Adversarial Walsh-Coherent KV Stress Probe (BF16 `Qwen2.5-1.5B` Operators, `2.0625 bpw`)",
        "",
        "| Arm | `Global Walsh-128 (dB)` | `Block-16 Walsh (dB)` | `Real-K + Walsh (dB)` | `Composite Mean (dB)` |",
        "|---|---:|---:|---:|---:|",
    ])
    for an in ("unrot_2bit_kv", "sylvester_h128_2bit_kv", "sylvester_rht_2bit_kv", "had163_rht_2bit_kv"):
        w = wb[an]
        lines.append(
            f"| `{an}` | `{w['global_walsh_128']['sqnr_db']:.2f}` (crest `{w['global_walsh_128']['mean_crest']:.2f}`) | "
            f"`{w['block_walsh_16']['sqnr_db']:.2f}` (crest `{w['block_walsh_16']['mean_crest']:.2f}`) | "
            f"`{w['real_kv_plus_walsh_outlier']['sqnr_db']:.2f}` (crest `{w['real_kv_plus_walsh_outlier']['mean_crest']:.2f}`) | "
            f"`{w['composite_mean_sqnr_db']:.2f}` |"
        )

    m_u = kg1["passkey_had163_vs_unrot_mcnemar"]
    p_u = kg1["passkey_had163_vs_unrot_perm"]
    m_r5 = kg1["passkey_had163_vs_r5_mcnemar"]
    lines.extend([
        "",
        "## 3. Kill-Gate Verification (`KG-1..KG-4`)",
        "",
        f"- **`KG-1` (`{kg1['pass']}`, 2-Bit RHT Rescues KV Collapse & Beats R5 Decoy):**",
        f"  - `WT2 (L=2048)` PPL degradation: `unrot_2bit_kv` `+{kg1['wt2_unrot_degradation']:.3f}` -> `had163_rht_2bit_kv` `+{kg1['wt2_had163_degradation']:.3f}` (**`{kg1['wt2_degradation_cut_frac'] * 100.0:.2f}%`** degradation cut, threshold `>= 50.0%`).",
        f"  - Passkey Retrieval (`N=40`): `had163_rht` `{sums['had163_rht_2bit_kv']['passkey_acc'] * 100.0:.1f}%` vs `unrot_2bit` `{sums['unrot_2bit_kv']['passkey_acc'] * 100.0:.1f}%` (**`+{(sums['had163_rht_2bit_kv']['passkey_acc'] - sums['unrot_2bit_kv']['passkey_acc']) * 100.0:.1f} pp`**, McNemar `b={m_u['b_a_wins']}/c={m_u['c_b_wins']}`, `p={m_u['p_one_sided']:.6f}`; 10,000-perm `p={p_u['p_one_sided']:.5f}`).",
        f"  - R5 Broken/Wrong-Inverse Decoy: `WT2 PPL={sums['r5_decoy_2bit_kv']['wt2_ppl']:.2f}`, `Passkey={sums['r5_decoy_2bit_kv']['passkey_acc'] * 100.0:.1f}%`, `had163 - R5 = +{(sums['had163_rht_2bit_kv']['passkey_acc'] - sums['r5_decoy_2bit_kv']['passkey_acc']) * 100.0:.1f} pp` (McNemar `p={m_r5['p_one_sided']:.2e}`).",
        f"- **`KG-2` (`{kg2['pass']}`, Sloane `Had.16.3 * D * H_16` vs Sylvester `H_128` Honest Comparison):**",
        f"  - Real `Qwen2.5-1.5B` vs `sylvester_h128_2bit_kv`: `dWT2_PPL={kg2['wt2_ppl_delta_vs_sylvester_h128']:+.3f}` (threshold `<= +0.150`), `dPasskey={kg2['passkey_delta_vs_sylvester_h128'] * 100.0:+.1f} pp` (threshold `>= 0.0 pp`), real KV SQNR delta `K={kg2['real_k_sqnr_delta_vs_sylvester_h128_db']:+.2f} dB`, `V={kg2['real_v_sqnr_delta_vs_sylvester_h128_db']:+.2f} dB`.",
        f"  - Real `Qwen2.5-1.5B` vs steelman `sylvester_rht_2bit_kv` (`H_128 * D`): `dWT2_PPL={kg2['wt2_ppl_delta_vs_sylvester_rht']:+.3f}`, `dPasskey={kg2['passkey_delta_vs_sylvester_rht'] * 100.0:+.1f} pp`, real KV SQNR delta `K={kg2['real_k_sqnr_delta_vs_sylvester_rht_db']:+.2f} dB`, `V={kg2['real_v_sqnr_delta_vs_sylvester_rht_db']:+.2f} dB`.",
        f"  - Adversarial Walsh-Coherent KV Stress composite SQNR: `had163_rht` `{kg2['walsh_composite_sqnr_had163_db']:.2f} dB` vs `sylvester_h128` `{kg2['walsh_composite_sqnr_sylv_h128_db']:.2f} dB` (**`{kg2['walsh_stress_gain_vs_sylv_h128_db']:+.2f} dB`**, threshold `>= +5.00 dB`) and vs `sylvester_rht` `{kg2['walsh_composite_sqnr_sylv_rht_db']:.2f} dB` (**`{kg2['walsh_stress_gain_vs_sylv_rht_db']:+.2f} dB`**); S216 unsigned 2-stage `e_k` crest `{verdict['s216_unsigned_2stage_ek_crest']:.2f}` vs `had163_rht` `{verdict['had163_rht_ek_crest']:.2f}`.",
        f"- **`KG-3` (`{kg3['pass']}`, `SiliQwen 2.0` Full `4.7304 bpw` Weight + `2.0625 bpw` KV Composition):**",
        f"  - `slqw_had163_2bit_kv` Passkey `{kg3['slqw_had163_passkey_acc'] * 100.0:.1f}%` vs `slqw_bf16_kv` `{kg3['slqw_bf16_passkey_acc'] * 100.0:.1f}%` (retention **`{kg3['slqw_passkey_retention_ratio'] * 100.0:.1f}%`**, threshold `>= 80.0%`; `slqw_unrot_2bit_kv` `{kg3['slqw_unrot_passkey_acc'] * 100.0:.1f}%`, McNemar `p={kg3['slqw_passkey_had_vs_unrot_mcnemar']['p_one_sided']:.6f}`).",
        f"  - `WT2 (L=2048)` PPL overhead: `{kg3['slqw_wt2_ppl_overhead']:+.3f}` (threshold `<= +1.500`), Phase-2 `SiliQwen 2.0` peak VRAM: **`{kg3['phase2_slqw_peak_vram_gib']:.3f} GiB`** (threshold `< 5.500 GiB`).",
        f"- **`KG-4` (`{kg4['pass']}`, VRAM / Live NVML / Clean Teardown / Hygiene):**",
        f"  - Overall peak VRAM: **`{rt['overall_peak_vram_gib']:.3f} GiB`** (`Phase 1 BF16: {rt['phase1_bf16_peak_vram_gib']:.3f} GiB`, `Phase 2 SiliQwen: {rt['phase2_slqw_peak_vram_gib']:.3f} GiB`, `backprop_bytes={rt['backprop_bytes']} B`, `cuda_alloc_after_phase1={rt['cuda_alloc_after_phase1_bytes']} B`, `cuda_alloc_after={rt['cuda_alloc_after_bytes']} B`).",
        f"  - Live NVML (`{nv['provenance_tag']}`): **`{nv['nvml_avg_power_w']:.2f} W`**, **`{nv['energy_j_per_tok']:.5f} J/tok`**, **`{nv['energy_tok_per_j']:.2f} tok/J`**, **`{nv['energy_wh_run']:.6f} Wh`**, `peak={nv['gpu_temp_c']:.1f} C` (`{nv['nvml_samples']}` samples @ `{nv['nvml_hz']:.1f} Hz`, `{nv['tokens_processed']}` tokens) -- {nv['disclaimer']}",
        "",
        "## 4. Passkey Depth Breakdown (`10% / 30% / 50% / 70% / 90%`) & Verification Scope",
        "",
        "| Arm | `10%` | `30%` | `50%` | `70%` | `90%` |",
        "|---|---:|---:|---:|---:|---:|",
    ])
    for an, s in sums.items():
        bd = s["passkey_by_depth"]
        lines.append(
            f"| `{an}` | `{bd['10'] * 100.0:.0f}%` | `{bd['30'] * 100.0:.0f}%` | `{bd['50'] * 100.0:.0f}%` | "
            f"`{bd['70'] * 100.0:.0f}%` | `{bd['90'] * 100.0:.0f}%` |"
        )
    lines.extend([
        "",
        "- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, exact `Had.16.3` / `128D` integer orthogonality, exact `2.0625 bpw` bit-packing arithmetic, `paired_outcomes.json` SHA-256, exact McNemar + `10,000`-perm `KG-1..KG-4` re-derivation, `STAGE1_REPORT.md` exact byte parity, and AST/text hygiene offline in pure stdlib; live GPU scores, KV SQNR, VRAM, teardown, and NVML telemetry are immutable live-GPU measurements.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Self-Tests (--cpu-selftest & --torch-selftest)
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    py_hyg = scan_python_ast_and_hygiene(Path(__file__).resolve())
    dir_hyg = scan_track_text_hygiene(tdir)
    alg = verify_exact_had163_and_bpw_algebra(int(prereg["kv_quant_config"]["d_seed_base"]))

    # Verify McNemar exact test on known analytical cases
    m1 = exact_mcnemar_one_sided_gt([1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    _require(abs(m1["p_one_sided"] - (1.0 / 1024.0)) < 1e-12, f"McNemar analytical check failed: {m1}")
    m0 = exact_mcnemar_one_sided_gt([1, 0, 1, 0], [1, 0, 1, 0])
    _require(m0["p_one_sided"] == 1.0, f"McNemar tie check failed: {m0}")

    # Verify paired sign-flip permutation determinism & signal separation
    p_a = paired_sign_flip_p([1.0] * 20, [0.0] * 20, seed=219999, n_perm=1000)
    p_b = paired_sign_flip_p([1.0] * 20, [0.0] * 20, seed=219999, n_perm=1000)
    _require(p_a == p_b and p_a["p_one_sided"] < 0.002, f"Perm check failed: {p_a}")

    out = {
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "exact_algebra": alg,
        "hygiene": {**py_hyg, **dir_hyg},
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    return 0


def run_torch_selftest() -> int:
    """Tiny mock 2-layer Qwen2 model verifying KV hooks quantize every layer's K/V and R5 fails."""
    import torch

    tdir = _track_dir()
    prereg, _ = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    dev = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    n_layers = 2
    n_q = 4
    n_kv = 2
    hdim = 128
    hidden = n_q * hdim
    interm = 256
    vocab = 128

    gen = torch.Generator(device="cpu").manual_seed(219333)
    w_emb = (0.1 * torch.randn((vocab, hidden), generator=gen)).to(device=dev, dtype=torch.bfloat16)
    final_nw = torch.ones((hidden,), device=dev, dtype=torch.bfloat16)
    layers: list[dict[str, Any]] = []
    for _ in range(n_layers):
        layers.append(
            {
                "in_nw": torch.ones((hidden,), device=dev, dtype=torch.bfloat16),
                "pa_nw": torch.ones((hidden,), device=dev, dtype=torch.bfloat16),
                "q_proj": (0.05 * torch.randn((n_q * hdim, hidden), generator=gen)).to(device=dev, dtype=torch.bfloat16),
                "q_bias": torch.zeros((n_q * hdim,), device=dev, dtype=torch.bfloat16),
                "k_proj": (0.05 * torch.randn((n_kv * hdim, hidden), generator=gen)).to(device=dev, dtype=torch.bfloat16),
                "k_bias": torch.zeros((n_kv * hdim,), device=dev, dtype=torch.bfloat16),
                "v_proj": (0.05 * torch.randn((n_kv * hdim, hidden), generator=gen)).to(device=dev, dtype=torch.bfloat16),
                "v_bias": torch.zeros((n_kv * hdim,), device=dev, dtype=torch.bfloat16),
                "o_proj": (0.05 * torch.randn((hidden, n_q * hdim), generator=gen)).to(device=dev, dtype=torch.bfloat16),
                "gate_proj": (0.05 * torch.randn((interm, hidden), generator=gen)).to(device=dev, dtype=torch.bfloat16),
                "up_proj": (0.05 * torch.randn((interm, hidden), generator=gen)).to(device=dev, dtype=torch.bfloat16),
                "down_proj": (0.05 * torch.randn((hidden, interm), generator=gen)).to(device=dev, dtype=torch.bfloat16),
            }
        )
    weights = {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": build_qwen2_rope_inv_freq(hdim).to(dev)}

    # 1. Build all BF16-phase specs & check orthogonality + R5 non-orthogonality
    specs = {
        an: build_arm_kv_spec(
            an, num_layers=n_layers, dev=dev,
            d_seed_base=int(qcfg["d_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
            lloyd_init=qcfg["lloyd_max_init"], opt_scale_iters=int(qcfg["opt_scale_iters"]),
        )
        for an in prereg["arms"]["bf16_phase"]
    }

    # 2. Verify full prefill vs incremental PackedKVCache equivalence & exact 33/256 byte ratio
    seq = torch.randint(0, vocab, (2, 24), generator=gen).to(dev)
    with torch.inference_mode():
        h_ref = forward_qwen2_hidden(seq, weights, specs["bf16_kv"], num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
        cache_bf16 = PackedKVCache(n_layers, specs["bf16_kv"])
        h_bp = forward_qwen2_hidden(seq[:, :16], weights, specs["bf16_kv"], pos_start=0, cache=cache_bf16, num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
        h_bsteps = [h_bp]
        for t in range(16, 24):
            h_bsteps.append(forward_qwen2_hidden(seq[:, t : t + 1], weights, specs["bf16_kv"], pos_start=t, cache=cache_bf16, num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim))
        bf16_inc_max_diff = float((h_ref.float() - torch.cat(h_bsteps, dim=1).float()).abs().max().item())
        _require(bf16_inc_max_diff < 0.08, f"BF16 prefill vs incremental cache drift too high: {bf16_inc_max_diff}")

        h_had_full = forward_qwen2_hidden(seq, weights, specs["had163_rht_2bit_kv"], num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
        _require(specs["had163_rht_2bit_kv"]["quant_calls"] == 2 * n_layers, "KV quantizer did not fire on every layer K & V")

        # Exact 0.0 bit-for-bit test of PackedKVCache vs cache-free prefill on identical [B, 16] input
        h_had_16_nocache = forward_qwen2_hidden(seq[:, :16], weights, specs["had163_rht_2bit_kv"], num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
        cache_had = PackedKVCache(n_layers, specs["had163_rht_2bit_kv"])
        h_p = forward_qwen2_hidden(seq[:, :16], weights, specs["had163_rht_2bit_kv"], pos_start=0, cache=cache_had, num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
        prefill_cache_parity = float((h_had_16_nocache.float() - h_p.float()).abs().max().item())
        _require(prefill_cache_parity == 0.0, f"Prefill PackedKVCache != cache-free prefill: {prefill_cache_parity}")

        # Exact 0.0 bit-for-bit test of PackedKVCache vs full roundtrip on identical K,V tensors
        k_syn = torch.randn((2, n_kv, 24, hdim), generator=gen).to(device=dev, dtype=torch.bfloat16)
        v_syn = torch.randn((2, n_kv, 24, hdim), generator=gen).to(device=dev, dtype=torch.bfloat16)
        k_rt_full = roundtrip_2bit_kv_layer(k_syn, specs["had163_rht_2bit_kv"], 0, "K")
        v_rt_full = roundtrip_2bit_kv_layer(v_syn, specs["had163_rht_2bit_kv"], 0, "V")
        cache_exact = PackedKVCache(n_layers, specs["had163_rht_2bit_kv"])
        cache_exact.append_and_get(0, k_syn[:, :, :16, :], v_syn[:, :, :16, :])
        k_rt_inc, v_rt_inc = None, None
        for t in range(16, 24):
            k_rt_inc, v_rt_inc = cache_exact.append_and_get(0, k_syn[:, :, t : t + 1, :], v_syn[:, :, t : t + 1, :])
        kv_pack_inc_max_diff = max(
            float((k_rt_full.float() - k_rt_inc.float()).abs().max().item()),
            float((v_rt_full.float() - v_rt_inc.float()).abs().max().item()),
        )
        _require(kv_pack_inc_max_diff == 0.0, f"PackedKVCache not bit-identical to full roundtrip: {kv_pack_inc_max_diff}")

        # End-to-end incremental decode appending tokens 16..23 one by one
        h_steps = [h_p]
        for t in range(16, 24):
            h_t = forward_qwen2_hidden(seq[:, t : t + 1], weights, specs["had163_rht_2bit_kv"], pos_start=t, cache=cache_had, num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
            h_steps.append(h_t)
        h_had_inc = torch.cat(h_steps, dim=1)
        inc_mean_diff = float((h_had_full.float() - h_had_inc.float()).abs().mean().item())
        _require(inc_mean_diff < 0.08, f"End-to-end incremental PackedKVCache mean drift too high: {inc_mean_diff}")

        # Exact byte ratio check: 33 / 256
        bf16_bytes = n_layers * 2 * 2 * n_kv * 24 * hdim * 2
        packed_bytes = cache_had.memory_bytes()
        _require(packed_bytes * 256 == bf16_bytes * 33, f"Byte packing ratio mismatch: {packed_bytes} vs {bf16_bytes}")

        # 3. Verify R5 decoy severely degrades KV SQNR & hidden state fidelity vs had163_rht
        h_r5 = forward_qwen2_hidden(seq, weights, specs["r5_decoy_2bit_kv"], num_attn_heads=n_q, num_kv_heads=n_kv, head_dim=hdim)
        _require(specs["r5_decoy_2bit_kv"]["quant_calls"] == 2 * n_layers, "R5 quantizer did not fire on every layer K & V")
        err_had = float((h_ref.float() - h_had_full.float()).pow(2).mean().item())
        err_r5 = float((h_ref.float() - h_r5.float()).pow(2).mean().item())
        _require(err_r5 > 2.5 * err_had, f"R5 decoy did not significantly degrade output vs had163: err_r5={err_r5}, err_had={err_had}")

        # Direct KV tensor SQNR check on synthetic Gaussian + Walsh-128 trap
        x_g = torch.randn((256, 128), generator=gen).to(device=dev, dtype=torch.bfloat16)
        x_g_had = roundtrip_2bit_kv_layer(x_g, specs["had163_rht_2bit_kv"], 0, "K")
        x_g_r5 = roundtrip_2bit_kv_layer(x_g, specs["r5_decoy_2bit_kv"], 0, "K")
        sqnr_had = 10.0 * math.log10(float(x_g.double().pow(2).sum().item()) / float((x_g.double() - x_g_had.double()).pow(2).sum().item()))
        sqnr_r5 = 10.0 * math.log10(float(x_g.double().pow(2).sum().item()) / float((x_g.double() - x_g_r5.double()).pow(2).sum().item()))
        _require(sqnr_had > 8.5 and sqnr_r5 < 0.0, f"Gaussian SQNR check failed: had={sqnr_had:.2f} dB, r5={sqnr_r5:.2f} dB")

        h128_f64, _, _, _, _ = _build_base_hadamard_tensors_f64()
        x_w = (0.05 * torch.randn((128, 128), generator=gen, dtype=torch.float64) + 10.0 * h128_f64).to(device=dev, dtype=torch.bfloat16)
        xw_had = roundtrip_2bit_kv_layer(x_w, specs["had163_rht_2bit_kv"], 0, "K")
        xw_sylv = roundtrip_2bit_kv_layer(x_w, specs["sylvester_h128_2bit_kv"], 0, "K")
        sqnr_w_had = 10.0 * math.log10(float(x_w.double().pow(2).sum().item()) / float((x_w.double() - xw_had.double()).pow(2).sum().item()))
        sqnr_w_sylv = 10.0 * math.log10(float(x_w.double().pow(2).sum().item()) / float((x_w.double() - xw_sylv.double()).pow(2).sum().item()))
        _require(sqnr_w_had - sqnr_w_sylv > 10.0, f"Walsh stress selftest failed: had={sqnr_w_had:.2f} vs sylv={sqnr_w_sylv:.2f}")

    # Clean teardown check
    del specs, cache_bf16, cache_exact, cache_had, seq, h_ref, h_bp, h_bsteps, h_had_full, h_had_16_nocache, h_had_inc, h_r5, h_steps, h_p, h_t
    del k_syn, v_syn, k_rt_full, v_rt_full, k_rt_inc, v_rt_inc, x_g, x_g_had, x_g_r5, x_w, xw_had, xw_sylv
    del w_emb, final_nw, layers
    alloc_after = release_model_weights(weights, dev)
    _require(alloc_after == 0, f"Torch selftest leaked GPU VRAM: {alloc_after} B")

    print(
        json.dumps(
            {
                "status": "TORCH_SELFTEST_PASS",
                "device": str(dev),
                "bf16_inc_max_diff": bf16_inc_max_diff,
                "prefill_cache_parity": prefill_cache_parity,
                "kv_pack_inc_max_diff": kv_pack_inc_max_diff,
                "inc_mean_diff": inc_mean_diff,
                "packed_bytes": packed_bytes,
                "bf16_bytes": bf16_bytes,
                "gaussian_sqnr_had163_db": round(sqnr_had, 3),
                "gaussian_sqnr_r5_db": round(sqnr_r5, 3),
                "walsh128_sqnr_had163_db": round(sqnr_w_had, 3),
                "walsh128_sqnr_sylv_h128_db": round(sqnr_w_sylv, 3),
                "err_had": err_had,
                "err_r5": err_r5,
                "cuda_alloc_after_bytes": alloc_after,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


# ---------------------------------------------------------------------------
# Live 1-Pass Guarded GPU Execution (--run-live-gpu)
# ---------------------------------------------------------------------------

def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA GPU required for --run-live-gpu")
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    scan_python_ast_and_hygiene(Path(__file__).resolve())
    verify_exact_had163_and_bpw_algebra(int(prereg["kv_quant_config"]["d_seed_base"]))

    dev = torch.device("cuda:0")
    torch.cuda.init()
    torch.cuda.set_device(dev)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    tmp_init = torch.empty((1,), device=dev)
    del tmp_init
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(dev)

    snap_dir = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap_dir), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)

    # Load all benchmarks offline (strict cal/eval separation)
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    wt_root = _wt2_snapshot_dir() / "wikitext-2-raw-v1"
    wt_cal_seqs = load_wt2_sequences(
        wt_root / "validation-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["val_parquet_bytes"]),
        expected_sha256=str(wt_cfg["val_parquet_sha256"]),
        tok=tok,
        num_seqs=int(wt_cfg["cal_seqs"]),
        seq_len=int(wt_cfg["cal_seq_len"]),
        seed=int(wt_cfg["cal_seed"]),
    )
    wt_eval_seqs = load_wt2_sequences(
        wt_root / "test-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["test_parquet_bytes"]),
        expected_sha256=str(wt_cfg["test_parquet_sha256"]),
        tok=tok,
        num_seqs=int(wt_cfg["eval_seqs"]),
        seq_len=int(wt_cfg["eval_seq_len"]),
        seed=int(wt_cfg["eval_seed"]),
    )
    wt_sqnr_seqs = wt_eval_seqs[: int(wt_cfg["sqnr_eval_seqs"])]
    passkey_items = build_passkey_niah_items(prereg, tok)
    arc_tasks = load_arc_challenge_eval(prereg, tok)

    qcfg = prereg["kv_quant_config"]
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    total_tokens = 0
    arm_outcomes: dict[str, Any] = {}
    t_run0 = time.monotonic()

    nvml_mon = NvmlEnergyMonitor(device_index=0, sample_hz=100.0)
    with nvml_mon:
        # ------------------------------------------------------------------
        # PHASE 1: BF16 Qwen2.5-1.5B-Instruct (6 arms)
        # ------------------------------------------------------------------
        print("[S219] Phase 1: Loading BF16 Qwen2.5-1.5B-Instruct...", flush=True)
        bf16_weights = load_all_bf16_weights(snap_dir / "model.safetensors", dev, prereg)
        bf16_arm_names = list(prereg["arms"]["bf16_phase"])
        bf16_specs = [
            build_arm_kv_spec(
                an,
                num_layers=QWEN2_NUM_LAYERS,
                dev=dev,
                d_seed_base=int(qcfg["d_seed_base"]),
                r5_seed=int(qcfg["r5_seed"]),
                lloyd_init=qcfg["lloyd_max_init"],
                opt_scale_iters=int(qcfg["opt_scale_iters"]),
            )
            for an in bf16_arm_names
        ]

        print("[S219] Phase 1: Calibrating 2-bit Lloyd-Max centroids strictly on WT2_cal...", flush=True)
        cal_centroids_bf16 = calibrate_arm_centroids_from_wt2_cal(
            bf16_weights, wt_cal_seqs, bf16_specs, dev, lloyd_iters=int(qcfg["lloyd_max_iters"])
        )
        total_tokens += sum(len(s) for s in wt_cal_seqs)

        print("[S219] Phase 1: Measuring 28-layer real KV SQNR & Walsh-coherent stress probe...", flush=True)
        sqnr_walsh_bf16 = eval_real_kv_sqnr_and_walsh_stress(
            bf16_weights,
            wt_sqnr_seqs,
            bf16_specs,
            dev,
            walsh_n=int(qcfg["walsh_stress_n"]),
            walsh_seed=int(qcfg["walsh_stress_seed"]),
            real_walsh_alpha=float(qcfg["walsh_stress_real_alpha"]),
        )
        total_tokens += int(sqnr_walsh_bf16["tokens_processed"])

        for spec in bf16_specs:
            an = str(spec["arm_name"])
            spec["quant_calls"] = 0
            t_a0 = time.monotonic()
            wt_res = eval_wt2_long_context(bf16_weights, wt_eval_seqs, spec, dev)
            pk_res = eval_passkey_niah_live_cache(
                bf16_weights, passkey_items, spec, tok, dev,
                max_new_tokens=int(pk_cfg["max_new_tokens"]),
                passkey_digits=int(pk_cfg["passkey_digits"]),
            )
            arc_res = eval_arc_challenge_kv(bf16_weights, arc_tasks, spec, dev)
            total_tokens += int(wt_res["tokens_processed"]) + int(pk_res["tokens_processed"]) + int(arc_res["tokens_processed"])
            if spec["mode"] == "kv_2bit":
                _require(int(spec["quant_calls"]) > 0, f"Zero quantizer calls for 2-bit arm {an}")
            arm_outcomes[an] = {
                **wt_res,
                **pk_res,
                **arc_res,
                "quant_calls": int(spec["quant_calls"]),
                "elapsed_s": time.monotonic() - t_a0,
            }
            print(
                f"[S219] {an:24s} | WT2={wt_res['wt2_ppl']:7.3f} | Passkey={pk_res['passkey_acc']*100:5.1f}% "
                f"| ARC={arc_res['arc_acc_norm']*100:5.2f}% (L_ans={arc_res['arc_L_ans']:.3f}) | {arm_outcomes[an]['elapsed_s']:.1f}s",
                flush=True,
            )

        torch.cuda.synchronize(dev)
        phase1_peak_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1 << 30)
        del spec
        bf16_specs.clear()
        del bf16_specs
        alloc_after_p1 = release_model_weights(bf16_weights, dev)
        _require(alloc_after_p1 == 0, f"Phase 1 BF16 teardown leaked VRAM: {alloc_after_p1} B")
        print(f"[S219] Phase 1 teardown complete: peak={phase1_peak_gib:.3f} GiB, alloc_after={alloc_after_p1} B", flush=True)

        # ------------------------------------------------------------------
        # PHASE 2: SiliQwen 2.0 (3 arms: BF16 KV, Unrotated 2-bit KV, Had.16.3 2-bit KV)
        # ------------------------------------------------------------------
        torch.cuda.reset_peak_memory_stats(dev)
        print("[S219] Phase 2: Loading SiliQwen 2.0 (.slqw v2 exact dequant)...", flush=True)
        slqw_weights = load_all_slqw_weights(_siliqwen2_slqw_path(), dev, prereg)
        slqw_arm_names = list(prereg["arms"]["slqw_phase"])
        slqw_specs = [
            build_arm_kv_spec(
                an,
                num_layers=QWEN2_NUM_LAYERS,
                dev=dev,
                d_seed_base=int(qcfg["d_seed_base"]),
                r5_seed=int(qcfg["r5_seed"]),
                lloyd_init=qcfg["lloyd_max_init"],
                opt_scale_iters=int(qcfg["opt_scale_iters"]),
            )
            for an in slqw_arm_names
        ]

        print("[S219] Phase 2: Calibrating SiliQwen 2.0 2-bit KV centroids strictly on WT2_cal...", flush=True)
        cal_centroids_slqw = calibrate_arm_centroids_from_wt2_cal(
            slqw_weights, wt_cal_seqs, slqw_specs, dev, lloyd_iters=int(qcfg["lloyd_max_iters"])
        )
        total_tokens += sum(len(s) for s in wt_cal_seqs)

        sqnr_walsh_slqw = eval_real_kv_sqnr_and_walsh_stress(
            slqw_weights,
            wt_sqnr_seqs,
            slqw_specs,
            dev,
            walsh_n=int(qcfg["walsh_stress_n"]),
            walsh_seed=int(qcfg["walsh_stress_seed"]),
            real_walsh_alpha=float(qcfg["walsh_stress_real_alpha"]),
        )
        total_tokens += int(sqnr_walsh_slqw["tokens_processed"])

        for spec in slqw_specs:
            an = str(spec["arm_name"])
            spec["quant_calls"] = 0
            t_a0 = time.monotonic()
            wt_res = eval_wt2_long_context(slqw_weights, wt_eval_seqs, spec, dev)
            pk_res = eval_passkey_niah_live_cache(
                slqw_weights, passkey_items, spec, tok, dev,
                max_new_tokens=int(pk_cfg["max_new_tokens"]),
                passkey_digits=int(pk_cfg["passkey_digits"]),
            )
            arc_res = eval_arc_challenge_kv(slqw_weights, arc_tasks, spec, dev)
            total_tokens += int(wt_res["tokens_processed"]) + int(pk_res["tokens_processed"]) + int(arc_res["tokens_processed"])
            if spec["mode"] == "kv_2bit":
                _require(int(spec["quant_calls"]) > 0, f"Zero quantizer calls for SiliQwen 2-bit arm {an}")
            arm_outcomes[an] = {
                **wt_res,
                **pk_res,
                **arc_res,
                "quant_calls": int(spec["quant_calls"]),
                "elapsed_s": time.monotonic() - t_a0,
            }
            print(
                f"[S219] {an:24s} | WT2={wt_res['wt2_ppl']:7.3f} | Passkey={pk_res['passkey_acc']*100:5.1f}% "
                f"| ARC={arc_res['arc_acc_norm']*100:5.2f}% (L_ans={arc_res['arc_L_ans']:.3f}) | {arm_outcomes[an]['elapsed_s']:.1f}s",
                flush=True,
            )

        torch.cuda.synchronize(dev)
        phase2_peak_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1 << 30)
        del spec
        slqw_specs.clear()
        del slqw_specs
        alloc_after_final = release_model_weights(slqw_weights, dev)
        _require(alloc_after_final == 0, f"Phase 2 SiliQwen teardown leaked VRAM: {alloc_after_final} B")
        print(f"[S219] Phase 2 teardown complete: peak={phase2_peak_gib:.3f} GiB, alloc_after={alloc_after_final} B", flush=True)

    # Strictly AFTER nvml_mon.__exit__!
    nvml_summary = nvml_mon.summary(total_tokens)
    overall_peak_gib = max(phase1_peak_gib, phase2_peak_gib)

    outcomes_obj = {
        "schema": "aletheia.outcomes.w26.s219_kv2bit_had16_rht.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "arms": arm_outcomes,
        "sqnr_and_walsh_bf16": sqnr_walsh_bf16,
        "sqnr_and_walsh_slqw": sqnr_walsh_slqw,
        "calibration_centroids_bf16": cal_centroids_bf16,
        "calibration_centroids_slqw": cal_centroids_slqw,
        "runtime_stats": {
            "wall_time_s": time.monotonic() - t_run0,
            "total_tokens": int(total_tokens),
            "backprop_bytes": 0,
            "phase1_bf16_peak_vram_gib": phase1_peak_gib,
            "phase2_slqw_peak_vram_gib": phase2_peak_gib,
            "overall_peak_vram_gib": overall_peak_gib,
            "cuda_alloc_after_phase1_bytes": int(alloc_after_p1),
            "cuda_alloc_after_bytes": int(alloc_after_final),
        },
        "nvml_telemetry": nvml_summary,
    }

    outcomes_path = tdir / OUTCOMES_FILENAME
    write_json_atomic(outcomes_path, outcomes_obj)
    outcomes_sha = _file_sha256(outcomes_path)

    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes_obj, outcomes_sha, tdir)
    report_md = render_stage1_report(verdict)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_md)

    print(
        f"[S219] DONE | decision={verdict['decision']} | overall_pass={verdict['overall_pass']} "
        f"| KG1..4={verdict['kill_gates']['KG-1']['pass']}/{verdict['kill_gates']['KG-2']['pass']}/"
        f"{verdict['kill_gates']['KG-3']['pass']}/{verdict['kill_gates']['KG-4']['pass']} "
        f"| peak={overall_peak_gib:.3f} GiB | NVML={nvml_summary['nvml_avg_power_w']:.2f}W",
        flush=True,
    )
    return 0


# ---------------------------------------------------------------------------
# Pure-Stdlib Deterministic Verification (--check)
# ---------------------------------------------------------------------------

def run_offline_check() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    outcomes_path = tdir / OUTCOMES_FILENAME
    verdict_path = tdir / VERDICT_FILENAME
    report_path = tdir / REPORT_FILENAME

    outcomes = read_json_strict(outcomes_path)
    outcomes_sha = _file_sha256(outcomes_path)
    _require(str(outcomes.get("prereg_sha256")) == prereg_sha, "paired_outcomes prereg_sha256 mismatch")

    recomputed_verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, tdir)
    on_disk_verdict = read_json_strict(verdict_path)
    _require(_strict_json_eq(recomputed_verdict, on_disk_verdict), "STAGE1_VERDICT.json mismatch vs deterministic re-derivation")

    recomputed_bytes = canonical_json_bytes(recomputed_verdict)
    disk_bytes = _read_regular_bytes_nofollow(verdict_path)
    _require(recomputed_bytes == disk_bytes, "STAGE1_VERDICT.json non-canonical byte mismatch")

    recomputed_report = render_stage1_report(recomputed_verdict).encode("utf-8")
    disk_report = _read_regular_bytes_nofollow(report_path)
    _require(recomputed_report == disk_report, "STAGE1_REPORT.md byte parity mismatch")

    print(
        json.dumps(
            {
                "status": "CHECK_PASS",
                "track": TRACK_NAME,
                "decision": recomputed_verdict["decision"],
                "overall_pass": recomputed_verdict["overall_pass"],
                "prereg_sha256": prereg_sha,
                "outcomes_sha256": outcomes_sha,
                "verdict_sha256": _sha256_bytes(disk_bytes),
                "report_sha256": _sha256_bytes(disk_report),
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S219: 2.0625 bpw Sloane Had.16.3 * D * H_16 KV-Cache")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--cpu-selftest", action="store_true", help="Pure-stdlib algebra, bit-packing, stats & AST self-test")
    mode.add_argument("--torch-selftest", action="store_true", help="Mock 2-layer PyTorch KV quantizer & R5 decoy self-test")
    mode.add_argument("--run-live-gpu", action="store_true", help="Run full guarded 1-pass live GPU evaluation")
    mode.add_argument("--check", action="store_true", help="Pure-stdlib deterministic re-derivation & byte-parity check")
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return run_offline_check()
    raise GateFailureError("Unreachable mode")


if __name__ == "__main__":
    raise SystemExit(main())
