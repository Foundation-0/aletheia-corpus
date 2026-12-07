#!/usr/bin/env python3
"""Track S193 (EXP-Q90): Gemma-4-E4B-it 8B Flagship Scaling + SOP-22 U-1 Probe.

Implements:
- Disjoint equal-length WikiText-2 and GSM8K calibration / held-out eval loaders
  with strict explicit bos_token_id=2 enforcement and SHA-256 provenance checks.
- Pure-Q (Fraction) Block-H4 and Sloane Had.16.3 orthogonality and [16, 11, 4]
  Hamming(72, 64) SECDED distance verification.
- Vectorized g=32 4.500 bpw quantization across three matched arms:
    Arm A: Contig_BH4 (Block-H4 RTN)
    Arm B: Sloane_Had163 (Sloane Had.16.3 RTN)
    Arm C: Sloane_Had163_ActGram_EF (U-1: Sloane Had.16.3 + Zero-Perm ActGram-EF)
- Streaming safetensors (safe_open + row-chunk get_slice) Stage A evaluator and
  .slgb v3 disk-streaming packer, followed by Stage B bare-metal sm_86 execution
  via s193_e4b_bench_sm86 (CUDA Graph B=1/B=16, 128K arena, 100 Hz NVML, parity).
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
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any
import zlib

# Pinned HF snapshot, dataset SHA-256 digests, and locked PREREG SHA-256.
MODEL_REPO_ID = "google/gemma-4-E4B-it"
MODEL_SNAPSHOT_REV = "4ecc2ba63bcac23ba4a767fc87025b1450f84c9c"
SAFETENSORS_FILE_BYTES = 15992595884
SAFETENSORS_HEADER_SHA256 = (
    "3d3bfac0fbdf7bd65981df4033efb7690240a8fe6f92eb2f3e3846b289a6f994"
)

WT2_VAL_SHA256 = "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
WT2_TEST_SHA256 = "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91"
GSM8K_TRAIN_SHA256 = "ea82612ea9582142387730c793eb67d3b12849002bc0b7fa6f8efafa7351419d"
GSM8K_TEST_SHA256 = "ee7b8da9e381df27b9e3f7758a159ab2bdaa4dbaa910546cbbc47e0cb44e4f59"

PREREG_FILENAME = "PREREG_W22_S193_GEMMA4_E4B.json"
PINNED_PREREG_SHA256 = "42cec2b972d57a18305b9deb6a91b7bff676fa1237bdf3c901aefdea93e490a7"

# Architectural constants matching google/gemma-4-E4B-it and s193_e4b_arena.hpp.
GEMMA4_BOS_TOKEN_ID = 2
GEMMA4_EOS_TOKEN_ID = 1
GEMMA4_PAD_TOKEN_ID = 0
GEMMA4_VOCAB_SIZE = 262144
GEMMA4_HIDDEN_SIZE = 2560
GEMMA4_INTERM_SIZE = 10240
GEMMA4_NUM_LAYERS = 42
GEMMA4_NUM_KV_LAYERS = 24
GEMMA4_FIRST_SHARED_LAYER = 24
GEMMA4_KV_STORE_SLIDING = 22
GEMMA4_KV_STORE_FULL = 23
GEMMA4_NUM_ATTN_HEADS = 8
GEMMA4_NUM_KV_HEADS = 2
GEMMA4_SLIDING_HEAD_DIM = 256
GEMMA4_GLOBAL_HEAD_DIM = 512
GEMMA4_SLIDING_WINDOW = 512
GEMMA4_PLE_DIM = 256
GEMMA4_FINAL_SOFTCAP = 30.0
GEMMA4_RMS_NORM_EPS = 1e-6

SLGB_MAGIC = 0x534C4734
SLGB_VERSION_V3 = 3
LIVE_LINEAR_COUNT = 343
LIVE_LINEAR_PARAMS = 3972792320
NORM_SCALAR_PARAMS_FP32 = 560170
WIRE_BYTES_G32_45BPW = 2234695680
LM_HEAD_SHADOW_G32_BYTES = 377487360
MAX_128K_VRAM_MIB = 5939.2
B1_TARGET_TOKS = 75.0
SQNR_MIN_GAIN_DB = 0.25

U4_LOOP_START = 32
U4_LOOP_END = 40

# Exact Sloane Had.16.3 matrix (16 rows x 16 cols of +/- 1/4).
HAD_16_3_STR = (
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

SECDED72_MASK_LO = (
    0x56AAAD5B,
    0x9B33366D,
    0xE3C3C78E,
    0x03FC07F0,
    0x03FFF800,
    0xFC000000,
    0x00000000,
)
SECDED72_MASK_HI = (
    0xAB555555,
    0xCD999999,
    0xF1E1E1E1,
    0x01FE01FE,
    0x01FFFE00,
    0x01FFFFFF,
    0xFE000000,
)

# Disjoint equal-length split sizes.
WT2_NUM_SEQS = 48
WT2_SEQ_LEN = 256
GSM8K_NUM_SEQS = 64
GSM8K_SEQ_LEN = 256

ARM_CONTIG_BH4 = "arm_a_contig_bh4"
ARM_SLOANE_HAD163 = "arm_b_sloane_had163"
ARM_U1_ACTGRAM_EF = "arm_c_u1_sloane_had163_actgram_ef"
ALL_ARMS = (ARM_CONTIG_BH4, ARM_SLOANE_HAD163, ARM_U1_ACTGRAM_EF)


class BosContractError(RuntimeError):
    """Raised when explicit bos_token_id=2 contract is violated."""


class HygieneError(RuntimeError):
    """Raised on AST, symlink, strict-JSON, or path-leak hygiene violations."""


class GateFailureError(RuntimeError):
    """Raised when a preregistered invariant or integrity gate fails."""


def _require(cond: bool, msg: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(msg)


def track_dir() -> Path:
    """Return canonical resolved track directory without touching symlinks."""
    return Path(__file__).resolve().parent


def slgb_release_dir() -> Path:
    """Return external HF release directory outside the git expedition tree."""
    return Path.home() / "hf-releases" / "siligemma-4-e4b-stage1"


def cuda_build_dir() -> Path:
    """Return external XDG cache directory holding compiled sm_86 binaries."""
    xdg = os.environ.get("XDG_CACHE_HOME")
    base = Path(xdg) if xdg else (Path.home() / ".cache")
    return base / "siligemma_e4b_build"


def hf_model_snapshot_dir() -> Path:
    """Return local cached snapshot directory for google/gemma-4-E4B-it."""
    hub_root = Path(os.environ.get("HF_HUB_CACHE", str(Path.home() / ".cache" / "huggingface" / "hub")))
    return hub_root / f"models--{MODEL_REPO_ID.replace('/', '--')}" / "snapshots" / MODEL_SNAPSHOT_REV


def hf_dataset_parquet_path(dataset_key: str, filename_hint: str, expected_sha: str) -> Path:
    """Resolve and SHA-verify dataset parquet from HF datasets hub cache."""
    hub_root = Path(os.environ.get("HF_HUB_CACHE", str(Path.home() / ".cache" / "huggingface" / "hub")))
    ds_root = hub_root / dataset_key / "snapshots"
    _require(ds_root.is_dir(), f"Missing dataset cache directory: {ds_root}", GateFailureError)
    matches = sorted(ds_root.rglob(filename_hint))
    _require(bool(matches), f"No parquet matching {filename_hint} under {ds_root}", GateFailureError)
    for cand in matches:
        actual = file_sha256(cand)
        if actual == expected_sha:
            return cand.resolve()
    raise GateFailureError(f"SHA256 mismatch for {dataset_key}/{filename_hint}; expected {expected_sha}")


def reject_symlinks_and_resolve(path: Path, allowed_root: Path | None = None) -> Path:
    """Reject symlink components on path itself and verify allowed root."""
    if path.is_symlink():
        raise HygieneError(f"Symlink rejected: {path}")
    for anc in path.parents:
        if anc == Path(anc.anchor):
            break
        if anc.exists() and anc.is_symlink():
            raise HygieneError(f"Symlink ancestor rejected: {anc}")
    resolved = path.resolve(strict=False)
    if allowed_root is not None:
        root_res = allowed_root.resolve()
        if resolved != root_res and root_res not in resolved.parents:
            raise HygieneError(f"Path outside allowed root {root_res}: {resolved}")
    return resolved


def open_regular_nofollow(path: Path, flags: int) -> int:
    """Open path with O_NOFOLLOW + O_CLOEXEC and verify regular file."""
    o_flags = flags | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    return os.open(str(path), o_flags, 0o644)


def file_sha256(path: Path) -> str:
    """Stream SHA-256 digest of a file using fixed 4 MiB chunks."""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            buf = f.read(4 * 1024 * 1024)
            if not buf:
                break
            h.update(buf)
    return h.hexdigest()


def safetensors_header_sha256(sf_path: Path) -> tuple[int, int, str, dict[str, Any]]:
    """Read only the 8-byte length prefix and JSON header from safetensors file."""
    size_bytes = sf_path.stat().st_size
    with open(sf_path, "rb") as f:
        hlen = struct.unpack("<Q", f.read(8))[0]
        hbytes = f.read(hlen)
    hsha = hashlib.sha256(hbytes).hexdigest()
    header = json.loads(hbytes.decode("utf-8"))
    return size_bytes, hlen, hsha, header


def read_json_strict(path: Path) -> Any:
    """Parse JSON rejecting NaN/Infinity constants and symlinks."""
    safe = reject_symlinks_and_resolve(path)
    _require(safe.is_file(), f"Missing JSON file: {safe}", GateFailureError)
    fd = open_regular_nofollow(safe, os.O_RDONLY)
    try:
        with os.fdopen(fd, "r", encoding="utf-8") as f:
            txt = f.read()
    except Exception:
        raise

    def _reject_nonfinite(tok: str) -> Any:
        raise HygieneError(f"Non-finite JSON constant rejected in {safe.name}: {tok}")

    return json.loads(txt, parse_constant=_reject_nonfinite)


def _sanitized_json_clone(obj: Any) -> Any:
    if isinstance(obj, float):
        _require(math.isfinite(obj), f"Non-finite float in JSON output: {obj}", HygieneError)
        return obj
    if isinstance(obj, dict):
        return {str(k): _sanitized_json_clone(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_sanitized_json_clone(v) for v in obj]
    return obj


def write_text_atomic(path: Path, text: str) -> None:
    """Atomically write UTF-8 text rejecting symlinks, CRLF, and leaks."""
    safe = reject_symlinks_and_resolve(path)
    _require("\r" not in text, f"CRLF forbidden in {safe.name}", HygieneError)
    safe.parent.mkdir(parents=True, exist_ok=True)
    tmp = safe.with_name(f".{safe.name}.{os.getpid()}.tmp")
    if tmp.is_symlink():
        raise HygieneError(f"Temp path is symlink: {tmp}")
    fd = open_regular_nofollow(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, safe)
    except Exception:
        if tmp.exists():
            tmp.unlink()
        raise


def write_json_atomic(path: Path, payload: dict[str, Any]) -> None:
    """Atomically write strict finite JSON with trailing newline."""
    clean = _sanitized_json_clone(payload)
    body = json.dumps(clean, indent=2, sort_keys=False, allow_nan=False) + "\n"
    write_text_atomic(path, body)


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    """Verify zero bare assert, zero duplicate def names, zero path leaks, and clean AST."""
    with open(py_path, "r", encoding="utf-8", newline="") as fh:
        txt = fh.read()
    _require("\r" not in txt, f"CRLF detected in {py_path.name}", HygieneError)
    home_pat = re.compile(r"/" + r"(?:home|tmp)/[A-Za-z0-9._-]+")
    leaks = home_pat.findall(txt)
    _require(not leaks, f"Hardcoded host/tmp path literal in {py_path.name}: {leaks[:3]}", HygieneError)

    tree = ast.parse(txt, filename=str(py_path))
    bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    seen_defs: dict[tuple[tuple[str, ...], str], int] = {}
    dup_defs: list[tuple[str, int, int]] = []

    def _visit_ast_scope(parent: ast.AST, scope: tuple[str, ...]) -> None:
        for child in ast.iter_child_nodes(parent):
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                key = (scope, child.name)
                if key in seen_defs:
                    dup_defs.append((".".join(scope + (child.name,)), seen_defs[key], child.lineno))
                else:
                    seen_defs[key] = child.lineno
                _visit_ast_scope(child, scope + (child.name,))
            elif isinstance(child, ast.ClassDef):
                _visit_ast_scope(child, scope + (child.name,))
            else:
                _visit_ast_scope(child, scope)

    _visit_ast_scope(tree, ())
    _require(not bare_asserts, f"Bare assert lines in {py_path.name}: {bare_asserts}", HygieneError)
    _require(not dup_defs, f"AST_DUP_DEF in {py_path.name}: {dup_defs}", HygieneError)
    return {"file": py_path.name, "defs": len(seen_defs), "bare_asserts": 0, "dup_defs": 0, "leaks": 0}


def had163_matrix_q() -> list[list[Fraction]]:
    """Return exact 16x16 Sloane Had.16.3 matrix over Q (entries +/- 1/4)."""
    q_quarter = Fraction(1, 4)
    mat: list[list[Fraction]] = []
    for row in HAD_16_3_STR:
        _require(len(row) == 16, "Invalid Had.16.3 row length", GateFailureError)
        mat.append([q_quarter if ch == "+" else -q_quarter for ch in row])
    return mat


def block_h4_matrix_q() -> list[list[Fraction]]:
    """Return exact 4x4 normalized Hadamard matrix over Q (entries +/- 1/2)."""
    half = Fraction(1, 2)
    return [
        [half, half, half, half],
        [half, -half, half, -half],
        [half, half, -half, -half],
        [half, -half, -half, half],
    ]


def verify_orthogonal_q(mat: list[list[Fraction]], label: str) -> None:
    """Exact pure-Q verification that mat @ mat^T == I and mat^T @ mat == I."""
    n = len(mat)
    for r in range(n):
        for c in range(n):
            dot_rr = sum(mat[r][k] * mat[c][k] for k in range(n))
            dot_cc = sum(mat[k][r] * mat[k][c] for k in range(n))
            exp = Fraction(1) if r == c else Fraction(0)
            _require(dot_rr == exp and dot_cc == exp, f"{label} non-orthogonal at ({r},{c})", GateFailureError)


def secded72_encode_u64(w64: int) -> int:
    """Compute Hamming(72, 64) SECDED parity byte matching s193_e4b_arena.hpp."""
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    p7 = 0
    for k in range(7):
        pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
        p7 |= pk << k
    pall = (w0.bit_count() + w1.bit_count() + p7.bit_count()) & 1
    return p7 | (pall << 7)


def secded72_decode_heal_u64(w64: int, ecc8: int) -> tuple[int, int]:
    """Return (healed_w64, status) with status: 0=clean, 1=SEC healed, 2=DED."""
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    syn = ecc8 & 0x7F
    for k in range(7):
        pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
        syn ^= pk << k
    perr = (w0.bit_count() + w1.bit_count() + (ecc8 & 0xFF).bit_count()) & 1
    if syn == 0 and perr == 0:
        return w64, 0
    if perr == 1:
        if syn == 0 or (syn & (syn - 1)) == 0:
            return w64, 1
        if syn > 71:
            return w64, 2
        p2_le = syn.bit_length()
        bit = syn - 1 - p2_le
        return w64 ^ (1 << bit), 1
    return w64, 2


def verify_ext_hamming_16_11_4_distance() -> int:
    """Verify Extended Hamming [16, 11, 4] minimum nonzero weight over all 2048 codewords."""
    min_w = 17
    for msg in range(1, 1 << 11):
        vec = [(msg >> i) & 1 for i in range(11)]
        cw = [0] * 16
        m_idx = 0
        for pos in range(1, 16):
            if (pos & (pos - 1)) != 0:
                cw[pos] = vec[m_idx]
                m_idx += 1
        for p in (1, 2, 4, 8):
            cw[p] = sum(cw[j] for j in range(1, 16) if (j & p) != 0) & 1
        cw[0] = sum(cw[1:16]) & 1
        w = sum(cw)
        if w < min_w:
            min_w = w
    _require(min_w == 4, f"Expected [16, 11, 4] distance 4, got {min_w}", GateFailureError)
    return min_w


def read_rss_mib() -> float:
    """Read current Linux process VmRSS from /proc/self/status in MiB."""
    with open("/proc/self/status", "r", encoding="utf-8") as f:
        for line in f:
            if line.startswith("VmRSS:"):
                kb = float(line.split()[1])
                return kb / 1024.0
    return 0.0


def verify_bos_sequences(seqs: list[list[int]], label: str) -> None:
    """Enforce explicit bos_token_id=2 as token index 0 on every sequence."""
    _require(bool(seqs), f"{label}: sequence list cannot be empty", BosContractError)
    for idx, seq in enumerate(seqs):
        _require(len(seq) >= 2, f"{label}[{idx}] too short ({len(seq)})", BosContractError)
        _require(
            seq[0] == GEMMA4_BOS_TOKEN_ID,
            f"{label}[{idx}] missing bos_token_id={GEMMA4_BOS_TOKEN_ID}; got {seq[0]}",
            BosContractError,
        )


def build_disjoint_wt2_splits(tok: Any) -> dict[str, Any]:
    """Build strictly disjoint equal-length WikiText-2 cal (val) and eval (test) chunks."""
    import pyarrow.parquet as pq

    val_p = hf_dataset_parquet_path("datasets--Salesforce--wikitext", "validation-*.parquet", WT2_VAL_SHA256)
    test_p = hf_dataset_parquet_path("datasets--Salesforce--wikitext", "test-*.parquet", WT2_TEST_SHA256)

    def _chunk_text(parquet_path: Path) -> list[list[int]]:
        tbl = pq.read_table(parquet_path, columns=["text"])
        lines = [t for t in tbl["text"].to_pylist() if isinstance(t, str) and t.strip()]
        ids = tok.encode("\n".join(lines), add_special_tokens=False)
        body_len = WT2_SEQ_LEN - 1
        need = WT2_NUM_SEQS * body_len
        _require(len(ids) >= need, f"{parquet_path.name} too short: {len(ids)} < {need}", GateFailureError)
        chunks = [
            [GEMMA4_BOS_TOKEN_ID] + [int(x) for x in ids[i * body_len : (i + 1) * body_len]]
            for i in range(WT2_NUM_SEQS)
        ]
        verify_bos_sequences(chunks, parquet_path.stem)
        return chunks

    cal_seqs = _chunk_text(val_p)
    eval_seqs = _chunk_text(test_p)
    _require(len(cal_seqs) == len(eval_seqs) == WT2_NUM_SEQS, "WT2 split length mismatch", GateFailureError)
    return {
        "cal_seqs": cal_seqs,
        "eval_seqs": eval_seqs,
        "cal_lens": [WT2_SEQ_LEN] * WT2_NUM_SEQS,
        "eval_lens": [WT2_SEQ_LEN] * WT2_NUM_SEQS,
        "val_sha256": WT2_VAL_SHA256,
        "test_sha256": WT2_TEST_SHA256,
    }


def build_disjoint_gsm8k_splits(tok: Any) -> dict[str, Any]:
    """Build strictly disjoint equal-count GSM8K cal (train) and eval (test) sequences."""
    import pyarrow.parquet as pq

    tr_p = hf_dataset_parquet_path("datasets--openai--gsm8k", "train-*.parquet", GSM8K_TRAIN_SHA256)
    te_p = hf_dataset_parquet_path("datasets--openai--gsm8k", "test-*.parquet", GSM8K_TEST_SHA256)

    def _encode_items(parquet_path: Path) -> tuple[list[list[int]], list[int]]:
        tbl = pq.read_table(parquet_path, columns=["question", "answer"])
        qs = tbl["question"].to_pylist()
        ans = tbl["answer"].to_pylist()
        _require(len(qs) >= GSM8K_NUM_SEQS, f"{parquet_path.name} items < {GSM8K_NUM_SEQS}", GateFailureError)
        seqs: list[list[int]] = []
        lens: list[int] = []
        for idx in range(GSM8K_NUM_SEQS):
            prompt = f"Question: {qs[idx].strip()}\nAnswer: {ans[idx].strip()}"
            ids = [GEMMA4_BOS_TOKEN_ID] + [int(x) for x in tok.encode(prompt, add_special_tokens=False)]
            ids = ids[:GSM8K_SEQ_LEN]
            vlen = len(ids)
            if vlen < GSM8K_SEQ_LEN:
                ids = ids + [GEMMA4_PAD_TOKEN_ID] * (GSM8K_SEQ_LEN - vlen)
            seqs.append(ids)
            lens.append(vlen)
        verify_bos_sequences(seqs, parquet_path.stem)
        return seqs, lens

    cal_seqs, cal_lens = _encode_items(tr_p)
    eval_seqs, eval_lens = _encode_items(te_p)
    _require(len(cal_seqs) == len(eval_seqs) == GSM8K_NUM_SEQS, "GSM8K split length mismatch", GateFailureError)
    return {
        "cal_seqs": cal_seqs,
        "eval_seqs": eval_seqs,
        "cal_lens": cal_lens,
        "eval_lens": eval_lens,
        "train_sha256": GSM8K_TRAIN_SHA256,
        "test_sha256": GSM8K_TEST_SHA256,
    }


def compute_uniform_token_nll(loss_sum: float, token_count: int) -> dict[str, float]:
    """Compute uniform token-weighted mean NLL and perplexity cleanly."""
    _require(token_count > 0, "Target token count must be positive", GateFailureError)
    _require(math.isfinite(loss_sum), f"Non-finite NLL sum: {loss_sum}", GateFailureError)
    mean_nll = loss_sum / float(token_count)
    ppl = math.exp(min(mean_nll, 40.0))
    return {"nll": mean_nll, "ppl": ppl, "target_tokens": int(token_count)}


def sqnr_db(ref: Any, test: Any) -> float:
    """Compute finite Signal-to-Quantization-Noise Ratio in dB in float64 to avoid bf16/fp16 overflow."""
    import torch

    r = ref.detach().to(torch.float64)
    t = test.detach().to(torch.float64)
    sig = float(torch.sum(r * r).item())
    err = float(torch.sum((r - t) ** 2).item())
    _require(math.isfinite(sig) and math.isfinite(err), "Non-finite SQNR terms", GateFailureError)
    if err <= 1e-30:
        return 120.0
    if sig <= 1e-30:
        return 0.0
    return 10.0 * math.log10(sig / err)


def _rot_matrix_torch(rot_mode: int, device: Any, dtype: Any) -> Any:
    import torch

    if rot_mode == 0:
        qmat = block_h4_matrix_q()
    else:
        qmat = had163_matrix_q()
    rows = [[float(x) for x in r] for r in qmat]
    return torch.tensor(rows, device=device, dtype=dtype)


def rotate_last_dim(x: Any, rot_mat: Any) -> Any:
    """Apply block-diagonal orthogonal rotation x_rot = x @ rot_mat.T along last dim."""
    blk = rot_mat.shape[0]
    shape = x.shape
    return (x.reshape(-1, blk) @ rot_mat.t()).reshape(shape)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    """Inverse orthogonal rotation x = x_rot @ rot_mat along last dim (since R^T R = I)."""
    blk = rot_mat.shape[0]
    shape = x_rot.shape
    return (x_rot.reshape(-1, blk) @ rot_mat).reshape(shape)


def _parity_u32_torch(x: Any) -> Any:
    v = x & 0xFFFFFFFF
    v = v ^ (v >> 16)
    v = v ^ (v >> 8)
    v = v ^ (v >> 4)
    v = v ^ (v >> 2)
    v = v ^ (v >> 1)
    return v & 1


def _secded72_encode_words_torch(w0: Any, w1: Any) -> Any:
    import torch

    p7 = torch.zeros_like(w0, dtype=torch.int64)
    for k in range(7):
        pk = _parity_u32_torch((w0 & SECDED72_MASK_LO[k]) ^ (w1 & SECDED72_MASK_HI[k]))
        p7 = p7 | (pk << k)
    pall = _parity_u32_torch(w0 ^ w1 ^ p7)
    return p7 | (pall << 7)


def pack_q_nibble_uint4(q_i8: Any) -> tuple[Any, Any]:
    """Pack signed int8 {-8..7} [M, K] into uint32 [M*K//32, 4] + uint16 SECDED72 ecc16 [M*K//32]."""
    import numpy as np
    import torch

    m, k = q_i8.shape
    _require(k % 32 == 0, f"K={k} must be divisible by 32", GateFailureError)
    u4_nib = (q_i8.to(torch.int32) & 0xF).reshape(m, k // 8, 8)
    shifts = torch.arange(0, 32, 4, device=u4_nib.device, dtype=torch.int64)
    words_i64 = torch.sum(u4_nib.to(torch.int64) << shifts, dim=-1).reshape(m * (k // 32), 4)
    ecc_lo = _secded72_encode_words_torch(words_i64[:, 0], words_i64[:, 1])
    ecc_hi = _secded72_encode_words_torch(words_i64[:, 2], words_i64[:, 3])
    ecc16_np = (ecc_lo | (ecc_hi << 8)).cpu().numpy().astype(np.uint16)
    words_np = words_i64.cpu().numpy().astype(np.uint32)
    return words_np, ecc16_np


def quantize_linear_g32(
    w_bf16: Any,
    arm_name: str,
    rot_mat_h4: Any,
    rot_mat_had163: Any,
    h_act_raw: Any | None = None,
    pack_bits: bool = False,
) -> dict[str, Any]:
    """Quantize [M, K] weight at g=32 4.500 bpw for Arm A, Arm B, or Arm C (U-1)."""
    import numpy as np
    import torch

    dev = w_bf16.device
    m, k = w_bf16.shape
    rot_mat = rot_mat_h4 if arm_name == ARM_CONTIG_BH4 else rot_mat_had163
    w_rot = rotate_last_dim(w_bf16.to(dtype=torch.float32), rot_mat)

    if arm_name != ARM_U1_ACTGRAM_EF or h_act_raw is None:
        w_blk = w_rot.reshape(m, k // 32, 32)
        amax = w_blk.abs().amax(dim=-1, keepdim=True)
        sc_f16 = (amax / 7.0).clamp(min=1e-7).to(torch.float16)
        sc_f32 = sc_f16.to(torch.float32)
        q_i8 = torch.round(w_blk / sc_f32).clamp(-8, 7).to(torch.int8)
        w_hat_rot = (q_i8.to(torch.float32) * sc_f32).reshape(m, k)
    else:
        _require(h_act_raw.shape == (k, k), f"Hessian shape {h_act_raw.shape} != {(k, k)}", GateFailureError)
        h_rot = h_act_raw.to(device=dev, dtype=torch.float32)
        dead = torch.diag(h_rot) <= 0.0
        if bool(dead.any().item()):
            idx_d = torch.nonzero(dead, as_tuple=False).flatten()
            h_rot[idx_d, idx_d] = 1.0
        diag_mean = torch.diag(h_rot).mean().clamp(min=1e-8)
        h_inv_chol = None
        for damp_f in (0.01, 0.05, 0.1, 0.5):
            h_d = h_rot.clone()
            h_d.diagonal().add_(damp_f * diag_mean)
            try:
                l_chol = torch.linalg.cholesky(h_d)
                del h_d
                h_inv = torch.cholesky_inverse(l_chol)
                del l_chol
                h_inv_chol = torch.linalg.cholesky(h_inv, upper=True)
                del h_inv
                break
            except RuntimeError:
                continue
        _require(h_inv_chol is not None, f"ActGram-EF Cholesky failed on K={k}", GateFailureError)
        del h_rot

        q_chunks: list[Any] = []
        sc_chunks: list[Any] = []
        w_work = w_rot
        for c0 in range(0, k, 32):
            c1 = c0 + 32
            w_blk = w_work[:, c0:c1].clone()
            h_blk = h_inv_chol[c0:c1, c0:c1]
            amax = w_blk.abs().amax(dim=-1, keepdim=True)
            sc_f16 = (amax / 7.0).clamp(min=1e-7).to(torch.float16)
            sc_f32 = sc_f16.to(torch.float32)
            inv_sc = 1.0 / sc_f32.squeeze(-1)
            q_blk = torch.empty((m, 32), device=dev, dtype=torch.int8)
            err_blk = torch.empty((m, 32), device=dev, dtype=torch.float32)
            for j in range(32):
                col = w_blk[:, j]
                d_jj = h_blk[j, j]
                qj = torch.round(col * inv_sc).clamp(-8.0, 7.0)
                q_blk[:, j] = qj.to(torch.int8)
                ej = (col - qj * sc_f32[:, 0]) / d_jj
                err_blk[:, j] = ej
                if j < 31:
                    w_blk[:, j + 1 :] -= ej.unsqueeze(1) * h_blk[j, j + 1 :].unsqueeze(0)
            if c1 < k:
                w_work[:, c1:] -= err_blk @ h_inv_chol[c0:c1, c1:]
            q_chunks.append(q_blk)
            sc_chunks.append(sc_f16)

        q_i8 = torch.cat(q_chunks, dim=1).reshape(m, k // 32, 32)
        sc_f16 = torch.cat(sc_chunks, dim=1).unsqueeze(-1)
        w_hat_rot = (q_i8.to(torch.float32) * sc_f16.to(torch.float32)).reshape(m, k)
        del h_inv_chol

    w_hat_bf16 = unrotate_last_dim(w_hat_rot, rot_mat).to(torch.bfloat16)
    out: dict[str, Any] = {"w_hat_bf16": w_hat_bf16}
    if pack_bits:
        u4_np, ecc_np = pack_q_nibble_uint4(q_i8.reshape(m, k))
        sc_u16 = sc_f16.reshape(m * (k // 32)).cpu().numpy().view(np.uint16)
        out["u4_np"] = u4_np
        out["sc_u16"] = sc_u16
        out["ecc_u16"] = ecc_np
    return out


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
        import threading

        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed", GateFailureError)
        rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
        _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed", GateFailureError)
        self._lib = lib
        self._stop = False
        self.samples_mw.clear()
        self.temps_c.clear()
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
        """Compute NVML energy metrics; raises if called before exiting context."""
        _require(self._exited, "NvmlEnergyMonitor.summary() must run strictly AFTER __exit__", GateFailureError)
        _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps", GateFailureError)
        dur = max(1e-6, float(self.t_end - self.t_start))
        n_samp = len(self.samples_mw)
        _require(n_samp >= 1, "Zero NVML power samples captured", GateFailureError)
        avg_w = (sum(self.samples_mw) / float(n_samp)) * 1e-3
        energy_j = avg_w * dur
        tok = max(1, int(tokens))
        return {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "duration_s": dur,
            "nvml_samples": n_samp,
            "nvml_hz": float(n_samp) / dur,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / max(energy_j, 1e-12),
            "energy_wh_run": energy_j / 3600.0,
            "peak_temp_c": float(max(self.temps_c) if self.temps_c else 0.0),
        }


class SlgbV3StreamWriter:
    """Streams packed uint4/fp16 scale/SECDED72 ecc16 blocks to temp files, then atomically emits .slgb v3."""

    def __init__(self, out_path: Path) -> None:
        self.out_path = reject_symlinks_and_resolve(out_path, out_path.parent)
        self.out_path.parent.mkdir(parents=True, exist_ok=True)
        self._tmp_dir = Path(tempfile.mkdtemp(prefix="s193_slgb_", dir=str(self.out_path.parent)))
        self._u4_path = self._tmp_dir / "weights_u4.bin"
        self._sc_path = self._tmp_dir / "weights_sc.bin"
        self._ecc_path = self._tmp_dir / "weights_ecc.bin"
        self._u4_f = open(self._u4_path, "wb")
        self._sc_f = open(self._sc_path, "wb")
        self._ecc_f = open(self._ecc_path, "wb")
        self.total_u4_groups = 0
        self.total_ecc_groups = 0
        self.linear_descs: list[tuple[int, int, int, int, int, int]] = []
        self.layer_descs: list[tuple[Any, ...]] = []
        self.norm_chunks: list[Any] = []
        self.norm_count = 0

    def append_linear(
        self,
        layer_idx: int,
        kind: int,
        out_f: int,
        in_f: int,
        u4_np: Any,
        sc_u16: Any,
        ecc_u16: Any | None = None,
    ) -> int:
        """Append packed quantized linear (including persisted SECDED72 ecc16) and return descriptor index."""
        n_grp = (out_f * in_f) // 32
        _require(u4_np.shape == (n_grp, 4) and sc_u16.shape == (n_grp,), "Linear group count mismatch", GateFailureError)
        _require(ecc_u16 is not None and ecc_u16.shape == (n_grp,), "Missing persisted SECDED72 ecc16 array", GateFailureError)
        idx = len(self.linear_descs)
        off = self.total_u4_groups
        self._u4_f.write(u4_np.tobytes())
        self._sc_f.write(sc_u16.tobytes())
        self._ecc_f.write(ecc_u16.tobytes())
        self.total_u4_groups += n_grp
        self.total_ecc_groups += n_grp
        self.linear_descs.append((layer_idx, kind, out_f, in_f, off, off))
        return idx

    def append_linear_from_files(
        self,
        layer_idx: int,
        kind: int,
        out_f: int,
        in_f: int,
        u4_path: Path,
        sc_path: Path,
        ecc_path: Path,
    ) -> int:
        """Stream pre-quantized uint4/sc/ecc16 binary files directly into .slgb staging."""
        n_grp = (out_f * in_f) // 32
        _require(
            u4_path.stat().st_size == n_grp * 16
            and sc_path.stat().st_size == n_grp * 2
            and ecc_path.stat().st_size == n_grp * 2,
            "Linear stream file size mismatch",
            GateFailureError,
        )
        idx = len(self.linear_descs)
        off = self.total_u4_groups
        for src_p, dst_f in ((u4_path, self._u4_f), (sc_path, self._sc_f), (ecc_path, self._ecc_f)):
            with open(src_p, "rb") as sf:
                while True:
                    buf = sf.read(8 * 1024 * 1024)
                    if not buf:
                        break
                    dst_f.write(buf)
        self.total_u4_groups += n_grp
        self.total_ecc_groups += n_grp
        self.linear_descs.append((layer_idx, kind, out_f, in_f, off, off))
        return idx

    def flush_staging(self) -> None:
        """Flush u4/sc/ecc staging streams to disk so LoopCD can inspect them before finalize()."""
        for fh in (self._u4_f, self._sc_f, self._ecc_f):
            if not fh.closed:
                fh.flush()

    def append_norm_f32(self, tensor_1d: Any) -> int:
        """Append 1D norm weight tensor to host norms vector and return float offset."""
        import numpy as np

        arr = tensor_1d.detach().float().cpu().numpy().astype(np.float32, copy=False).reshape(-1)
        off = self.norm_count
        self.norm_chunks.append(arr)
        self.norm_count += int(arr.size)
        return off

    def add_layer_desc(self, desc: tuple[Any, ...]) -> None:
        """Record 128-byte SlgbRuntimeLayerDesc field tuple."""
        self.layer_descs.append(desc)

    def finalize(
        self,
        inv_slide: Any,
        inv_full: Any,
        rot_mode: int,
        guard_dims: tuple[int, int, int, int],
        loopcd_w: float,
        tau_sr: float,
        tau_cos: float,
    ) -> Path:
        """Assemble complete .slgb v3 binary with payload CRC32 + persisted ECC + CRC32 header."""
        import numpy as np

        self._u4_f.close()
        self._sc_f.close()
        self._ecc_f.close()
        _require(len(self.linear_descs) == LIVE_LINEAR_COUNT + 1, "Unexpected .slgb linear count", GateFailureError)
        _require(len(self.layer_descs) == GEMMA4_NUM_LAYERS, "Unexpected .slgb layer count", GateFailureError)
        _require(self.norm_count == NORM_SCALAR_PARAMS_FP32, f"Norm float count {self.norm_count} != {NORM_SCALAR_PARAMS_FP32}", GateFailureError)
        _require(self.total_ecc_groups == self.total_u4_groups, "ECC/U4 group count mismatch", GateFailureError)

        tmp_out = self.out_path.with_suffix(".slgb.tmp")
        try:
            payload_crc = 0
            with open(tmp_out, "wb") as out_f:
                out_f.write(b"\x00" * 136)

                def _emit(chunk: bytes) -> None:
                    nonlocal payload_crc
                    out_f.write(chunk)
                    payload_crc = zlib.crc32(chunk, payload_crc) & 0xFFFFFFFF

                for ld in self.linear_descs:
                    _emit(struct.pack("<4I2Q", *ld))
                for lay in self.layer_descs:
                    packed = struct.pack("<6Iif7Q10I", *lay)
                    _require(len(packed) == 128, f"LayerDesc size {len(packed)} != 128", GateFailureError)
                    _emit(packed)
                _emit(inv_slide.float().cpu().numpy().astype(np.float32).tobytes())
                _emit(inv_full.float().cpu().numpy().astype(np.float32).tobytes())
                for arr in self.norm_chunks:
                    _emit(arr.tobytes())
                for chunk_p in (self._u4_path, self._sc_path, self._ecc_path):
                    with open(chunk_p, "rb") as src:
                        while True:
                            buf = src.read(8 * 1024 * 1024)
                            if not buf:
                                break
                            _emit(buf)

                hdr_base = struct.pack(
                    "<12I4Q4f4i2I3fI",
                    SLGB_MAGIC,
                    SLGB_VERSION_V3,
                    GEMMA4_NUM_LAYERS,
                    GEMMA4_NUM_KV_LAYERS,
                    GEMMA4_HIDDEN_SIZE,
                    GEMMA4_VOCAB_SIZE,
                    GEMMA4_PLE_DIM,
                    len(self.linear_descs),
                    1,
                    0,
                    rot_mode,
                    0,
                    self.total_u4_groups,
                    self.total_u4_groups,
                    self.norm_count,
                    self.total_ecc_groups,
                    math.sqrt(float(GEMMA4_HIDDEN_SIZE)),
                    1.0 / math.sqrt(float(GEMMA4_HIDDEN_SIZE)),
                    1.0 / math.sqrt(2.0),
                    GEMMA4_FINAL_SOFTCAP,
                    int(guard_dims[0]),
                    int(guard_dims[1]),
                    int(guard_dims[2]),
                    int(guard_dims[3]),
                    U4_LOOP_START,
                    U4_LOOP_END,
                    float(loopcd_w),
                    float(tau_sr),
                    float(tau_cos),
                    payload_crc,
                )
                _require(len(hdr_base) == 136, f"Header size {len(hdr_base)} != 136", GateFailureError)
                crc = zlib.crc32(hdr_base) & 0xFFFFFFFF
                hdr_bytes = hdr_base[:44] + struct.pack("<I", crc) + hdr_base[48:]
                out_f.seek(0)
                out_f.write(hdr_bytes)
                out_f.flush()
                os.fsync(out_f.fileno())
            os.replace(tmp_out, self.out_path)
            return self.out_path
        finally:
            if tmp_out.exists():
                tmp_out.unlink()
            shutil.rmtree(self._tmp_dir, ignore_errors=True)

    def abort(self) -> None:
        """Close open temp handles and remove temp directory on failure."""
        for f in (self._u4_f, self._sc_f, self._ecc_f):
            if not f.closed:
                f.close()
        shutil.rmtree(self._tmp_dir, ignore_errors=True)


def compute_slgb_v3_header_crc32(hdr_bytes: bytes) -> int:
    """Compute IEEE CRC32 over 136-byte header with header_crc32 field zeroed."""
    _require(len(hdr_bytes) == 136, f"Expected 136-byte header, got {len(hdr_bytes)}", GateFailureError)
    zeroed = hdr_bytes[:44] + b"\x00\x00\x00\x00" + hdr_bytes[48:]
    return zlib.crc32(zeroed) & 0xFFFFFFFF


def rms_norm_exact(x: Any, weight: Any | None, eps: float = GEMMA4_RMS_NORM_EPS) -> Any:
    """Gemma4 RMSNorm matching transformers (fp32 variance, optional weight)."""
    import torch

    x_f32 = x.float()
    var = x_f32.pow(2).mean(dim=-1, keepdim=True)
    y = x_f32 * torch.rsqrt(var + eps)
    if weight is not None:
        return (y * weight.float()).to(x.dtype)
    return y.to(x.dtype)


def apply_rope_gemma4(x: Any, cos: Any, sin: Any) -> Any:
    """Apply Gemma4 rotary position embedding on [B, T, n_heads, head_dim]."""
    import torch

    half = x.shape[-1] // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    c = cos.unsqueeze(2)
    s = sin.unsqueeze(2)
    return (x * c) + (rot * s)


def gelu_tanh_exact(x: Any) -> Any:
    """Exact gelu_pytorch_tanh activation matching Gemma4TextMLP and CUDA kernel."""
    import torch.nn.functional as f_nn

    return f_nn.gelu(x, approximate="tanh")


def eval_e4b_layer_torch(
    h_in: Any,
    ple_l: Any,
    weights: dict[str, Any],
    cos: Any,
    sin: Any,
    is_kv_shared: bool,
    shared_kv: tuple[Any, Any] | None,
    sliding_window: int | None,
    hess_ctx: dict[str, Any] | None = None,
) -> tuple[Any, tuple[Any, Any]]:
    """Forward one Gemma-4-E4B decoder layer identically to transformers + CUDA engine."""
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, d_model = h_in.shape
    head_dim = weights["q_norm"].shape[0]
    n_heads = GEMMA4_NUM_ATTN_HEADS
    n_kv = GEMMA4_NUM_KV_HEADS
    g_rep = n_heads // n_kv
    q_dim = n_heads * head_dim

    def _acc_hess(buf_key: str, act_t: Any, dim_k: int) -> None:
        if hess_ctx is None:
            return
        m_flat = hess_ctx["mask_flat"]
        n_cb = hess_ctx["n_cb"]
        sub = act_t[:n_cb].reshape(-1, dim_k)[m_flat].float()
        xr = rotate_last_dim(sub, hess_ctx["rot"])
        hess_ctx["bufs"][buf_key].addmm_(xr.t(), xr)

    res = h_in
    hn = rms_norm_exact(h_in, weights["in_nw"])
    _acc_hess("attn_in", hn, d_model)
    q = f_nn.linear(hn, weights["q_proj"]).view(b_sz, t_len, n_heads, head_dim)
    q = apply_rope_gemma4(rms_norm_exact(q, weights["q_norm"]), cos, sin).transpose(1, 2)

    if is_kv_shared:
        _require(shared_kv is not None, "Shared KV layer missing stored KV tuple", GateFailureError)
        k_st, v_st = shared_kv
    else:
        k = f_nn.linear(hn, weights["k_proj"]).view(b_sz, t_len, n_kv, head_dim)
        v = f_nn.linear(hn, weights["v_proj"]).view(b_sz, t_len, n_kv, head_dim)
        k_st = apply_rope_gemma4(rms_norm_exact(k, weights["k_norm"]), cos, sin).transpose(1, 2)
        v_st = rms_norm_exact(v, None).transpose(1, 2)

    k_exp = k_st.repeat_interleave(g_rep, dim=1)
    v_exp = v_st.repeat_interleave(g_rep, dim=1)
    scores = torch.matmul(q.float(), k_exp.float().transpose(-2, -1))
    pos = torch.arange(t_len, device=h_in.device)
    causal = pos.unsqueeze(1) < pos.unsqueeze(0)
    if sliding_window is not None:
        win_mask = (pos.unsqueeze(1) - pos.unsqueeze(0)) >= sliding_window
        causal = causal | win_mask
    scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), -1e9)
    probs = torch.softmax(scores, dim=-1).to(v_exp.dtype)
    attn_out = torch.matmul(probs, v_exp).transpose(1, 2).reshape(b_sz, t_len, q_dim)
    _acc_hess("o_in", attn_out, q_dim)
    attn_proj = f_nn.linear(attn_out, weights["o_proj"])
    h_mid = res + rms_norm_exact(attn_proj, weights["pa_nw"])

    res2 = h_mid
    hm = rms_norm_exact(h_mid, weights["pf_nw"])
    _acc_hess("mlp_in", hm, d_model)
    mlp_act = gelu_tanh_exact(f_nn.linear(hm, weights["gate_proj"])) * f_nn.linear(hm, weights["up_proj"])
    _acc_hess("down_in", mlp_act, GEMMA4_INTERM_SIZE)
    mlp_out = f_nn.linear(mlp_act, weights["down_proj"])
    h_post_mlp = res2 + rms_norm_exact(mlp_out, weights["pff_nw"])

    res3 = h_post_mlp
    _acc_hess("ple_gate_in", h_post_mlp, d_model)
    ple_act = gelu_tanh_exact(f_nn.linear(h_post_mlp, weights["ple_gate"])) * ple_l
    _acc_hess("ple_proj_in", ple_act, GEMMA4_PLE_DIM)
    ple_proj = f_nn.linear(ple_act, weights["ple_proj"])
    h_out = (res3 + rms_norm_exact(ple_proj, weights["ppl_nw"])) * float(weights["layer_scalar"])
    return h_out, (k_st, v_st)


def build_e4b_rope_tensors(config_dir: Path) -> tuple[Any, Any, Any]:
    """Instantiate tiny RoPE module + text config without allocating any model weights."""
    import torch
    from transformers import AutoConfig
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextRotaryEmbedding

    cfg = AutoConfig.from_pretrained(str(config_dir), local_files_only=True)
    text_cfg = cfg.text_config
    rope = Gemma4TextRotaryEmbedding(text_cfg)
    inv_slide = rope.sliding_attention_inv_freq.detach().float().clone()
    inv_full = rope.full_attention_inv_freq.detach().float().clone()
    return text_cfg, inv_slide, inv_full


class SafeTensorsPreReader:
    """Zero-mmap safetensors tensor reader using pread + POSIX_FADV_DONTNEED to bound host VmRSS."""

    def __init__(self, sf_path: Path) -> None:
        import stat

        hub_root = Path(os.environ.get("HF_HUB_CACHE", str(Path.home() / ".cache" / "huggingface" / "hub"))).resolve()
        if sf_path.is_symlink():
            target_resolved = sf_path.resolve(strict=True)
            _require(
                hub_root in target_resolved.parents and "blobs" in target_resolved.relative_to(hub_root).parts,
                f"HF snapshot symlink must resolve canonically into hub blobs/: {sf_path} -> {target_resolved}",
                HygieneError,
            )
            resolved = target_resolved
        else:
            resolved = sf_path.resolve(strict=True)
            _require(
                hub_root in resolved.parents or sf_path.parent.resolve() in resolved.parents,
                f"Untrusted safetensors target: {resolved}",
                HygieneError,
            )
        self.path = resolved
        self.fd = open_regular_nofollow(self.path, os.O_RDONLY)
        st = os.fstat(self.fd)
        _require(stat.S_ISREG(st.st_mode), f"Non-regular safetensors file: {self.path}", HygieneError)
        hlen_bytes = self._pread_raw(0, 8)
        hlen = struct.unpack("<Q", hlen_bytes)[0]
        hbytes = self._pread_raw(8, hlen)
        self.data_base = 8 + hlen
        self.header: dict[str, Any] = json.loads(bytes(hbytes).decode("utf-8"))

    def _pread_raw(self, offset: int, nbytes: int) -> bytearray:
        buf = bytearray(nbytes)
        mv = memoryview(buf)
        pos = 0
        while pos < nbytes:
            chunk = os.pread(self.fd, nbytes - pos, offset + pos)
            _require(bool(chunk), f"Unexpected EOF reading {self.path.name} at {offset + pos}", GateFailureError)
            n = len(chunk)
            mv[pos : pos + n] = chunk
            pos += n
        if hasattr(os, "posix_fadvise") and nbytes >= 65536:
            try:
                os.posix_fadvise(self.fd, offset, nbytes, os.POSIX_FADV_DONTNEED)
            except OSError:
                pass
        return buf

    def _dtype_torch(self, dt_str: str) -> tuple[Any, int]:
        import torch

        if dt_str == "BF16":
            return torch.bfloat16, 2
        if dt_str == "F32":
            return torch.float32, 4
        if dt_str == "F16":
            return torch.float16, 2
        raise GateFailureError(f"Unsupported safetensors dtype: {dt_str}")

    def get_tensor(self, key: str) -> Any:
        """Read one full tensor via pread cleanly without mmap resident pages."""
        import torch

        meta = self.header[key]
        dt, elem_sz = self._dtype_torch(meta["dtype"])
        beg, end = meta["data_offsets"]
        nbytes = int(end - beg)
        raw = self._pread_raw(self.data_base + int(beg), nbytes)
        return torch.frombuffer(raw, dtype=dt).reshape(tuple(meta["shape"]))

    def get_slice_rows(self, key: str, r0: int, r1: int) -> Any:
        """Read row slice [r0:r1] of a 2D tensor via pread cleanly."""
        import torch

        meta = self.header[key]
        shape = tuple(meta["shape"])
        _require(len(shape) == 2, f"Expected 2D tensor for row slice {key}: {shape}", GateFailureError)
        dt, elem_sz = self._dtype_torch(meta["dtype"])
        beg = int(meta["data_offsets"][0])
        row_bytes = int(shape[1]) * elem_sz
        off = self.data_base + beg + int(r0) * row_bytes
        nbytes = int(r1 - r0) * row_bytes
        raw = self._pread_raw(off, nbytes)
        return torch.frombuffer(raw, dtype=dt).reshape(int(r1 - r0), int(shape[1]))

    def close(self) -> None:
        """Close underlying file descriptor."""
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1

    def __enter__(self) -> "SafeTensorsPreReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


def load_row_subsets_safetensors(
    sf: SafeTensorsPreReader,
    key: str,
    unique_ids_sorted: Any,
    chunk_rows: int = 16384,
) -> dict[int, Any]:
    """Stream large embedding matrix in bounded pread row chunks to keep CPU RSS minimal."""
    import torch

    vocab_n = int(sf.header[key]["shape"][0])
    row_map: dict[int, Any] = {}
    uid_t = torch.as_tensor(unique_ids_sorted, dtype=torch.int64)
    for r0 in range(0, vocab_n, chunk_rows):
        r1 = min(vocab_n, r0 + chunk_rows)
        sel = uid_t[(uid_t >= r0) & (uid_t < r1)]
        if sel.numel() == 0:
            continue
        blk = sf.get_slice_rows(key, r0, r1)
        picked = blk[sel - r0].clone()
        for uid, row in zip(sel.tolist(), picked):
            row_map[int(uid)] = row
        del blk, picked
    return row_map


def paired_bootstrap_ci(
    diffs: list[float], n_boot: int = 4000, seed: int = 193001
) -> dict[str, Any]:
    """Compute paired mean, 95% percentile bootstrap CI, and exact/MC sign-flip p-value."""
    _require(bool(diffs), "Empty difference list", GateFailureError)
    n = len(diffs)
    mean_v = float(sum(diffs)) / float(n)
    med_v = float(statistics.median(diffs))
    rng = random.Random(seed)
    boots: list[float] = []
    for _ in range(n_boot):
        s = sum(diffs[rng.randrange(n)] for _ in range(n))
        boots.append(s / float(n))
    boots.sort()
    lo_idx = int(0.025 * (n_boot - 1))
    hi_idx = int(0.975 * (n_boot - 1))
    ge_count = 0
    for _ in range(n_boot):
        signed_s = sum(diffs[i] if rng.random() < 0.5 else -diffs[i] for i in range(n))
        if abs(signed_s / float(n)) >= abs(mean_v):
            ge_count += 1
    return {
        "n": n,
        "mean": mean_v,
        "median": med_v,
        "ci95_low": boots[lo_idx],
        "ci95_high": boots[hi_idx],
        "two_sided_perm_p": float(ge_count + 1) / float(n_boot + 1),
        "positive_frac": float(sum(1 for d in diffs if d > 0.0)) / float(n),
    }


NVML_MANDATORY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)


def run_sass_audit_check() -> dict[str, Any]:
    """Run make audit-sass on bench, .o, and .so targets and verify <=48 regs / 0 spill / 0 LDL+STL."""
    tdir = track_dir()
    bdir = cuda_build_dir()
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    res = subprocess.run(["make", "-C", str(tdir), "audit-sass"], env=env, check=False, capture_output=True, text=True)
    _require(res.returncode == 0, f"make audit-sass failed:\n{res.stderr}\n{res.stdout}", GateFailureError)

    specs = (
        ("bench", bdir / "ptxas_bench.log", bdir / "bench_res.txt", bdir / "bench.sass"),
        ("obj", bdir / "ptxas_obj.log", bdir / "obj_res.txt", bdir / "obj.sass"),
        ("so", bdir / "ptxas_so.log", bdir / "so_res.txt", bdir / "so.sass"),
    )
    targets: dict[str, Any] = {}
    all_ok = True
    for label, ptx_p, res_p, sa_p in specs:
        for fp in (ptx_p, res_p, sa_p):
            _require(fp.is_file(), f"Missing SASS audit artifact for {label}: {fp}", GateFailureError)
        ptx_txt = ptx_p.read_text(encoding="utf-8")
        res_txt = res_p.read_text(encoding="utf-8")
        sass_txt = sa_p.read_text(encoding="utf-8")

        p_regs = [int(m.group(1)) for m in re.finditer(r"Used\s+(\d+)\s+registers", ptx_txt)]
        p_st = [
            m
            for m in re.finditer(
                r"(\d+)\s+bytes stack frame,\s*(\d+)\s+bytes spill stores,\s*(\d+)\s+bytes spill loads",
                ptx_txt,
            )
        ]
        r_regs = [int(m.group(1)) for m in re.finditer(r"REG:(\d+)", res_txt)]
        r_st = [int(m.group(1)) for m in re.finditer(r"STACK:(\d+)", res_txt)]
        r_loc = [int(m.group(1)) for m in re.finditer(r"LOCAL:(\d+)", res_txt)]
        ldl_stl = len(re.findall(r"\b(?:LDL|STL)(?:\.[A-Z0-9]+)?\b", sass_txt))

        ptx_max = max(p_regs, default=-1)
        cuobj_max = max(r_regs, default=-1)
        max_stack = max(max([int(m.group(1)) for m in p_st], default=-1), max(r_st, default=-1))
        max_sp_st = max([int(m.group(2)) for m in p_st], default=-1)
        max_sp_ld = max([int(m.group(3)) for m in p_st], default=-1)
        max_local = max(r_loc, default=-1)

        t_ok = (
            bool(p_regs)
            and len(p_st) == len(p_regs)
            and bool(r_regs)
            and len(r_st) == len(r_regs)
            and len(r_loc) == len(r_regs)
            and ptx_max <= 48
            and cuobj_max <= 48
            and max_stack == 0
            and max_sp_st == 0
            and max_sp_ld == 0
            and max_local == 0
            and ldl_stl == 0
        )
        targets[label] = {
            "ptx_entries": len(p_regs),
            "cuobj_entries": len(r_regs),
            "ptx_max_reg": ptx_max,
            "cuobj_max_reg": cuobj_max,
            "max_stack_bytes": max_stack,
            "max_spill_stores": max_sp_st,
            "max_spill_loads": max_sp_ld,
            "max_local_bytes": max_local,
            "ldl_stl_count": ldl_stl,
            "sass_bytes": int(sa_p.stat().st_size),
            "passed": bool(t_ok),
        }
        all_ok = all_ok and t_ok

    _require(all_ok, f"SASS audit failed on one or more targets: {targets}", GateFailureError)
    return {"targets": targets, "all_passed": bool(all_ok)}


def evaluate_s193_verdict(
    prereg: dict[str, Any],
    prereg_sha: str,
    sqnr_layerwise: dict[str, list[float]],
    sqnr_ple_proj: dict[str, float],
    nll_metrics: dict[str, Any],
    bench_metrics: dict[str, Any],
    stage_a_stats: dict[str, Any],
    cuda_parity: dict[str, Any],
    sass_audit: dict[str, Any],
) -> dict[str, Any]:
    """Re-derive KG-E4B-1, KG-E4B-2, KG-E4B-3, and SOP-22 U-1 verdict bound directly to PREREG."""
    _require(prereg.get("model") == MODEL_REPO_ID, "PREREG model anchor mismatch", GateFailureError)
    _require(prereg.get("model_snapshot") == MODEL_SNAPSHOT_REV, "PREREG snapshot anchor mismatch", GateFailureError)
    _require(int(prereg.get("safetensors_bytes", -1)) == SAFETENSORS_FILE_BYTES, "PREREG safetensors_bytes mismatch", GateFailureError)
    _require(prereg.get("safetensors_header_sha256") == SAFETENSORS_HEADER_SHA256, "PREREG safetensors_header_sha256 mismatch", GateFailureError)

    splits_cfg = prereg["splits"]
    _require(bool(splits_cfg["strict_disjoint"]) and bool(splits_cfg["equal_seq_counts"]), "PREREG split contract invalid", GateFailureError)
    _require(int(splits_cfg["explicit_bos_token_id"]) == GEMMA4_BOS_TOKEN_ID, "PREREG BOS id mismatch", GateFailureError)
    _require(bool(splits_cfg["uniform_token_weighted_nll"]), "PREREG uniform NLL flag missing", GateFailureError)
    _require(splits_cfg["wt2_cal"]["sha256"] == WT2_VAL_SHA256 and splits_cfg["wt2_eval"]["sha256"] == WT2_TEST_SHA256, "PREREG WT2 SHA mismatch", GateFailureError)
    _require(splits_cfg["gsm8k_cal"]["sha256"] == GSM8K_TRAIN_SHA256 and splits_cfg["gsm8k_eval"]["sha256"] == GSM8K_TEST_SHA256, "PREREG GSM8K SHA mismatch", GateFailureError)

    arms_cfg = prereg["arms"]
    _require(arms_cfg.get("eval_precision_parity") == "exact_slgb_quantized", "PREREG eval_precision_parity mismatch", GateFailureError)

    kg1_cfg = prereg["kill_gates"]["KG-E4B-1"]
    kg2_cfg = prereg["kill_gates"]["KG-E4B-2"]
    kg3_cfg = prereg["kill_gates"]["KG-E4B-3"]

    sqnr_a = [float(x) for x in sqnr_layerwise[ARM_CONTIG_BH4]]
    sqnr_b = [float(x) for x in sqnr_layerwise[ARM_SLOANE_HAD163]]
    sqnr_c = [float(x) for x in sqnr_layerwise[ARM_U1_ACTGRAM_EF]]
    _require(len(sqnr_a) == len(sqnr_b) == len(sqnr_c) == GEMMA4_NUM_LAYERS, "Invalid SQNR layer count", GateFailureError)
    for ak in ALL_ARMS:
        _require(ak in sqnr_ple_proj and math.isfinite(float(sqnr_ple_proj[ak])), f"Missing/non-finite PLE proj SQNR for {ak}", GateFailureError)

    diff_cb = [c - b for c, b in zip(sqnr_c, sqnr_b)]
    diff_ca = [c - a for c, a in zip(sqnr_c, sqnr_a)]
    stats_cb = paired_bootstrap_ci(diff_cb, seed=193101)
    stats_ca = paired_bootstrap_ci(diff_ca, seed=193102)

    _require(nll_metrics.get("eval_precision_parity") == "exact_slgb_quantized", "NLL metrics missing exact_slgb_quantized parity tag", GateFailureError)
    exp_wt2_eval_tok = int(splits_cfg["wt2_eval"]["target_tokens"])
    exp_gsm_eval_tok = int(splits_cfg["gsm8k_eval"]["target_tokens"])
    for ak in ("ref_bf16", ARM_CONTIG_BH4, ARM_SLOANE_HAD163, ARM_U1_ACTGRAM_EF, "arm_c_bf16_head_ablation"):
        _require(ak in nll_metrics, f"Missing NLL arm {ak}", GateFailureError)
        _require(int(nll_metrics[ak]["wt2_eval"]["target_tokens"]) == exp_wt2_eval_tok, f"WT2 eval target_tokens mismatch on {ak}", GateFailureError)
        _require(int(nll_metrics[ak]["gsm8k_eval"]["target_tokens"]) == exp_gsm_eval_tok, f"GSM8K eval target_tokens mismatch on {ak}", GateFailureError)

    wt2_a = float(nll_metrics[ARM_CONTIG_BH4]["wt2_eval"]["nll"])
    wt2_b = float(nll_metrics[ARM_SLOANE_HAD163]["wt2_eval"]["nll"])
    wt2_c = float(nll_metrics[ARM_U1_ACTGRAM_EF]["wt2_eval"]["nll"])
    gsm_a = float(nll_metrics[ARM_CONTIG_BH4]["gsm8k_eval"]["nll"])
    gsm_b = float(nll_metrics[ARM_SLOANE_HAD163]["gsm8k_eval"]["nll"])
    gsm_c = float(nll_metrics[ARM_U1_ACTGRAM_EF]["gsm8k_eval"]["nll"])

    min_cos = float(kg1_cfg["min_cuda_parity_cosine"])
    min_hf_cos = float(kg1_cfg["min_hf_bf16_parity_cosine"])
    parity_ok = (
        float(cuda_parity["cosine_sim"]) >= min_cos
        and math.isfinite(float(cuda_parity["max_abs_diff"]))
        and float(cuda_parity["b2_slgb_cosine"]) >= min_cos
        and math.isfinite(float(cuda_parity["b2_slgb_max_abs_diff"]))
        and float(cuda_parity["hf_bf16_cosine"]) >= min_hf_cos
        and math.isfinite(float(cuda_parity["hf_bf16_max_abs_diff"]))
    )
    _require(bool(cuda_parity["passed"]) == parity_ok, "cuda_parity.passed disagrees with numeric thresholds", GateFailureError)

    max_128k_mib = float(kg1_cfg["max_128k_static_vram_mib"])
    verify_ok = bool(bench_metrics.get("slgb_verify_passed", False)) and bool(bench_metrics.get("slgb_tamper_rejected", False))
    ded_rb_ok = bool(bench_metrics.get("live_ded_rollback_passed", False))
    kg_e4b_1 = (
        (bool(stage_a_stats["stream_layer_by_layer"]) == bool(kg1_cfg["stream_layer_by_layer"]))
        and float(stage_a_stats["peak_cpu_rss_gib"]) < float(kg1_cfg["max_cpu_rss_gib"])
        and float(stage_a_stats["peak_gpu_vram_gib"]) < float(kg1_cfg["max_gpu_vram_gib"])
        and float(bench_metrics["exact_128k_alloc_mib"]) <= max_128k_mib
        and float(bench_metrics["arena_128k_layout_with_ecc72_mib"]) <= max_128k_mib
        and float(bench_metrics["device_mem_info_128k_mib"]) <= max_128k_mib
        and int(bench_metrics["dynamic_vram_delta_bytes_1k"]) == int(kg1_cfg["dynamic_decode_alloc_bytes"])
        and int(bench_metrics["secded_ded_cnt"]) == int(kg1_cfg["secded_ded_cnt"])
        and int(bench_metrics["iris_poisoned"]) == int(kg1_cfg["iris_poisoned"])
        and (verify_ok or not bool(kg1_cfg["require_slgb_verify_pass"]))
        and (ded_rb_ok or not bool(kg1_cfg["require_precommit_ded_rollback"]))
        and parity_ok
    )

    min_gain = float(kg2_cfg["min_sqnr_gain_db_vs_a_and_b"])
    gsm_tol = float(kg2_cfg["gsm8k_eval_nll_non_degradation_tol"])
    sqnr_ok = (stats_cb["mean"] >= min_gain) and (stats_ca["mean"] >= min_gain)
    wt2_strict_ok = ((wt2_c < wt2_b) and (wt2_c < wt2_a)) if bool(kg2_cfg["require_strict_wt2_eval_nll_reduction"]) else True
    gsm_nondeg_ok = gsm_c <= (min(gsm_a, gsm_b) + gsm_tol)
    had_beats_bh4 = (sum(sqnr_b) / float(GEMMA4_NUM_LAYERS)) > (sum(sqnr_a) / float(GEMMA4_NUM_LAYERS)) and (wt2_b < wt2_a)

    kg_e4b_2 = sqnr_ok and wt2_strict_ok and gsm_nondeg_ok

    max_regs = int(kg3_cfg["max_ptxas_registers"])
    max_spill = int(kg3_cfg["max_spill_bytes"])
    max_ldl_stl = int(kg3_cfg["max_ldl_stl_count"])
    req_targets = list(kg3_cfg["require_sass_all_targets"])
    sass_targets = sass_audit.get("targets", {})
    sass_ok = bool(sass_audit.get("all_passed", False)) and all(
        tgt in sass_targets
        and int(sass_targets[tgt]["ptx_entries"]) > 0
        and int(sass_targets[tgt]["cuobj_entries"]) > 0
        and int(sass_targets[tgt]["ptx_max_reg"]) <= max_regs
        and int(sass_targets[tgt]["cuobj_max_reg"]) <= max_regs
        and int(sass_targets[tgt]["max_stack_bytes"]) <= max_spill
        and int(sass_targets[tgt]["max_spill_stores"]) <= max_spill
        and int(sass_targets[tgt]["max_spill_loads"]) <= max_spill
        and int(sass_targets[tgt]["max_local_bytes"]) <= max_spill
        and int(sass_targets[tgt]["ldl_stl_count"]) <= max_ldl_stl
        and bool(sass_targets[tgt]["passed"])
        for tgt in req_targets
    )

    min_hz = float(kg3_cfg["min_nvml_hz"])
    min_samples = int(kg3_cfg["min_nvml_samples"])
    e_tol = float(kg3_cfg["nvml_window_energy_tol"])
    nv_arms = bench_metrics["nvml_arms"]
    nvml_ok = True
    for arm_k in ("b1_k1_g32_t128", "b1_k2_g32_t128", "b16_k1_g32_t128"):
        ent = nv_arms[arm_k]
        pwr = float(ent["nvml_avg_power_w"])
        wtoks = float(ent["nvml_window_toks"])
        jpt = float(ent["energy_j_per_tok"])
        tpj = float(ent["energy_tok_per_j"])
        if not (
            int(ent["nvml_samples"]) >= min_samples
            and float(ent["nvml_hz"]) >= min_hz
            and pwr > 0.0
            and wtoks > 0.0
            and jpt > 0.0
            and tpj > 0.0
            and abs(jpt - (pwr / wtoks)) <= e_tol
            and abs((jpt * tpj) - 1.0) <= e_tol
        ):
            nvml_ok = False
    prov_ok = (bench_metrics.get("provenance_tag") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED") or (
        not bool(kg3_cfg["require_nvml_100hz_uncontrolled_laptop_disclaimer"])
    )

    kg_e4b_3 = (
        sass_ok
        and float(bench_metrics["b1_k1_g32_t128_toks"]) >= float(kg3_cfg["min_b1_k1_toks"])
        and int(bench_metrics["dynamic_vram_delta_bytes_1k"]) == int(kg1_cfg["dynamic_decode_alloc_bytes"])
        and nvml_ok
        and prov_ok
    )

    if kg_e4b_2:
        if kg_e4b_1 and kg_e4b_3:
            u1_decision = "PROMOTE_U1"
        elif not kg_e4b_1:
            hf_cos_only_fail = (
                float(cuda_parity["hf_bf16_cosine"]) < min_hf_cos
                and float(cuda_parity["cosine_sim"]) >= min_cos
                and float(cuda_parity["b2_slgb_cosine"]) >= min_cos
            )
            u1_decision = "HOLD_KG1_HF_COSINE" if hf_cos_only_fail else "HOLD_KG1_FAIL"
        else:
            u1_decision = "HOLD_KG3_FAIL"
    elif had_beats_bh4:
        u1_decision = "KEEP_HAD163_ONLY"
    else:
        u1_decision = "KILL_FALSIFIED"

    return {
        "track": "S193",
        "experiment": "EXP-Q90",
        "model": MODEL_REPO_ID,
        "model_snapshot": MODEL_SNAPSHOT_REV,
        "prereg_sha256": prereg_sha,
        "prereg_title": prereg.get("title", ""),
        "u1_decision": u1_decision,
        "kill_gates": {
            "KG-E4B-1": "PASS" if kg_e4b_1 else "FAIL",
            "KG-E4B-2": "PASS" if kg_e4b_2 else "FAIL",
            "KG-E4B-3": "PASS" if kg_e4b_3 else "FAIL",
        },
        "sqnr_summary": {
            "mean_db_arm_a_bh4": sum(sqnr_a) / float(GEMMA4_NUM_LAYERS),
            "mean_db_arm_b_had163": sum(sqnr_b) / float(GEMMA4_NUM_LAYERS),
            "mean_db_arm_c_u1": sum(sqnr_c) / float(GEMMA4_NUM_LAYERS),
            "delta_c_minus_b": stats_cb,
            "delta_c_minus_a": stats_ca,
            "ple_model_projection_db": {ak: float(sqnr_ple_proj[ak]) for ak in ALL_ARMS},
            "per_layer": sqnr_layerwise,
        },
        "nll_metrics": nll_metrics,
        "stage_a_stats": stage_a_stats,
        "cuda_parity": cuda_parity,
        "sass_audit": sass_audit,
        "bare_metal_bench": bench_metrics,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Render concise factual Markdown report strictly from verified verdict dictionary."""
    kg = verdict["kill_gates"]
    sq = verdict["sqnr_summary"]
    ple_sq = sq["ple_model_projection_db"]
    nm = verdict["nll_metrics"]
    bm = verdict["bare_metal_bench"]
    sa = verdict["stage_a_stats"]
    cp = verdict["cuda_parity"]
    sass_t = verdict["sass_audit"]["targets"]
    nv1 = bm["nvml_arms"]["b1_k1_g32_t128"]
    nv16 = bm["nvml_arms"]["b16_k1_g32_t128"]
    dcb = sq["delta_c_minus_b"]
    dca = sq["delta_c_minus_a"]
    es = bm["ecc_scope"]
    fc = bm["selftest_fault_counts"]

    lines = [
        "# Track S193 Stage-1 Report (`EXP-Q90`: Gemma-4-E4B-it + `U-1`)",
        "",
        f"- **Model:** `{verdict['model']}` (`{verdict['model_snapshot']}`)",
        f"- **PREREG SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **Verdict (`U-1`):** `{verdict['u1_decision']}`",
        f"- **Kill Gates:** `KG-E4B-1={kg['KG-E4B-1']}`, `KG-E4B-2={kg['KG-E4B-2']}`, `KG-E4B-3={kg['KG-E4B-3']}`",
        "",
        "## Streaming, Arena, Integrity & Parity (`KG-E4B-1`)",
        f"- **Peak Host RSS (Stage A):** `{sa['peak_cpu_rss_gib']:.3f} GiB` (limit `< 6.0 GiB`), **Peak GPU VRAM:** `{sa['peak_gpu_vram_gib']:.3f} GiB` (limit `< 6.5 GiB`)",
        f"- **Static 128K Arena (`sm_86`):** `{bm['exact_128k_alloc_mib']:.2f} MiB` (`device_mem_info={bm['device_mem_info_128k_mib']:.2f} MiB`, layout `{bm['arena_128k_layout_with_ecc72_mib']:.2f} MiB <= 5939.20 MiB`); scope `{bm['kv_128k_probe_scope']}`; dynamic alloc `{bm['dynamic_vram_delta_bytes_1k']} B` (`{bm['alloc_check_scope']}`)",
        f"- **`.slgb v3` Integrity (`--verify` + Payload CRC32 + Persisted ECC72):** `verify={bm['slgb_verify_passed']}`, `tamper_rejected={bm['slgb_tamper_rejected']}`, `sec={bm['secded_sec_cnt']}`, `ded={bm['secded_ded_cnt']}`, `iris_poisoned={bm['iris_poisoned']}`, `live_ded_rollback={bm['live_ded_rollback_passed']}` (`b1_sec={fc['b1_sec']}/3`, `b16_sec={fc['b16_sec']}/4`, `ecc_sec={fc['ecc_sec']}/1`, `ded_rb={fc['ded_rollback']}/3`, `iris={fc['iris_trap']}/1`)",
        f"- **ECC Scope (Register-Heal Only, No HBM Scrub):** protected `uint4` weight words `{es['protected_u4_weight_bytes']} B` (`persisted_ecc72={es['persisted_ecc72_bytes']} B`, all tiles covered); unprotected `fp16` scales `{es['fp16_scales_unprotected_bytes']} B`, norms `{es['norms_f32_unprotected_bytes']} B`, 128K KV `{es['kv_128k_unprotected_bytes']} B`, scratch `{es['act_scratch_unprotected_bytes']} B`",
        f"- **CUDA Logit Parity:** `B=1` vs `.slgb v3` Python `cos={cp['cosine_sim']:.6f}` (`max_abs={cp['max_abs_diff']:.4e}`), `B=2` vs `.slgb v3` Python `cos={cp['b2_slgb_cosine']:.6f}` (`max_abs={cp['b2_slgb_max_abs_diff']:.4e}`), `B=1` vs HF BF16 `cos={cp['hf_bf16_cosine']:.6f}` (`max_abs={cp['hf_bf16_max_abs_diff']:.4e}`, `top1 cuda={cp['hf_bf16_top1_cuda']} hf={cp['hf_bf16_top1_hf']}`, `top5_overlap={cp['hf_bf16_top5_overlap']}/5`, `top10_overlap={cp['hf_bf16_top10_overlap']}/10`)",
        "",
        "## Matched `4.500 bpw` End-to-End Shipped-`.slgb` Precision Arms (`KG-E4B-2`)",
        f"- **Layer-wise Mean Output SQNR (`42` layers):** Arm A (`Block-H4`) = `{sq['mean_db_arm_a_bh4']:.3f} dB`, Arm B (`Had.16.3`) = `{sq['mean_db_arm_b_had163']:.3f} dB`, Arm C (`U-1`) = `{sq['mean_db_arm_c_u1']:.3f} dB`",
        f"- **`per_layer_model_projection` Eval SQNR:** Arm A `{ple_sq[ARM_CONTIG_BH4]:.3f} dB`, Arm B `{ple_sq[ARM_SLOANE_HAD163]:.3f} dB`, Arm C `{ple_sq[ARM_U1_ACTGRAM_EF]:.3f} dB`",
        f"- **Paired Delta (`C - B`):** `{dcb['mean']:+.3f} dB` (`95% CI [{dcb['ci95_low']:+.3f}, {dcb['ci95_high']:+.3f}]`, `p={dcb['two_sided_perm_p']:.4g}`)",
        f"- **Paired Delta (`C - A`):** `{dca['mean']:+.3f} dB` (`95% CI [{dca['ci95_low']:+.3f}, {dca['ci95_high']:+.3f}]`, `p={dca['two_sided_perm_p']:.4g}`)",
        f"- **Held-out WT2 NLL (`{nm['ref_bf16']['wt2_eval']['target_tokens']}` tok, `{nm['eval_precision_parity']}`):** Ref BF16 `{nm['ref_bf16']['wt2_eval']['nll']:.4f}`, Arm A `{nm[ARM_CONTIG_BH4]['wt2_eval']['nll']:.4f}`, Arm B `{nm[ARM_SLOANE_HAD163]['wt2_eval']['nll']:.4f}`, Arm C (shipped `.slgb`) `{nm[ARM_U1_ACTGRAM_EF]['wt2_eval']['nll']:.4f}` (BF16-head ablation `{nm['arm_c_bf16_head_ablation']['wt2_eval']['nll']:.4f}`)",
        f"- **Held-out GSM8K NLL (`{nm['ref_bf16']['gsm8k_eval']['target_tokens']}` tok, `{nm['eval_precision_parity']}`):** Ref BF16 `{nm['ref_bf16']['gsm8k_eval']['nll']:.4f}`, Arm A `{nm[ARM_CONTIG_BH4]['gsm8k_eval']['nll']:.4f}`, Arm B `{nm[ARM_SLOANE_HAD163]['gsm8k_eval']['nll']:.4f}`, Arm C (shipped `.slgb`) `{nm[ARM_U1_ACTGRAM_EF]['gsm8k_eval']['nll']:.4f}` (BF16-head ablation `{nm['arm_c_bf16_head_ablation']['gsm8k_eval']['nll']:.4f}`)",
        "",
        "## Bare-Metal `sm_86` SASS, Throughput & Aligned NVML (`KG-E4B-3`)",
        f"- **SASS Audit (`bench`/`obj`/`so`):** `bench` `{sass_t['bench']['ptx_entries']}` entries `max_reg={sass_t['bench']['cuobj_max_reg']}`, `obj` `{sass_t['obj']['ptx_entries']}` entries `max_reg={sass_t['obj']['cuobj_max_reg']}`, `so` `{sass_t['so']['ptx_entries']}` entries `max_reg={sass_t['so']['cuobj_max_reg']}` (`0 B` stack/local/spill, `0` `LDL/STL`)",
        f"- **Provenance:** `{bm['provenance_tag']}` — {NVML_MANDATORY_DISCLAIMER}",
        f"- **`B=1, K=1, t=128` (`rot=1` Had.16.3 vs `rot=0` kernel-timing-only):** `{bm['b1_k1_g32_t128_toks']:.2f} tok/s` (`{bm['b1_k1_g32_t128_ms']:.3f} ms`), `{bm['rot0_ablation_scope']}={bm.get('rot0_b1_k1_g32_t128_toks', 0.0):.2f} tok/s`, NVML window `{nv1['nvml_window_toks']:.2f} tok/s` @ `{nv1['nvml_avg_power_w']:.2f} W` = `{nv1['energy_j_per_tok']:.6f} J/tok` (`{nv1['energy_tok_per_j']:.3f} tok/J`, `{nv1['energy_wh_run']:.6f} Wh`, `peak={nv1['peak_temp_c']:.0f} C`, `{nv1['nvml_samples']}` @ `{nv1['nvml_hz']:.1f} Hz`)",
        f"- **`B=16, K=1, t=128` (`rot=1`):** `{bm['b16_k1_g32_t128_toks']:.2f} tok/s` (`{bm['b16_k1_g32_t128_ms']:.3f} ms`), NVML window `{nv16['nvml_window_toks']:.2f} tok/s` @ `{nv16['nvml_avg_power_w']:.2f} W` = `{nv16['energy_j_per_tok']:.6f} J/tok` (`{nv16['energy_tok_per_j']:.3f} tok/J`)",
        f"- **`B=1, K=2, t=128` (`LoopCD-Hidden`):** `{bm['b1_k2_g32_t128_toks']:.2f} tok/s` (`{bm['b1_k2_g32_t128_ms']:.3f} ms`), `b1_adaptive={bm['b1_adaptive_toks']:.2f} tok/s` (`mean_k={bm['b1_adaptive_mean_k']:.3f}`, promoted=`{sa.get('loopcd_promoted', False)}`)",
        "",
    ]
    return "\n".join(lines)


def _dequant_slgb_linear_rows(
    slgb_file: Any,
    u4_base_off: int,
    sc_base_off: int,
    lin_desc: tuple[int, int, int, int, int, int],
    row_indices: list[int] | None,
    rot_mat_gpu: Any,
    dev: Any,
    sc_file: Any | None = None,
) -> Any:
    """Read and dequantize full linear or selected rows directly from .slgb v3 or staging files."""
    import numpy as np
    import torch

    sc_fh = sc_file if sc_file is not None else slgb_file
    _, _, out_f, in_f, off_u4, off_sc = lin_desc
    n_grp_row = in_f // 32
    if row_indices is None:
        n_grp = out_f * n_grp_row
        slgb_file.seek(u4_base_off + off_u4 * 16)
        u4_raw = np.frombuffer(slgb_file.read(n_grp * 16), dtype=np.uint32).reshape(out_f, in_f // 8)
        sc_fh.seek(sc_base_off + off_sc * 2)
        sc_raw = np.frombuffer(sc_fh.read(n_grp * 2), dtype=np.uint16).reshape(out_f, n_grp_row)
        rows_out = out_f
    else:
        rows_out = len(row_indices)
        u4_raw = np.empty((rows_out, in_f // 8), dtype=np.uint32)
        sc_raw = np.empty((rows_out, n_grp_row), dtype=np.uint16)
        for ii, r_idx in enumerate(row_indices):
            slgb_file.seek(u4_base_off + (off_u4 + r_idx * n_grp_row) * 16)
            u4_raw[ii] = np.frombuffer(slgb_file.read(n_grp_row * 16), dtype=np.uint32)
            sc_fh.seek(sc_base_off + (off_sc + r_idx * n_grp_row) * 2)
            sc_raw[ii] = np.frombuffer(sc_fh.read(n_grp_row * 2), dtype=np.uint16)

    u4_t = torch.from_numpy(u4_raw.astype(np.int64, copy=True)).to(dev)
    shifts = torch.arange(0, 32, 4, device=dev, dtype=torch.int64)
    nibs = ((u4_t.unsqueeze(-1) >> shifts) & 0xF).reshape(rows_out, n_grp_row, 32)
    q_s8 = (nibs ^ 8) - 8
    sc_t = torch.from_numpy(sc_raw.view(np.float16).astype(np.float32, copy=True)).to(dev).unsqueeze(-1)
    w_rot = (q_s8.float() * sc_t).reshape(rows_out, in_f)
    return unrotate_last_dim(w_rot, rot_mat_gpu).to(torch.bfloat16)


def eval_slgb_v3_prompt(
    slgb_path: Path,
    prompt_ids: list[int] | list[list[int]],
    prompt_ple_tok_cpu: Any,
    dev: Any,
) -> Any:
    """Run exact .slgb v3 forward pass in Python for B>=1 parity comparison vs CUDA."""
    import torch
    import torch.nn.functional as f_nn

    rot_h163 = _rot_matrix_torch(1, dev, torch.float32)
    if prompt_ids and isinstance(prompt_ids[0], int):
        batch_ids = [list(prompt_ids)]  # type: ignore[arg-type]
        squeeze_out = True
    else:
        batch_ids = [list(r) for r in prompt_ids]  # type: ignore[arg-type]
        squeeze_out = False
    b_sz = len(batch_ids)
    _require(b_sz >= 1 and all(len(r) == len(batch_ids[0]) for r in batch_ids), "Invalid batch prompt shape", GateFailureError)
    verify_bos_sequences(batch_ids, "eval_slgb_v3_prompt")
    pt_n = len(batch_ids[0])
    flat_ids = [t for row in batch_ids for t in row]

    with open(slgb_path, "rb") as f:
        hdr_bytes = f.read(136)
        hdr = struct.unpack("<12I4Q4f4i2I3fI", hdr_bytes)
        _require(hdr[11] == compute_slgb_v3_header_crc32(hdr_bytes), ".slgb header CRC mismatch in eval_slgb_v3_prompt", GateFailureError)
        num_linears = hdr[7]
        total_u4 = hdr[12]
        total_sc = hdr[13]
        total_norms = hdr[14]
        emb_scale = hdr[16]
        ple_proj_scale = hdr[17]
        ple_in_scale = hdr[18]
        softcap = hdr[19]

        linears = [struct.unpack("<4I2Q", f.read(32)) for _ in range(num_linears)]
        layers = [struct.unpack("<6Iif7Q10I", f.read(128)) for _ in range(GEMMA4_NUM_LAYERS)]
        inv_slide = torch.frombuffer(bytearray(f.read((GEMMA4_SLIDING_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        inv_full = torch.frombuffer(bytearray(f.read((GEMMA4_GLOBAL_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        norms_f32 = torch.frombuffer(bytearray(f.read(total_norms * 4)), dtype=torch.float32).to(dev)
        u4_base = f.tell()
        sc_base = u4_base + total_u4 * 16

        ple_norm_off = total_norms - (GEMMA4_PLE_DIM + GEMMA4_HIDDEN_SIZE)
        final_norm_off = total_norms - GEMMA4_HIDDEN_SIZE
        ple_proj_nw = norms_f32[ple_norm_off : ple_norm_off + GEMMA4_PLE_DIM].to(torch.bfloat16)
        final_nw = norms_f32[final_norm_off:].to(torch.bfloat16)

        lm_desc = linears[LIVE_LINEAR_COUNT]
        emb_rows = _dequant_slgb_linear_rows(f, u4_base, sc_base, lm_desc, flat_ids, rot_h163, dev)
        h_cur = (emb_rows.float() * emb_scale).to(torch.bfloat16).view(b_sz, pt_n, GEMMA4_HIDDEN_SIZE)

        ple_mod_w = _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[LIVE_LINEAR_COUNT - 1], None, rot_h163, dev)
        ctx_raw = f_nn.linear(h_cur, ple_mod_w) * ple_proj_scale
        ctx_n = rms_norm_exact(ctx_raw.view(b_sz, pt_n, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw)
        ple_comb = (
            (ctx_n + prompt_ple_tok_cpu.view(b_sz, pt_n, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM).to(dev)) * ple_in_scale
        ).to(torch.bfloat16)
        del ple_mod_w, emb_rows

        pos_ids = torch.arange(pt_n, device=dev, dtype=torch.float32).view(1, pt_n, 1)
        emb_s = pos_ids * inv_slide.view(1, 1, -1)
        emb_f = pos_ids * inv_full.view(1, 1, -1)
        cos_s = emb_s.cos().repeat(1, 1, 2).expand(b_sz, -1, -1)
        sin_s = emb_s.sin().repeat(1, 1, 2).expand(b_sz, -1, -1)
        cos_f = emb_f.cos().repeat(1, 1, 2).expand(b_sz, -1, -1)
        sin_f = emb_f.sin().repeat(1, 1, 2).expand(b_sz, -1, -1)

        kv_prompt: dict[int, tuple[Any, Any]] = {}
        for l_idx in range(GEMMA4_NUM_LAYERS):
            lay = layers[l_idx]
            is_full = bool(lay[1])
            is_shared = bool(lay[2])
            kv_slot = int(lay[3])
            sw = None if is_full else GEMMA4_SLIDING_WINDOW
            w_d: dict[str, Any] = {
                "in_nw": norms_f32[lay[8] : lay[8] + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
                "q_norm": norms_f32[lay[9] : lay[9] + int(lay[4])].to(torch.bfloat16),
                "pa_nw": norms_f32[lay[11] : lay[11] + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
                "pf_nw": norms_f32[lay[12] : lay[12] + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
                "pff_nw": norms_f32[lay[13] : lay[13] + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
                "ppl_nw": norms_f32[lay[14] : lay[14] + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16),
                "layer_scalar": float(lay[7]),
                "q_proj": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[15]], None, rot_h163, dev),
                "o_proj": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[18]], None, rot_h163, dev),
                "gate_proj": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[19]], None, rot_h163, dev),
                "up_proj": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[20]], None, rot_h163, dev),
                "down_proj": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[21]], None, rot_h163, dev),
                "ple_gate": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[22]], None, rot_h163, dev),
                "ple_proj": _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[23]], None, rot_h163, dev),
            }
            if not is_shared:
                w_d["k_norm"] = norms_f32[lay[10] : lay[10] + int(lay[4])].to(torch.bfloat16)
                w_d["k_proj"] = _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[16]], None, rot_h163, dev)
                w_d["v_proj"] = _dequant_slgb_linear_rows(f, u4_base, sc_base, linears[lay[17]], None, rot_h163, dev)
            h_cur, kv_o = eval_e4b_layer_torch(
                h_cur,
                ple_comb[:, :, l_idx, :],
                w_d,
                cos_f if is_full else cos_s,
                sin_f if is_full else sin_s,
                is_shared,
                kv_prompt.get(kv_slot),
                sw,
            )
            if not is_shared:
                kv_prompt[kv_slot] = kv_o
            del w_d

        h_fin = rms_norm_exact(h_cur[:, -1, :], final_nw)
        logits_out = torch.empty((b_sz, GEMMA4_VOCAB_SIZE), device="cpu", dtype=torch.float32)
        for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
            v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
            w_lm_c = _dequant_slgb_linear_rows(f, u4_base, sc_base, lm_desc, list(range(v0, v1)), rot_h163, dev)
            lg = f_nn.linear(h_fin, w_lm_c).float()
            logits_out[:, v0:v1] = (softcap * torch.tanh(lg / softcap)).cpu()
            del w_lm_c
        return logits_out.squeeze(0).numpy() if squeeze_out else logits_out.numpy()


def _load_single_layer_weights(sf: Any, layer_idx: int) -> dict[str, Any]:
    """Load BF16 weights of one Gemma-4-E4B decoder layer via safe_open."""
    prefix = f"model.language_model.layers.{layer_idx}"
    is_shared = layer_idx >= GEMMA4_FIRST_SHARED_LAYER
    w: dict[str, Any] = {
        "in_nw": sf.get_tensor(f"{prefix}.input_layernorm.weight"),
        "q_norm": sf.get_tensor(f"{prefix}.self_attn.q_norm.weight"),
        "pa_nw": sf.get_tensor(f"{prefix}.post_attention_layernorm.weight"),
        "pf_nw": sf.get_tensor(f"{prefix}.pre_feedforward_layernorm.weight"),
        "pff_nw": sf.get_tensor(f"{prefix}.post_feedforward_layernorm.weight"),
        "ppl_nw": sf.get_tensor(f"{prefix}.post_per_layer_input_norm.weight"),
        "layer_scalar": float(sf.get_tensor(f"{prefix}.layer_scalar").float().item()),
        "q_proj": sf.get_tensor(f"{prefix}.self_attn.q_proj.weight"),
        "o_proj": sf.get_tensor(f"{prefix}.self_attn.o_proj.weight"),
        "gate_proj": sf.get_tensor(f"{prefix}.mlp.gate_proj.weight"),
        "up_proj": sf.get_tensor(f"{prefix}.mlp.up_proj.weight"),
        "down_proj": sf.get_tensor(f"{prefix}.mlp.down_proj.weight"),
        "ple_gate": sf.get_tensor(f"{prefix}.per_layer_input_gate.weight"),
        "ple_proj": sf.get_tensor(f"{prefix}.per_layer_projection.weight"),
    }
    if not is_shared:
        w["k_norm"] = sf.get_tensor(f"{prefix}.self_attn.k_norm.weight")
        w["k_proj"] = sf.get_tensor(f"{prefix}.self_attn.k_proj.weight")
        w["v_proj"] = sf.get_tensor(f"{prefix}.self_attn.v_proj.weight")
    return w


def _build_arm_layer_weights(
    w_cpu: dict[str, Any],
    arm_name: str,
    dev: Any,
    h_bufs: dict[str, Any] | None,
    rot_h4: Any,
    rot_had163: Any,
    pack_writer: SlgbV3StreamWriter | None,
    layer_idx: int,
) -> tuple[dict[str, Any], tuple[Any, ...] | None]:
    """Quantize one layer for an arm and optionally stream its .slgb v3 descriptors."""
    import torch

    is_shared = layer_idx >= GEMMA4_FIRST_SHARED_LAYER
    is_full = (layer_idx % 6) == 5
    q_dim = (GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM) * GEMMA4_NUM_ATTN_HEADS
    kv_dim = (GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM) * GEMMA4_NUM_KV_HEADS

    out: dict[str, Any] = {
        "in_nw": w_cpu["in_nw"].to(dev),
        "q_norm": w_cpu["q_norm"].to(dev),
        "pa_nw": w_cpu["pa_nw"].to(dev),
        "pf_nw": w_cpu["pf_nw"].to(dev),
        "pff_nw": w_cpu["pff_nw"].to(dev),
        "ppl_nw": w_cpu["ppl_nw"].to(dev),
        "layer_scalar": w_cpu["layer_scalar"],
    }
    if not is_shared:
        out["k_norm"] = w_cpu["k_norm"].to(dev)

    proj_specs = [
        ("q_proj", 0, "attn_in", q_dim, GEMMA4_HIDDEN_SIZE),
    ]
    if not is_shared:
        proj_specs.extend([
            ("k_proj", 1, "attn_in", kv_dim, GEMMA4_HIDDEN_SIZE),
            ("v_proj", 2, "attn_in", kv_dim, GEMMA4_HIDDEN_SIZE),
        ])
    proj_specs.extend([
        ("o_proj", 3, "o_in", GEMMA4_HIDDEN_SIZE, q_dim),
        ("gate_proj", 4, "mlp_in", GEMMA4_INTERM_SIZE, GEMMA4_HIDDEN_SIZE),
        ("up_proj", 5, "mlp_in", GEMMA4_INTERM_SIZE, GEMMA4_HIDDEN_SIZE),
        ("down_proj", 6, "down_in", GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE),
        ("ple_gate", 7, "ple_gate_in", GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE),
        ("ple_proj", 8, "ple_proj_in", GEMMA4_HIDDEN_SIZE, GEMMA4_PLE_DIM),
    ])

    lin_ids: dict[str, int] = {}
    for pname, kind, h_key, m_dim, k_dim in proj_specs:
        h_mat = h_bufs.get(h_key) if h_bufs is not None else None
        qres = quantize_linear_g32(
            w_cpu[pname].to(dev),
            arm_name=arm_name,
            rot_mat_h4=rot_h4,
            rot_mat_had163=rot_had163,
            h_act_raw=h_mat,
            pack_bits=(pack_writer is not None),
        )
        out[pname] = qres["w_hat_bf16"]
        if pack_writer is not None:
            lin_ids[pname] = pack_writer.append_linear(
                layer_idx, kind, m_dim, k_dim, qres["u4_np"], qres["sc_u16"], qres["ecc_u16"]
            )

    layer_desc = None
    if pack_writer is not None:
        off_in = pack_writer.append_norm_f32(w_cpu["in_nw"])
        off_qn = pack_writer.append_norm_f32(w_cpu["q_norm"])
        off_kn = pack_writer.append_norm_f32(w_cpu["k_norm"]) if not is_shared else 0
        off_pa = pack_writer.append_norm_f32(w_cpu["pa_nw"])
        off_pf = pack_writer.append_norm_f32(w_cpu["pf_nw"])
        off_pff = pack_writer.append_norm_f32(w_cpu["pff_nw"])
        off_ppl = pack_writer.append_norm_f32(w_cpu["ppl_nw"])
        kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else layer_idx
        hd = GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM
        sw = -1 if is_full else GEMMA4_SLIDING_WINDOW
        layer_desc = (
            layer_idx,
            1 if is_full else 0,
            1 if is_shared else 0,
            kv_slot,
            hd,
            GEMMA4_INTERM_SIZE,
            sw,
            float(w_cpu["layer_scalar"]),
            off_in,
            off_qn,
            off_kn,
            off_pa,
            off_pf,
            off_pff,
            off_ppl,
            lin_ids["q_proj"],
            lin_ids.get("k_proj", 0),
            lin_ids.get("v_proj", 0),
            lin_ids["o_proj"],
            lin_ids["gate_proj"],
            lin_ids["up_proj"],
            lin_ids["down_proj"],
            lin_ids["ple_gate"],
            lin_ids["ple_proj"],
            0,
        )
    return out, layer_desc


def _spill_tensor_raw(path: Path, t: Any) -> tuple[tuple[int, ...], str]:
    """Write contiguous float32/bfloat16 CPU tensor bytes to disk preserving exact dtype."""
    import torch

    if t.dtype == torch.float32:
        dtag = "f32"
    elif t.dtype == torch.bfloat16:
        dtag = "bf16"
    else:
        raise GateFailureError(f"Unsupported spill tensor dtype: {t.dtype}")
    raw = t.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes()
    with open(path, "wb") as f:
        f.write(raw)
    return tuple(int(d) for d in t.shape), dtag


def _load_tensor_raw_slice(path: Path, shape: tuple[int, ...], dtag: str, r0: int, r1: int) -> Any:
    """Read leading-dim row slice [r0:r1] from a spilled binary tensor file via pread."""
    import torch

    if dtag == "f32":
        dt, elem_sz = torch.float32, 4
    elif dtag == "bf16":
        dt, elem_sz = torch.bfloat16, 2
    else:
        raise GateFailureError(f"Unknown spill dtag: {dtag}")
    stride_elems = 1
    for d in shape[1:]:
        stride_elems *= int(d)
    off = int(r0) * stride_elems * elem_sz
    nbytes = int(r1 - r0) * stride_elems * elem_sz
    buf = bytearray(nbytes)
    mv = memoryview(buf)
    fd = os.open(str(path), os.O_RDONLY)
    try:
        pos = 0
        while pos < nbytes:
            ch = os.pread(fd, nbytes - pos, off + pos)
            _require(bool(ch), f"Unexpected EOF in {path.name}", GateFailureError)
            mv[pos : pos + len(ch)] = ch
            pos += len(ch)
        if hasattr(os, "posix_fadvise") and nbytes >= 65536:
            try:
                os.posix_fadvise(fd, off, nbytes, os.POSIX_FADV_DONTNEED)
            except OSError:
                pass
    finally:
        os.close(fd)
    return torch.frombuffer(buf, dtype=dt).reshape(int(r1 - r0), *shape[1:])


def _eval_batches_layer(
    h_cpu_bf16: Any,
    ple_cpu_bf16: Any,
    weights_gpu: dict[str, Any],
    cos_gpu: Any,
    sin_gpu: Any,
    is_kv_shared: bool,
    shared_kv_spec: Any,
    sliding_window: int | None,
    dev: Any,
    mb_size: int = 16,
    collect_hess_rot: Any | None = None,
    cal_valid_lens: list[int] | None = None,
    collect_split_slice: int | None = None,
    save_kv_to_dir: Path | None = None,
    kv_tag: str | None = None,
) -> tuple[Any, Any, dict[str, Any] | None]:
    """Run microbatched GPU layer forward with optional disk-streamed KV persistence."""
    import torch

    total_b, t_len, d_model = h_cpu_bf16.shape
    h_out_cpu = torch.empty_like(h_cpu_bf16)
    save_kv = (not is_kv_shared) and (save_kv_to_dir is not None)
    k_store_cpu = None
    v_store_cpu = None
    h_bufs: dict[str, Any] | None = None
    head_dim = weights_gpu["q_norm"].shape[0]
    q_dim = GEMMA4_NUM_ATTN_HEADS * head_dim

    if collect_hess_rot is not None:
        h_bufs = {
            "attn_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "o_in": torch.zeros((q_dim, q_dim), device=dev, dtype=torch.float32),
            "mlp_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "down_in": torch.zeros((GEMMA4_INTERM_SIZE, GEMMA4_INTERM_SIZE), device=dev, dtype=torch.float32),
            "ple_gate_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "ple_proj_in": torch.zeros((GEMMA4_PLE_DIM, GEMMA4_PLE_DIM), device=dev, dtype=torch.float32),
        }
    total_cal_toks = 0

    for b0 in range(0, total_b, mb_size):
        b1 = min(total_b, b0 + mb_size)
        hb = h_cpu_bf16[b0:b1].to(dev)
        pb = ple_cpu_bf16[b0:b1].to(dev)
        skv = None
        if is_kv_shared and shared_kv_spec is not None:
            if isinstance(shared_kv_spec, dict):
                row0 = int(shared_kv_spec.get("row_offset", 0))
                k_sl = _load_tensor_raw_slice(shared_kv_spec["k_path"], shared_kv_spec["k_shape"], shared_kv_spec["k_dtype"], row0 + b0, row0 + b1).to(dev)
                v_sl = _load_tensor_raw_slice(shared_kv_spec["v_path"], shared_kv_spec["v_shape"], shared_kv_spec["v_dtype"], row0 + b0, row0 + b1).to(dev)
                skv = (k_sl, v_sl)
            else:
                skv = (shared_kv_spec[0][b0:b1].to(dev), shared_kv_spec[1][b0:b1].to(dev))

        h_ctx = None
        if h_bufs is not None and collect_split_slice is not None and b0 < collect_split_slice:
            cal_b1 = min(b1, collect_split_slice)
            n_cb = cal_b1 - b0
            if n_cb > 0:
                mask = torch.zeros((n_cb, t_len), device=dev, dtype=torch.bool)
                _require(cal_valid_lens is not None, "Missing cal_valid_lens", GateFailureError)
                for ii in range(n_cb):
                    vl = int(cal_valid_lens[b0 + ii])
                    mask[ii, :vl] = True
                m_flat = mask.reshape(-1)
                total_cal_toks += int(m_flat.sum().item())
                h_ctx = {"bufs": h_bufs, "rot": collect_hess_rot, "mask_flat": m_flat, "n_cb": n_cb}

        ho, (ks, vs) = eval_e4b_layer_torch(
            hb, pb, weights_gpu, cos_gpu[: (b1 - b0)], sin_gpu[: (b1 - b0)], is_kv_shared, skv, sliding_window, hess_ctx=h_ctx
        )
        h_out_cpu[b0:b1] = ho.cpu()
        if save_kv:
            if k_store_cpu is None:
                k_store_cpu = torch.empty((total_b, *ks.shape[1:]), dtype=ks.dtype, device="cpu")
                v_store_cpu = torch.empty((total_b, *vs.shape[1:]), dtype=vs.dtype, device="cpu")
            k_store_cpu[b0:b1] = ks.cpu()
            v_store_cpu[b0:b1] = vs.cpu()
        del skv, ks, vs, ho, hb, pb

    if h_bufs is not None and total_cal_toks > 0:
        inv_n = 1.0 / float(total_cal_toks)
        for hk in h_bufs:
            h_bufs[hk].mul_(inv_n)

    if save_kv and save_kv_to_dir is not None and k_store_cpu is not None and v_store_cpu is not None:
        tag = kv_tag or "kv"
        kp = save_kv_to_dir / f"{tag}_k.bin"
        vp = save_kv_to_dir / f"{tag}_v.bin"
        k_sh, k_dt = _spill_tensor_raw(kp, k_store_cpu)
        v_sh, v_dt = _spill_tensor_raw(vp, v_store_cpu)
        del k_store_cpu, v_store_cpu
        return h_out_cpu, {"k_path": kp, "v_path": vp, "k_shape": k_sh, "v_shape": v_sh, "k_dtype": k_dt, "v_dtype": v_dt, "row_offset": 0}, h_bufs

    return h_out_cpu, None, h_bufs


def _eval_lm_head_splits_streaming_multi(
    trajs: dict[str, Any],
    norm_w_gpu: Any,
    sf_reader: SafeTensorsPreReader | None,
    token_seqs: list[list[int]],
    valid_lens: list[int],
    offsets: dict[str, tuple[int, int]],
    dev: Any,
    softcap: float = GEMMA4_FINAL_SOFTCAP,
    chunk_vocab: int = 32768,
    emb_bin_path: Path | None = None,
    hf_final_h: Any | None = None,
) -> tuple[dict[str, dict[str, dict[str, float]]], Any | None]:
    """Stream embed_tokens/lm_head (either BF16 safetensors or quantized .bin) across trajectories + optional HF logits."""
    import torch
    import torch.nn.functional as f_nn

    first_traj = next(iter(trajs.values()))
    _, t_len, d_model = first_traj.shape

    split_pos_info: dict[str, tuple[Any, Any, int]] = {}
    arm_h_norm_cpu: dict[str, dict[str, Any]] = {ak: {} for ak in trajs}
    accum: dict[str, dict[str, tuple[Any, Any, Any, int]]] = {ak: {} for ak in trajs}

    for sp_name, (s0, s1) in offsets.items():
        seq_sub = token_seqs[s0:s1]
        len_sub = valid_lens[s0:s1]
        targets = torch.tensor([seq_sub[r][1:] for r in range(s1 - s0)], dtype=torch.int64).reshape(-1)
        mask = torch.zeros((s1 - s0, t_len - 1), dtype=torch.bool)
        for rr in range(s1 - s0):
            vl = int(len_sub[rr]) - 1
            if vl > 0:
                mask[rr, :vl] = True
        m_flat = mask.reshape(-1)
        tgt_v = targets[m_flat]
        n_pos = int(tgt_v.shape[0])
        split_pos_info[sp_name] = (m_flat, tgt_v, n_pos)
        for ak, h_full in trajs.items():
            h_list = []
            h_sub = h_full[s0:s1]
            for i0 in range(0, s1 - s0, 16):
                i1 = min(s1 - s0, i0 + 16)
                hn = rms_norm_exact(h_sub[i0:i1, :-1, :].to(dev), norm_w_gpu).reshape(-1, d_model)
                h_list.append(hn.cpu())
            arm_h_norm_cpu[ak][sp_name] = torch.cat(h_list, dim=0)[m_flat].contiguous()
            accum[ak][sp_name] = (
                torch.full((n_pos,), -1e30, dtype=torch.float32),
                torch.zeros((n_pos,), dtype=torch.float32),
                torch.zeros((n_pos,), dtype=torch.float32),
                n_pos,
            )

    hf_logits_out = torch.empty((GEMMA4_VOCAB_SIZE,), device="cpu", dtype=torch.float32) if hf_final_h is not None else None

    for v0 in range(0, GEMMA4_VOCAB_SIZE, chunk_vocab):
        v1 = min(GEMMA4_VOCAB_SIZE, v0 + chunk_vocab)
        if emb_bin_path is not None:
            w_blk_gpu = _load_tensor_raw_slice(emb_bin_path, (GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE), "bf16", v0, v1).to(dev)
        else:
            _require(sf_reader is not None, "Missing SafeTensorsPreReader for BF16 LM head", GateFailureError)
            w_blk_gpu = sf_reader.get_slice_rows("model.language_model.embed_tokens.weight", v0, v1).to(dev)  # type: ignore[union-attr]

        if hf_logits_out is not None and hf_final_h is not None:
            lg_hf = f_nn.linear(hf_final_h, w_blk_gpu).float().squeeze(0)
            if softcap > 0.0:
                lg_hf = softcap * torch.tanh(lg_hf / softcap)
            hf_logits_out[v0:v1] = lg_hf.cpu()

        for ak in trajs:
            for sp_name in offsets:
                _, tgt_v, n_pos = split_pos_info[sp_name]
                if n_pos == 0:
                    continue
                hb_cpu = arm_h_norm_cpu[ak][sp_name]
                m_log, s_exp, t_log, _ = accum[ak][sp_name]
                for p0 in range(0, n_pos, 4096):
                    p1 = min(n_pos, p0 + 4096)
                    lg = f_nn.linear(hb_cpu[p0:p1].to(dev), w_blk_gpu).float()
                    if softcap > 0.0:
                        lg = softcap * torch.tanh(lg / softcap)
                    c_max = lg.max(dim=-1).values
                    prev_m = m_log[p0:p1].to(dev)
                    new_m = torch.maximum(prev_m, c_max)
                    se_new = s_exp[p0:p1].to(dev) * torch.exp(prev_m - new_m) + torch.exp(lg - new_m.unsqueeze(1)).sum(dim=-1)
                    m_log[p0:p1] = new_m.cpu()
                    s_exp[p0:p1] = se_new.cpu()
                    tv_p = tgt_v[p0:p1].to(dev)
                    in_rng = (tv_p >= v0) & (tv_p < v1)
                    if bool(in_rng.any().item()):
                        idx_r = torch.nonzero(in_rng, as_tuple=False).flatten()
                        t_log[p0:p1][idx_r.cpu()] = lg[idx_r, tv_p[idx_r] - v0].cpu()
        del w_blk_gpu

    results: dict[str, dict[str, dict[str, float]]] = {}
    for ak in trajs:
        results[ak] = {}
        for sp_name in offsets:
            m_log, s_exp, t_log, n_pos = accum[ak][sp_name]
            lse = m_log + torch.log(s_exp)
            loss_sum = float((lse - t_log).sum().item())
            results[ak][sp_name] = compute_uniform_token_nll(loss_sum, n_pos)

    return results, (hf_logits_out.numpy() if hf_logits_out is not None else None)


def run_cpu_selftest() -> int:
    """Run zero-GPU deterministic unit checks and mock verdict/report dry-run."""
    print("[cpu-selftest] Scanning script hygiene and AST...")
    scan_python_ast_and_hygiene(Path(__file__).resolve())

    print("[cpu-selftest] Verifying exact pure-Q orthogonality and [16, 11, 4] codewords...")
    verify_orthogonal_q(block_h4_matrix_q(), "Block-H4")
    verify_orthogonal_q(had163_matrix_q(), "Sloane Had.16.3")
    min_d = verify_ext_hamming_16_11_4_distance()

    print("[cpu-selftest] Verifying Hamming(72, 64) SECDED + .slgb v3 header CRC32...")
    rng = random.Random(193)
    for _ in range(32):
        w64 = rng.getrandbits(64)
        ecc = secded72_encode_u64(w64)
        healed, st0 = secded72_decode_heal_u64(w64, ecc)
        _require(st0 == 0 and healed == w64, "SECDED clean word failed", GateFailureError)
        b = rng.randrange(64)
        h1, st1 = secded72_decode_heal_u64(w64 ^ (1 << b), ecc)
        _require(st1 == 1 and h1 == w64, f"SECDED SEC failed on bit {b}", GateFailureError)
        b2 = (b + 17) % 64
        _, st2 = secded72_decode_heal_u64(w64 ^ (1 << b) ^ (1 << b2), ecc)
        _require(st2 == 2, "SECDED DED detection failed", GateFailureError)

    dummy_hdr = b"SLG4" + b"\x00" * 132
    crc = compute_slgb_v3_header_crc32(dummy_hdr)
    _require(crc != 0, "CRC32 unexpectedly zero", GateFailureError)

    print("[cpu-selftest] Verifying BOS=2 fail-closed negative control...")
    bad_raised = False
    try:
        verify_bos_sequences([[1, 100, 200]], "neg_bos")
    except BosContractError:
        bad_raised = True
    _require(bad_raised, "Expected BosContractError on non-2 BOS token", GateFailureError)

    print("[cpu-selftest] Verifying mock PREREG/verdict/report dry-run...")
    prereg_real = read_json_strict(track_dir() / PREREG_FILENAME)
    mock_sqnr = {
        ARM_CONTIG_BH4: [20.0 + 0.02 * i for i in range(GEMMA4_NUM_LAYERS)],
        ARM_SLOANE_HAD163: [21.0 + 0.02 * i for i in range(GEMMA4_NUM_LAYERS)],
        ARM_U1_ACTGRAM_EF: [22.0 + 0.02 * i for i in range(GEMMA4_NUM_LAYERS)],
    }
    mock_ple_sqnr = {
        ARM_CONTIG_BH4: 24.0,
        ARM_SLOANE_HAD163: 24.5,
        ARM_U1_ACTGRAM_EF: 29.0,
    }
    mock_nll = {
        "eval_precision_parity": "exact_slgb_quantized",
        "ref_bf16": {"wt2_eval": {"nll": 2.40, "ppl": 11.02, "target_tokens": 12240}, "gsm8k_eval": {"nll": 1.60, "ppl": 4.95, "target_tokens": 11701}},
        ARM_CONTIG_BH4: {"wt2_eval": {"nll": 2.65, "ppl": 14.15, "target_tokens": 12240}, "gsm8k_eval": {"nll": 1.80, "ppl": 6.05, "target_tokens": 11701}},
        ARM_SLOANE_HAD163: {"wt2_eval": {"nll": 2.55, "ppl": 12.81, "target_tokens": 12240}, "gsm8k_eval": {"nll": 1.72, "ppl": 5.58, "target_tokens": 11701}},
        ARM_U1_ACTGRAM_EF: {"wt2_eval": {"nll": 2.49, "ppl": 12.06, "target_tokens": 12240}, "gsm8k_eval": {"nll": 1.68, "ppl": 5.37, "target_tokens": 11701}},
        "arm_c_bf16_head_ablation": {"wt2_eval": {"nll": 2.47, "ppl": 11.82, "target_tokens": 12240}, "gsm8k_eval": {"nll": 1.66, "ppl": 5.26, "target_tokens": 11701}},
    }
    mock_bench = {
        "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "rot0_ablation_scope": "kernel_timing_only_block_h4_kernels_on_rot1_slgb",
        "b1_k1_g32_t128_ms": 11.0,
        "b1_k1_g32_t128_toks": 90.9,
        "rot0_b1_k1_g32_t128_toks": 91.2,
        "b1_k2_g32_t128_ms": 13.5,
        "b1_k2_g32_t128_toks": 74.1,
        "b1_adaptive_toks": 0.0,
        "b1_adaptive_mean_k": 1.0,
        "b16_k1_g32_t128_ms": 48.0,
        "b16_k1_g32_t128_toks": 333.3,
        "dynamic_vram_delta_bytes_1k": 0,
        "alloc_check_scope": "cuda_graph_1000step_zero_dynamic_alloc_and_cudaMemGetInfo_delta_0",
        "exact_128k_alloc_mib": 4862.26,
        "arena_128k_layout_with_ecc72_mib": 4862.82,
        "device_mem_info_128k_mib": 5266.06,
        "kv_128k_probe_scope": "synthetic_bf16_kv_prefill_plus_pos131068_131071_decode_addressing_and_static_arena_fit",
        "secded_sec_cnt": 0,
        "secded_ded_cnt": 0,
        "iris_poisoned": 0,
        "slgb_verify_passed": True,
        "slgb_tamper_rejected": True,
        "live_ded_rollback_passed": True,
        "selftest_fault_counts": {"b1_sec": 3, "b16_sec": 4, "ecc_sec": 1, "ded_rollback": 3, "iris_trap": 1, "last_syndrome_nonzero": True},
        "ecc_scope": {
            "protected_u4_weight_bytes": 2321940480,
            "persisted_ecc72_bytes": 290242560,
            "fp16_scales_unprotected_bytes": 290242560,
            "norms_f32_unprotected_bytes": 2240680,
            "kv_128k_unprotected_bytes": 2168455168,
            "act_scratch_unprotected_bytes": 25165824,
            "register_heal_only_no_hbm_scrub": True,
            "all_u4_tiles_covered": True,
        },
        "nvml_arms": {
            "b1_k1_g32_t128": {"nvml_avg_power_w": 80.0, "nvml_window_toks": 80.0, "nvml_window_duration_s": 1.5, "energy_j_per_tok": 1.0, "energy_tok_per_j": 1.0, "energy_wh_run": 0.03, "peak_temp_c": 66.0, "nvml_samples": 150, "nvml_hz": 100.0},
            "b1_k2_g32_t128": {"nvml_avg_power_w": 80.0, "nvml_window_toks": 64.0, "nvml_window_duration_s": 1.5, "energy_j_per_tok": 1.25, "energy_tok_per_j": 0.8, "energy_wh_run": 0.03, "peak_temp_c": 67.0, "nvml_samples": 150, "nvml_hz": 100.0},
            "b16_k1_g32_t128": {"nvml_avg_power_w": 80.0, "nvml_window_toks": 400.0, "nvml_window_duration_s": 1.5, "energy_j_per_tok": 0.2, "energy_tok_per_j": 5.0, "energy_wh_run": 0.03, "peak_temp_c": 68.0, "nvml_samples": 150, "nvml_hz": 100.0},
        },
    }
    mock_sass = {
        "targets": {
            t: {"ptx_entries": 22, "cuobj_entries": 22, "ptx_max_reg": 48, "cuobj_max_reg": 48, "max_stack_bytes": 0, "max_spill_stores": 0, "max_spill_loads": 0, "max_local_bytes": 0, "ldl_stl_count": 0, "sass_bytes": 1024, "passed": True}
            for t in ("bench", "obj", "so")
        },
        "all_passed": True,
    }
    mock_parity = {
        "passed": True,
        "cosine_sim": 0.99999,
        "max_abs_diff": 5e-4,
        "prompt_len": 5,
        "b2_slgb_cosine": 0.99998,
        "b2_slgb_max_abs_diff": 6e-4,
        "b2_prompt_len": 3,
        "hf_bf16_cosine": 0.985,
        "hf_bf16_max_abs_diff": 1.2,
        "hf_bf16_top1_cuda": 2,
        "hf_bf16_top1_hf": 2,
        "hf_bf16_top5_overlap": 4,
        "hf_bf16_top10_overlap": 8,
    }
    mv = evaluate_s193_verdict(
        prereg_real,
        file_sha256(track_dir() / PREREG_FILENAME),
        mock_sqnr,
        mock_ple_sqnr,
        mock_nll,
        mock_bench,
        {"stream_layer_by_layer": True, "peak_cpu_rss_gib": 2.1, "peak_gpu_vram_gib": 1.8, "loopcd_promoted": False},
        mock_parity,
        mock_sass,
    )
    _require(mv["u1_decision"] == "PROMOTE_U1" and all(v == "PASS" for v in mv["kill_gates"].values()), "Mock verdict mismatch", GateFailureError)
    rep = render_stage1_report(mv)
    _require("PROMOTE_U1" in rep and NVML_MANDATORY_DISCLAIMER in rep and "\r" not in rep, "Mock report invalid", GateFailureError)
    # R5 negative controls: verify degraded Arm C triggers KEEP_HAD163_ONLY and degraded B+C triggers KILL_FALSIFIED
    bad_sqnr = dict(mock_sqnr)
    bad_sqnr[ARM_U1_ACTGRAM_EF] = [18.0 for _ in range(GEMMA4_NUM_LAYERS)]
    keep_v = evaluate_s193_verdict(
        prereg_real,
        mv["prereg_sha256"],
        bad_sqnr,
        mock_ple_sqnr,
        mock_nll,
        mock_bench,
        {"stream_layer_by_layer": True, "peak_cpu_rss_gib": 2.1, "peak_gpu_vram_gib": 1.8, "loopcd_promoted": False},
        mock_parity,
        mock_sass,
    )
    _require(keep_v["u1_decision"] == "KEEP_HAD163_ONLY" and keep_v["kill_gates"]["KG-E4B-2"] == "FAIL", "Mock KEEP_HAD163_ONLY negative control failed", GateFailureError)
    bad_sqnr[ARM_SLOANE_HAD163] = [19.0 for _ in range(GEMMA4_NUM_LAYERS)]
    bad_v = evaluate_s193_verdict(
        prereg_real,
        mv["prereg_sha256"],
        bad_sqnr,
        mock_ple_sqnr,
        mock_nll,
        mock_bench,
        {"stream_layer_by_layer": True, "peak_cpu_rss_gib": 2.1, "peak_gpu_vram_gib": 1.8, "loopcd_promoted": False},
        mock_parity,
        mock_sass,
    )
    _require(bad_v["u1_decision"] == "KILL_FALSIFIED" and bad_v["kill_gates"]["KG-E4B-2"] == "FAIL", "Mock KILL_FALSIFIED negative control failed", GateFailureError)
    hold_parity = dict(mock_parity, passed=False, hf_bf16_cosine=0.882)
    hold_v = evaluate_s193_verdict(
        prereg_real,
        mv["prereg_sha256"],
        mock_sqnr,
        mock_ple_sqnr,
        mock_nll,
        mock_bench,
        {"stream_layer_by_layer": True, "peak_cpu_rss_gib": 2.1, "peak_gpu_vram_gib": 1.8, "loopcd_promoted": False},
        hold_parity,
        mock_sass,
    )
    _require(
        hold_v["u1_decision"] == "HOLD_KG1_HF_COSINE"
        and hold_v["kill_gates"]["KG-E4B-1"] == "FAIL"
        and hold_v["kill_gates"]["KG-E4B-2"] == "PASS"
        and hold_v["kill_gates"]["KG-E4B-3"] == "PASS",
        "Mock HOLD_KG1_HF_COSINE negative control failed",
        GateFailureError,
    )
    print(f"CPU_SELFTEST_OK d_min={min_d} mock_decision={mv['u1_decision']} neg_decision={bad_v['u1_decision']} hold_decision={hold_v['u1_decision']}")
    return 0


def _load_hf_decoder_layer_from_cpu(text_cfg: Any, layer_idx: int, w_cpu: dict[str, Any], dev: Any, dtype: Any) -> Any:
    """Instantiate real HF Gemma4TextDecoderLayer and strict-load exact state_dict weights."""
    import torch
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextDecoderLayer

    is_shared = layer_idx >= GEMMA4_FIRST_SHARED_LAYER
    layer_hf = Gemma4TextDecoderLayer(text_cfg, layer_idx=layer_idx)
    sd_map: dict[str, Any] = {
        "input_layernorm.weight": w_cpu["in_nw"],
        "self_attn.q_norm.weight": w_cpu["q_norm"],
        "post_attention_layernorm.weight": w_cpu["pa_nw"],
        "pre_feedforward_layernorm.weight": w_cpu["pf_nw"],
        "post_feedforward_layernorm.weight": w_cpu["pff_nw"],
        "post_per_layer_input_norm.weight": w_cpu["ppl_nw"],
        "layer_scalar": torch.tensor([float(w_cpu["layer_scalar"])], dtype=dtype),
        "self_attn.q_proj.weight": w_cpu["q_proj"],
        "self_attn.o_proj.weight": w_cpu["o_proj"],
        "mlp.gate_proj.weight": w_cpu["gate_proj"],
        "mlp.up_proj.weight": w_cpu["up_proj"],
        "mlp.down_proj.weight": w_cpu["down_proj"],
        "per_layer_input_gate.weight": w_cpu["ple_gate"],
        "per_layer_projection.weight": w_cpu["ple_proj"],
    }
    if not is_shared:
        sd_map["self_attn.k_norm.weight"] = w_cpu["k_norm"]
        sd_map["self_attn.k_proj.weight"] = w_cpu["k_proj"]
        sd_map["self_attn.v_proj.weight"] = w_cpu["v_proj"]
    layer_hf.load_state_dict(sd_map, strict=True)
    return layer_hf.to(device=dev, dtype=dtype).eval()


def _torch_selftest_cuda_body(dev: Any, snap: Path) -> float:
    """Isolated frame executing PyTorch CUDA parity (sliding + full + shared) and max-shape stress checks."""
    import torch
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextDecoderLayer, Gemma4TextRotaryEmbedding

    print("[torch-selftest] Gate 3: Sliding + Full + Shared Gemma4TextDecoderLayer parity vs HF transformers...")
    text_cfg, inv_slide, inv_full = build_e4b_rope_tensors(snap)
    text_cfg._attn_implementation = "eager"
    rope_hf = Gemma4TextRotaryEmbedding(text_cfg).to(dev)
    torch.manual_seed(193002)
    b_t, t_t = 1, 520  # > GEMMA4_SLIDING_WINDOW=512 to exercise sliding window masking!
    x_t = torch.randn((b_t, t_t, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32) * 0.25
    ple_t = torch.randn((b_t, t_t, GEMMA4_PLE_DIM), device=dev, dtype=torch.float32) * 0.25
    pos_ids = torch.arange(t_t, device=dev).unsqueeze(0).expand(b_t, t_t)
    mask_map = {
        "full_attention": create_causal_mask(config=text_cfg, inputs_embeds=x_t, attention_mask=None, cache=None, position_ids=pos_ids),
        "sliding_attention": create_sliding_window_causal_mask(config=text_cfg, inputs_embeds=x_t, attention_mask=None, cache=None, position_ids=pos_ids),
    }

    shared_kv_hf: dict[str, Any] = {}
    stored_kv_ours: dict[str, tuple[Any, Any]] = {}
    layer_cases = (
        (22, "sliding_attention", inv_slide, False, GEMMA4_SLIDING_WINDOW),
        (23, "full_attention", inv_full, False, None),
        (25, "sliding_attention", inv_slide, True, GEMMA4_SLIDING_WINDOW),
        (29, "full_attention", inv_full, True, None),
    )
    for l_idx, l_type, inv_f, is_sh, sw in layer_cases:
        layer_hf = Gemma4TextDecoderLayer(text_cfg, layer_idx=l_idx).to(dev).eval()
        for p in layer_hf.parameters():
            if p.ndim >= 2:
                torch.nn.init.normal_(p, mean=0.0, std=0.02)
            elif p.numel() == 1:
                torch.nn.init.constant_(p, 0.85)
            else:
                torch.nn.init.uniform_(p, 0.8, 1.2)
        cos_f, sin_f = rope_hf(x_t, pos_ids, l_type)
        with torch.no_grad():
            y_hf = layer_hf(
                x_t,
                per_layer_input=ple_t,
                shared_kv_states=shared_kv_hf,
                position_embeddings=(cos_f, sin_f),
                attention_mask=mask_map[l_type],
                position_ids=pos_ids,
            )
            sd = layer_hf.state_dict()
            w_d = {
                "in_nw": sd["input_layernorm.weight"],
                "q_norm": sd["self_attn.q_norm.weight"],
                "pa_nw": sd["post_attention_layernorm.weight"],
                "pf_nw": sd["pre_feedforward_layernorm.weight"],
                "pff_nw": sd["post_feedforward_layernorm.weight"],
                "ppl_nw": sd["post_per_layer_input_norm.weight"],
                "layer_scalar": float(sd["layer_scalar"].item()),
                "q_proj": sd["self_attn.q_proj.weight"],
                "o_proj": sd["self_attn.o_proj.weight"],
                "gate_proj": sd["mlp.gate_proj.weight"],
                "up_proj": sd["mlp.up_proj.weight"],
                "down_proj": sd["mlp.down_proj.weight"],
                "ple_gate": sd["per_layer_input_gate.weight"],
                "ple_proj": sd["per_layer_projection.weight"],
            }
            if not is_sh:
                w_d["k_norm"] = sd["self_attn.k_norm.weight"]
                w_d["k_proj"] = sd["self_attn.k_proj.weight"]
                w_d["v_proj"] = sd["self_attn.v_proj.weight"]
            # Also verify strict roundtrip loading through _load_hf_decoder_layer_from_cpu
            reloaded = _load_hf_decoder_layer_from_cpu(text_cfg, l_idx, w_d, dev, torch.float32)
            del reloaded
            y_ours, kv_out = eval_e4b_layer_torch(
                x_t, ple_t, w_d, cos_f, sin_f, is_sh, stored_kv_ours.get(l_type), sw
            )
            if not is_sh:
                stored_kv_ours[l_type] = kv_out
            diff = float((y_hf - y_ours).abs().max().item())
            _require(diff < 5e-4, f"Layer {l_idx} ({l_type}, shared={is_sh}) parity diff too large: {diff}", GateFailureError)
            print(f"  L{l_idx} ({l_type}, shared={is_sh}, T={t_t}): max_abs_diff={diff:.3e} OK")
        del layer_hf, w_d, sd, y_hf, y_ours
    del x_t, ple_t, pos_ids, mask_map, shared_kv_hf, stored_kv_ours, rope_hf, inv_slide, inv_full

    print("[torch-selftest] Gate 4: Vectorized SECDED72 + Max-shape Zero-Perm ActGram-EF SQNR + VRAM stress test...")
    q_chk = torch.randint(-8, 8, (4, 64), device=dev, dtype=torch.int8)
    u4_c, ecc_c = pack_q_nibble_uint4(q_chk)
    for gi in range(8):
        w_lo = int(u4_c[gi, 0]) | (int(u4_c[gi, 1]) << 32)
        w_hi = int(u4_c[gi, 2]) | (int(u4_c[gi, 3]) << 32)
        _require(int(ecc_c[gi]) == (secded72_encode_u64(w_lo) | (secded72_encode_u64(w_hi) << 8)), "CUDA SECDED72 pack mismatch", GateFailureError)
    del q_chk, u4_c, ecc_c

    rot_h4 = _rot_matrix_torch(0, dev, torch.float32)
    rot_h163 = _rot_matrix_torch(1, dev, torch.float32)
    t0 = time.monotonic()
    for m_d, k_d in ((GEMMA4_INTERM_SIZE, GEMMA4_HIDDEN_SIZE), (GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE)):
        x_corr = torch.randn((128, k_d), device=dev, dtype=torch.float32)
        scale_col = torch.linspace(0.5, 4.0, k_d, device=dev)
        x_corr[:, ::16] *= 5.0
        x_corr *= scale_col
        w_syn = (torch.randn((m_d, k_d), device=dev, dtype=torch.float32) * 0.02).to(torch.bfloat16)
        x_rot = rotate_last_dim(x_corr, rot_h163)
        h_rot = (x_rot.t() @ x_rot) / 128.0
        q_b = quantize_linear_g32(w_syn, ARM_SLOANE_HAD163, rot_h4, rot_h163, None, pack_bits=False)["w_hat_bf16"]
        q_c = quantize_linear_g32(w_syn, ARM_U1_ACTGRAM_EF, rot_h4, rot_h163, h_rot, pack_bits=True)
        y_ref = torch.nn.functional.linear(x_corr, w_syn.float())
        sq_b = sqnr_db(y_ref, torch.nn.functional.linear(x_corr, q_b.float()))
        sq_c = sqnr_db(y_ref, torch.nn.functional.linear(x_corr, q_c["w_hat_bf16"].float()))
        _require(sq_c > sq_b, f"Max-shape {(m_d, k_d)} ActGram-EF did not beat Had163 RTN: {sq_c:.2f} vs {sq_b:.2f}", GateFailureError)
        print(f"  shape={(m_d, k_d)}: Had163={sq_b:.2f} dB, ActGram-EF={sq_c:.2f} dB (+{sq_c - sq_b:.2f} dB)")
        del x_corr, scale_col, w_syn, x_rot, h_rot, q_b, q_c, y_ref
    dt_q = time.monotonic() - t0
    peak_vram_gb = float(torch.cuda.max_memory_allocated(dev)) / float(1024**3)
    _require(peak_vram_gb < 5.0, f"Selftest max-shape peak VRAM {peak_vram_gb:.2f} GiB >= 5.0 GiB", GateFailureError)
    print(f"  max-shape stress time={dt_q:.2f}s peak_vram={peak_vram_gb:.3f} GiB")
    return peak_vram_gb


def run_torch_selftest() -> int:
    """Preflight CUDA gate: tokenizer BOS, PREREG lock, SASS, HF parity, max-shape ActGram-EF, compiled sm_86 selftest."""
    import torch
    from transformers import AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA required for --torch-selftest", GateFailureError)
    dev = torch.device("cuda:0")
    snap = hf_model_snapshot_dir()
    _require(snap.is_dir(), f"Missing model snapshot: {snap}", GateFailureError)

    print("[torch-selftest] Gate 1: Verifying Gemma-4-E4B tokenizer BOS=2 contract...")
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    _require(tok.bos_token_id == GEMMA4_BOS_TOKEN_ID, f"Expected bos_token_id=2, got {tok.bos_token_id}", BosContractError)
    probe_ids = tok.encode("Hello world", add_special_tokens=True)
    _require(probe_ids[0] != GEMMA4_BOS_TOKEN_ID, "Tokenizer unexpectedly prepended BOS", GateFailureError)
    wt2 = build_disjoint_wt2_splits(tok)
    gsm = build_disjoint_gsm8k_splits(tok)
    verify_bos_sequences(wt2["cal_seqs"] + wt2["eval_seqs"], "wt2")
    verify_bos_sequences(gsm["cal_seqs"] + gsm["eval_seqs"], "gsm8k")

    print("[torch-selftest] Gate 2: Checking PREREG lock, SafeTensorsPreReader blobs, & SASS audit...")
    prereg_p = track_dir() / PREREG_FILENAME
    _require(prereg_p.is_file(), f"Missing locked PREREG: {prereg_p}", GateFailureError)
    _ = read_json_strict(prereg_p)
    prereg_sha = file_sha256(prereg_p)
    if PINNED_PREREG_SHA256 != "UNSET_PRE_LOCK":
        _require(prereg_sha == PINNED_PREREG_SHA256, "PREREG SHA mismatch against pinned constant", GateFailureError)
    with SafeTensorsPreReader(snap / "model.safetensors") as sf_chk:
        _require("blobs" in sf_chk.path.parts, "SafeTensorsPreReader did not resolve into blobs/", HygieneError)
    sass_audit = run_sass_audit_check()
    _require(bool(sass_audit["all_passed"]), "SASS audit failed in torch-selftest", GateFailureError)

    peak_vram_gb = _torch_selftest_cuda_body(dev, snap)

    print("[torch-selftest] Gate 5: Compiled sm_86 engine --selftest-gpu & NVML monitor test...")
    bench_bin = cuda_build_dir() / "s193_e4b_bench_sm86"
    _require(bench_bin.is_file(), f"Missing compiled CUDA binary: {bench_bin}", GateFailureError)
    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nvmon:
        r_gpu = subprocess.run([str(bench_bin), "--selftest-gpu"], check=False, capture_output=True, text=True)
        _require(r_gpu.returncode == 0, f"CUDA --selftest-gpu failed:\n{r_gpu.stderr}\n{r_gpu.stdout}", GateFailureError)
    nv_sum = nvmon.summary(tokens=100)
    _require(nv_sum["nvml_samples"] >= 1 and math.isfinite(nv_sum["nvml_avg_power_w"]), "NVML summary invalid", GateFailureError)

    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    rem = int(torch.cuda.memory_allocated(dev))
    _require(rem == 0, f"Isolated GPU teardown leaked {rem} bytes", GateFailureError)
    print(f"TORCH_SELFTEST_OK bos_contract=1 layer_parity=1 sass=1 vram_peak_gib={peak_vram_gb:.3f} leaked_bytes=0")
    return 0


def _spill_ple_for_arm(
    h_init_cpu: Any,
    all_seqs: list[list[int]],
    ple_map: dict[int, Any],
    ple_proj_w_gpu: Any,
    ple_proj_nw_gpu: Any,
    out_paths: list[Path],
    ple_tok_scale: float,
    ple_proj_scale: float,
    ple_in_scale: float,
    dev: Any,
) -> None:
    """Compute and spill 42 per-layer PLE tensors to NVMe binary files for one arm."""
    import torch

    n_tot, seq_len, _ = h_init_cpu.shape
    fhs = [open(p, "wb") for p in out_paths]
    try:
        for b0 in range(0, n_tot, 16):
            b1 = min(n_tot, b0 + 16)
            hb = h_init_cpu[b0:b1].to(dev)
            p_tok_b = (
                torch.stack(
                    [torch.stack([ple_map[t] for t in all_seqs[ri]], dim=0) for ri in range(b0, b1)],
                    dim=0,
                )
                .float()
                .to(dev)
                * ple_tok_scale
            ).view(b1 - b0, seq_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)
            ctx_raw = torch.nn.functional.linear(hb, ple_proj_w_gpu) * ple_proj_scale
            ctx_n = rms_norm_exact(ctx_raw.view(b1 - b0, seq_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw_gpu)
            comb_b = ((ctx_n + p_tok_b) * ple_in_scale).to(torch.bfloat16).cpu()
            for ll in range(GEMMA4_NUM_LAYERS):
                sl_u16 = comb_b[:, :, ll, :].contiguous().view(torch.uint16).numpy()
                fhs[ll].write(sl_u16.tobytes())
            del p_tok_b, ctx_raw, ctx_n, comb_b, hb
    finally:
        for fh in fhs:
            fh.close()


def _run_stage_a_streaming(dev: Any, t_run_start: float) -> dict[str, Any]:
    """Isolated Stage A frame streaming E4B layers with exact quantized-shipped eval + HF BF16 parity."""
    import numpy as np
    import torch
    from transformers import AutoTokenizer
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextRotaryEmbedding, KVSharingDict

    tdir = track_dir()
    prereg_p = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_p)
    prereg_sha = file_sha256(prereg_p)
    if PINNED_PREREG_SHA256 != "UNSET_PRE_LOCK":
        _require(prereg_sha == PINNED_PREREG_SHA256, "PREREG SHA mismatch against pinned digest", GateFailureError)

    snap = hf_model_snapshot_dir()
    sf_path = snap / "model.safetensors"
    sz, _, hsha, _ = safetensors_header_sha256(sf_path)
    _require(sz == SAFETENSORS_FILE_BYTES and hsha == SAFETENSORS_HEADER_SHA256, "model.safetensors mismatch", GateFailureError)

    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    _require(tok.bos_token_id == GEMMA4_BOS_TOKEN_ID, "Tokenizer bos_token_id != 2", BosContractError)
    wt2 = build_disjoint_wt2_splits(tok)
    gsm = build_disjoint_gsm8k_splits(tok)

    cal_seqs = wt2["cal_seqs"] + gsm["cal_seqs"]
    cal_lens = wt2["cal_lens"] + gsm["cal_lens"]
    eval_seqs = wt2["eval_seqs"] + gsm["eval_seqs"]
    eval_lens = wt2["eval_lens"] + gsm["eval_lens"]
    all_seqs = cal_seqs + eval_seqs
    all_lens = cal_lens + eval_lens
    n_cal = len(cal_seqs)
    n_tot = len(all_seqs)
    seq_len = WT2_SEQ_LEN
    split_offsets = {
        "wt2_cal": (0, WT2_NUM_SEQS),
        "gsm8k_cal": (WT2_NUM_SEQS, n_cal),
        "wt2_eval": (n_cal, n_cal + WT2_NUM_SEQS),
        "gsm8k_eval": (n_cal + WT2_NUM_SEQS, n_tot),
    }

    prompt_parity_ids = [GEMMA4_BOS_TOKEN_ID, 107, 236743, 818, 2248]
    prompt_b2_ids = [[GEMMA4_BOS_TOKEN_ID, 107, 236743], [GEMMA4_BOS_TOKEN_ID, 818, 2248]]
    unique_toks = sorted({t for s in all_seqs for t in s} | set(prompt_parity_ids) | {t for r in prompt_b2_ids for t in r})
    peak_rss_mib = read_rss_mib()
    peak_vram_bytes = 0

    def _track_mem() -> None:
        nonlocal peak_rss_mib, peak_vram_bytes
        peak_rss_mib = max(peak_rss_mib, read_rss_mib())
        peak_vram_bytes = max(peak_vram_bytes, int(torch.cuda.max_memory_allocated(dev)))

    text_cfg, inv_slide, inv_full = build_e4b_rope_tensors(snap)
    text_cfg._attn_implementation = "eager"
    pos_all = torch.arange(seq_len, device=dev, dtype=torch.float32).view(1, seq_len, 1)
    emb_s = pos_all * inv_slide.to(dev).view(1, 1, -1)
    emb_f = pos_all * inv_full.to(dev).view(1, 1, -1)
    cos_slide = emb_s.cos().repeat(1, 1, 2).expand(16, -1, -1).contiguous()
    sin_slide = emb_s.sin().repeat(1, 1, 2).expand(16, -1, -1).contiguous()
    cos_full = emb_f.cos().repeat(1, 1, 2).expand(16, -1, -1).contiguous()
    sin_full = emb_f.sin().repeat(1, 1, 2).expand(16, -1, -1).contiguous()

    rot_h4 = _rot_matrix_torch(0, dev, torch.float32)
    rot_h163 = _rot_matrix_torch(1, dev, torch.float32)

    rel_dir = slgb_release_dir()
    rel_dir.mkdir(parents=True, exist_ok=True)
    for stale in rel_dir.glob("s193_*"):
        if stale.is_dir():
            shutil.rmtree(stale, ignore_errors=True)

    slgb_path = rel_dir / "gemma4_e4b_u1_g32.slgb"
    writer = SlgbV3StreamWriter(slgb_path)

    try:
        with SafeTensorsPreReader(sf_path) as sf, tempfile.TemporaryDirectory(prefix="s193_stream_", dir=str(rel_dir)) as cache_s:
            cache_dir = Path(cache_s)
            print(f"[stage-a] Streaming unique embeddings ({len(unique_toks)}/{GEMMA4_VOCAB_SIZE} rows) via pread...")
            emb_map_ref = load_row_subsets_safetensors(sf, "model.language_model.embed_tokens.weight", unique_toks, chunk_rows=32768)
            ple_map = load_row_subsets_safetensors(sf, "model.language_model.embed_tokens_per_layer.weight", unique_toks, chunk_rows=16384)
            _track_mem()

            emb_scale = math.sqrt(float(GEMMA4_HIDDEN_SIZE))
            ple_tok_scale = math.sqrt(float(GEMMA4_PLE_DIM))
            ple_proj_scale = 1.0 / math.sqrt(float(GEMMA4_HIDDEN_SIZE))
            ple_in_scale = 1.0 / math.sqrt(2.0)

            h_init_ref = torch.empty((n_tot, seq_len, GEMMA4_HIDDEN_SIZE), dtype=torch.bfloat16, device="cpu")
            for r_i, s_ids in enumerate(all_seqs):
                h_init_ref[r_i] = (torch.stack([emb_map_ref[t] for t in s_ids], dim=0).float() * emb_scale).to(torch.bfloat16)

            prompt_ple = torch.stack([ple_map[t] for t in prompt_parity_ids], dim=0).float() * ple_tok_scale
            prompt_raw_emb = torch.stack([emb_map_ref[t] for t in prompt_parity_ids], dim=0).to(dev)
            prompt_hid_init_bf16 = (prompt_raw_emb.float() * emb_scale).to(torch.bfloat16).unsqueeze(0).cpu()
            prompt_b2_ple = torch.stack(
                [torch.stack([ple_map[t] for t in row], dim=0) for row in prompt_b2_ids], dim=0
            ).float() * ple_tok_scale
            del emb_map_ref, prompt_raw_emb

            ple_proj_w = sf.get_tensor("model.language_model.per_layer_model_projection.weight").to(dev)
            ple_proj_nw = sf.get_tensor("model.language_model.per_layer_projection_norm.weight").to(dev)
            final_nw = sf.get_tensor("model.language_model.norm.weight").to(dev)

            # Exact HF BF16 PLE for the 5-token prompt parity pass
            ctx_p_hf = torch.nn.functional.linear(prompt_hid_init_bf16.to(dev), ple_proj_w) * ple_proj_scale
            ctx_p_hf_n = rms_norm_exact(ctx_p_hf.view(1, len(prompt_parity_ids), GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw)
            prompt_ple_hf = (
                (ctx_p_hf_n + prompt_ple.view(1, len(prompt_parity_ids), GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM).to(dev)) * ple_in_scale
            ).to(torch.bfloat16).cpu()
            del ctx_p_hf, ctx_p_hf_n

            # Spill BF16 Ref PLE tensors once (reused in Pass 1 cal & Pass 2 Ref + SQNR reference)
            ple_ref_paths = [cache_dir / f"ple_ref_{l:02d}.bin" for l in range(GEMMA4_NUM_LAYERS)]
            _spill_ple_for_arm(
                h_init_ref, all_seqs, ple_map, ple_proj_w, ple_proj_nw, ple_ref_paths,
                ple_tok_scale, ple_proj_scale, ple_in_scale, dev,
            )
            _track_mem()

            # Pass 1 (Ref BF16 on cal ONLY) to collect calibration-only h_lm_cal for tied embed_tokens/lm_head U-1
            print("[stage-a] Pass 1 (Ref BF16 cal-only) collecting h_lm_cal for tied embed_tokens/lm_head U-1...")
            h_ref_cal = h_init_ref[:n_cal].clone()
            kv_cal_ref: dict[int, Any] = {}
            for l_idx in range(GEMMA4_NUM_LAYERS):
                is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
                is_full = (l_idx % 6) == 5
                sw = None if is_full else GEMMA4_SLIDING_WINDOW
                kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
                save_kv_dir = cache_dir if l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL) else None
                ple_c_l = _load_tensor_raw_slice(ple_ref_paths[l_idx], (n_tot, seq_len, GEMMA4_PLE_DIM), "bf16", 0, n_cal)
                w_cpu = _load_single_layer_weights(sf, l_idx)
                w_ref_gpu = {k: (v.to(dev) if isinstance(v, torch.Tensor) else v) for k, v in w_cpu.items()}
                h_ref_cal, kv_o, _ = _eval_batches_layer(
                    h_ref_cal,
                    ple_c_l,
                    w_ref_gpu,
                    cos_full if is_full else cos_slide,
                    sin_full if is_full else sin_slide,
                    is_shared,
                    kv_cal_ref.get(kv_slot),
                    sw,
                    dev,
                    save_kv_to_dir=save_kv_dir,
                    kv_tag=f"p1_ref_L{l_idx}",
                )
                if not is_shared and kv_o is not None:
                    kv_cal_ref[kv_slot] = kv_o
                del w_ref_gpu, w_cpu, ple_c_l
            for kv_d in kv_cal_ref.values():
                for kp_key in ("k_path", "v_path"):
                    if isinstance(kv_d, dict) and kp_key in kv_d and Path(kv_d[kp_key]).exists():
                        Path(kv_d[kp_key]).unlink()
            del kv_cal_ref

            h_lm_cal = torch.zeros((GEMMA4_HIDDEN_SIZE, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32)
            for b0 in range(0, n_cal, 16):
                b1 = min(n_cal, b0 + 16)
                hn = rms_norm_exact(h_ref_cal[b0:b1].to(dev), final_nw)
                mask_c = torch.zeros((b1 - b0, seq_len), device=dev, dtype=torch.bool)
                for rr in range(b1 - b0):
                    mask_c[rr, : int(cal_lens[b0 + rr])] = True
                xr_fin = rotate_last_dim(hn.reshape(-1, GEMMA4_HIDDEN_SIZE)[mask_c.reshape(-1)].float(), rot_h163)
                h_lm_cal.addmm_(xr_fin.t(), xr_fin)
                del hn, mask_c, xr_fin
            h_lm_cal.div_(float(max(1, sum(cal_lens))))
            del h_ref_cal
            gc.collect()
            _track_mem()

            # Quantize tied embed_tokens/lm_head [262144, 2560] in 32K chunks -> NVMe .bin + unique row cache
            print("[stage-a] Quantizing tied embed_tokens/lm_head across Arm A/B/C (4.500 bpw)...")
            emb_bin_paths = {arm: cache_dir / f"emb_{arm}.bin" for arm in ALL_ARMS}
            emb_fhs = {arm: open(p, "wb") for arm, p in emb_bin_paths.items()}
            lm_u4_path = cache_dir / "lm_u4.bin"
            lm_sc_path = cache_dir / "lm_sc.bin"
            lm_ecc_path = cache_dir / "lm_ecc.bin"
            lm_u4_fh = open(lm_u4_path, "wb")
            lm_sc_fh = open(lm_sc_path, "wb")
            lm_ecc_fh = open(lm_ecc_path, "wb")
            emb_map_arms: dict[str, dict[int, Any]] = {arm: {} for arm in ALL_ARMS}
            uid_t = torch.as_tensor(unique_toks, dtype=torch.int64)
            try:
                for r0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
                    r1 = min(GEMMA4_VOCAB_SIZE, r0 + 32768)
                    sel = uid_t[(uid_t >= r0) & (uid_t < r1)]
                    w_blk_gpu = sf.get_slice_rows("model.language_model.embed_tokens.weight", r0, r1).to(dev)
                    for arm in ALL_ARMS:
                        q_res = quantize_linear_g32(
                            w_blk_gpu,
                            arm,
                            rot_h4,
                            rot_h163,
                            h_lm_cal if arm == ARM_U1_ACTGRAM_EF else None,
                            pack_bits=(arm == ARM_U1_ACTGRAM_EF),
                        )
                        w_hat_gpu = q_res["w_hat_bf16"]
                        emb_fhs[arm].write(w_hat_gpu.cpu().contiguous().view(torch.uint16).numpy().tobytes())
                        if sel.numel() > 0:
                            picked = w_hat_gpu[sel.to(dev) - r0].cpu()
                            for uid_v, row_t in zip(sel.tolist(), picked):
                                emb_map_arms[arm][int(uid_v)] = row_t
                            del picked
                        if arm == ARM_U1_ACTGRAM_EF:
                            lm_u4_fh.write(q_res["u4_np"].tobytes())
                            lm_sc_fh.write(q_res["sc_u16"].tobytes())
                            lm_ecc_fh.write(q_res["ecc_u16"].tobytes())
                        del q_res, w_hat_gpu
                    del w_blk_gpu
            finally:
                for fh in emb_fhs.values():
                    fh.close()
                for fh in (lm_u4_fh, lm_sc_fh, lm_ecc_fh):
                    fh.close()
            del h_lm_cal, uid_t

            # Build per-arm quantized h_init, quantize per_layer_model_projection, measure eval SQNR, spill per-arm PLE
            h_init_arms: dict[str, Any] = {}
            for arm in ALL_ARMS:
                h_a = torch.empty((n_tot, seq_len, GEMMA4_HIDDEN_SIZE), dtype=torch.bfloat16, device="cpu")
                em = emb_map_arms[arm]
                for r_i, s_ids in enumerate(all_seqs):
                    h_a[r_i] = (torch.stack([em[t] for t in s_ids], dim=0).float() * emb_scale).to(torch.bfloat16)
                h_init_arms[arm] = h_a
            del emb_map_arms

            h_ple_cal = torch.zeros((GEMMA4_HIDDEN_SIZE, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32)
            for b0 in range(0, n_cal, 16):
                b1 = min(n_cal, b0 + 16)
                hb_c = h_init_arms[ARM_U1_ACTGRAM_EF][b0:b1].to(dev)
                mask_p = torch.zeros((b1 - b0, seq_len), device=dev, dtype=torch.bool)
                for rr in range(b1 - b0):
                    mask_p[rr, : int(cal_lens[b0 + rr])] = True
                xr_p = rotate_last_dim(hb_c.float().reshape(-1, GEMMA4_HIDDEN_SIZE)[mask_p.reshape(-1)], rot_h163)
                h_ple_cal.addmm_(xr_p.t(), xr_p)
                del hb_c, mask_p, xr_p
            h_ple_cal.div_(float(max(1, sum(cal_lens))))

            sqnr_ple_proj: dict[str, float] = {}
            ple_mod_w_arms: dict[str, Any] = {}
            ple_mod_u4 = None
            ple_mod_sc = None
            ple_mod_ecc = None
            for arm in ALL_ARMS:
                q_ple = quantize_linear_g32(
                    ple_proj_w,
                    arm,
                    rot_h4,
                    rot_h163,
                    h_ple_cal if arm == ARM_U1_ACTGRAM_EF else None,
                    pack_bits=(arm == ARM_U1_ACTGRAM_EF),
                )
                ple_mod_w_arms[arm] = q_ple["w_hat_bf16"]
                if arm == ARM_U1_ACTGRAM_EF:
                    ple_mod_u4 = q_ple["u4_np"]
                    ple_mod_sc = q_ple["sc_u16"]
                    ple_mod_ecc = q_ple["ecc_u16"]
                del q_ple

                # Exact FP64 held-out eval Output SQNR for per_layer_model_projection
                sig_sum = 0.0
                err_sum = 0.0
                for b0 in range(n_cal, n_tot, 16):
                    b1 = min(n_tot, b0 + 16)
                    hb_ev = h_init_ref[b0:b1].to(dev)
                    y_ref_p = (torch.nn.functional.linear(hb_ev, ple_proj_w) * ple_proj_scale).to(torch.float64)
                    y_arm_p = (torch.nn.functional.linear(hb_ev, ple_mod_w_arms[arm]) * ple_proj_scale).to(torch.float64)
                    sig_sum += float(torch.sum(y_ref_p * y_ref_p).item())
                    err_sum += float(torch.sum((y_ref_p - y_arm_p) ** 2).item())
                    del hb_ev, y_ref_p, y_arm_p
                sqnr_ple_proj[arm] = 120.0 if err_sum <= 1e-30 else (10.0 * math.log10(sig_sum / err_sum))

            ple_arm_paths: dict[str, list[Path]] = {}
            for arm in ALL_ARMS:
                ple_arm_paths[arm] = [cache_dir / f"ple_{arm}_{l:02d}.bin" for l in range(GEMMA4_NUM_LAYERS)]
                _spill_ple_for_arm(
                    h_init_arms[arm], all_seqs, ple_map, ple_mod_w_arms[arm], ple_proj_nw, ple_arm_paths[arm],
                    ple_tok_scale, ple_proj_scale, ple_in_scale, dev,
                )
            del ple_map, ple_proj_w, ple_mod_w_arms, h_ple_cal
            _track_mem()

            traj: dict[str, Any] = {
                "ref": h_init_ref,
                ARM_CONTIG_BH4: h_init_arms[ARM_CONTIG_BH4],
                ARM_SLOANE_HAD163: h_init_arms[ARM_SLOANE_HAD163],
                ARM_U1_ACTGRAM_EF: h_init_arms[ARM_U1_ACTGRAM_EF],
            }
            del h_init_ref, h_init_arms
            gc.collect()

            # Setup HF Transformers Gemma4TextDecoderLayer streaming for live BF16 prompt ground truth
            rope_hf = Gemma4TextRotaryEmbedding(text_cfg).to(dev)
            h_hf_prompt = prompt_hid_init_bf16.to(dev)
            pos_hf = torch.arange(len(prompt_parity_ids), device=dev).unsqueeze(0)
            mask_hf_map = {
                "full_attention": create_causal_mask(config=text_cfg, inputs_embeds=h_hf_prompt, attention_mask=None, cache=None, position_ids=pos_hf),
                "sliding_attention": create_sliding_window_causal_mask(config=text_cfg, inputs_embeds=h_hf_prompt, attention_mask=None, cache=None, position_ids=pos_hf),
            }
            kv_hf_shared = KVSharingDict()

            kv_cache_ref: dict[int, Any] = {}
            kv_cache_arms: dict[str, dict[int, Any]] = {k: {} for k in ALL_ARMS}
            sqnr_layers: dict[str, list[float]] = {k: [] for k in ALL_ARMS}
            h_l40_path = cache_dir / "h_l40_u1.bin"
            h_l40_shape: tuple[int, ...] = ()
            h_l40_dtype = "bf16"
            h_bend_samples_cal: list[Any] = []
            guard_dims = (0, 1, 2, 3)

            print("[stage-a] Pass 2: Streaming 42 Gemma-4-E4B layers (matched SQNR, shipped-weight trajectories, HF BF16 parity)...")
            for l_idx in range(GEMMA4_NUM_LAYERS):
                is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
                is_full = (l_idx % 6) == 5
                l_type = "full_attention" if is_full else "sliding_attention"
                sw = None if is_full else GEMMA4_SLIDING_WINDOW
                kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
                save_kv_dir = cache_dir if l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL) else None
                c_m = cos_full if is_full else cos_slide
                s_m = sin_full if is_full else sin_slide
                ple_ref_l = _load_tensor_raw_slice(ple_ref_paths[l_idx], (n_tot, seq_len, GEMMA4_PLE_DIM), "bf16", 0, n_tot)

                w_cpu = _load_single_layer_weights(sf, l_idx)

                # Step real HF Gemma4TextDecoderLayer on the 5-token BF16 parity prompt
                with torch.no_grad():
                    layer_hf = _load_hf_decoder_layer_from_cpu(text_cfg, l_idx, w_cpu, dev, torch.bfloat16)
                    cos_hp, sin_hp = rope_hf(h_hf_prompt, pos_hf, l_type)
                    h_hf_prompt = layer_hf(
                        h_hf_prompt,
                        per_layer_input=prompt_ple_hf[:, :, l_idx, :].to(dev),
                        shared_kv_states=kv_hf_shared,
                        position_embeddings=(cos_hp, sin_hp),
                        attention_mask=mask_hf_map[l_type],
                        position_ids=pos_hf,
                    )
                    del layer_hf, cos_hp, sin_hp

                w_ref_gpu = {k: (v.to(dev) if isinstance(v, torch.Tensor) else v) for k, v in w_cpu.items()}
                h_ref_out, kv_ref_out, h_act_c = _eval_batches_layer(
                    traj["ref"],
                    ple_ref_l,
                    w_ref_gpu,
                    c_m,
                    s_m,
                    is_shared,
                    kv_cache_ref.get(kv_slot),
                    sw,
                    dev,
                    collect_hess_rot=rot_h163,
                    cal_valid_lens=cal_lens,
                    collect_split_slice=n_cal,
                    save_kv_to_dir=save_kv_dir,
                    kv_tag=f"ref_L{l_idx}",
                )
                if not is_shared and kv_ref_out is not None:
                    kv_cache_ref[kv_slot] = kv_ref_out
                del w_ref_gpu

                h_ref_in = traj["ref"]
                traj["ref"] = h_ref_out

                for arm in ALL_ARMS:
                    pw = writer if arm == ARM_U1_ACTGRAM_EF else None
                    w_arm_gpu, l_desc = _build_arm_layer_weights(
                        w_cpu, arm, dev, h_act_c if arm == ARM_U1_ACTGRAM_EF else None,
                        rot_h4, rot_h163, pw, l_idx,
                    )
                    if l_desc is not None:
                        writer.add_layer_desc(l_desc)

                    skv_eval_ref = None
                    if is_shared and kv_slot in kv_cache_ref:
                        ref_sp = kv_cache_ref[kv_slot]
                        skv_eval_ref = {**ref_sp, "row_offset": n_cal}
                    h_sens_arm, _, _ = _eval_batches_layer(
                        h_ref_in[n_cal:],
                        ple_ref_l[n_cal:],
                        w_arm_gpu,
                        c_m,
                        s_m,
                        is_shared,
                        skv_eval_ref,
                        sw,
                        dev,
                    )
                    sqnr_layers[arm].append(sqnr_db(h_ref_out[n_cal:], h_sens_arm))
                    del h_sens_arm

                    ple_arm_l = _load_tensor_raw_slice(ple_arm_paths[arm][l_idx], (n_tot, seq_len, GEMMA4_PLE_DIM), "bf16", 0, n_tot)
                    h_arm_out, kv_arm_out, _ = _eval_batches_layer(
                        traj[arm],
                        ple_arm_l,
                        w_arm_gpu,
                        c_m,
                        s_m,
                        is_shared,
                        kv_cache_arms[arm].get(kv_slot),
                        sw,
                        dev,
                        save_kv_to_dir=save_kv_dir,
                        kv_tag=f"{arm}_L{l_idx}",
                    )
                    traj[arm] = h_arm_out
                    if not is_shared and kv_arm_out is not None:
                        kv_cache_arms[arm][kv_slot] = kv_arm_out
                    del w_arm_gpu, ple_arm_l

                if l_idx == U4_LOOP_END:
                    h_l40_shape, h_l40_dtype = _spill_tensor_raw(h_l40_path, traj[ARM_U1_ACTGRAM_EF])
                if U4_LOOP_START <= l_idx <= U4_LOOP_END:
                    h_bend_samples_cal.append(traj[ARM_U1_ACTGRAM_EF][:n_cal, :4, :].float().pow(4).mean(dim=(0, 1)).cpu())

                if ple_ref_paths[l_idx].exists():
                    ple_ref_paths[l_idx].unlink()
                for arm in (ARM_CONTIG_BH4, ARM_SLOANE_HAD163):
                    if ple_arm_paths[arm][l_idx].exists():
                        ple_arm_paths[arm][l_idx].unlink()
                if l_idx < U4_LOOP_START and ple_arm_paths[ARM_U1_ACTGRAM_EF][l_idx].exists():
                    ple_arm_paths[ARM_U1_ACTGRAM_EF][l_idx].unlink()

                del h_ref_in, w_cpu, h_act_c, ple_ref_l
                gc.collect()
                _track_mem()
                if (l_idx + 1) % 7 == 0 or l_idx == GEMMA4_NUM_LAYERS - 1:
                    print(
                        f"  L{l_idx:02d}/41 SQNR: BH4={sqnr_layers[ARM_CONTIG_BH4][-1]:.2f} "
                        f"Had163={sqnr_layers[ARM_SLOANE_HAD163][-1]:.2f} "
                        f"U1={sqnr_layers[ARM_U1_ACTGRAM_EF][-1]:.2f} dB | rss={peak_rss_mib/1024:.2f} GiB"
                    )

            h_hf_final = rms_norm_exact(h_hf_prompt[:, -1, :], final_nw)
            del h_hf_prompt, kv_hf_shared, rope_hf, pos_hf, mask_hf_map, prompt_ple_hf

            if h_bend_samples_cal:
                kurt_vec = torch.stack(h_bend_samples_cal, dim=0).mean(dim=0)
                top4 = torch.topk(kurt_vec, k=4).indices.tolist()
                guard_dims = (int(top4[0]), int(top4[1]), int(top4[2]), int(top4[3]))
            del h_bend_samples_cal

            # Append per_layer_model_projection, norms, and tied quantized lm_head_g32
            writer.append_linear(0, 9, GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE, ple_mod_u4, ple_mod_sc, ple_mod_ecc)
            del ple_mod_u4, ple_mod_sc, ple_mod_ecc
            for _ in range(GEMMA4_NUM_LAYERS):
                writer.append_norm_f32(torch.zeros((1,), dtype=torch.float32))
            writer.append_norm_f32(ple_proj_nw.cpu())
            writer.append_norm_f32(final_nw.cpu())
            del ple_proj_nw
            writer.append_linear_from_files(0, 10, GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE, lm_u4_path, lm_sc_path, lm_ecc_path)
            for p_lm in (lm_u4_path, lm_sc_path, lm_ecc_path):
                if p_lm.exists():
                    p_lm.unlink()

            # Score exact quantized-shipped NLL per arm AND BF16 head ablation + real HF BF16 prompt logits
            print("[stage-a] Scoring Ref BF16 + BF16-head ablation + HF prompt logits...")
            bf16_nll, prompt_logits_hf_bf16_cpu = _eval_lm_head_splits_streaming_multi(
                trajs={"ref_bf16": traj["ref"], "arm_c_bf16_head_ablation": traj[ARM_U1_ACTGRAM_EF]},
                norm_w_gpu=final_nw,
                sf_reader=sf,
                token_seqs=all_seqs,
                valid_lens=all_lens,
                offsets=split_offsets,
                dev=dev,
                hf_final_h=h_hf_final,
            )
            _require(prompt_logits_hf_bf16_cpu is not None, "Missing HF BF16 prompt logits", GateFailureError)
            del h_hf_final
            nll_results: dict[str, Any] = {
                "eval_precision_parity": "exact_slgb_quantized",
                "ref_bf16": bf16_nll["ref_bf16"],
                "arm_c_bf16_head_ablation": bf16_nll["arm_c_bf16_head_ablation"],
            }
            del bf16_nll
            for arm in ALL_ARMS:
                print(f"[stage-a] Scoring exact quantized embed/lm_head NLL for {arm}...")
                arm_nll, _ = _eval_lm_head_splits_streaming_multi(
                    trajs={arm: traj[arm]},
                    norm_w_gpu=final_nw,
                    sf_reader=None,
                    token_seqs=all_seqs,
                    valid_lens=all_lens,
                    offsets=split_offsets,
                    dev=dev,
                    emb_bin_path=emb_bin_paths[arm],
                )
                nll_results[arm] = arm_nll[arm]
                del arm_nll

            kv_u1_shared = kv_cache_arms[ARM_U1_ACTGRAM_EF]
            del traj, kv_cache_ref
            kv_cache_arms.pop(ARM_CONTIG_BH4, None)
            kv_cache_arms.pop(ARM_SLOANE_HAD163, None)

            # Evaluate LoopCD-Hidden K=2 BEFORE writer.finalize() using staging files & cal-only promotion gating (L2 fix!)
            writer.flush_staging()
            loopcd_promoted = False
            loopcd_w_best = 0.0
            loopcd_eval_info: dict[str, Any] = {"tested": True, "promoted": False, "selection_scope": "cal_only"}
            if h_l40_path.is_file():
                print("[stage-a] Evaluating K=2 LoopCD-Hidden recurrence (cal-only gating, exact quantized lm_head)...")
                h_l40_u1 = _load_tensor_raw_slice(h_l40_path, h_l40_shape, h_l40_dtype, 0, n_tot)
                norms_arr = np.concatenate(writer.norm_chunks, axis=0)
                lin_r = writer.linear_descs
                lay_r = writer.layer_descs
                with open(writer._u4_path, "rb") as f_u4, open(writer._sc_path, "rb") as f_sc:
                    h_k2 = h_l40_u1.clone()
                    for ll in range(U4_LOOP_START, U4_LOOP_END + 1):
                        lay_l = lay_r[ll]
                        is_f = bool(lay_l[1])
                        ple_ll = _load_tensor_raw_slice(ple_arm_paths[ARM_U1_ACTGRAM_EF][ll], (n_tot, seq_len, GEMMA4_PLE_DIM), "bf16", 0, n_tot)
                        w_ll = {
                            "in_nw": torch.from_numpy(norms_arr[lay_l[8] : lay_l[8] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                            "q_norm": torch.from_numpy(norms_arr[lay_l[9] : lay_l[9] + int(lay_l[4])].copy()).to(dev, torch.bfloat16),
                            "pa_nw": torch.from_numpy(norms_arr[lay_l[11] : lay_l[11] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                            "pf_nw": torch.from_numpy(norms_arr[lay_l[12] : lay_l[12] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                            "pff_nw": torch.from_numpy(norms_arr[lay_l[13] : lay_l[13] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                            "ppl_nw": torch.from_numpy(norms_arr[lay_l[14] : lay_l[14] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                            "layer_scalar": float(lay_l[7]),
                            "q_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[15]], None, rot_h163, dev, sc_file=f_sc),
                            "o_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[18]], None, rot_h163, dev, sc_file=f_sc),
                            "gate_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[19]], None, rot_h163, dev, sc_file=f_sc),
                            "up_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[20]], None, rot_h163, dev, sc_file=f_sc),
                            "down_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[21]], None, rot_h163, dev, sc_file=f_sc),
                            "ple_gate": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[22]], None, rot_h163, dev, sc_file=f_sc),
                            "ple_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay_l[23]], None, rot_h163, dev, sc_file=f_sc),
                        }
                        h_k2, _, _ = _eval_batches_layer(
                            h_k2, ple_ll, w_ll, cos_full if is_f else cos_slide, sin_full if is_f else sin_slide,
                            True, kv_u1_shared[int(lay_l[3])], None if is_f else GEMMA4_SLIDING_WINDOW, dev,
                        )
                        del w_ll, ple_ll

                    lay41 = lay_r[41]
                    ple_41 = _load_tensor_raw_slice(ple_arm_paths[ARM_U1_ACTGRAM_EF][41], (n_tot, seq_len, GEMMA4_PLE_DIM), "bf16", 0, n_tot)
                    w_41 = {
                        "in_nw": torch.from_numpy(norms_arr[lay41[8] : lay41[8] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                        "q_norm": torch.from_numpy(norms_arr[lay41[9] : lay41[9] + int(lay41[4])].copy()).to(dev, torch.bfloat16),
                        "pa_nw": torch.from_numpy(norms_arr[lay41[11] : lay41[11] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                        "pf_nw": torch.from_numpy(norms_arr[lay41[12] : lay41[12] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                        "pff_nw": torch.from_numpy(norms_arr[lay41[13] : lay41[13] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                        "ppl_nw": torch.from_numpy(norms_arr[lay41[14] : lay41[14] + GEMMA4_HIDDEN_SIZE].copy()).to(dev, torch.bfloat16),
                        "layer_scalar": float(lay41[7]),
                        "q_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[15]], None, rot_h163, dev, sc_file=f_sc),
                        "o_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[18]], None, rot_h163, dev, sc_file=f_sc),
                        "gate_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[19]], None, rot_h163, dev, sc_file=f_sc),
                        "up_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[20]], None, rot_h163, dev, sc_file=f_sc),
                        "down_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[21]], None, rot_h163, dev, sc_file=f_sc),
                        "ple_gate": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[22]], None, rot_h163, dev, sc_file=f_sc),
                        "ple_proj": _dequant_slgb_linear_rows(f_u4, 0, 0, lin_r[lay41[23]], None, rot_h163, dev, sc_file=f_sc),
                    }
                    gd_set = set(guard_dims)
                    keep_mask = torch.tensor([d not in gd_set for d in range(GEMMA4_HIDDEN_SIZE)], dtype=torch.bool)
                    k2_cands: dict[str, Any] = {}
                    for w_cand in (-0.15, 0.0, 0.15):
                        h_test = h_k2.clone()
                        if w_cand != 0.0:
                            delta_k = h_test[:, :, keep_mask] - h_l40_u1[:, :, keep_mask]
                            h_test[:, :, keep_mask] = (h_test[:, :, keep_mask].float() + w_cand * delta_k.float()).to(torch.bfloat16)
                        h_fin_k2, _, _ = _eval_batches_layer(
                            h_test, ple_41, w_41, cos_full, sin_full, True, kv_u1_shared[23], None, dev
                        )
                        k2_cands[f"w_{w_cand:+.2f}"] = h_fin_k2
                        del h_test
                    k2_nll_all, _ = _eval_lm_head_splits_streaming_multi(
                        trajs=k2_cands, norm_w_gpu=final_nw, sf_reader=None, token_seqs=all_seqs,
                        valid_lens=all_lens, offsets=split_offsets, dev=dev, emb_bin_path=emb_bin_paths[ARM_U1_ACTGRAM_EF],
                    )
                    del k2_cands, ple_41, h_l40_u1, w_41, h_k2, norms_arr

                    k1_cal_gsm = nll_results[ARM_U1_ACTGRAM_EF]["gsm8k_cal"]["nll"]
                    k1_cal_wt2 = nll_results[ARM_U1_ACTGRAM_EF]["wt2_cal"]["nll"]
                    best_cal_gsm = k1_cal_gsm
                    best_w = 0.0
                    best_cand = k2_nll_all["w_+0.00"]
                    cal_improved = False
                    for w_cand in (-0.15, 0.0, 0.15):
                        m_k2 = k2_nll_all[f"w_{w_cand:+.2f}"]
                        if m_k2["gsm8k_cal"]["nll"] < best_cal_gsm and m_k2["wt2_cal"]["nll"] <= k1_cal_wt2:
                            best_cal_gsm = m_k2["gsm8k_cal"]["nll"]
                            best_w = w_cand
                            best_cand = m_k2
                            cal_improved = True
                    # Cal-only gating (never peek at eval NLL for promotion decision!)
                    loopcd_promoted = bool(cal_improved)
                    loopcd_w_best = best_w if loopcd_promoted else 0.0
                    k1_gsm = nll_results[ARM_U1_ACTGRAM_EF]["gsm8k_eval"]["nll"]
                    k1_wt2 = nll_results[ARM_U1_ACTGRAM_EF]["wt2_eval"]["nll"]
                    k2_gsm = best_cand["gsm8k_eval"]["nll"]
                    k2_wt2 = best_cand["wt2_eval"]["nll"]
                    loopcd_eval_info = {
                        "tested": True,
                        "selection_scope": "cal_only",
                        "best_cal_w": best_w,
                        "promoted": loopcd_promoted,
                        "k2_wt2_eval_nll": k2_wt2,
                        "k2_gsm8k_eval_nll": k2_gsm,
                        "delta_wt2_eval_nll": k2_wt2 - k1_wt2,
                        "delta_gsm8k_eval_nll": k2_gsm - k1_gsm,
                    }
                    print(f"  LoopCD K=2 (cal-only gate={loopcd_promoted}): eval_obs dWT2={k2_wt2 - k1_wt2:+.4f}, dGSM8K={k2_gsm - k1_gsm:+.4f}")

            print("[stage-a] Finalizing .slgb v3 binary atomically AFTER LoopCD selection...")
            writer.finalize(
                inv_slide=inv_slide,
                inv_full=inv_full,
                rot_mode=1,
                guard_dims=guard_dims,
                loopcd_w=loopcd_w_best,
                tau_sr=0.0,
                tau_cos=1.0,
            )

            del kv_u1_shared, kv_cache_arms, final_nw

            prompt_logits_py_cpu = eval_slgb_v3_prompt(
                slgb_path, prompt_parity_ids, prompt_ple.view(1, len(prompt_parity_ids), GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), dev
            )
            prompt_logits_py_b2 = eval_slgb_v3_prompt(
                slgb_path, prompt_b2_ids, prompt_b2_ple.view(len(prompt_b2_ids), len(prompt_b2_ids[0]), GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), dev
            )
            prompt_ple_bytes = (
                prompt_ple.view(len(prompt_parity_ids), GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM).float().numpy().tobytes()
            )
            prompt_b2_ple_bytes = (
                prompt_b2_ple.view(len(prompt_b2_ids), len(prompt_b2_ids[0]), GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM).float().numpy().tobytes()
            )
            del rot_h4, rot_h163, cos_slide, sin_slide, cos_full, sin_full, prompt_ple, prompt_b2_ple, prompt_hid_init_bf16

            stage_a_stats = {
                "stream_layer_by_layer": True,
                "peak_cpu_rss_gib": peak_rss_mib / 1024.0,
                "peak_gpu_vram_gib": float(peak_vram_bytes) / float(1024**3),
                "stage_a_wall_s": time.monotonic() - t_run_start,
                "guard_dims": list(guard_dims),
                "loopcd_promoted": loopcd_promoted,
                "loopcd_w": loopcd_w_best,
                "loopcd_eval": loopcd_eval_info,
                "slgb_path": slgb_path.name,
                "slgb_bytes": int(slgb_path.stat().st_size),
            }
            return {
                "prereg": prereg,
                "prereg_sha": prereg_sha,
                "sqnr_layers": sqnr_layers,
                "sqnr_ple_proj": sqnr_ple_proj,
                "nll_results": nll_results,
                "stage_a_stats": stage_a_stats,
                "slgb_path": slgb_path,
                "prompt_parity_ids": prompt_parity_ids,
                "prompt_b2_ids": prompt_b2_ids,
                "prompt_logits_py_cpu": prompt_logits_py_cpu,
                "prompt_logits_py_b2": prompt_logits_py_b2,
                "prompt_logits_hf_bf16_cpu": prompt_logits_hf_bf16_cpu,
                "prompt_ple_bytes": prompt_ple_bytes,
                "prompt_b2_ple_bytes": prompt_b2_ple_bytes,
                "loopcd_promoted": loopcd_promoted,
                "loopcd_w_best": loopcd_w_best,
            }
    except Exception:
        writer.abort()
        raise


def _logit_parity_metrics(a: Any, b: Any) -> tuple[float, float, int, int, int, int]:
    """Return (cosine, max_abs, top1_a, top1_b, top5_overlap, top10_overlap)."""
    import numpy as np

    af = a.astype(np.float64)
    bf = b.astype(np.float64)
    cos = float(np.dot(af, bf)) / max(float(np.linalg.norm(af)) * float(np.linalg.norm(bf)), 1e-12)
    mad = float(np.max(np.abs(a.astype(np.float32) - b.astype(np.float32))))
    top1_a = int(np.argmax(af))
    top1_b = int(np.argmax(bf))
    top5_a = set(np.argsort(af)[-5:].tolist())
    top5_b = set(np.argsort(bf)[-5:].tolist())
    top10_a = set(np.argsort(af)[-10:].tolist())
    top10_b = set(np.argsort(bf)[-10:].tolist())
    return cos, mad, top1_a, top1_b, len(top5_a & top5_b), len(top10_a & top10_b)


def run_live_gpu() -> int:
    """Execute 1-pass Stage A streaming quantization + Stage B sm_86 execution + atomic flush."""
    import numpy as np
    import torch

    _require(torch.cuda.is_available(), "CUDA required for --run-live-gpu", GateFailureError)
    dev = torch.device("cuda:0")
    t_run_start = time.monotonic()
    tdir = track_dir()

    s_out = _run_stage_a_streaming(dev, t_run_start)
    gc.collect()
    torch.cuda.synchronize(dev)
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated(dev)) == 0, "Stage A teardown leaked VRAM", GateFailureError)

    prereg = s_out["prereg"]
    prereg_sha = s_out["prereg_sha"]
    sqnr_layers = s_out["sqnr_layers"]
    sqnr_ple_proj = s_out["sqnr_ple_proj"]
    nll_results = s_out["nll_results"]
    stage_a_stats = s_out["stage_a_stats"]
    slgb_path = s_out["slgb_path"]
    prompt_parity_ids = s_out["prompt_parity_ids"]
    prompt_b2_ids = s_out["prompt_b2_ids"]
    prompt_logits_py_cpu = s_out["prompt_logits_py_cpu"]
    prompt_logits_py_b2 = s_out["prompt_logits_py_b2"]
    prompt_logits_hf_bf16_cpu = s_out["prompt_logits_hf_bf16_cpu"]
    prompt_ple_bytes = s_out["prompt_ple_bytes"]
    prompt_b2_ple_bytes = s_out["prompt_b2_ple_bytes"]
    loopcd_promoted = bool(s_out["loopcd_promoted"])
    loopcd_w_best = float(s_out["loopcd_w_best"])

    print("[stage-b] Running --verify, tamper controls, B=1/B=2 --dump-logits parity, 128K + NVML bench, and SASS audit...")
    bench_bin = cuda_build_dir() / "s193_e4b_bench_sm86"
    sass_audit = run_sass_audit_check()

    with tempfile.TemporaryDirectory(prefix="s193_stageb_", dir=str(slgb_path.parent)) as tmp_s:
        tmp_d = Path(tmp_s)

        # 1. Standalone fail-closed --verify pass + tamper negative controls
        r_ver = subprocess.run([str(bench_bin), "--verify", str(slgb_path)], check=False, capture_output=True, text=True)
        _require(r_ver.returncode == 0, f"--verify failed on valid .slgb:\n{r_ver.stderr}\n{r_ver.stdout}", GateFailureError)

        trunc_p = tmp_d / "trunc.slgb"
        with open(slgb_path, "rb") as sf_tr:
            trunc_p.write_bytes(sf_tr.read(4096))
        sym_p = tmp_d / "sym.slgb"
        os.symlink(slgb_path, sym_p)
        fifo_p = tmp_d / "fifo.slgb"
        os.mkfifo(fifo_p)
        tamper_p = tmp_d / "tamper_payload.slgb"
        shutil.copyfile(slgb_path, tamper_p)
        with open(tamper_p, "r+b") as tf:
            tf.seek(-64, os.SEEK_END)
            orig_b = tf.read(1)
            tf.seek(-64, os.SEEK_END)
            tf.write(bytes([orig_b[0] ^ 0x01]))
        tamper_ok = True
        for neg_p in (trunc_p, sym_p, fifo_p, tamper_p):
            r_neg = subprocess.run([str(bench_bin), "--verify", str(neg_p)], check=False, capture_output=True, text=True, timeout=15)
            if r_neg.returncode == 0:
                tamper_ok = False
        tamper_p.unlink()
        _require(tamper_ok, "One or more --verify tamper negative controls unexpectedly passed", GateFailureError)

        # 2. B=1 --dump-logits parity vs Python .slgb AND real HF BF16 logits
        ple_bin = tmp_d / "prompt_ple.bin"
        logits_bin = tmp_d / "cuda_logits.bin"
        ple_bin.write_bytes(prompt_ple_bytes)
        prompt_csv = ",".join(str(x) for x in prompt_parity_ids)
        r_par = subprocess.run(
            [
                str(bench_bin), "--run-slgb", str(slgb_path), "--load-lm-bf16", "0", "--rot-mode", "1",
                "--dump-logits", str(logits_bin), "--prompt-ids", prompt_csv, "--dump-b", "1",
                "--dump-k", "1", "--dump-lm-bf16", "0", "--ple-tok-bin", str(ple_bin),
            ],
            check=False, capture_output=True, text=True,
        )
        _require(r_par.returncode == 0, f"Stage B B=1 --dump-logits failed:\n{r_par.stderr}\n{r_par.stdout}", GateFailureError)
        cuda_all = np.fromfile(logits_bin, dtype=np.float32).reshape(len(prompt_parity_ids), GEMMA4_VOCAB_SIZE)
        cuda_last = cuda_all[-1]
        cos_sim, max_diff, _, _, _, _ = _logit_parity_metrics(cuda_last, prompt_logits_py_cpu)
        hf_cos, hf_mad, t1_cu, t1_hf, t5_ov, t10_ov = _logit_parity_metrics(cuda_last, prompt_logits_hf_bf16_cpu)

        # 3. B=2 --dump-logits parity verifying aligned [B][n_steps] ID & PLE layout (L3 fix)
        ple_b2_bin = tmp_d / "prompt_b2_ple.bin"
        logits_b2_bin = tmp_d / "cuda_b2_logits.bin"
        ple_b2_bin.write_bytes(prompt_b2_ple_bytes)
        b2_csv = ",".join(str(x) for row in prompt_b2_ids for x in row)
        r_par2 = subprocess.run(
            [
                str(bench_bin), "--run-slgb", str(slgb_path), "--load-lm-bf16", "0", "--rot-mode", "1",
                "--dump-logits", str(logits_b2_bin), "--prompt-ids", b2_csv, "--dump-b", "2",
                "--dump-k", "1", "--dump-lm-bf16", "0", "--ple-tok-bin", str(ple_b2_bin),
            ],
            check=False, capture_output=True, text=True,
        )
        _require(r_par2.returncode == 0, f"Stage B B=2 --dump-logits failed:\n{r_par2.stderr}\n{r_par2.stdout}", GateFailureError)
        b2_nsteps = len(prompt_b2_ids[0])
        cuda_b2 = np.fromfile(logits_b2_bin, dtype=np.float32).reshape(b2_nsteps, 2, GEMMA4_VOCAB_SIZE)[-1]
        cos_b2_0, mad_b2_0, _, _, _, _ = _logit_parity_metrics(cuda_b2[0], prompt_logits_py_b2[0])
        cos_b2_1, mad_b2_1, _, _, _, _ = _logit_parity_metrics(cuda_b2[1], prompt_logits_py_b2[1])
        b2_cos = min(cos_b2_0, cos_b2_1)
        b2_mad = max(mad_b2_0, mad_b2_1)

        min_cos = float(prereg["kill_gates"]["KG-E4B-1"]["min_cuda_parity_cosine"])
        min_hf_cos = float(prereg["kill_gates"]["KG-E4B-1"]["min_hf_bf16_parity_cosine"])
        parity_passed = (
            cos_sim >= min_cos
            and math.isfinite(max_diff)
            and b2_cos >= min_cos
            and math.isfinite(b2_mad)
            and hf_cos >= min_hf_cos
            and math.isfinite(hf_mad)
        )
        cuda_parity = {
            "passed": bool(parity_passed),
            "cosine_sim": cos_sim,
            "max_abs_diff": max_diff,
            "prompt_len": len(prompt_parity_ids),
            "b2_slgb_cosine": b2_cos,
            "b2_slgb_max_abs_diff": b2_mad,
            "b2_prompt_len": b2_nsteps,
            "hf_bf16_cosine": hf_cos,
            "hf_bf16_max_abs_diff": hf_mad,
            "hf_bf16_top1_cuda": t1_cu,
            "hf_bf16_top1_hf": t1_hf,
            "hf_bf16_top5_overlap": t5_ov,
            "hf_bf16_top10_overlap": t10_ov,
        }

        # 4. Bare-metal benchmark (rot=1) + rot=0 kernel-timing-only ablation
        bench_json = tmp_d / "bench_sm86.json"
        r_bench = subprocess.run(
            [
                str(bench_bin), "--run-slgb", str(slgb_path), "--load-lm-bf16", "0", "--rot-mode", "1",
                "--run-adaptive", "1" if loopcd_promoted else "0", "--loopcd-w", f"{loopcd_w_best:.6f}",
                "--out-json", str(bench_json),
            ],
            check=False, capture_output=True, text=True,
        )
        _require(r_bench.returncode == 0, f"Stage B benchmark failed:\n{r_bench.stderr}\n{r_bench.stdout}", GateFailureError)
        bench_metrics = read_json_strict(bench_json)
        bench_metrics["slgb_verify_passed"] = True
        bench_metrics["slgb_tamper_rejected"] = bool(tamper_ok)

        bench_rot0_json = tmp_d / "bench_sm86_rot0.json"
        r_b0 = subprocess.run(
            [
                str(bench_bin), "--run-slgb", str(slgb_path), "--load-lm-bf16", "0", "--rot-mode", "0",
                "--run-adaptive", "0", "--out-json", str(bench_rot0_json),
            ],
            check=False, capture_output=True, text=True,
        )
        _require(r_b0.returncode == 0, f"Stage B rot=0 benchmark failed:\n{r_b0.stderr}\n{r_b0.stdout}", GateFailureError)
        b0_metrics = read_json_strict(bench_rot0_json)
        bench_metrics["rot0_ablation_scope"] = "kernel_timing_only_block_h4_kernels_on_rot1_slgb"
        bench_metrics["rot0_b1_k1_g32_t128_toks"] = float(b0_metrics["b1_k1_g32_t128_toks"])
        bench_metrics["rot0_b16_k1_g32_t128_toks"] = float(b0_metrics["b16_k1_g32_t128_toks"])

    verdict = evaluate_s193_verdict(
        prereg=prereg,
        prereg_sha=prereg_sha,
        sqnr_layerwise=sqnr_layers,
        sqnr_ple_proj=sqnr_ple_proj,
        nll_metrics=nll_results,
        bench_metrics=bench_metrics,
        stage_a_stats=stage_a_stats,
        cuda_parity=cuda_parity,
        sass_audit=sass_audit,
    )
    report_md = render_stage1_report(verdict)

    verdict_p = tdir / "STAGE1_VERDICT.json"
    report_p = tdir / "STAGE1_REPORT.md"
    write_json_atomic(verdict_p, verdict)
    write_text_atomic(report_p, report_md)

    _require(int(torch.cuda.memory_allocated(dev)) == 0, "Final GPU memory_allocated != 0", GateFailureError)
    print(f"RUN_LIVE_GPU_DONE decision={verdict['u1_decision']} kg={verdict['kill_gates']} wall_s={time.monotonic()-t_run_start:.1f}")
    return 0


def run_check_verdict(verdict_path: Path) -> int:
    """Strictly verify and re-derive PREREG, full verdict dict equality, and full report parity on CPU."""
    verdict = read_json_strict(verdict_path)
    tdir = track_dir()
    prereg_p = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_p)
    actual_sha = file_sha256(prereg_p)
    _require(verdict.get("prereg_sha256") == actual_sha, "Verdict PREREG SHA256 mismatch", GateFailureError)
    if PINNED_PREREG_SHA256 != "UNSET_PRE_LOCK":
        _require(actual_sha == PINNED_PREREG_SHA256, "Pinned PREREG SHA256 mismatch", GateFailureError)

    rederived = evaluate_s193_verdict(
        prereg=prereg,
        prereg_sha=actual_sha,
        sqnr_layerwise=verdict["sqnr_summary"]["per_layer"],
        sqnr_ple_proj=verdict["sqnr_summary"]["ple_model_projection_db"],
        nll_metrics=verdict["nll_metrics"],
        bench_metrics=verdict["bare_metal_bench"],
        stage_a_stats=verdict["stage_a_stats"],
        cuda_parity=verdict["cuda_parity"],
        sass_audit=verdict["sass_audit"],
    )
    _require(rederived == verdict, "Full rederived == verdict dict equality failed", GateFailureError)

    report_p = verdict_path.with_name("STAGE1_REPORT.md")
    _require(report_p.is_file(), f"Missing report file: {report_p}", GateFailureError)
    with open(reject_symlinks_and_resolve(report_p), "r", encoding="utf-8", newline="") as rf:
        report_txt = rf.read()
    _require("\r" not in report_txt, "CRLF in STAGE1_REPORT.md", HygieneError)
    expected_report = render_stage1_report(rederived)
    _require(report_txt == expected_report, "Full STAGE1_REPORT.md parity diff failed", GateFailureError)
    _require("UNCONTROLLED_LAPTOP_NOT_CLAIMED" in report_txt, "NVML provenance missing from STAGE1_REPORT.md", GateFailureError)
    _require(NVML_MANDATORY_DISCLAIMER in report_txt, "NVML disclaimer missing from STAGE1_REPORT.md", GateFailureError)
    print(f"CHECK_VERDICT_OK decision={verdict['u1_decision']} kill_gates={verdict['kill_gates']}")
    return 0


def run_verify_cli() -> int:
    """Validate STAGE1_VERDICT.json gates/PREREG and run C++ --verify on .slgb BEFORE any weight load."""
    tdir = track_dir()
    verdict_p = tdir / "STAGE1_VERDICT.json"
    _require(run_check_verdict(verdict_p) == 0, "Verdict check failed", GateFailureError)
    verdict = read_json_strict(verdict_p)
    _require(verdict["u1_decision"] == "PROMOTE_U1", f"Unexpected decision: {verdict['u1_decision']}", GateFailureError)
    _require(all(v == "PASS" for v in verdict["kill_gates"].values()), f"Gate failure: {verdict['kill_gates']}", GateFailureError)
    slgb_p = slgb_release_dir() / str(verdict["stage_a_stats"]["slgb_path"])
    _require(slgb_p.is_file(), f"Missing .slgb artifact: {slgb_p}", GateFailureError)
    bench_bin = cuda_build_dir() / "s193_e4b_bench_sm86"
    _require(bench_bin.is_file(), f"Missing compiled binary: {bench_bin}", GateFailureError)
    r_v = subprocess.run([str(bench_bin), "--verify", str(slgb_p)], check=False, capture_output=True, text=True)
    _require(r_v.returncode == 0, f"Binary --verify failed:\n{r_v.stderr}\n{r_v.stdout}", GateFailureError)
    print(f"VERIFY_ALL_OK slgb={slgb_p.name} bytes={slgb_p.stat().st_size}")
    return 0


def main() -> int:
    """CLI entry point supporting --cpu-selftest, --torch-selftest, --run-live-gpu, --check, and --verify."""
    ap = argparse.ArgumentParser(description="Track S193 (EXP-Q90) Gemma-4-E4B-it + U-1 Probe")
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true", help="Run zero-GPU CPU selftests and mock dry-run")
    grp.add_argument("--torch-selftest", action="store_true", help="Run 5-gate GPU preflight selftest")
    grp.add_argument("--run-live-gpu", action="store_true", help="Run 1-pass live GPU E4B streaming + sm_86 bench")
    grp.add_argument("--check", type=Path, help="Verify and re-derive existing STAGE1_VERDICT.json on CPU")
    grp.add_argument("--verify", action="store_true", help="Verify receipts, gates, and .slgb integrity on CPU")
    args = ap.parse_args()

    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.verify:
        return run_verify_cli()
    return run_check_verdict(args.check)


if __name__ == "__main__":
    sys.exit(main())
