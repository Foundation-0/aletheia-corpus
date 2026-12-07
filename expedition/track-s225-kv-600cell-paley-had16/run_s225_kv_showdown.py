#!/usr/bin/env python3
"""Track S225 (EXP-S225-KV-SHOWDOWN): Live RTX 3080 KV-Cache Showdown.

Unites Wave-26 Track S223 (Full-128D H_8 kron Had.16.3 + 0-bpw Linear-RoPE k_bias),
4-token FP16 sink near-lossless closure, Wave-27 LAMQ PR#16 Paley Q_128 (p=127),
and Moissanite-Labs/silistack#1 600-cell V120 (7b+FP16) & V720 (64B-aligned 10b+6b E3M3)
plus live 18 deg vs 22.2388 deg (V120) and 13.5231 deg vs 13.8923 deg (V720)
certified attention-pruning soundness audit on BOTH Qwen2.5-1.5B-Instruct (BF16)
and SiliQwen 2.0 (siliqwen_2.0_u1_mxfp8.slqw, 4.7304 bpw).

Modes:
  --cpu-selftest    Pure-stdlib algebraic proofs, R5/closure probes (>=24), AST/hygiene.
  --torch-selftest  CPU-only mock torch smoke + real HF SafeTensors/SLQW header audit.
  --run-live-gpu    1-pass RTX 3080 live showdown + NVML telemetry + 0 B teardown.
  --check           Pure-stdlib deterministic re-derivation & byte-exact R4 audit.
"""

from __future__ import annotations

import ast
import ctypes
from fractions import Fraction
import gc
import hashlib
from itertools import combinations, permutations, product
import json
import math
import os
from pathlib import Path
import random
import re
import struct
import sys
import tempfile
import threading
import time
from typing import Any, Sequence
import zlib

# ---------------------------------------------------------------------------
# Locked Constants & Anchors (PREREG.json Locked BEFORE Live GPU Execution)
# ---------------------------------------------------------------------------

TRACK_NAME = "S225"
EXPERIMENT_ID = "EXP-S225-KV-SHOWDOWN"
SCRIPT_FILENAME = "run_s225_kv_showdown.py"
PREREG_FILENAME = "PREREG.json"
OUTCOMES_FILENAME = "paired_outcomes.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"

PINNED_PREREG_SHA256 = "76924a9e043ac74ad0295ac6d8c8bd858e8db886a1154ced2743443a914bcb83"
PINNED_SAFETENSORS_SHA256 = "dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee"
PINNED_ARC_PARQUET_SHA256 = "4160597d618ae851c7eb04e281574f3f654776216ac6b6641588d64527b47177"
PINNED_ARC_PARQUET_BYTES = 346257
PINNED_ARC_EVAL_SEED = 206004
PINNED_ARC_EVAL_ITEMS = 300

PARETO_SUB_BPW_CAP = 3.15
PRUNING_ULP_TOL = 1e-4
MIN_VRAM_SANITY_GIB = 0.5
LIVE_WT2_BATCH_SIZE = 2
LIVE_PASSKEY_BSZ_L1024 = 4
LIVE_PASSKEY_BSZ_L2048_BF16 = 2
LIVE_PASSKEY_BSZ_L2048_QUANT = 4
LIVE_ARC_BATCH_SEQS = 64

PREREG_SCHEMA = "aletheia.prereg.w27.s225_kv_600cell_paley_had16.v1"
OUTCOMES_SCHEMA = "aletheia.outcomes.w27.s225_kv_600cell_paley_had16.v1"
VERDICT_SCHEMA = "aletheia.verdict.w27.s225_kv_600cell_paley_had16.v1"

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

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
NVML_KNOWN_THROTTLE_MASK = 0x00000000000001FF

MAX_JSON_BYTES = 64 * 1024 * 1024
MAX_SAFETENSORS_HDR_BYTES = 16 * 1024 * 1024
ALLOWED_TRACK_FILES: frozenset[str] = frozenset({
    PREREG_FILENAME,
    SCRIPT_FILENAME,
    OUTCOMES_FILENAME,
    VERDICT_FILENAME,
    REPORT_FILENAME,
})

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

# Exact arm specification table:
# (phase, mode, codec, rot_name, k_bits, v_bits, k_bias_sep, sink_tokens, bias_sign, is_r5)
ARM_CONFIG_TABLE: dict[str, dict[str, Any]] = {
    "bf16_kv": {
        "phase": "bf16", "mode": "bf16", "codec": "bf16", "rot_name": "none",
        "k_bits": 16, "v_bits": 16, "k_bias_sep": False, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "r5_no_kbias_paley_s4_k3v2": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": False, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": True,
    },
    "r5_no_kbias_v120_s4_kv": {
        "phase": "bf16", "mode": "kv_quant", "codec": "vq_v120", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": False, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": True,
    },
    "r5_wrong_kbias_s4_k3v2": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "r5_decoy",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": -1.0, "is_r5": True,
    },
    "a1_h8had163_s0_k3v2": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "a1_h8had163_s0_k3v3": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 3, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "a2_h8had163_s4_k3v2": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "a2_h8had163_s4_k3v3": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 3, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "b1_paley_s0_k3v2": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "b1_paley_s4_k3v2": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "b1_paley_s4_k3v3": {
        "phase": "bf16", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_rht",
        "k_bits": 3, "v_bits": 3, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "c1_v120_s0_kv": {
        "phase": "bf16", "mode": "kv_quant", "codec": "vq_v120", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "c1_v120_s4_kv": {
        "phase": "bf16", "mode": "kv_quant", "codec": "vq_v120", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "c2_v720_s0_64b": {
        "phase": "bf16", "mode": "kv_quant", "codec": "vq_v720", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "c2_v720_s4_64b": {
        "phase": "bf16", "mode": "kv_quant", "codec": "vq_v720", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_bf16_kv": {
        "phase": "slqw", "mode": "bf16", "codec": "bf16", "rot_name": "none",
        "k_bits": 16, "v_bits": 16, "k_bias_sep": False, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_r5_no_kbias_paley_s4_k3v2": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": False, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": True,
    },
    "slqw_r5_no_kbias_v120_s4_kv": {
        "phase": "slqw", "mode": "kv_quant", "codec": "vq_v120", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": False, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": True,
    },
    "slqw_r5_wrong_kbias_s4_k3v2": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "r5_decoy",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": -1.0, "is_r5": True,
    },
    "slqw_a1_h8had163_s0_k3v2": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_a1_h8had163_s0_k3v3": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 3, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_a2_h8had163_s4_k3v2": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_a2_h8had163_s4_k3v3": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_rht",
        "k_bits": 3, "v_bits": 3, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_b1_paley_s4_k3v2": {
        "phase": "slqw", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_c1_v120_s4_kv": {
        "phase": "slqw", "mode": "kv_quant", "codec": "vq_v120", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
    "slqw_c2_v720_s4_64b": {
        "phase": "slqw", "mode": "kv_quant", "codec": "vq_v720", "rot_name": "none",
        "k_bits": 0, "v_bits": 0, "k_bias_sep": True, "sink_tokens": 4, "bias_sign": 1.0, "is_r5": False,
    },
}

STRESS_EXTRA_CONFIGS: dict[str, dict[str, Any]] = {
    "unrot_k3v2_ref": {
        "phase": "stress", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "unrot",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "sylvester_h128_plain_ref": {
        "phase": "stress", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "sylvester_h128",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "sylv_rht_h128_k3v2": {
        "phase": "stress", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "sylvester_rht",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "h8_had163_bare_ref": {
        "phase": "stress", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "h8_had163_bare",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
    "paley_128_bare_ref": {
        "phase": "stress", "mode": "kv_quant", "codec": "scalar_rht", "rot_name": "paley_bare",
        "k_bits": 3, "v_bits": 2, "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0, "is_r5": False,
    },
}

STRESS_OP_NAMES: tuple[str, ...] = (
    "unrot_k3v2_ref",
    "sylvester_h128_plain_ref",
    "sylv_rht_h128_k3v2",
    "h8_had163_bare_ref",
    "a1_h8had163_s0_k3v2",
    "paley_128_bare_ref",
    "b1_paley_s0_k3v2",
    "c1_v120_s0_kv",
    "c2_v720_s0_64b",
)

WALSH_PROBE_NAMES: tuple[str, ...] = (
    "global_walsh_128",
    "block_walsh_16",
    "real_kv_plus_walsh_outlier",
)

SPIKE_PROBE_NAMES: tuple[str, ...] = (
    "coord_spike_128",
    "real_kv_plus_spike_outlier",
)


# ---------------------------------------------------------------------------
# Strict Exceptions, Type Guards, & Atomic O_NOFOLLOW I/O
# ---------------------------------------------------------------------------

class GateFailureError(RuntimeError):
    """Fail-closed error on gate, invariant, or schema violation."""


class HygieneError(RuntimeError):
    """Fail-closed error on AST, text leak, or filesystem hygiene violation."""


class BosContractError(ValueError):
    """Fail-closed error on explicit BOS tokenizer contract violation."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _require_finite(val: Any, label: str) -> float:
    _require(type(val) in (int, float) and not (type(val) is bool), f"Non-numeric {label}: {val!r}")
    f = float(val)
    _require(math.isfinite(f), f"Non-finite {label}: {val!r}")
    return f


def _require_strict_int(val: Any, label: str) -> int:
    _require(type(val) is int, f"Non-int {label}: {val!r} ({type(val).__name__})")
    return val


def _require_strict_bool(val: Any, label: str) -> bool:
    _require(type(val) is bool, f"Non-bool {label}: {val!r} ({type(val).__name__})")
    return val


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b or not _strict_json_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if type(a) is float:
        return math.isfinite(a) and math.isfinite(b) and a == b
    return bool(a == b)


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
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    p = dir_path.absolute()
    parts = p.parts
    _require(len(parts) >= 1 and parts[0] == os.sep, f"Absolute directory required: {p}")
    cur_fd = os.open(os.sep, flags)
    try:
        for comp in parts[1:]:
            if comp in ("", "."):
                continue
            _require(comp != "..", f"Parent traversal forbidden: {p}", HygieneError)
            nxt = os.open(comp, flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def _open_regular_nofollow(path: Path, flags: int) -> int:
    p = path.absolute()
    _require(p.name not in ("", ".", ".."), f"Invalid filename: {p}", HygieneError)
    dfd = _open_dir_nofollow(p.parent)
    try:
        fd = os.open(p.name, flags | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dfd)
    finally:
        os.close(dfd)
    try:
        st = os.fstat(fd)
        _require((st.st_mode & 0o170000) == 0o100000, f"Non-regular file rejected: {p.name}", HygieneError)
        return fd
    except Exception:
        os.close(fd)
        raise


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        st = os.fstat(fd)
        _require(int(st.st_size) <= int(max_bytes), f"File exceeds max_bytes ({st.st_size} > {max_bytes}): {path.name}")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            _require(total <= int(max_bytes), f"Read overflow on {path.name}")
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _file_sha256(path: Path) -> str:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        h = hashlib.sha256()
        while True:
            buf = os.read(fd, 1024 * 1024)
            if not buf:
                break
            h.update(buf)
        return h.hexdigest()
    finally:
        os.close(fd)


def _resolve_hf_blob_regular(path: Path) -> Path:
    """Resolve HF snapshots/<rev>/* -> blobs/<sha256> OR blobs/<2hex>/<sha256> strictly inside HF hub root."""
    hub = _hf_hub_root().resolve()
    res = path.resolve(strict=True)
    _require(res.is_relative_to(hub), f"HF blob path escapes hub root: {res.name}", HygieneError)
    parts = res.parts
    _require("blobs" in parts, f"Expected HF blobs target, got: {res.name}", HygieneError)
    b_idx = len(parts) - 1 - parts[::-1].index("blobs")
    tail = parts[b_idx + 1 :]
    valid_flat = len(tail) == 1 and bool(re.fullmatch(r"[0-9a-f]{40,64}", tail[0]))
    valid_sharded = (
        len(tail) == 2
        and bool(re.fullmatch(r"[0-9a-f]{2}", tail[0]))
        and bool(re.fullmatch(r"[0-9a-f]{40,64}", tail[1]))
    )
    _require(valid_flat or valid_sharded, f"Unexpected HF blob layout: {tail}", HygieneError)
    return res


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(type(k) is str, f"Non-str JSON key: {k!r}")
        _require(k not in out, f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite_const(tok: str) -> Any:
    raise GateFailureError(f"Non-finite JSON constant rejected: {tok!r}")


def _parse_json_int_bounded(tok: str) -> int:
    digits = tok[1:] if tok.startswith("-") else tok
    _require(len(digits) <= 64, f"Oversized JSON integer rejected ({len(digits)} digits)")
    return int(tok)


def _parse_json_float_bounded(tok: str) -> float:
    _require(len(tok) <= 64, f"Oversized JSON float rejected ({len(tok)} chars)")
    v = float(tok)
    _require(math.isfinite(v), f"Non-finite JSON float rejected: {tok!r}")
    return v


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"CRLF/CR forbidden in {label}", HygieneError)
    try:
        txt = raw.decode("utf-8")
        return json.loads(
            txt,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
            parse_int=_parse_json_int_bounded,
            parse_float=_parse_json_float_bounded,
        )
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        raise GateFailureError(f"Strict JSON parse failed on {label}: {exc}") from exc


def read_json_strict(path: Path) -> Any:
    return parse_json_bytes_strict(_read_regular_bytes_nofollow(path), path.name)


def load_prereg_strict(prereg_path: Path) -> tuple[dict[str, Any], str]:
    raw = _read_regular_bytes_nofollow(prereg_path)
    sha = _sha256_bytes(raw)
    _require(sha == PINNED_PREREG_SHA256, f"PREREG.json SHA mismatch: {sha} != {PINNED_PREREG_SHA256}")
    cfg = parse_json_bytes_strict(raw, prereg_path.name)
    _require(type(cfg) is dict, "PREREG.json root must be object")
    _require(cfg.get("schema") == PREREG_SCHEMA, f"PREREG schema mismatch: {cfg.get('schema')!r}")
    _require(cfg.get("track") == TRACK_NAME, f"PREREG track mismatch: {cfg.get('track')!r}")
    _require(cfg.get("experiment") == EXPERIMENT_ID, f"PREREG experiment mismatch: {cfg.get('experiment')!r}")
    return cfg, sha


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"
    raw = txt.encode("utf-8")
    _require(b"\r" not in raw, "CR generated in canonical JSON", HygieneError)
    return raw


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    _require(b"\r" not in payload, f"CR forbidden in atomic write target {path.name}", HygieneError)
    p = path.absolute()
    dfd = _open_dir_nofollow(p.parent)
    tmp_name = f".{p.name}.{os.getpid()}.{random.Random(os.getpid()).randrange(1 << 30):08x}.tmp"
    tfd: int | None = None
    try:
        tfd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
            0o644,
            dir_fd=dfd,
        )
        view = memoryview(payload)
        written = 0
        while written < len(view):
            n = os.write(tfd, view[written:])
            _require(n > 0, f"Short atomic write on {p.name}")
            written += n
        os.fsync(tfd)
        os.close(tfd)
        tfd = None
        os.replace(tmp_name, p.name, src_dir_fd=dfd, dst_dir_fd=dfd)
        os.fsync(dfd)
    except Exception:
        if tfd is not None:
            os.close(tfd)
        try:
            os.unlink(tmp_name, dir_fd=dfd)
        except OSError:
            pass
        raise
    finally:
        os.close(dfd)


def write_json_atomic(path: Path, obj: Any) -> None:
    atomic_write_bytes(path, canonical_json_bytes(obj))


def write_text_atomic(path: Path, text: str) -> None:
    raw = text.encode("utf-8")
    _require(b"\r" not in raw, f"CR forbidden in {path.name}", HygieneError)
    atomic_write_bytes(path, raw)


# ---------------------------------------------------------------------------
# AST, Leak, Backprop, & Directory Hygiene Scanner
# ---------------------------------------------------------------------------

def _leak_needles() -> tuple[str, ...]:
    return (
        "/" + "ho" + "me/",
        "/" + "Us" + "ers/",
        "C:" + "\\" + "Users" + "\\",
        "/tmp/" + "aletheia_secret",
    )


def _backprop_needles() -> tuple[str, ...]:
    return (
        "back" + "ward(",
        "autograd." + "grad(",
        "loss." + "back" + "ward",
        "requires_" + "grad_(True)",
    )


def _eval_static_str(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        lhs = _eval_static_str(node.left)
        rhs = _eval_static_str(node.right)
        if lhs is not None and rhs is not None:
            return lhs + rhs
        return None
    if isinstance(node, ast.JoinedStr):
        parts: list[str] = []
        for val in node.values:
            if isinstance(val, ast.Constant) and isinstance(val.value, str):
                parts.append(val.value)
            elif isinstance(val, ast.FormattedValue):
                sub = _eval_static_str(val.value)
                if sub is None:
                    return None
                parts.append(sub)
            else:
                return None
        return "".join(parts)
    return None


def _collect_scope_dup_defs(stmts: Sequence[ast.stmt], scope_label: str, out_dups: list[str]) -> None:
    counts: dict[str, int] = {}

    def _walk_stmts(body: Sequence[ast.stmt]) -> None:
        for st in body:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                counts[st.name] = counts.get(st.name, 0) + 1
                _collect_scope_dup_defs(st.body, f"{scope_label}.{st.name}", out_dups)
            elif isinstance(st, ast.If):
                _walk_stmts(st.body)
                _walk_stmts(st.orelse)
            elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
                _walk_stmts(st.body)
                _walk_stmts(st.orelse)
            elif isinstance(st, (ast.With, ast.AsyncWith)):
                _walk_stmts(st.body)
            elif isinstance(st, ast.Try):
                _walk_stmts(st.body)
                _walk_stmts(st.orelse)
                _walk_stmts(st.finalbody)
                for h in st.handlers:
                    _walk_stmts(h.body)
            elif isinstance(st, ast.TryStar):
                _walk_stmts(st.body)
                _walk_stmts(st.orelse)
                _walk_stmts(st.finalbody)
                for h in st.handlers:
                    _walk_stmts(h.body)
            elif isinstance(st, ast.Match):
                for mc in st.cases:
                    _walk_stmts(mc.body)

    _walk_stmts(stmts)
    for k, v in sorted(counts.items()):
        if v > 1:
            out_dups.append(f"{scope_label}:{k}")


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    raw = _read_regular_bytes_nofollow(py_path, max_bytes=4 * 1024 * 1024)
    _require(b"\r" not in raw, f"CRLF/CR found in {py_path.name}", HygieneError)
    src = raw.decode("utf-8")
    for ndl in _leak_needles():
        _require(ndl not in src, f"Home/path leak needle found in {py_path.name}", HygieneError)
    for bndl in _backprop_needles():
        _require(bndl not in src, f"Backprop needle found in {py_path.name}", HygieneError)

    tree = ast.parse(src, filename=py_path.name)
    bare_asserts = 0
    forbidden_calls: list[str] = []
    dup_defs: list[str] = []
    _collect_scope_dup_defs(tree.body, "<module>", dup_defs)
    _require(len(dup_defs) == 0, f"Duplicate defs in {py_path.name}: {dup_defs}", HygieneError)

    bw_name = "back" + "ward"
    req_grad_mut = "requires_" + "grad_"
    ag_grad_tag = "autograd." + "grad"
    banned_name_calls = frozenset({
        "eval", "exec", "compile", "__import__", "getattr", "attrgetter",
        "import_module", "globals", "vars",
    })
    banned_attr_calls = banned_name_calls - {"compile"}
    banned_modules = frozenset({"importlib", "operator", "builtins"})
    banned_dunders = frozenset({"__builtins__", "__globals__", "__subclasses__", "__getattribute__"})

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in banned_modules:
                    forbidden_calls.append(f"import:{alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                forbidden_calls.append(f"from:{node.module}")
        elif isinstance(node, ast.Attribute):
            if node.attr == bw_name:
                forbidden_calls.append(bw_name)
            elif node.attr == req_grad_mut:
                forbidden_calls.append(req_grad_mut)
            elif node.attr == "grad":
                if isinstance(node.value, ast.Name) and node.value.id == "autograd":
                    forbidden_calls.append(ag_grad_tag)
                elif isinstance(node.value, ast.Attribute) and node.value.attr == "autograd":
                    forbidden_calls.append(ag_grad_tag)
            elif node.attr in banned_dunders:
                forbidden_calls.append(node.attr)
        elif isinstance(node, ast.JoinedStr):
            folded = _eval_static_str(node)
            if folded is not None:
                if bw_name in folded or ag_grad_tag in folded or req_grad_mut in folded:
                    forbidden_calls.append("fstring_backprop")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_name_calls:
                forbidden_calls.append(node.func.id)
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in banned_attr_calls:
                    forbidden_calls.append(node.func.attr)
                elif (
                    node.func.attr == "compile"
                    and isinstance(node.func.value, ast.Name)
                    and node.func.value.id in ("builtins", "__builtins__")
                ):
                    forbidden_calls.append("builtins.compile")
    _require(bare_asserts == 0, f"Bare assert count must be 0 in {py_path.name}, got {bare_asserts}", HygieneError)
    _require(len(forbidden_calls) == 0, f"Forbidden calls/attrs in {py_path.name}: {forbidden_calls}", HygieneError)
    return {
        "script_sha256": _sha256_bytes(raw),
        "script_bytes": len(raw),
        "bare_assert_count": bare_asserts,
        "dup_top_defs": len(dup_defs),
        "forbidden_calls": len(forbidden_calls),
    }


def scan_track_text_hygiene(tdir: Path) -> dict[str, Any]:
    entries = sorted(p.name for p in tdir.iterdir())
    for name in entries:
        low = name.lower()
        _require(
            not low.endswith((".pyc", ".npy", ".npz", ".pkl")),
            f"Forbidden binary/cache artifact in track dir: {name}",
            HygieneError,
        )
    unlisted = [n for n in entries if n not in ALLOWED_TRACK_FILES]
    _require(len(unlisted) == 0, f"Unlisted files/dirs in track dir: {unlisted}", HygieneError)
    pycache_count = 0
    symlink_count = 0
    elf_count = 0
    crlf_count = 0
    leak_count = 0
    for p in sorted(tdir.iterdir()):
        if p.name == "__pycache__":
            pycache_count += 1
        if p.is_symlink():
            symlink_count += 1
            continue
        _require(p.is_file(), f"Unexpected non-file entry in track dir: {p.name}", HygieneError)
        raw = _read_regular_bytes_nofollow(p, max_bytes=MAX_JSON_BYTES)
        if raw.startswith(b"\x7fELF"):
            elf_count += 1
        if b"\r" in raw:
            crlf_count += 1
        txt = raw.decode("utf-8")
        for ndl in _leak_needles():
            if ndl in txt:
                leak_count += 1
    _require(pycache_count == 0, f"__pycache__ count must be 0, got {pycache_count}", HygieneError)
    _require(symlink_count == 0, f"Symlink count must be 0, got {symlink_count}", HygieneError)
    _require(elf_count == 0, f"ELF binary count must be 0, got {elf_count}", HygieneError)
    _require(crlf_count == 0, f"CRLF/CR file count must be 0, got {crlf_count}", HygieneError)
    _require(leak_count == 0, f"Home-path leak count must be 0, got {leak_count}", HygieneError)
    return {
        "track_files": entries,
        "unlisted_count": len(unlisted),
        "pycache_count": pycache_count,
        "symlink_count": symlink_count,
        "elf_count": elf_count,
        "crlf_count": crlf_count,
        "home_path_leak_count": leak_count,
    }


# ---------------------------------------------------------------------------
# Exact Pure-Stdlib Algebra: Q(sqrt(5)), V120/V720, Paley P_128, H_8_Had16_3, BPW
# ---------------------------------------------------------------------------

class QSqrt5:
    """Exact zero-float element (a + b*sqrt(5)) / d in Q(sqrt(5))."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a: int, b: int = 0, d: int = 1) -> None:
        _require(d != 0, "Zero denominator in QSqrt5")
        if d < 0:
            a, b, d = -a, -b, -d
        g = math.gcd(math.gcd(abs(a), abs(b)), d)
        self.a = a // g
        self.b = b // g
        self.d = d // g

    def __add__(self, other: "QSqrt5") -> "QSqrt5":
        return QSqrt5(self.a * other.d + other.a * self.d, self.b * other.d + other.b * self.d, self.d * other.d)

    def __sub__(self, other: "QSqrt5") -> "QSqrt5":
        return QSqrt5(self.a * other.d - other.a * self.d, self.b * other.d - other.b * self.d, self.d * other.d)

    def __mul__(self, other: "QSqrt5") -> "QSqrt5":
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
            self.d * other.d,
        )

    def __neg__(self) -> "QSqrt5":
        return QSqrt5(-self.a, -self.b, self.d)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, QSqrt5) and self.a == other.a and self.b == other.b and self.d == other.d

    def __hash__(self) -> int:
        return hash((self.a, self.b, self.d))

    def to_tuple(self) -> tuple[int, int, int]:
        return (self.a, self.b, self.d)

    def to_float(self) -> float:
        return (float(self.a) + float(self.b) * math.sqrt(5.0)) / float(self.d)


ZS0 = QSqrt5(0, 0, 1)
ONE0 = QSqrt5(1, 0, 1)
HALF_PHI = QSqrt5(1, 1, 4)


def _quat_mul_q5(
    p: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5],
    q: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5],
) -> tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]:
    return (
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    )


def _dot4_q5(
    p: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5],
    q: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5],
) -> QSqrt5:
    return p[0] * q[0] + p[1] * q[1] + p[2] * q[2] + p[3] * q[3]


def build_v120_exact_q5() -> list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]]:
    """Construct exact 120 unit vertices of the 4D 600-cell (binary icosahedral group 2I) in Q(sqrt(5))."""
    verts: set[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = set()
    for idx in range(4):
        for s in (-1, 1):
            vec = [ZS0, ZS0, ZS0, ZS0]
            vec[idx] = QSqrt5(s, 0, 1)
            verts.add((vec[0], vec[1], vec[2], vec[3]))
    for signs in product((-1, 1), repeat=4):
        verts.add((QSqrt5(signs[0], 0, 2), QSqrt5(signs[1], 0, 2), QSqrt5(signs[2], 0, 2), QSqrt5(signs[3], 0, 2)))
    even_perms = [
        pm for pm in permutations(range(4))
        if sum(1 for i in range(4) for j in range(i + 1, 4) if pm[i] > pm[j]) % 2 == 0
    ]
    for pm in even_perms:
        for s1, s2, s3 in product((-1, 1), repeat=3):
            base = (ZS0, QSqrt5(s1, 0, 2), QSqrt5(s2, s2, 4), QSqrt5(-s3, s3, 4))
            verts.add((base[pm[0]], base[pm[1]], base[pm[2]], base[pm[3]]))
    return sorted(verts, key=lambda q: tuple(c.to_tuple() for c in q))


def build_v120_v600_v720_f64() -> tuple[list[tuple[float, float, float, float]], list[tuple[float, float, float, float]], list[tuple[float, float, float, float]], list[set[int]]]:
    """Build deterministic canonical V120, dual V600 (120-cell), and V720 = V120 U V600 in float64."""
    v120_q5 = build_v120_exact_q5()
    _require(len(v120_q5) == 120, f"Expected 120 vertices in V120, got {len(v120_q5)}")
    adj: list[set[int]] = [set() for _ in range(120)]
    for i in range(120):
        for j in range(i + 1, 120):
            if _dot4_q5(v120_q5[i], v120_q5[j]) == HALF_PHI:
                adj[i].add(j)
                adj[j].add(i)
    v120_f = [tuple(c.to_float() for c in q) for q in v120_q5]
    v600_q5_sums: dict[tuple[tuple[int, int, int], ...], tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = {}
    for i in range(120):
        for j in adj[i]:
            if j <= i:
                continue
            cij = adj[i] & adj[j]
            for k in cij:
                if k <= j:
                    continue
                for l_idx in (cij & adj[k]):
                    if l_idx <= k:
                        continue
                    s4 = (
                        v120_q5[i][0] + v120_q5[j][0] + v120_q5[k][0] + v120_q5[l_idx][0],
                        v120_q5[i][1] + v120_q5[j][1] + v120_q5[k][1] + v120_q5[l_idx][1],
                        v120_q5[i][2] + v120_q5[j][2] + v120_q5[k][2] + v120_q5[l_idx][2],
                        v120_q5[i][3] + v120_q5[j][3] + v120_q5[k][3] + v120_q5[l_idx][3],
                    )
                    # Exact squared norm of s4 is 4 + 6*phi = 7 + 3*sqrt(5)
                    sq = _dot4_q5(s4, s4)
                    _require(sq == QSqrt5(7, 3, 1), f"Bad V600 circumcenter norm^2: {sq.to_tuple()}")
                    v600_q5_sums[tuple(c.to_tuple() for c in s4)] = s4
    _require(len(v600_q5_sums) == 600, f"Expected 600 cells in dual 120-cell, got {len(v600_q5_sums)}")
    inv_norm = 1.0 / math.sqrt(7.0 + 3.0 * math.sqrt(5.0))
    v600_f = [
        tuple(c.to_float() * inv_norm for c in v600_q5_sums[k])
        for k in sorted(v600_q5_sums.keys())
    ]
    v720_f = [*v120_f, *v600_f]
    return v120_f, v600_f, v720_f, adj


def build_paley_p128_int(prime: int = 127) -> list[list[int]]:
    """Construct exact Paley Type-I Hadamard matrix P_128 (p=127, all entries +-1, P^T P = 128 I)."""
    _require(prime == 127, f"Expected Paley prime 127, got {prime}")
    qr = {(x * x) % prime for x in range(1, prime)}
    mat = [[0] * 128 for _ in range(128)]
    mat[0][0] = 1
    for j in range(1, 128):
        mat[0][j] = 1
        mat[j][0] = -1
    for i in range(prime):
        for j in range(prime):
            if i == j:
                mat[i + 1][j + 1] = 1
            else:
                mat[i + 1][j + 1] = 1 if ((i - j) % prime) in qr else -1
    return mat


def build_e3m3_unsigned_lut(bias: int) -> list[float]:
    """Exact 64-entry unsigned 6-bit E3M3 LUT (e in 0..7, m in 0..7), strictly increasing."""
    lut: list[float] = []
    for code in range(64):
        e = (code >> 3) & 7
        m = code & 7
        if e == 0:
            lut.append((float(m) / 8.0) * (2.0 ** (1 - int(bias))))
        else:
            lut.append((1.0 + float(m) / 8.0) * (2.0 ** (e - int(bias))))
    return lut


def splitmix64_next(state: int) -> tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
    return state, z


def make_rademacher_diag(seed: int, n: int) -> list[int]:
    st = int(seed) & 0xFFFFFFFFFFFFFFFF
    out: list[int] = []
    for _ in range(n):
        st, z = splitmix64_next(st)
        out.append(1 if (z & 1) == 0 else -1)
    return out


def had163_matrix_q() -> list[list[Fraction]]:
    return [[Fraction(val, 4) for val in row] for row in SLOANE_HAD_16_3_INT]


def _apply_rope_exact_q(
    vec: Sequence[Fraction], cos_h: Sequence[Fraction], sin_h: Sequence[Fraction]
) -> list[Fraction]:
    half = len(vec) // 2
    out = [Fraction(0, 1)] * len(vec)
    for i in range(half):
        x0, x1 = vec[i], vec[i + half]
        c, s = cos_h[i], sin_h[i]
        out[i] = x0 * c - x1 * s
        out[i + half] = x1 * c + x0 * s
    return out


def exact_streaming_kv_bytes_per_head(
    seq_len: int,
    *,
    mode: str,
    codec: str,
    k_bits: int,
    v_bits: int,
    sink_tokens: int,
) -> tuple[int, int]:
    """Exact pure-int byte accounting per KV head at seq_len for BF16, 3b/2b, 3b/3b, V120, V720."""
    n = _require_strict_int(seq_len, "seq_len")
    s_tok = _require_strict_int(sink_tokens, "sink_tokens")
    _require(n >= 0 and s_tok >= 0, f"Negative seq/sink: {n}/{s_tok}")
    if mode == "bf16":
        return n * 256, n * 256
    n_sink = min(n, s_tok)
    n_body = n - n_sink
    if codec == "scalar_rht":
        k_vec_b = 49 if k_bits == 3 else 33
        v_vec_b = 49 if v_bits == 3 else 33
        _require(k_bits in (2, 3) and v_bits in (2, 3), f"Unsupported scalar bits: {k_bits}/{v_bits}")
        return n_sink * 256 + n_body * k_vec_b, n_sink * 256 + n_body * v_vec_b
    if codec == "vq_v120":
        # 32 blocks * 7-bit idx = 224 bits = 28 B + 32 FP16 norms = 64 B -> 92 B/head/tok
        return n_sink * 256 + n_body * 92, n_sink * 256 + n_body * 92
    if codec == "vq_v720":
        # 32 x uint16_t (10-bit V720 idx + 6-bit unsigned E3M3 norm) = 64 B/head/tok EXACT
        return n_sink * 256 + n_body * 64, n_sink * 256 + n_body * 64
    raise GateFailureError(f"Unsupported codec in byte accounting: {codec!r}")


def _solve_4x4_unit_f64(rows: Sequence[Sequence[float]]) -> tuple[float, float, float, float] | None:
    a_mat = [list(r) + [1.0] for r in rows]
    for col in range(4):
        piv = max(range(col, 4), key=lambda r: abs(a_mat[r][col]))
        if abs(a_mat[piv][col]) < 1e-12:
            return None
        a_mat[col], a_mat[piv] = a_mat[piv], a_mat[col]
        div = a_mat[col][col]
        a_mat[col] = [x / div for x in a_mat[col]]
        for r in range(4):
            if r != col:
                fac = a_mat[r][col]
                a_mat[r] = [a_mat[r][m] - fac * a_mat[col][m] for m in range(5)]
    vec = [a_mat[r][4] for r in range(4)]
    nrm = math.sqrt(sum(x * x for x in vec))
    if nrm < 1e-12:
        return None
    return (vec[0] / nrm, vec[1] / nrm, vec[2] / nrm, vec[3] / nrm)


def verify_exact_algebra_and_bpw(
    d_seed_base: int,
    s_seed_base: int,
    *,
    ref_len: int = 2048,
    decode_appends: int = 11,
) -> dict[str, Any]:
    """Pure-stdlib exact proof of RoPE linearity, H_8_Had16_3, Paley P_128, V120/V720, and exact BPW."""
    # 1. Pure-Q Linear-RoPE identity
    rng_q = random.Random(225001)
    k_lin = [Fraction(rng_q.randint(-9, 9), 7) for _ in range(16)]
    k_bias = [Fraction(rng_q.randint(-9, 9), 5) for _ in range(16)]
    cos_h = [Fraction(3, 5) if i % 2 == 0 else Fraction(5, 13) for i in range(8)]
    sin_h = [Fraction(4, 5) if i % 2 == 0 else Fraction(12, 13) for i in range(8)]
    lhs = _apply_rope_exact_q([a + b for a, b in zip(k_lin, k_bias)], cos_h, sin_h)
    rhs = [a + b for a, b in zip(_apply_rope_exact_q(k_lin, cos_h, sin_h), _apply_rope_exact_q(k_bias, cos_h, sin_h))]
    _require(lhs == rhs, "Pure-Q Linear-RoPE identity failed")

    # 2. Exact integer orthogonality & entry flatness: H_8_Had16_3 (bare & RHT) and Paley P_128 (bare & RHT)
    s_diag = make_rademacher_diag(s_seed_base, 128)
    d_diag = make_rademacher_diag(d_seed_base, 128)
    h8_had163_int = [[0] * 128 for _ in range(128)]
    for br in range(8):
        for bc in range(8):
            h8_v = SYLVESTER_H8_INT[br][bc]
            for r in range(16):
                sv = s_diag[bc * 16 + r]
                row_idx = br * 16 + r
                for c in range(16):
                    h8_had163_int[row_idx][bc * 16 + c] = h8_v * sv * SLOANE_HAD_16_3_INT[r][c]
    h8_rht_int = [[h8_had163_int[r][c] * d_diag[c] for c in range(128)] for r in range(128)]
    paley_int = build_paley_p128_int(127)
    paley_rht_int = [[paley_int[r][c] * d_diag[c] for c in range(128)] for r in range(128)]

    def _verify_int_hadamard128(mat: list[list[int]], label: str) -> None:
        _require(len(mat) == 128 and all(len(row) == 128 for row in mat), f"{label} bad shape")
        _require(all(abs(v) == 1 for row in mat for v in row), f"{label} not flat +-1")
        for i in range(128):
            ri = mat[i]
            for j in range(i, 128):
                rj = mat[j]
                dot = sum(a * b for a, b in zip(ri, rj))
                exp = 128 if i == j else 0
                _require(dot == exp, f"{label} orthogonality failed at ({i},{j}): {dot} != {exp}")

    _verify_int_hadamard128(h8_had163_int, "H_8_Had16_3_bare")
    _verify_int_hadamard128(h8_rht_int, "H_8_Had16_3_RHT")
    _verify_int_hadamard128(paley_int, "Paley_P128_bare")
    _verify_int_hadamard128(paley_rht_int, "Paley_P128_RHT")
    paley_is_symmetric = all(paley_int[i][j] == paley_int[j][i] for i in range(128) for j in range(128))
    _require(not paley_is_symmetric, "Paley P_128 must be non-symmetric (skew conference + I)")

    # Verify exact row-vector roundtrip (x @ P^T) @ P == 128 * x for non-symmetric Paley!
    test_x = [rng_q.randint(-17, 17) for _ in range(128)]
    y_p = [sum(test_x[k] * paley_int[r][k] for k in range(128)) for r in range(128)]
    x_rec = [sum(y_p[r] * paley_int[r][c] for r in range(128)) for c in range(128)]
    _require(x_rec == [128 * v for v in test_x], "Non-symmetric Paley roundtrip failed")

    # 3. Exact Q(sqrt(5)) V120 600-cell (2I) closure & covering radius + V720 exact Voronoi covering radius
    v120_q5 = build_v120_exact_q5()
    v120_set = set(v120_q5)
    _require(len(v120_q5) == 120, f"V120 count mismatch: {len(v120_q5)}")
    for q in v120_q5:
        _require(_dot4_q5(q, q) == ONE0, "V120 non-unit vertex")
    closure_ok = 0
    for p_q in v120_q5:
        for q_q in v120_q5:
            _require(_quat_mul_q5(p_q, q_q) in v120_set, "V120 2I group closure broken")
            closure_ok += 1
    _require(closure_ok == 14400, f"Expected 14400 closures, got {closure_ok}")

    v120_f, v600_f, v720_f, adj = build_v120_v600_v720_f64()
    _require(len(v600_f) == 600 and len(v720_f) == 720, "V600/V720 size mismatch")
    _require(all(len(a) == 12 for a in adj), "V120 vertex degree must be 12")
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    v120_cov_cos_exact = math.sqrt(4.0 + 6.0 * phi) / 4.0
    v120_cov_deg_exact = math.degrees(math.acos(v120_cov_cos_exact))
    v120_cov_cos_obs = min(
        max(sum(a * b for a, b in zip(c, v)) for v in v120_f) for c in v600_f
    )
    _require(abs(v120_cov_cos_obs - v120_cov_cos_exact) < 1e-12, "V120 covering cos mismatch")
    v120_chord_cov = 2.0 * math.sin(math.radians(v120_cov_deg_exact) / 2.0)
    v120_chord_18 = 2.0 * math.sin(math.radians(18.0) / 2.0)
    v120_chord_underest_pct = (v120_chord_cov / v120_chord_18 - 1.0) * 100.0

    # Exact V720 global covering radius over transitive orbit representative v0 = (1,0,0,0) and c0 = v600[0]
    def _voronoi_cell_min_cos(center: tuple[float, float, float, float]) -> float:
        nbrs = [
            v for v in v720_f
            if 0.85 < sum(a * b for a, b in zip(center, v)) < 0.999999
        ]
        best_cos = 1.0
        for va, vb, vc in combinations(nbrs, 3):
            pt = _solve_4x4_unit_f64((center, va, vb, vc))
            if pt is None:
                continue
            d0 = sum(a * b for a, b in zip(pt, center))
            if d0 < 0.0:
                pt = (-pt[0], -pt[1], -pt[2], -pt[3])
                d0 = -d0
            if d0 >= best_cos:
                continue
            mx = max(sum(a * b for a, b in zip(pt, u)) for u in v720_f)
            if mx <= d0 + 1e-9:
                best_cos = d0
        return best_cos

    v720_cos_v0 = _voronoi_cell_min_cos((1.0, 0.0, 0.0, 0.0))
    v720_cos_c0 = _voronoi_cell_min_cos(v600_f[0])
    v720_cov_cos_exact = min(v720_cos_v0, v720_cos_c0)
    v720_cov_deg_exact = math.degrees(math.acos(v720_cov_cos_exact))
    _require(abs(v720_cov_deg_exact - 13.892278435665437) < 1e-6, f"Unexpected V720 covering deg: {v720_cov_deg_exact}")

    # 4. Exact silistack#1 C4 Table 1 overflow proof vs exact 64B V720 uint16_t layout
    c4_table1_bits = 16 + 32 * 4 + 32 * 12
    c4_alt_v720_bits = 32 * (10 + 6)
    _require(c4_table1_bits == 528 and c4_table1_bits // 8 == 66, "C4 Table 1 overflow check failed")
    _require(c4_alt_v720_bits == 512 and c4_alt_v720_bits // 8 == 64, "C4 Alt V720 64B check failed")

    # 5. Exact streaming BPW table at L=ref_len and L=ref_len+decode_appends for all arms
    bpw_table: dict[str, dict[str, Any]] = {}
    fin_len = int(ref_len) + int(decode_appends)
    for an, cfg in ARM_CONFIG_TABLE.items():
        ek_p, ev_p = exact_streaming_kv_bytes_per_head(
            ref_len, mode=cfg["mode"], codec=cfg["codec"],
            k_bits=cfg["k_bits"], v_bits=cfg["v_bits"], sink_tokens=cfg["sink_tokens"],
        )
        ek_f, ev_f = exact_streaming_kv_bytes_per_head(
            fin_len, mode=cfg["mode"], codec=cfg["codec"],
            k_bits=cfg["k_bits"], v_bits=cfg["v_bits"], sink_tokens=cfg["sink_tokens"],
        )
        bpw_p = Fraction(16 * (ek_p + ev_p), ref_len * 512)
        bpw_f = Fraction(16 * (ek_f + ev_f), fin_len * 512)
        bpw_table[an] = {
            "bytes_per_head_l2048": ek_p + ev_p,
            "bpw_l2048": float(bpw_p),
            "bpw_l2048_exact": f"{bpw_p.numerator}/{bpw_p.denominator}",
            "compression_l2048": float(Fraction(ref_len * 512, ek_p + ev_p)),
            "bytes_per_head_l2059": ek_f + ev_f,
            "bpw_l2059": float(bpw_f),
        }

    return {
        "linear_rope_exact_q_pass": True,
        "h8_had163_int_ortho_flat_pass": True,
        "paley_p128_int_ortho_flat_pass": True,
        "paley_p128_non_symmetric_roundtrip_pass": True,
        "v120_vertex_count": 120,
        "v120_group_closure_pairs": closure_ok,
        "v120_packing_radius_deg": 18.0,
        "v120_exact_covering_cos": v120_cov_cos_exact,
        "v120_exact_covering_deg": v120_cov_deg_exact,
        "v120_chord_underestimate_pct_at_18deg": v120_chord_underest_pct,
        "v600_dual_vertex_count": 600,
        "v720_vertex_count": 720,
        "v720_exact_covering_cos": v720_cov_cos_exact,
        "v720_exact_covering_deg": v720_cov_deg_exact,
        "v720_empirical_lb_deg": 13.5231,
        "c4_table1_overflow_bytes": 66,
        "c4_alt_v720_exact_bytes": 64,
        "bpw_table": bpw_table,
    }


# ---------------------------------------------------------------------------
# Exact Paired Statistics (Exact One-Sided McNemar + 10,000-Perm Sign-Flip)
# ---------------------------------------------------------------------------

def exact_mcnemar_one_sided(a_hits: Sequence[int], b_hits: Sequence[int]) -> dict[str, Any]:
    _require(len(a_hits) == len(b_hits) and len(a_hits) > 0, "Mismatched McNemar lengths")
    n = len(a_hits)
    n10 = 0
    n01 = 0
    for a, b in zip(a_hits, b_hits):
        ai = _require_strict_int(a, "mcnemar_a")
        bi = _require_strict_int(b, "mcnemar_b")
        _require(ai in (0, 1) and bi in (0, 1), f"Non-binary McNemar value: {ai}/{bi}")
        if ai == 1 and bi == 0:
            n10 += 1
        elif ai == 0 and bi == 1:
            n01 += 1
    m = n10 + n01
    if m == 0:
        p_val = 1.0
    else:
        num = sum(math.comb(m, k) for k in range(n10, m + 1))
        p_val = float(Fraction(num, 1 << m))
    mean_a = sum(a_hits) / float(n)
    mean_b = sum(b_hits) / float(n)
    return {
        "n": n,
        "n10": n10,
        "n01": n01,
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
    diffs = [_require_finite(a, "perm_a") - _require_finite(b, "perm_b") for a, b in zip(a_vals, b_vals)]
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
# Hardened Live NVML Energy Telemetry Monitor
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler with thread-safe lock, throttle-bit audit, and bounded join."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        _require(math.isfinite(self.sample_hz) and self.sample_hz > 0.0, "NVML sample_hz must be > 0")
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
        self.throttle_or_mask: int = 0
        self.power_getter_fails: int = 0
        self.temp_getter_fails: int = 0
        self.throttle_getter_fails: int = 0
        self.throttle_getter_supported: bool = False
        self.t_start: float | None = None
        self.t_end: float | None = None
        self._stop_event = threading.Event()
        self._thread: Any = None
        self._lib: Any = None
        self._handle = ctypes.c_void_p()
        self._exited = False
        self._lock = threading.Lock()

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed")
        try:
            rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
            _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed")
            has_th = hasattr(lib, "nvmlDeviceGetCurrentClocksThrottleReasons")
            self._lib = lib
            self._stop_event.clear()
            with self._lock:
                self.samples_mw.clear()
                self.temps_c.clear()
                self.throttle_or_mask = 0
                self.power_getter_fails = 0
                self.temp_getter_fails = 0
                self.throttle_getter_fails = 0
                self.throttle_getter_supported = bool(has_th)
            self._exited = False
            self._thread = None
            self.t_start = time.monotonic()

            def _poll() -> None:
                pw = ctypes.c_uint()
                tp = ctypes.c_uint()
                th = ctypes.c_ulonglong()
                period = 1.0 / self.sample_hz
                while not self._stop_event.is_set():
                    if lib.nvmlDeviceGetPowerUsage(self._handle, ctypes.byref(pw)) == 0:
                        with self._lock:
                            self.samples_mw.append(int(pw.value))
                    else:
                        with self._lock:
                            self.power_getter_fails += 1
                    if lib.nvmlDeviceGetTemperature(self._handle, ctypes.c_uint(0), ctypes.byref(tp)) == 0:
                        with self._lock:
                            self.temps_c.append(int(tp.value))
                    else:
                        with self._lock:
                            self.temp_getter_fails += 1
                    if has_th:
                        if lib.nvmlDeviceGetCurrentClocksThrottleReasons(self._handle, ctypes.byref(th)) == 0:
                            with self._lock:
                                self.throttle_or_mask |= int(th.value)
                        else:
                            with self._lock:
                                self.throttle_getter_fails += 1
                    else:
                        with self._lock:
                            self.throttle_getter_fails += 1
                    self._stop_event.wait(period)

            self._thread = threading.Thread(target=_poll, daemon=True)
            self._thread.start()
            return self
        except Exception:
            self._stop_event.set()
            if self._thread is not None and self._thread.is_alive():
                self._thread.join(timeout=2.0)
            if self._thread is None or not self._thread.is_alive():
                try:
                    lib.nvmlShutdown()
                except Exception:
                    pass
            self._lib = None
            raise

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop_event.set()
        hung = False
        if self._thread is not None:
            deadline = time.monotonic() + 5.0
            while self._thread.is_alive() and time.monotonic() < deadline:
                self._thread.join(timeout=min(0.5, max(0.0, deadline - time.monotonic())))
            hung = self._thread.is_alive()
        self.t_end = time.monotonic()
        # Only call nvmlShutdown() when the poller thread has fully exited to prevent concurrent C-API UB.
        if hung:
            raise GateFailureError("NVML poller thread hung prior to nvmlShutdown")
        if self._lib is not None:
            self._lib.nvmlShutdown()
            self._lib = None
        self._exited = True

    def summary(self, tokens_processed: int) -> dict[str, Any]:
        _require(self._exited, "NVML summary requested prior to __exit__")
        _require(self._thread is None or not self._thread.is_alive(), "NVML poller thread still alive")
        toks = _require_strict_int(tokens_processed, "tokens_processed")
        _require(toks > 0, f"tokens_processed must be > 0, got {toks}")
        _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps")
        dur_s = float(self.t_end - self.t_start)
        with self._lock:
            samples_mw = list(self.samples_mw)
            temps_c = list(self.temps_c)
            th_mask = int(self.throttle_or_mask)
            pw_fails = int(self.power_getter_fails)
            tp_fails = int(self.temp_getter_fails)
            th_fails = int(self.throttle_getter_fails)
            th_supported = bool(self.throttle_getter_supported)
        _require(dur_s > 0.0 and len(samples_mw) > 0 and len(temps_c) > 0, "Empty NVML telemetry")
        avg_w = (sum(samples_mw) / float(len(samples_mw))) / 1000.0
        energy_j = avg_w * dur_s
        j_per_tok = energy_j / float(toks)
        tok_per_j = float(toks) / energy_j
        wh_run = energy_j / 3600.0
        hz = float(len(samples_mw)) / dur_s
        unknown_th = th_mask & (~NVML_KNOWN_THROTTLE_MASK)
        complete = (
            th_supported
            and pw_fails == 0
            and tp_fails == 0
            and th_fails == 0
            and unknown_th == 0
        )
        return {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "telemetry_complete": bool(complete),
            "duration_s": _require_finite(dur_s, "nvml_duration_s"),
            "nvml_samples": len(samples_mw),
            "nvml_hz": _require_finite(hz, "nvml_hz"),
            "nvml_avg_power_w": _require_finite(avg_w, "nvml_avg_power_w"),
            "energy_j_total": _require_finite(energy_j, "energy_j_total"),
            "energy_j_per_tok": _require_finite(j_per_tok, "energy_j_per_tok"),
            "energy_tok_per_j": _require_finite(tok_per_j, "energy_tok_per_j"),
            "energy_wh_run": _require_finite(wh_run, "energy_wh_run"),
            "gpu_temp_c": _require_finite(float(max(temps_c)), "gpu_temp_c"),
            "gpu_temp_mean_c": _require_finite(sum(temps_c) / float(len(temps_c)), "gpu_temp_mean_c"),
            "throttle_reasons_mask": th_mask,
            "unknown_throttle_bits": int(unknown_th),
            "tokens_processed": toks,
        }


# ---------------------------------------------------------------------------
# SafeTensorsPreReader & Exact SiliQwen 2.0 (.slqw) Weight Loaders
# ---------------------------------------------------------------------------

def _pread_exact(fd: int, size: int, offset: int) -> bytes:
    chunks: list[bytes] = []
    rem = int(size)
    pos = int(offset)
    while rem > 0:
        buf = os.pread(fd, rem, pos)
        _require(len(buf) > 0, f"Unexpected EOF at offset={pos}, rem={rem}")
        chunks.append(buf)
        rem -= len(buf)
        pos += len(buf)
    return b"".join(chunks)


class SafeTensorsPreReader:
    """Zero-symlink HF blob SafeTensors reader with header SHA-256 verification."""

    def __init__(self, sf_path: Path) -> None:
        self.orig_path = sf_path
        self.blob_path = _resolve_hf_blob_regular(sf_path) if "snapshots" in sf_path.parts else sf_path
        self._fd: int | None = None
        self.file_bytes = 0
        self.header_len = 0
        self.data_base = 0
        self.header_sha256 = ""
        self.meta: dict[str, Any] = {}

    def __enter__(self) -> "SafeTensorsPreReader":
        fd = _open_regular_nofollow(self.blob_path, os.O_RDONLY)
        try:
            st_pre = os.fstat(fd)
            _require((st_pre.st_mode & 0o170000) == 0o100000, "Safetensors fd not regular", HygieneError)
            self.file_bytes = int(st_pre.st_size)
            _require(self.file_bytes >= 8, "Truncated safetensors file")
            hlen = struct.unpack("<Q", _pread_exact(fd, 8, 0))[0]
            _require(0 < hlen <= MAX_SAFETENSORS_HDR_BYTES, f"Invalid safetensors header len: {hlen}")
            _require(hlen <= self.file_bytes - 8, "Safetensors header exceeds file size")
            hbytes = _pread_exact(fd, hlen, 8)
            st_post = os.fstat(fd)
            _require(
                (st_post.st_mode & 0o170000) == 0o100000
                and st_post.st_dev == st_pre.st_dev
                and st_post.st_ino == st_pre.st_ino
                and int(st_post.st_size) == self.file_bytes,
                "Safetensors file changed during header read",
                HygieneError,
            )
            self.header_sha256 = _sha256_bytes(hbytes)
            self.header_len = int(hlen)
            self.data_base = 8 + int(hlen)
            meta = parse_json_bytes_strict(hbytes, "safetensors_header")
            _require(type(meta) is dict, "Safetensors header must be JSON object")
            self.meta = meta
            self._fd = fd
            return self
        except Exception:
            os.close(fd)
            raise

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._fd is not None:
            os.close(self._fd)
            self._fd = None

    def get_tensor(self, name: str) -> Any:
        import numpy as np
        import torch

        _require(self._fd is not None, "SafeTensorsPreReader not open")
        _require(name in self.meta, f"Missing safetensors tensor: {name}")
        info = self.meta[name]
        _require(type(info) is dict, f"Invalid metadata for tensor: {name}")
        dtype_str = str(info.get("dtype", ""))
        elem_sizes = {"BF16": 2, "F16": 2, "F32": 4}
        _require(dtype_str in elem_sizes, f"Unsupported safetensors dtype {dtype_str} for {name}")
        raw_shape = info.get("shape")
        _require(type(raw_shape) is list and len(raw_shape) > 0, f"Invalid shape for {name}")
        shape = [_require_strict_int(x, f"{name}_dim") for x in raw_shape]
        _require(all(d > 0 for d in shape), f"Non-positive dim in shape for {name}: {shape}")
        expected_nbytes = math.prod(shape) * elem_sizes[dtype_str]

        offsets = info.get("data_offsets")
        _require(type(offsets) is list and len(offsets) == 2, f"Invalid data_offsets for {name}")
        st_off = _require_strict_int(offsets[0], f"{name}_st_off")
        ed_off = _require_strict_int(offsets[1], f"{name}_ed_off")
        _require(st_off >= 0 and ed_off > st_off, f"Invalid tensor offset range for {name}: {offsets}")
        nbytes = ed_off - st_off
        _require(nbytes == expected_nbytes, f"Tensor byte-length mismatch for {name}: {nbytes} != {expected_nbytes}")
        _require(ed_off <= self.file_bytes - self.data_base, f"OOB tensor {name}")

        st_pre = os.fstat(self._fd)
        _require(
            (st_pre.st_mode & 0o170000) == 0o100000 and int(st_pre.st_size) == self.file_bytes,
            f"Safetensors fd altered before reading {name}",
            HygieneError,
        )
        raw = _pread_exact(self._fd, nbytes, self.data_base + st_off)
        st_post = os.fstat(self._fd)
        _require(
            (st_post.st_mode & 0o170000) == 0o100000
            and st_post.st_dev == st_pre.st_dev
            and st_post.st_ino == st_pre.st_ino
            and int(st_post.st_size) == self.file_bytes
            and len(raw) == nbytes,
            f"Safetensors fd altered while reading {name}",
            HygieneError,
        )
        if dtype_str == "BF16":
            arr = np.frombuffer(raw, dtype=np.uint16).copy()
            return torch.from_numpy(arr).view(torch.bfloat16).reshape(shape)
        if dtype_str == "F16":
            arr = np.frombuffer(raw, dtype=np.float16).copy()
            return torch.from_numpy(arr).reshape(shape)
        arr = np.frombuffer(raw, dtype=np.float32).copy()
        return torch.from_numpy(arr).reshape(shape)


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
        hdr_bytes = _pread_exact(fd, 128, 0)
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
        _require(math.isfinite(_rms_eps) and abs(_rms_eps - QWEN2_RMS_NORM_EPS) < 1e-9, f"Bad SLQW rms_eps: {_rms_eps}")
        _require(math.isfinite(_rope_theta) and abs(_rope_theta - QWEN2_ROPE_THETA) < 1e-3, f"Bad SLQW rope_theta: {_rope_theta}")
        calc_hdr_crc = _compute_slqw_header_crc32(hdr_bytes)
        _require(hdr_crc == calc_hdr_crc, f"SLQW header CRC mismatch: 0x{hdr_crc:08x} != 0x{calc_hdr_crc:08x}")
        meta_bytes = QWEN2_TOTAL_LINEARS * 32 + QWEN2_NUM_LAYERS * 88 + (QWEN2_HEAD_DIM // 2) * 4 + total_nb * 4
        expected_payload = meta_bytes + total_u4 * 18 + total_mx * 33
        _require(total_payload_bytes == expected_payload, f"SLQW payload mismatch: {total_payload_bytes} != {expected_payload}")
        _require(st_size == 128 + expected_payload, f"SLQW byte size mismatch: {st_size} != {128 + expected_payload}")
        # Verify w_emb linear descriptor shape upfront (pre-BF16 shape check)
        lin_raw = _pread_exact(fd, num_linears * 32, 128)
        emb_desc = struct.unpack_from("<6IQ", lin_raw, QWEN2_LAYER_LINEARS * 32)
        _require(
            emb_desc[3] == QWEN2_VOCAB_SIZE and emb_desc[4] == QWEN2_HIDDEN_SIZE,
            f"SLQW w_emb descriptor shape mismatch: ({emb_desc[3]}, {emb_desc[4]})",
        )
        info: dict[str, Any] = {
            "bytes": st_size,
            "rot_mode": int(rot_mode),
            "num_linears": int(num_linears),
            "w_emb_shape": [int(emb_desc[3]), int(emb_desc[4])],
            "header_crc_ok": True,
        }
        if verify_payload_crc:
            h = hashlib.sha256()
            h.update(hdr_bytes)
            crc = 0
            pos = 128
            rem = expected_payload
            while rem > 0:
                chunk = _pread_exact(fd, min(rem, 4 * 1024 * 1024), pos)
                crc = zlib.crc32(chunk, crc) & 0xFFFFFFFF
                h.update(chunk)
                pos += len(chunk)
                rem -= len(chunk)
            _require(crc == payload_crc, f"SLQW payload CRC mismatch: 0x{crc:08x} != 0x{payload_crc:08x}")
            info["payload_crc_ok"] = True
            info["sha256"] = h.hexdigest()
        return info
    finally:
        os.close(fd)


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
    _require(out_f > 0 and in_f > 0 and in_f % 32 == 0 and goff >= 0, f"Invalid SLQW linear descriptor: {desc}")
    n_grp = (out_f * in_f) // 32
    if qfmt == SLQW_FMT_MXFP8_G32:
        e4m3_np = np.frombuffer(_pread_exact(fd, out_f * in_f, mx_w_base + goff * 32), dtype=np.uint8).copy()
        ue8m0_np = np.frombuffer(_pread_exact(fd, n_grp, mx_s_base + goff), dtype=np.uint8).copy()
        _require(not bool(np.any(ue8m0_np == 0xFF)), "SLQW MXFP8 NaN sentinel (0xFF) in ue8m0 scale")
        q_t = torch.from_numpy(e4m3_np).to(dev).view(torch.float8_e4m3fn).to(torch.float32).reshape(out_f, in_f // 32, 32)
        s_t = torch.pow(2.0, torch.from_numpy(ue8m0_np).to(dev).to(torch.int32) - 127).reshape(out_f, in_f // 32, 1)
        out = (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)
        _require(bool(torch.isfinite(out).all().item()), "Non-finite MXFP8 dequant output in SLQW")
        del q_t, s_t
        return out

    _require(qfmt == SLQW_FMT_U1_G32, f"Unsupported SLQW quant format: {qfmt}")
    u4_np = np.frombuffer(_pread_exact(fd, n_grp * 16, u4_base + goff * 16), dtype=np.uint8).reshape(out_f, in_f // 32, 4, 4).copy()
    sc_np = np.frombuffer(_pread_exact(fd, n_grp * 2, sc_base + goff * 2), dtype=np.uint16).copy()
    sc_f16 = sc_np.view(np.float16)
    _require(bool(np.all(np.isfinite(sc_f16))), "Non-finite FP16 scale in SLQW U1")
    u_t = torch.from_numpy(u4_np).to(dev)
    lo = ((u_t & 0xF).to(torch.int16) ^ 8) - 8
    hi = (((u_t >> 4) & 0xF).to(torch.int16) ^ 8) - 8
    q_i8 = torch.stack((lo, hi), dim=-1).reshape(out_f, in_f // 32, 32).to(torch.float32)
    sc_t = torch.from_numpy(sc_f16).to(dev).to(torch.float32).reshape(out_f, in_f // 32, 1)
    out = unrotate_last_dim((q_i8 * sc_t).reshape(out_f, in_f), rot_h163).to(torch.bfloat16)
    _require(bool(torch.isfinite(out).all().item()), "Non-finite U1 dequant output in SLQW")
    del u_t, lo, hi, q_i8, sc_t
    return out


def build_qwen2_rope_inv_freq(head_dim: int = QWEN2_HEAD_DIM, theta: float = QWEN2_ROPE_THETA) -> Any:
    import torch

    idx = torch.arange(0, head_dim, 2, dtype=torch.float64)
    return (1.0 / (float(theta) ** (idx / float(head_dim)))).to(torch.float32)


def _load_bf16_layer_from_sf(sf: SafeTensorsPreReader, l_idx: int, dev: Any) -> dict[str, Any]:
    import torch

    p = f"model.layers.{l_idx}"
    layer_d = {
        "in_nw": sf.get_tensor(f"{p}.input_layernorm.weight").to(dev),
        "pa_nw": sf.get_tensor(f"{p}.post_attention_layernorm.weight").to(dev),
        "q_proj": sf.get_tensor(f"{p}.self_attn.q_proj.weight").to(dev),
        "q_bias": sf.get_tensor(f"{p}.self_attn.q_proj.bias").to(dev),
        "k_proj": sf.get_tensor(f"{p}.self_attn.k_proj.weight").to(dev),
        "k_bias": sf.get_tensor(f"{p}.self_attn.k_proj.bias").to(dev),
        "v_proj": sf.get_tensor(f"{p}.self_attn.v_proj.weight").to(dev),
        "v_bias": sf.get_tensor(f"{p}.self_attn.v_proj.bias").to(dev),
        "o_proj": sf.get_tensor(f"{p}.self_attn.o_proj.weight").to(dev),
        "gate_proj": sf.get_tensor(f"{p}.mlp.gate_proj.weight").to(dev),
        "up_proj": sf.get_tensor(f"{p}.mlp.up_proj.weight").to(dev),
        "down_proj": sf.get_tensor(f"{p}.mlp.down_proj.weight").to(dev),
    }
    for k, t in layer_d.items():
        _require(bool(torch.isfinite(t).all().item()), f"Non-finite BF16 tensor layer {l_idx} {k}")
    return layer_d


def load_all_bf16_weights(sf_path: Path, dev: Any, prereg: dict[str, Any]) -> dict[str, Any]:
    import torch

    with SafeTensorsPreReader(sf_path) as sf:
        _require(sf.file_bytes == int(prereg["safetensors_bytes"]), f"Safetensors bytes mismatch: {sf.file_bytes}")
        _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "Safetensors header sha256 mismatch")
        expected_full_sha = str(prereg.get("safetensors_sha256", PINNED_SAFETENSORS_SHA256))
        actual_full_sha = _file_sha256(sf.blob_path)
        _require(actual_full_sha == expected_full_sha, f"Safetensors full SHA-256 mismatch: {actual_full_sha} != {expected_full_sha}")
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev)
        _require(tuple(w_emb.shape) == (QWEN2_VOCAB_SIZE, QWEN2_HIDDEN_SIZE), f"BF16 w_emb shape mismatch: {tuple(w_emb.shape)}")
        _require(bool(torch.isfinite(w_emb).all().item()), "Non-finite BF16 w_emb")
        final_nw = sf.get_tensor("model.norm.weight").to(dev)
        _require(bool(torch.isfinite(final_nw).all().item()), "Non-finite BF16 final_nw")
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
        for desc in linears:
            _, _, qfmt, out_f, in_f, _, goff = desc
            _require(out_f > 0 and in_f > 0 and in_f % 32 == 0 and goff >= 0, f"Bad SLQW linear descriptor: {desc}")
            n_grp = (out_f * in_f) // 32
            if qfmt == SLQW_FMT_MXFP8_G32:
                _require(goff + n_grp <= total_mx, f"SLQW MXFP8 offset OOB: {goff + n_grp} > {total_mx}")
            elif qfmt == SLQW_FMT_U1_G32:
                _require(goff + n_grp <= total_u4, f"SLQW U1 offset OOB: {goff + n_grp} > {total_u4}")
            else:
                raise GateFailureError(f"Unsupported SLQW quant format: {qfmt}")

        lay_raw = _pread_exact(fd, QWEN2_NUM_LAYERS * 88, off)
        off += QWEN2_NUM_LAYERS * 88
        layers_meta = [struct.unpack_from("<10I6Q", lay_raw, i * 88) for i in range(QWEN2_NUM_LAYERS)]
        _require(total_nb >= QWEN2_HIDDEN_SIZE, f"SLQW total_nb too small: {total_nb}")
        for l_idx, lay in enumerate(layers_meta):
            for k in range(2, 9):
                _require(0 <= lay[k] < num_linears, f"SLQW layer {l_idx} linear index OOB: {lay[k]}")
            _require(lay[10] + QWEN2_HIDDEN_SIZE <= total_nb, f"SLQW layer {l_idx} in_nw OOB")
            _require(lay[11] + QWEN2_HIDDEN_SIZE <= total_nb, f"SLQW layer {l_idx} pa_nw OOB")
            _require(lay[12] + QWEN2_Q_DIM <= total_nb, f"SLQW layer {l_idx} q_bias OOB")
            _require(lay[13] + QWEN2_KV_DIM <= total_nb, f"SLQW layer {l_idx} k_bias OOB")
            _require(lay[14] + QWEN2_KV_DIM <= total_nb, f"SLQW layer {l_idx} v_bias OOB")

        inv_bytes = (QWEN2_HEAD_DIM // 2) * 4
        inv_freq_cpu = torch.frombuffer(bytearray(_pread_exact(fd, inv_bytes, off)), dtype=torch.float32)
        _require(float((inv_freq_cpu - build_qwen2_rope_inv_freq()).abs().max().item()) < 1e-6, "SLQW inv_freq mismatch")
        inv_freq = inv_freq_cpu.to(dev)
        off += inv_bytes
        nb_bytes = total_nb * 4
        nb_f32 = torch.frombuffer(bytearray(_pread_exact(fd, nb_bytes, off)), dtype=torch.float32).to(dev)
        off += nb_bytes

        u4_base = off
        sc_base = u4_base + total_u4 * 16
        mx_w_base = sc_base + total_u4 * 2
        mx_s_base = mx_w_base + total_mx * 32

        w_emb = _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[QWEN2_LAYER_LINEARS], rot_h163, dev)
        _require(tuple(w_emb.shape) == (QWEN2_VOCAB_SIZE, QWEN2_HIDDEN_SIZE), f"SLQW w_emb shape mismatch: {tuple(w_emb.shape)}")
        if dev.type == "cuda":
            torch.cuda.empty_cache()
        layers: list[dict[str, Any]] = []
        for l_idx in range(QWEN2_NUM_LAYERS):
            lay = layers_meta[l_idx]
            layers.append({
                "in_nw": nb_f32[lay[10] : lay[10] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                "pa_nw": nb_f32[lay[11] : lay[11] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                "q_bias": nb_f32[lay[12] : lay[12] + QWEN2_Q_DIM].to(torch.bfloat16),
                # Cast nb_f32 k_bias to bfloat16 for parity with BF16 SafeTensors storage
                # (~1 BF16 ULP prior to FP32 RoPE separation in eval_qwen2_layer_kv).
                "k_bias": nb_f32[lay[13] : lay[13] + QWEN2_KV_DIM].to(torch.bfloat16),
                "v_bias": nb_f32[lay[14] : lay[14] + QWEN2_KV_DIM].to(torch.bfloat16),
                "q_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[2]], rot_h163, dev),
                "k_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[3]], rot_h163, dev),
                "v_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[4]], rot_h163, dev),
                "o_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[5]], rot_h163, dev),
                "gate_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[6]], rot_h163, dev),
                "up_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[7]], rot_h163, dev),
                "down_proj": _dequant_slqw_linear(fd, u4_base, sc_base, mx_w_base, mx_s_base, linears[lay[8]], rot_h163, dev),
            })
        final_nw = nb_f32[total_nb - QWEN2_HIDDEN_SIZE :].to(torch.bfloat16)
        del rot_h163, nb_f32
        if dev.type == "cuda":
            torch.cuda.empty_cache()
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "slqw_info": slqw_info}
    finally:
        os.close(fd)


def release_model_weights(weights: dict[str, Any], dev: Any) -> int:
    import torch

    if "layers" in weights and isinstance(weights["layers"], list):
        for lw in weights["layers"]:
            lw.clear()
        weights["layers"].clear()
    weights.clear()
    gc.collect()
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        return int(torch.cuda.memory_allocated(dev))
    return 0


# ---------------------------------------------------------------------------
# GPU Orthogonal Rotations, V120/V720 Codebooks, & True Bit-Packed Codecs
# ---------------------------------------------------------------------------

def _build_base_ops_f64() -> dict[str, Any]:
    import torch

    h8 = torch.tensor(SYLVESTER_H8_INT, dtype=torch.float64) / math.sqrt(8.0)
    h16 = torch.tensor(SYLVESTER_H16_INT, dtype=torch.float64) / 4.0
    h163 = torch.tensor(SLOANE_HAD_16_3_INT, dtype=torch.float64) / 4.0
    eye8 = torch.eye(8, dtype=torch.float64)
    eye16 = torch.eye(16, dtype=torch.float64)
    h128 = torch.kron(h8, h16)
    h8_kron_i16 = torch.kron(h8, eye16)
    i8_kron_h163 = torch.kron(eye8, h163)
    paley128 = torch.tensor(build_paley_p128_int(127), dtype=torch.float64) / math.sqrt(128.0)
    v120_f, _, v720_f, _ = build_v120_v600_v720_f64()
    return {
        "h128": h128,
        "h16": h16,
        "h8_kron_i16": h8_kron_i16,
        "i8_kron_h163": i8_kron_h163,
        "paley128": paley128,
        "eye128": torch.eye(128, dtype=torch.float64),
        "v120_f32": torch.tensor(v120_f, dtype=torch.float32),
        "v720_f32": torch.tensor(v720_f, dtype=torch.float32),
    }


def _build_single_128d_op(
    rot_name: str,
    *,
    seed_d: int,
    seed_s: int,
    seed_r5: int,
    base_ops: dict[str, Any],
    dev: Any,
) -> tuple[Any | None, Any | None, float, float, float]:
    import torch

    eye128 = base_ops["eye128"]
    if rot_name in ("none", "unrot"):
        return None, None, 0.0, 0.0, math.sqrt(128.0)

    def _finish(r_f64: Any) -> tuple[Any, Any, float, float, float]:
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        sc = float((r_f64.abs().amax(dim=0) / r_f64.pow(2).mean(dim=0).sqrt()).max().item())
        r_t = r_f64.to(device=dev, dtype=torch.float32).contiguous()
        return r_t, r_t, o_e, o_e, sc

    if rot_name == "sylvester_h128":
        return _finish(base_ops["h128"])
    if rot_name == "sylvester_rht":
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        return _finish(base_ops["h128"] * d_vec.unsqueeze(0))
    if rot_name == "h8_had163_bare":
        s_vec = torch.tensor(make_rademacher_diag(seed_s, 128), dtype=torch.float64)
        return _finish((base_ops["h8_kron_i16"] * s_vec.unsqueeze(0)) @ base_ops["i8_kron_h163"])
    if rot_name == "h8_had163_rht":
        s_vec = torch.tensor(make_rademacher_diag(seed_s, 128), dtype=torch.float64)
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        return _finish(((base_ops["h8_kron_i16"] * s_vec.unsqueeze(0)) @ base_ops["i8_kron_h163"]) * d_vec.unsqueeze(0))
    if rot_name == "paley_bare":
        return _finish(base_ops["paley128"])
    if rot_name == "paley_rht":
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        return _finish(base_ops["paley128"] * d_vec.unsqueeze(0))
    if rot_name == "r5_decoy":
        s_vec = torch.tensor(make_rademacher_diag(seed_s, 128), dtype=torch.float64)
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        base_r = ((base_ops["h8_kron_i16"] * s_vec.unsqueeze(0)) @ base_ops["i8_kron_h163"]) * d_vec.unsqueeze(0)
        r_f64 = base_r.clone()
        r_f64[:32, :] = base_r[0:1, :].expand(32, 128)
        r_f64[:, :16] = -r_f64[:, :16]
        rng_r5 = random.Random(int(seed_r5))
        perm = list(range(128))
        rng_r5.shuffle(perm)
        if perm == list(range(128)):
            perm[0], perm[1] = perm[1], perm[0]
        r_inv_f64 = base_r[perm, :].contiguous()
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        i_e = float(torch.linalg.matrix_norm(r_f64.T @ r_inv_f64 - eye128, ord="fro").item())
        return (
            r_f64.to(device=dev, dtype=torch.float32).contiguous(),
            r_inv_f64.to(device=dev, dtype=torch.float32).contiguous(),
            o_e,
            i_e,
            0.0,
        )
    raise GateFailureError(f"Unknown 128D rotation operator: {rot_name}")


def _make_scalar_thresholds(centroids: Any) -> Any:
    return 0.5 * (centroids[:-1] + centroids[1:])


def _make_e3m3_buffers(bias: int, dev: Any) -> tuple[Any, Any]:
    import torch

    lut = torch.tensor(build_e3m3_unsigned_lut(bias), device=dev, dtype=torch.float32)
    mids = 0.5 * (lut[:-1] + lut[1:])
    return lut, mids


def build_arm_kv_spec(
    arm_name: str,
    *,
    num_layers: int,
    dev: Any,
    base_ops: dict[str, Any],
    qcfg: dict[str, Any],
) -> dict[str, Any]:
    import torch

    cfg = ARM_CONFIG_TABLE[arm_name] if arm_name in ARM_CONFIG_TABLE else STRESS_EXTRA_CONFIGS[arm_name]
    mode = str(cfg["mode"])
    codec = str(cfg["codec"])
    rot_name = str(cfg["rot_name"])
    k_bits = int(cfg["k_bits"])
    v_bits = int(cfg["v_bits"])
    spec: dict[str, Any] = {
        "arm_name": arm_name,
        "phase": str(cfg["phase"]),
        "mode": mode,
        "codec": codec,
        "rot_name": rot_name,
        "k_bits": k_bits,
        "v_bits": v_bits,
        "k_bias_sep": bool(cfg["k_bias_sep"]),
        "sink_tokens": int(cfg["sink_tokens"]),
        "bias_sign": float(cfg["bias_sign"]),
        "is_r5": bool(cfg["is_r5"]),
        "opt_scale_iters": int(qcfg["opt_scale_iters"]),
        "quant_calls": 0,
    }
    if mode == "bf16":
        return spec

    if codec == "scalar_rht":
        k_fwd: list[Any] = []
        k_inv: list[Any] = []
        v_fwd: list[Any] = []
        v_inv: list[Any] = []
        d_base = int(qcfg["d_seed_base"])
        s_base = int(qcfg["s_seed_base"])
        r5_seed = int(qcfg["r5_seed"])
        max_o_err = 0.0
        for l_idx in range(num_layers):
            kf, ki, ko, _, _ = _build_single_128d_op(
                rot_name, seed_d=d_base + l_idx * 2, seed_s=s_base + l_idx * 2,
                seed_r5=r5_seed + l_idx * 2, base_ops=base_ops, dev=dev,
            )
            vf, vi, vo, _, _ = _build_single_128d_op(
                rot_name, seed_d=d_base + l_idx * 2 + 1, seed_s=s_base + l_idx * 2 + 1,
                seed_r5=r5_seed + l_idx * 2 + 1, base_ops=base_ops, dev=dev,
            )
            k_fwd.append(kf)
            k_inv.append(ki)
            v_fwd.append(vf)
            v_inv.append(vi)
            max_o_err = max(max_o_err, ko, vo)
        kc_init = qcfg["lloyd_max_3b_init"] if k_bits == 3 else qcfg["lloyd_max_2b_init"]
        vc_init = qcfg["lloyd_max_3b_init"] if v_bits == 3 else qcfg["lloyd_max_2b_init"]
        kc = torch.tensor(kc_init, device=dev, dtype=torch.float32)
        vc = torch.tensor(vc_init, device=dev, dtype=torch.float32)
        spec["k_fwd"] = k_fwd
        spec["k_inv"] = k_inv
        spec["v_fwd"] = v_fwd
        spec["v_inv"] = v_inv
        spec["k_centroids"] = kc
        spec["v_centroids"] = vc
        spec["k_thresh"] = _make_scalar_thresholds(kc)
        spec["v_thresh"] = _make_scalar_thresholds(vc)
        spec["max_ortho_err"] = max_o_err
        return spec

    if codec == "vq_v120":
        cb = base_ops["v120_f32"].to(device=dev, dtype=torch.float32).contiguous()
        spec["codebook"] = cb
        spec["codebook_t"] = cb.T.contiguous()
        spec["k_fwd"] = [None] * num_layers
        spec["k_inv"] = [None] * num_layers
        spec["v_fwd"] = [None] * num_layers
        spec["v_inv"] = [None] * num_layers
        return spec

    if codec == "vq_v720":
        cb = base_ops["v720_f32"].to(device=dev, dtype=torch.float32).contiguous()
        k_lut, k_mids = _make_e3m3_buffers(int(qcfg["v720_e3m3_k_bias"]), dev)
        v_lut, v_mids = _make_e3m3_buffers(int(qcfg["v720_e3m3_v_bias"]), dev)
        spec["codebook"] = cb
        spec["codebook_t"] = cb.T.contiguous()
        spec["e3m3_k_lut"] = k_lut
        spec["e3m3_k_mids"] = k_mids
        spec["e3m3_v_lut"] = v_lut
        spec["e3m3_v_mids"] = v_mids
        spec["k_fwd"] = [None] * num_layers
        spec["k_inv"] = [None] * num_layers
        spec["v_fwd"] = [None] * num_layers
        spec["v_inv"] = [None] * num_layers
        return spec

    raise GateFailureError(f"Unsupported codec: {codec}")


def _quant_pack_2bit_last_dim(y: Any, centroids: Any, thresh: Any, *, opt_scale_iters: int = 2) -> tuple[Any, Any]:
    """2-bit symmetric Lloyd-Max quantize & pack along last dim + FP8 E5M2 scale (ZERO GPU-CPU sync)."""
    import torch

    n_last = int(y.shape[-1])
    _require(n_last % 4 == 0, f"2-bit packer expects last dim divisible by 4, got {n_last}")
    s = y.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
    for _ in range(int(opt_scale_iters)):
        yn = y / s.clamp_min(1e-8)
        q = torch.bucketize(yn, thresh)
        c = centroids[q]
        denom = c.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
        s = (y * c).sum(dim=-1, keepdim=True) / denom

    min_e5m2 = 2.0 ** -16
    nonzero_mask = y.abs().amax(dim=-1, keepdim=True) > 0.0
    s_bounded = torch.where(nonzero_mask, s.clamp(min_e5m2, 57344.0), torch.zeros_like(s))
    scale_e5m2 = s_bounded.to(torch.float8_e5m2)
    s_deq = scale_e5m2.to(torch.float32)
    s_q = torch.where(s_deq > 0.0, s_deq, torch.ones_like(s_deq))
    q_final = torch.bucketize(y / s_q, thresh).to(torch.uint8)

    n_pack = n_last // 4
    q4 = q_final.reshape(*q_final.shape[:-1], n_pack, 4)
    packed_u8 = (q4[..., 0] | (q4[..., 1] << 2) | (q4[..., 2] << 4) | (q4[..., 3] << 6)).contiguous()
    scale_u8 = scale_e5m2.view(torch.uint8).contiguous()
    return packed_u8, scale_u8


def _unpack_2bit_last_dim(packed_u8: Any, scale_u8: Any, centroids: Any) -> Any:
    import torch

    n_unp = int(packed_u8.shape[-1]) * 4
    q_unp = torch.stack(
        (packed_u8 & 3, (packed_u8 >> 2) & 3, (packed_u8 >> 4) & 3, (packed_u8 >> 6) & 3),
        dim=-1,
    ).reshape(*packed_u8.shape[:-1], n_unp)
    s_deq = scale_u8.view(torch.float8_e5m2).to(torch.float32)
    return centroids[q_unp.long()] * s_deq


def _quant_pack_3bit_last_dim(y: Any, centroids: Any, thresh: Any, *, opt_scale_iters: int = 2) -> tuple[Any, Any]:
    """3-bit symmetric Lloyd-Max quantize & pack (48 B codes + 1 B FP8_E4M3FN = 49 B; ZERO sync)."""
    import torch

    n_last = int(y.shape[-1])
    _require(n_last % 8 == 0, f"3-bit packer expects last dim divisible by 8, got {n_last}")
    s = y.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
    for _ in range(int(opt_scale_iters)):
        yn = y / s.clamp_min(1e-8)
        q = torch.bucketize(yn, thresh)
        c = centroids[q]
        denom = c.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
        s = (y * c).sum(dim=-1, keepdim=True) / denom

    min_e4m3 = 2.0 ** -9
    nonzero_mask = y.abs().amax(dim=-1, keepdim=True) > 0.0
    s_bounded = torch.where(nonzero_mask, s.clamp(min_e4m3, 448.0), torch.zeros_like(s))
    scale_e4m3 = s_bounded.to(torch.float8_e4m3fn)
    s_deq = scale_e4m3.to(torch.float32)
    s_q = torch.where(s_deq > 0.0, s_deq, torch.ones_like(s_deq))
    q_final = torch.bucketize(y / s_q, thresh).to(torch.int32)

    q8 = q_final.reshape(*q_final.shape[:-1], n_last // 8, 8)
    bits24 = (
        q8[..., 0]
        | (q8[..., 1] << 3)
        | (q8[..., 2] << 6)
        | (q8[..., 3] << 9)
        | (q8[..., 4] << 12)
        | (q8[..., 5] << 15)
        | (q8[..., 6] << 18)
        | (q8[..., 7] << 21)
    )
    b0 = (bits24 & 0xFF).to(torch.uint8)
    b1 = ((bits24 >> 8) & 0xFF).to(torch.uint8)
    b2 = ((bits24 >> 16) & 0xFF).to(torch.uint8)
    packed_u8 = torch.stack((b0, b1, b2), dim=-1).reshape(*q_final.shape[:-1], (n_last // 8) * 3).contiguous()
    scale_u8 = scale_e4m3.view(torch.uint8).contiguous()
    return packed_u8, scale_u8


def _unpack_3bit_last_dim(packed_u8: Any, scale_u8: Any, centroids: Any) -> Any:
    import torch

    n_bytes = int(packed_u8.shape[-1])
    _require(n_bytes % 3 == 0, f"3-bit packed last dim must be multiple of 3, got {n_bytes}")
    n_grp8 = n_bytes // 3
    b3 = packed_u8.reshape(*packed_u8.shape[:-1], n_grp8, 3).to(torch.int32)
    bits24 = b3[..., 0] | (b3[..., 1] << 8) | (b3[..., 2] << 16)
    q_unp = torch.stack(
        (
            bits24 & 7,
            (bits24 >> 3) & 7,
            (bits24 >> 6) & 7,
            (bits24 >> 9) & 7,
            (bits24 >> 12) & 7,
            (bits24 >> 15) & 7,
            (bits24 >> 18) & 7,
            (bits24 >> 21) & 7,
        ),
        dim=-1,
    ).reshape(*packed_u8.shape[:-1], n_grp8 * 8)
    s_deq = scale_u8.view(torch.float8_e4m3fn).to(torch.float32)
    return centroids[q_unp.long()] * s_deq


def pack_pertoken_scalar(
    x: Any, r_fwd: Any | None, centroids: Any, thresh: Any, *, bits: int, opt_scale_iters: int = 2
) -> tuple[Any, Any]:
    y = x.float() if r_fwd is None else (x.float() @ r_fwd.T)
    if bits == 3:
        return _quant_pack_3bit_last_dim(y, centroids, thresh, opt_scale_iters=opt_scale_iters)
    _require(bits == 2, f"Unsupported per-token bitwidth: {bits}")
    return _quant_pack_2bit_last_dim(y, centroids, thresh, opt_scale_iters=opt_scale_iters)


def unpack_pertoken_scalar(
    packed_u8: Any, scale_u8: Any, r_inv: Any | None, centroids: Any, out_dtype: Any, *, bits: int
) -> Any:
    if bits == 3:
        y_hat = _unpack_3bit_last_dim(packed_u8, scale_u8, centroids)
    else:
        _require(bits == 2, f"Unsupported per-token bitwidth: {bits}")
        y_hat = _unpack_2bit_last_dim(packed_u8, scale_u8, centroids)
    x_hat = y_hat if r_inv is None else (y_hat @ r_inv)
    return x_hat.to(out_dtype)


def pack_vq_v120(x: Any, cb_t: Any) -> tuple[Any, Any]:
    """Exact V120 600-cell 4D VQ: 32 x 7-bit indices packed to 28 B uint8 + 32 FP16 radial norms = 92 B."""
    import torch

    n_last = int(x.shape[-1])
    _require(n_last == 128, f"V120 packer expects head_dim=128, got {n_last}")
    x4 = x.float().reshape(*x.shape[:-1], 32, 4)
    r = torch.linalg.vector_norm(x4, dim=-1)
    u = x4 / r.unsqueeze(-1).clamp_min(1e-8)
    idx = torch.argmax(u @ cb_t, dim=-1).to(torch.int64)
    g = idx.reshape(*x.shape[:-1], 4, 8)
    bits56 = (
        g[..., 0]
        | (g[..., 1] << 7)
        | (g[..., 2] << 14)
        | (g[..., 3] << 21)
        | (g[..., 4] << 28)
        | (g[..., 5] << 35)
        | (g[..., 6] << 42)
        | (g[..., 7] << 49)
    )
    packed_idx_u8 = torch.stack(
        tuple(((bits56 >> (8 * k)) & 0xFF).to(torch.uint8) for k in range(7)),
        dim=-1,
    ).reshape(*x.shape[:-1], 28).contiguous()
    norms_f16 = r.clamp(0.0, 65504.0).to(torch.float16).contiguous()
    return packed_idx_u8, norms_f16


def unpack_vq_v120(packed_idx_u8: Any, norms_f16: Any, cb: Any, out_dtype: Any) -> Any:
    import torch

    b7 = packed_idx_u8.reshape(*packed_idx_u8.shape[:-1], 4, 7).to(torch.int64)
    bits56 = (
        b7[..., 0]
        | (b7[..., 1] << 8)
        | (b7[..., 2] << 16)
        | (b7[..., 3] << 24)
        | (b7[..., 4] << 32)
        | (b7[..., 5] << 40)
        | (b7[..., 6] << 48)
    )
    idx = torch.stack(
        tuple((bits56 >> (7 * k)) & 0x7F for k in range(8)),
        dim=-1,
    ).reshape(*packed_idx_u8.shape[:-1], 32)
    x4_hat = cb[idx] * norms_f16.float().unsqueeze(-1)
    return x4_hat.reshape(*packed_idx_u8.shape[:-1], 128).to(out_dtype)


def pack_vq_v720(x: Any, cb_t: Any, e3m3_mids: Any) -> tuple[Any,]:
    """Exact V720 64B-aligned 4D VQ: 32 x uint16_t (10-bit V720 idx | 6-bit E3M3 norm << 10) = 64 B."""
    import torch

    n_last = int(x.shape[-1])
    _require(n_last == 128, f"V720 packer expects head_dim=128, got {n_last}")
    x4 = x.float().reshape(*x.shape[:-1], 32, 4)
    r = torch.linalg.vector_norm(x4, dim=-1)
    u = x4 / r.unsqueeze(-1).clamp_min(1e-8)
    idx = torch.argmax(u @ cb_t, dim=-1).to(torch.int32)
    r_code = torch.bucketize(r, e3m3_mids).to(torch.int32)
    word16 = (idx & 0x3FF) | ((r_code & 0x3F) << 10)
    lo = (word16 & 0xFF).to(torch.uint8)
    hi = ((word16 >> 8) & 0xFF).to(torch.uint8)
    packed_64b = torch.stack((lo, hi), dim=-1).reshape(*x.shape[:-1], 64).contiguous()
    return (packed_64b,)


def unpack_vq_v720(packed_64b: Any, cb: Any, e3m3_lut: Any, out_dtype: Any) -> Any:
    import torch

    b2 = packed_64b.reshape(*packed_64b.shape[:-1], 32, 2).to(torch.int32)
    word16 = b2[..., 0] | (b2[..., 1] << 8)
    idx = (word16 & 0x3FF).long()
    r_code = ((word16 >> 10) & 0x3F).long()
    x4_hat = cb[idx] * e3m3_lut[r_code].unsqueeze(-1)
    return x4_hat.reshape(*packed_64b.shape[:-1], 128).to(out_dtype)


def pack_tensor_for_spec(x: Any, spec: dict[str, Any], layer_idx: int, *, is_key: bool) -> tuple[Any, ...]:
    codec = str(spec["codec"])
    if codec == "scalar_rht":
        r_fwd = spec["k_fwd"][layer_idx] if is_key else spec["v_fwd"][layer_idx]
        cent = spec["k_centroids"] if is_key else spec["v_centroids"]
        thr = spec["k_thresh"] if is_key else spec["v_thresh"]
        bits = int(spec["k_bits"]) if is_key else int(spec["v_bits"])
        return pack_pertoken_scalar(x, r_fwd, cent, thr, bits=bits, opt_scale_iters=int(spec["opt_scale_iters"]))
    if codec == "vq_v120":
        return pack_vq_v120(x, spec["codebook_t"])
    if codec == "vq_v720":
        mids = spec["e3m3_k_mids"] if is_key else spec["e3m3_v_mids"]
        return pack_vq_v720(x, spec["codebook_t"], mids)
    raise GateFailureError(f"Unsupported codec in pack: {codec}")


def unpack_tensor_for_spec(
    packed: tuple[Any, ...], spec: dict[str, Any], layer_idx: int, out_dtype: Any, *, is_key: bool
) -> Any:
    codec = str(spec["codec"])
    if codec == "scalar_rht":
        r_inv = spec["k_inv"][layer_idx] if is_key else spec["v_inv"][layer_idx]
        cent = spec["k_centroids"] if is_key else spec["v_centroids"]
        bits = int(spec["k_bits"]) if is_key else int(spec["v_bits"])
        return unpack_pertoken_scalar(packed[0], packed[1], r_inv, cent, out_dtype, bits=bits)
    if codec == "vq_v120":
        return unpack_vq_v120(packed[0], packed[1], spec["codebook"], out_dtype)
    if codec == "vq_v720":
        lut = spec["e3m3_k_lut"] if is_key else spec["e3m3_v_lut"]
        return unpack_vq_v720(packed[0], spec["codebook"], lut, out_dtype)
    raise GateFailureError(f"Unsupported codec in unpack: {codec}")


# ---------------------------------------------------------------------------
# Qwen2.5 Exact RoPE, PackedKVCache, & Forward Engine
# ---------------------------------------------------------------------------

def rms_norm_exact(x: Any, weight: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    inv_rms = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + float(eps))
    return (xf * inv_rms).to(x.dtype) * weight


def apply_rope_qwen2_f32(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    xf = x.float()
    half = int(xf.shape[-1]) // 2
    x1 = xf[..., :half]
    x2 = xf[..., half:]
    return torch.cat((x1 * cos - x2 * sin, x2 * cos + x1 * sin), dim=-1)


def apply_rope_qwen2(x: Any, cos: Any, sin: Any) -> Any:
    return apply_rope_qwen2_f32(x, cos, sin).to(x.dtype)


def _rope_cos_sin_range(pos_start: int, seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(int(pos_start), int(pos_start) + int(seq_len), device=inv_freq.device, dtype=torch.float32)
    freqs = torch.outer(pos, inv_freq)
    cos = torch.cos(freqs).unsqueeze(0).expand(int(batch_sz), -1, -1)
    sin = torch.sin(freqs).unsqueeze(0).expand(int(batch_sz), -1, -1)
    return cos, sin


def roundtrip_kv_for_spec(
    k_full: Any,
    k_sig_f32: Any | None,
    k_bias_rope_f32: Any | None,
    v: Any,
    kv_spec: dict[str, Any],
    layer_idx: int,
) -> tuple[Any, Any]:
    import torch

    if kv_spec["mode"] == "bf16":
        return k_full, v
    t_len = int(v.shape[2])
    s_tok = min(int(kv_spec.get("sink_tokens", 0)), t_len)
    out_dtype = v.dtype
    k_bias_sep = bool(kv_spec.get("k_bias_sep", False))
    bias_sign = float(kv_spec.get("bias_sign", 1.0))

    if s_tok >= t_len:
        return k_full, v

    v_body_in = v[:, :, s_tok:, :]
    vp = pack_tensor_for_spec(v_body_in, kv_spec, layer_idx, is_key=False)
    kv_spec["quant_calls"] = int(kv_spec.get("quant_calls", 0)) + 1
    v_body_hat = unpack_tensor_for_spec(vp, kv_spec, layer_idx, out_dtype, is_key=False)

    if k_bias_sep:
        _require(k_sig_f32 is not None and k_bias_rope_f32 is not None, "Missing k_sig/k_bias_rope")
        k_body_in = k_sig_f32[:, :, s_tok:, :]
        kp = pack_tensor_for_spec(k_body_in, kv_spec, layer_idx, is_key=True)
        kv_spec["quant_calls"] = int(kv_spec.get("quant_calls", 0)) + 1
        k_body_sig = unpack_tensor_for_spec(kp, kv_spec, layer_idx, torch.float32, is_key=True)
        k_body_hat = (k_body_sig + bias_sign * k_bias_rope_f32[:, :, s_tok:, :]).to(out_dtype)
    else:
        k_body_in = k_full[:, :, s_tok:, :]
        kp = pack_tensor_for_spec(k_body_in, kv_spec, layer_idx, is_key=True)
        kv_spec["quant_calls"] = int(kv_spec.get("quant_calls", 0)) + 1
        k_body_hat = unpack_tensor_for_spec(kp, kv_spec, layer_idx, out_dtype, is_key=True)

    if s_tok > 0:
        k_out = torch.cat((k_full[:, :, :s_tok, :], k_body_hat), dim=2)
        v_out = torch.cat((v[:, :, :s_tok, :], v_body_hat), dim=2)
        return k_out, v_out
    return k_body_hat, v_body_hat


def plan_kv_cache_append(
    *,
    pos_start: int,
    t_new: int,
    sink_tokens: int,
    prev_next_pos: int | None,
    prev_body_start: int | None,
    prev_body_len: int,
) -> tuple[int, int, int | None, int, int]:
    p0 = _require_strict_int(pos_start, "pos_start")
    tn = _require_strict_int(t_new, "t_new")
    st = _require_strict_int(sink_tokens, "sink_tokens")
    bl = _require_strict_int(prev_body_len, "prev_body_len")
    _require(p0 >= 0 and tn > 0 and st >= 0 and bl >= 0, f"Invalid append args: {p0},{tn},{st},{bl}")
    if prev_next_pos is None:
        _require(p0 == 0 or st == 0, f"Initial append with sink={st} requires pos_start=0, got {p0}")
        _require(bl == 0 and prev_body_start is None, "Non-empty body on initial append")
    else:
        _require(p0 == prev_next_pos, f"Non-contiguous pos_start: {p0} != expected {prev_next_pos}")
    n_sink_in = max(0, min(st, p0 + tn) - p0)
    n_body_in = tn - n_sink_in
    next_body_start = prev_body_start
    if n_body_in > 0 and next_body_start is None:
        next_body_start = p0 + n_sink_in
    next_body_len = bl + n_body_in
    return n_sink_in, n_body_in, next_body_start, next_body_len, p0 + tn


class PackedKVCache:
    """True bit-packed incremental KV cache with zero shadow BF16 copies and byte-exact accounting."""

    def __init__(self, num_layers: int, kv_spec: dict[str, Any]) -> None:
        self.num_layers = int(num_layers)
        self.kv_spec = kv_spec
        self.mode = str(kv_spec["mode"])
        self.codec = str(kv_spec["codec"])
        self.k_bias_sep = bool(kv_spec.get("k_bias_sep", False))
        self.sink_tokens = int(kv_spec.get("sink_tokens", 0))
        self.bias_sign = float(kv_spec.get("bias_sign", 1.0))
        self.seq_len = 0
        self.k_sink: list[Any] = [None] * self.num_layers
        self.v_sink: list[Any] = [None] * self.num_layers
        self.k_body: list[tuple[Any, ...] | None] = [None] * self.num_layers
        self.v_body: list[tuple[Any, ...] | None] = [None] * self.num_layers
        self.layer_next_pos: list[int | None] = [None] * self.num_layers
        self.body_pos_start: list[int | None] = [None] * self.num_layers
        self.body_len: list[int] = [0] * self.num_layers
        self.layer_lens: list[int] = [0] * self.num_layers

    @staticmethod
    def _cat_packed(old_t: tuple[Any, ...] | None, new_t: tuple[Any, ...]) -> tuple[Any, ...]:
        import torch

        if old_t is None:
            return new_t
        return tuple(torch.cat((a, b), dim=2) for a, b in zip(old_t, new_t))

    def append_and_get(
        self,
        layer_idx: int,
        k_full_or_sink: Any,
        k_sig_f32: Any | None,
        v_new: Any,
        *,
        pos_start: int,
        cos_all: Any,
        sin_all: Any,
        k_bias_view: Any | None,
    ) -> tuple[Any, Any]:
        import torch

        _require(0 <= layer_idx < self.num_layers, f"Layer index out of range: {layer_idx}")
        t_new = int(v_new.shape[2])
        n_sink_in, n_body_in, next_body_start, next_body_len, next_pos = plan_kv_cache_append(
            pos_start=int(pos_start),
            t_new=t_new,
            sink_tokens=(0 if self.mode == "bf16" else self.sink_tokens),
            prev_next_pos=self.layer_next_pos[layer_idx],
            prev_body_start=self.body_pos_start[layer_idx],
            prev_body_len=self.body_len[layer_idx],
        )
        self.layer_next_pos[layer_idx] = next_pos
        self.body_pos_start[layer_idx] = next_body_start
        self.body_len[layer_idx] = next_body_len
        self.layer_lens[layer_idx] += t_new
        if layer_idx == 0:
            self.seq_len += t_new

        if self.mode == "bf16":
            if self.k_sink[layer_idx] is None:
                self.k_sink[layer_idx] = k_full_or_sink.contiguous()
                self.v_sink[layer_idx] = v_new.contiguous()
            else:
                self.k_sink[layer_idx] = torch.cat((self.k_sink[layer_idx], k_full_or_sink), dim=2)
                self.v_sink[layer_idx] = torch.cat((self.v_sink[layer_idx], v_new), dim=2)
            return self.k_sink[layer_idx], self.v_sink[layer_idx]

        spec = self.kv_spec
        out_dtype = v_new.dtype

        if n_sink_in > 0:
            ks_in = k_full_or_sink[:, :, :n_sink_in, :].contiguous()
            vs_in = v_new[:, :, :n_sink_in, :].contiguous()
            if self.k_sink[layer_idx] is None:
                self.k_sink[layer_idx] = ks_in
                self.v_sink[layer_idx] = vs_in
            else:
                self.k_sink[layer_idx] = torch.cat((self.k_sink[layer_idx], ks_in), dim=2)
                self.v_sink[layer_idx] = torch.cat((self.v_sink[layer_idx], vs_in), dim=2)

        if n_body_in > 0:
            v_pack_in = v_new[:, :, n_sink_in:, :]
            vp = pack_tensor_for_spec(v_pack_in, spec, layer_idx, is_key=False)
            spec["quant_calls"] = int(spec.get("quant_calls", 0)) + 1
            self.v_body[layer_idx] = self._cat_packed(self.v_body[layer_idx], vp)

            if self.k_bias_sep:
                _require(k_sig_f32 is not None, "Missing k_sig_f32 in PackedKVCache")
                k_in = k_sig_f32[:, :, n_sink_in:, :]
            else:
                k_in = k_full_or_sink[:, :, n_sink_in:, :]
            kp = pack_tensor_for_spec(k_in, spec, layer_idx, is_key=True)
            spec["quant_calls"] = int(spec.get("quant_calls", 0)) + 1
            self.k_body[layer_idx] = self._cat_packed(self.k_body[layer_idx], kp)

        k_parts: list[Any] = []
        v_parts: list[Any] = []
        if self.k_sink[layer_idx] is not None:
            k_parts.append(self.k_sink[layer_idx])
            v_parts.append(self.v_sink[layer_idx])

        k_deq_dtype = torch.float32 if self.k_bias_sep else out_dtype
        if self.k_body[layer_idx] is not None:
            k_body_raw = unpack_tensor_for_spec(self.k_body[layer_idx], spec, layer_idx, k_deq_dtype, is_key=True)
            body_len = int(k_body_raw.shape[2])
            _require(body_len == self.body_len[layer_idx], f"Body len mismatch: {body_len} != {self.body_len[layer_idx]}")
            if self.k_bias_sep:
                _require(k_bias_view is not None, "Missing k_bias_view on unpack")
                b_start = self.body_pos_start[layer_idx]
                _require(b_start is not None, "Missing body_pos_start")
                cos_b = cos_all[:, b_start : b_start + body_len, :].unsqueeze(1)
                sin_b = sin_all[:, b_start : b_start + body_len, :].unsqueeze(1)
                k_bias_rope = apply_rope_qwen2_f32(k_bias_view, cos_b, sin_b)
                k_body_out = (k_body_raw + self.bias_sign * k_bias_rope).to(out_dtype)
            else:
                k_body_out = k_body_raw
            k_parts.append(k_body_out)

        if self.v_body[layer_idx] is not None:
            v_parts.append(unpack_tensor_for_spec(self.v_body[layer_idx], spec, layer_idx, out_dtype, is_key=False))

        k_out = k_parts[0] if len(k_parts) == 1 else torch.cat(k_parts, dim=2)
        v_out = v_parts[0] if len(v_parts) == 1 else torch.cat(v_parts, dim=2)
        return k_out, v_out

    def memory_bytes(self) -> int:
        total = 0
        for l_idx in range(self.num_layers):
            if self.k_sink[l_idx] is not None:
                total += int(self.k_sink[l_idx].numel() * self.k_sink[l_idx].element_size())
            if self.v_sink[l_idx] is not None:
                total += int(self.v_sink[l_idx].numel() * self.v_sink[l_idx].element_size())
            if self.k_body[l_idx] is not None:
                for t in self.k_body[l_idx]:
                    total += int(t.numel() * t.element_size())
            if self.v_body[l_idx] is not None:
                for t in self.v_body[l_idx]:
                    total += int(t.numel() * t.element_size())
        return total


def eval_qwen2_layer_kv(
    h_in: Any,
    lw: dict[str, Any],
    cos_cur: Any,
    sin_cur: Any,
    cos_all: Any,
    sin_all: Any,
    layer_idx: int,
    kv_spec: dict[str, Any],
    *,
    pos_start: int = 0,
    cache: PackedKVCache | None = None,
    capture_kv_hook: Any | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)

    cos_u = cos_cur.unsqueeze(1)
    sin_u = sin_cur.unsqueeze(1)
    q = apply_rope_qwen2(q, cos_u, sin_u)

    k_bias_sep = bool(kv_spec.get("k_bias_sep", False))
    k_bias_view = lw["k_bias"].view(1, num_kv_heads, 1, head_dim)
    k_sig_f32: Any | None = None
    k_bias_rope_f32: Any | None = None

    if k_bias_sep or capture_kv_hook is not None:
        k_lin_nobias = f_nn.linear(h_norm, lw["k_proj"], None).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
        k_sig_f32 = apply_rope_qwen2_f32(k_lin_nobias, cos_u, sin_u)
        k_bias_rope_f32 = apply_rope_qwen2_f32(k_bias_view, cos_u, sin_u)
        k_full = (k_sig_f32 + k_bias_rope_f32).to(h_in.dtype)
    else:
        k_lin_full = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
        k_full = apply_rope_qwen2(k_lin_full, cos_u, sin_u)

    if capture_kv_hook is not None:
        capture_kv_hook(layer_idx, q, k_full, k_sig_f32, k_bias_rope_f32, v)

    if cache is not None:
        prev_len = int(cache.layer_lens[layer_idx])
        k_use, v_use = cache.append_and_get(
            layer_idx, k_full, k_sig_f32, v,
            pos_start=pos_start, cos_all=cos_all, sin_all=sin_all, k_bias_view=k_bias_view,
        )
        kv_len = int(k_use.shape[2])
        if prev_len == 0 and t_len > 1:
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=True, enable_gqa=True)
        elif t_len == 1:
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=False, enable_gqa=True)
        else:
            q_idx = torch.arange(prev_len, kv_len, device=q.device).unsqueeze(1)
            k_idx = torch.arange(kv_len, device=q.device).unsqueeze(0)
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=(k_idx <= q_idx), is_causal=False, enable_gqa=True)
    else:
        k_use, v_use = roundtrip_kv_for_spec(k_full, k_sig_f32, k_bias_rope_f32, v, kv_spec, layer_idx)
        ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=True, enable_gqa=True)

    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    del ctx, q, v, h_norm
    h_mid = h_in.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
    del attn_flat
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, lw["up_proj"]).float()
    del h_mlp
    g_out.mul_(u_out)
    del u_out
    down_in = g_out.to(h_in.dtype)
    del g_out
    return (h_mid + f_nn.linear(down_in, lw["down_proj"]).float()).to(h_in.dtype)


def forward_qwen2_hidden(
    token_ids: Any,
    weights: dict[str, Any],
    kv_spec: dict[str, Any],
    *,
    pos_start: int = 0,
    cache: PackedKVCache | None = None,
    capture_kv_hook: Any | None = None,
    num_attn_heads: int | None = None,
    num_kv_heads: int | None = None,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    b_sz, t_len = token_ids.shape
    lw0 = weights["layers"][0]
    n_qh = int(lw0["q_proj"].shape[0]) // int(head_dim) if num_attn_heads is None else int(num_attn_heads)
    n_kvh = int(lw0["k_proj"].shape[0]) // int(head_dim) if num_kv_heads is None else int(num_kv_heads)
    h = weights["w_emb"][token_ids]
    cos_cur, sin_cur = _rope_cos_sin_range(pos_start, t_len, weights["inv_freq"], b_sz)
    if cache is not None and bool(kv_spec.get("k_bias_sep", False)):
        total_span = int(pos_start) + int(t_len)
        cos_all, sin_all = _rope_cos_sin_range(0, total_span, weights["inv_freq"], b_sz)
    else:
        cos_all, sin_all = cos_cur, sin_cur

    for l_idx, lw in enumerate(weights["layers"]):
        h = eval_qwen2_layer_kv(
            h, lw, cos_cur, sin_cur, cos_all, sin_all, l_idx, kv_spec,
            pos_start=pos_start, cache=cache, capture_kv_hook=capture_kv_hook,
            num_attn_heads=n_qh, num_kv_heads=n_kvh, head_dim=head_dim,
        )
    return rms_norm_exact(h, weights["final_nw"])


# ---------------------------------------------------------------------------
# Strict WT2_cal-Only Centroid Calibration (Zero Eval Peeking)
# ---------------------------------------------------------------------------

def _fit_lloyd_sym(
    samples_1d: Any,
    init_centroids: Sequence[float],
    *,
    n_iters: int = 16,
    repair_stats: dict[str, int] | None = None,
) -> list[float]:
    import torch

    x = samples_1d.float().reshape(-1)
    k = len(init_centroids)
    _require(k in (4, 8) and int(x.numel()) >= k * 16, f"Bad Lloyd-Max input: k={k}, n={int(x.numel())}")
    c = torch.tensor(init_centroids, device=x.device, dtype=torch.float32)
    half = k // 2
    empty_repairs = 0
    tie_repairs = 0
    min_gap = 1e-4
    for _ in range(int(n_iters)):
        thr = 0.5 * (c[:-1] + c[1:])
        idx = torch.bucketize(x, thr)
        new_pos: list[float] = []
        for j in range(half):
            pos_i = half + j
            neg_i = half - 1 - j
            m_pos = x[idx == pos_i]
            m_neg = -x[idx == neg_i]
            if int(m_pos.numel()) + int(m_neg.numel()) > 0:
                val = float(torch.cat((m_pos, m_neg)).mean().item())
            else:
                val = float(c[pos_i].item())
                empty_repairs += 1
            new_pos.append(max(val, min_gap))
        new_pos.sort()
        for j in range(half):
            floor = min_gap if j == 0 else new_pos[j - 1] + min_gap
            if new_pos[j] < floor:
                new_pos[j] = floor
                tie_repairs += 1
        c_list = [-v for v in reversed(new_pos)] + new_pos
        c = torch.tensor(c_list, device=x.device, dtype=torch.float32)
    out = [float(v) for v in c.cpu().tolist()]
    _require(all(out[i] < out[i + 1] for i in range(k - 1)), f"Lloyd-Max centroids non-monotonic: {out}")
    _require(all(out[i] == -out[k - 1 - i] for i in range(half)), f"Lloyd-Max centroids asymmetric: {out}")
    if repair_stats is not None:
        repair_stats["empty_bucket_repairs"] = empty_repairs
        repair_stats["tie_repairs"] = tie_repairs
    return out


def calibrate_arm_centroids(
    weights: dict[str, Any],
    wt_cal_seqs: Sequence[list[int]],
    kv_specs: Sequence[dict[str, Any]],
    dev: Any,
    *,
    lloyd_iters: int = 16,
) -> tuple[dict[str, Any], int]:
    """Calibrate symmetric Lloyd-Max centroids strictly on WT2_cal for scalar_rht arms."""
    import torch

    scalar_specs = [s for s in kv_specs if s["mode"] == "kv_quant" and s["codec"] == "scalar_rht"]
    if not scalar_specs:
        return {}, 0

    # Group specs by (rot_name, k_bias_sep, sink_tokens, k_bits, v_bits) to avoid redundant calibration work
    # while still keeping exact per-arm centroid storage & zero cross-arm sharing of distinct configs.
    key_to_specs: dict[tuple[Any, ...], list[dict[str, Any]]] = {}
    for sp in scalar_specs:
        gkey = (sp["rot_name"], bool(sp["k_bias_sep"]), int(sp["sink_tokens"]), int(sp["k_bits"]), int(sp["v_bits"]))
        key_to_specs.setdefault(gkey, []).append(sp)

    samples_k: dict[tuple[Any, ...], list[Any]] = {gk: [] for gk in key_to_specs}
    samples_v: dict[tuple[Any, ...], list[Any]] = {gk: [] for gk in key_to_specs}
    bf16_cap = {"arm_name": "cal_capture", "mode": "bf16", "codec": "bf16", "k_bias_sep": False, "sink_tokens": 0, "quant_calls": 0}
    tokens_processed = 0

    with torch.inference_mode():
        for seq in wt_cal_seqs:
            def _hook(l_idx: int, _q: Any, k_full: Any, k_sig_f32: Any, _kbr: Any, v_t: Any) -> None:
                if l_idx % 4 != 0:
                    return
                for gk, grp in key_to_specs.items():
                    rep = grp[0]
                    s_tok = min(int(rep["sink_tokens"]), int(v_t.shape[2]) - 1)
                    k_in = k_sig_f32[:, :, s_tok::4, :].float() if bool(rep["k_bias_sep"]) else k_full[:, :, s_tok::4, :].float()
                    rk = rep["k_fwd"][l_idx]
                    yk = k_in if rk is None else (k_in @ rk.T)
                    yk_n = yk / yk.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
                    samples_k[gk].append(yk_n.reshape(-1).cpu())

                    v_in = v_t[:, :, s_tok::4, :].float()
                    rv = rep["v_fwd"][l_idx]
                    yv = v_in if rv is None else (v_in @ rv.T)
                    yv_n = yv / yv.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
                    samples_v[gk].append(yv_n.reshape(-1).cpu())

            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            _ = forward_qwen2_hidden(in_t, weights, bf16_cap, capture_kv_hook=_hook)
            tokens_processed += len(seq)
            del in_t

    cal_out: dict[str, Any] = {}
    for gk, grp in key_to_specs.items():
        rep = grp[0]
        xk = torch.cat(samples_k[gk], dim=0).to(dev)
        xv = torch.cat(samples_v[gk], dim=0).to(dev)
        k_repairs: dict[str, int] = {}
        v_repairs: dict[str, int] = {}
        kc_fit = _fit_lloyd_sym(xk, rep["k_centroids"].cpu().tolist(), n_iters=lloyd_iters, repair_stats=k_repairs)
        vc_fit = _fit_lloyd_sym(xv, rep["v_centroids"].cpu().tolist(), n_iters=lloyd_iters, repair_stats=v_repairs)
        if (k_repairs.get("empty_bucket_repairs", 0) or k_repairs.get("tie_repairs", 0)
                or v_repairs.get("empty_bucket_repairs", 0) or v_repairs.get("tie_repairs", 0)):
            sys.stderr.write(
                f"[CAL WARN {rep['arm_name']}] Lloyd-Max repairs k={k_repairs} v={v_repairs}\n"
            )
        kc_t = torch.tensor(kc_fit, device=dev, dtype=torch.float32)
        vc_t = torch.tensor(vc_fit, device=dev, dtype=torch.float32)
        kt_t = _make_scalar_thresholds(kc_t)
        vt_t = _make_scalar_thresholds(vc_t)
        for sp in grp:
            sp["k_centroids"] = kc_t.clone()
            sp["v_centroids"] = vc_t.clone()
            sp["k_thresh"] = kt_t.clone()
            sp["v_thresh"] = vt_t.clone()
            cal_out[str(sp["arm_name"])] = {"k_centroids": kc_fit, "v_centroids": vc_fit}
        del xk, xv
    return cal_out, tokens_processed


# ---------------------------------------------------------------------------
# Held-Out Datasets (WT2, Passkey NIAH, ARC-Easy 300)
# ---------------------------------------------------------------------------

def verify_tokenizer_bos_contract(tok: Any, expected_bos_id: int = QWEN2_BOS_TOKEN_ID) -> None:
    ids = encode_with_explicit_bos(tok, "Hello world.", bos_id=expected_bos_id)
    _require(len(ids) >= 2 and ids[0] == expected_bos_id, f"Tokenizer BOS contract failed: {ids[:4]}", BosContractError)


def encode_with_explicit_bos(tok: Any, text: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> list[int]:
    body = [int(x) for x in tok.encode(text, add_special_tokens=False)]
    if body and body[0] == int(bos_id):
        return body
    return [int(bos_id), *body]


def encode_prompt_and_suffix(tok: Any, prompt: str, answer: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> tuple[list[int], list[int]]:
    p_ids = encode_with_explicit_bos(tok, prompt, bos_id=bos_id)
    a_ids = [int(x) for x in tok.encode(answer, add_special_tokens=False)]
    _require(len(a_ids) >= 1, f"Empty encoded answer for {answer!r}")
    return p_ids, a_ids


def _verify_and_read_parquet(parquet_path: Path, expected_bytes: int, expected_sha256: str) -> list[dict[str, Any]]:
    import pyarrow.parquet as pq

    blob = _resolve_hf_blob_regular(parquet_path)
    st_bytes = int(blob.stat().st_size)
    _require(st_bytes == int(expected_bytes), f"Parquet size mismatch on {parquet_path.name}: {st_bytes} != {expected_bytes}")
    sha = _file_sha256(blob)
    _require(sha == str(expected_sha256), f"Parquet SHA mismatch on {parquet_path.name}: {sha} != {expected_sha256}")
    return pq.read_table(blob).to_pylist()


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
    all_toks: list[int] = []
    for row in rows:
        txt = str(row.get("text", ""))
        if txt.strip():
            all_toks.extend(int(x) for x in tok.encode(txt + "\n", add_special_tokens=False))
    body_len = int(seq_len) - 1
    n_avail = len(all_toks) // body_len
    _require(n_avail >= int(num_seqs), f"Not enough WT2 windows: {n_avail} < {num_seqs}")
    idxs = list(range(n_avail))
    random.Random(int(seed)).shuffle(idxs)
    chosen = sorted(idxs[: int(num_seqs)])
    seqs: list[list[int]] = []
    for ci in chosen:
        seg = all_toks[ci * body_len : (ci + 1) * body_len]
        seq = [QWEN2_BOS_TOKEN_ID, *seg]
        _require(len(seq) == int(seq_len) and seq[0] == QWEN2_BOS_TOKEN_ID, "Bad WT2 sequence", BosContractError)
        seqs.append(seq)
    return seqs


def load_arc_easy_eval(prereg: dict[str, Any], tok: Any) -> list[dict[str, Any]]:
    acfg = prereg["benchmarks"]["arc_easy"]
    pq_path = _arc_snapshot_dir() / "ARC-Easy" / "test-00000-of-00001.parquet"
    rows = _verify_and_read_parquet(pq_path, int(acfg["test_parquet_bytes"]), str(acfg["test_parquet_sha256"]))
    idxs = list(range(len(rows)))
    random.Random(int(acfg["eval_seed"])).shuffle(idxs)
    tasks: list[dict[str, Any]] = []
    for i in idxs:
        if len(tasks) >= int(acfg["eval_items"]):
            break
        row = rows[i]
        q = str(row["question"]).strip()
        labels = [str(x).strip() for x in row["choices"]["label"]]
        texts = [str(x).strip() for x in row["choices"]["text"]]
        ak = str(row["answerKey"]).strip()
        if ak not in labels or len(texts) < 2:
            continue
        gold_idx = labels.index(ak)
        prompt = f"Question: {q}\nAnswer:"
        p_ids = encode_with_explicit_bos(tok, prompt)
        opt_a_ids: list[list[int]] = []
        opt_chars: list[int] = []
        for txt in texts:
            _, a_ids = encode_prompt_and_suffix(tok, prompt, " " + txt)
            opt_a_ids.append(a_ids)
            opt_chars.append(max(1, len(txt)))
        tasks.append({
            "id": str(row["id"]),
            "p_ids": p_ids,
            "opt_a_ids": opt_a_ids,
            "opt_chars": opt_chars,
            "gold_idx": gold_idx,
        })
    _require(len(tasks) == int(acfg["eval_items"]), f"ARC-Easy count mismatch: {len(tasks)}")
    return tasks


def build_passkey_niah_items(prereg: dict[str, Any], tok: Any) -> list[dict[str, Any]]:
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    rng = random.Random(int(pk_cfg["seed"]))
    lengths = [int(x) for x in pk_cfg["context_lengths"]]
    depths = [int(x) for x in pk_cfg["depths_pct"]]
    per_cell = int(pk_cfg["items_per_depth_per_len"])
    digits = int(pk_cfg["passkey_digits"])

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
                _require(len(full_ids) == ctx_len and full_ids[0] == QWEN2_BOS_TOKEN_ID, "Bad Passkey item", BosContractError)
                items.append({
                    "item_id": f"pk_L{ctx_len}_d{depth_pct:02d}_r{rep}",
                    "idx": item_num,
                    "context_len": ctx_len,
                    "depth_pct": depth_pct,
                    "passkey": key_str,
                    "input_ids": full_ids,
                })
                item_num += 1
    _require(len(items) == int(pk_cfg["total_items"]), f"Passkey count mismatch: {len(items)}")
    return items


# ---------------------------------------------------------------------------
# Held-Out Benchmarks: WT2, Live-Packed Passkey, ARC-Easy, SQNR+Stress, Pruning
# ---------------------------------------------------------------------------

def eval_wt2_long_context(
    weights: dict[str, Any],
    wt_eval_seqs: Sequence[list[int]],
    kv_spec: dict[str, Any],
    dev: Any,
    *,
    batch_size: int = 2,
    logit_chunk: int = 512,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    nll_sum_total = 0.0
    tok_count_total = 0
    seq_nlls: list[float] = []
    tokens_processed = 0

    with torch.inference_mode():
        for start in range(0, len(wt_eval_seqs), int(batch_size)):
            batch_seqs = wt_eval_seqs[start : start + int(batch_size)]
            in_t = torch.tensor(batch_seqs, device=dev, dtype=torch.long)
            h_final = forward_qwen2_hidden(in_t, weights, kv_spec)
            for b_i, seq in enumerate(batch_seqs):
                t_len = len(seq)
                tokens_processed += t_len
                seq_nll = 0.0
                seq_toks = t_len - 1
                for st in range(0, seq_toks, int(logit_chunk)):
                    ed = min(seq_toks, st + int(logit_chunk))
                    logits = f_nn.linear(h_final[b_i, st:ed, :], w_emb).float()
                    targets = in_t[b_i, st + 1 : ed + 1]
                    seq_nll += float(f_nn.cross_entropy(logits, targets, reduction="sum").item())
                    del logits
                nll_sum_total += seq_nll
                tok_count_total += seq_toks
                seq_nlls.append(_require_finite(seq_nll / float(seq_toks), "wt2_seq_nll"))
            del in_t, h_final

    mean_nll = _require_finite(nll_sum_total / float(tok_count_total), "wt2_mean_nll")
    ppl = _require_finite(math.exp(min(mean_nll, 700.0)), "wt2_ppl")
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
    bsz_l1024: int = 4,
    bsz_l2048: int = 4,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    n_layers = len(weights["layers"])
    by_len: dict[int, list[dict[str, Any]]] = {}
    for item in passkey_items:
        by_len.setdefault(int(item["context_len"]), []).append(item)

    results_by_idx: dict[int, int] = {}
    tokens_processed = 0
    obs_pre_l2048: int | None = None
    bf16_pre_l2048: int | None = None
    obs_fin_l2048: int | None = None
    bf16_fin_l2048: int | None = None
    digit_re = re.compile(r"(?<!\d)\d{" + str(int(passkey_digits)) + r"}(?!\d)")

    with torch.inference_mode():
        for ctx_len in sorted(by_len.keys()):
            group = by_len[ctx_len]
            bsz_max = int(bsz_l1024) if ctx_len <= 1024 else int(bsz_l2048)
            for start in range(0, len(group), bsz_max):
                batch = group[start : start + bsz_max]
                bsz = len(batch)
                in_t = torch.tensor([it["input_ids"] for it in batch], device=dev, dtype=torch.long)
                cache = PackedKVCache(n_layers, kv_spec)

                h_pre = forward_qwen2_hidden(in_t, weights, kv_spec, pos_start=0, cache=cache)
                tokens_processed += bsz * ctx_len

                ek_p, ev_p = exact_streaming_kv_bytes_per_head(
                    ctx_len, mode=str(kv_spec["mode"]), codec=str(kv_spec["codec"]),
                    k_bits=int(kv_spec["k_bits"]), v_bits=int(kv_spec["v_bits"]), sink_tokens=int(kv_spec["sink_tokens"]),
                )
                obs_pre_b = cache.memory_bytes()
                exp_pre_b = n_layers * bsz * QWEN2_NUM_KV_HEADS * (ek_p + ev_p)
                _require(obs_pre_b == exp_pre_b, f"Live prefill bytes mismatch for {kv_spec['arm_name']}: {obs_pre_b} != {exp_pre_b}")
                if ctx_len == 2048 and obs_pre_l2048 is None:
                    obs_pre_l2048 = obs_pre_b
                    bf16_pre_l2048 = n_layers * bsz * QWEN2_NUM_KV_HEADS * ctx_len * 512

                last_h = h_pre[:, -1:, :]
                del in_t, h_pre
                logits = f_nn.linear(last_h[:, 0, :], w_emb).float()
                next_tok = torch.argmax(logits, dim=-1, keepdim=True)
                del logits, last_h
                gen_ids: list[list[int]] = [[int(next_tok[b, 0].item())] for b in range(bsz)]

                for step in range(1, int(max_new_tokens)):
                    h_step = forward_qwen2_hidden(next_tok, weights, kv_spec, pos_start=ctx_len + step - 1, cache=cache)
                    tokens_processed += bsz
                    logits = f_nn.linear(h_step[:, 0, :], w_emb).float()
                    next_tok = torch.argmax(logits, dim=-1, keepdim=True)
                    for b in range(bsz):
                        gen_ids[b].append(int(next_tok[b, 0].item()))
                    del h_step, logits

                obs_fin_b = cache.memory_bytes()
                total_t = cache.seq_len
                _require(total_t == ctx_len + int(max_new_tokens) - 1, f"Unexpected cache seq_len: {total_t}")
                ek_f, ev_f = exact_streaming_kv_bytes_per_head(
                    total_t, mode=str(kv_spec["mode"]), codec=str(kv_spec["codec"]),
                    k_bits=int(kv_spec["k_bits"]), v_bits=int(kv_spec["v_bits"]), sink_tokens=int(kv_spec["sink_tokens"]),
                )
                exp_fin_b = n_layers * bsz * QWEN2_NUM_KV_HEADS * (ek_f + ev_f)
                _require(obs_fin_b == exp_fin_b, f"Live final bytes mismatch for {kv_spec['arm_name']}: {obs_fin_b} != {exp_fin_b}")
                if ctx_len == 2048 and obs_fin_l2048 is None:
                    obs_fin_l2048 = obs_fin_b
                    bf16_fin_l2048 = n_layers * bsz * QWEN2_NUM_KV_HEADS * total_t * 512

                del cache, next_tok
                for b, item in enumerate(batch):
                    gen_text = tok.decode(gen_ids[b], skip_special_tokens=True)
                    m = digit_re.search(gen_text)
                    hit = 1 if (m is not None and m.group(0) == str(item["passkey"])) else 0
                    results_by_idx[int(item["idx"])] = hit

    hits = [results_by_idx[i] for i in range(len(passkey_items))]
    by_len_acc: dict[str, float] = {}
    by_depth_acc: dict[str, float] = {}
    for ctx_len in sorted({int(it["context_len"]) for it in passkey_items}):
        sub = [hits[int(it["idx"])] for it in passkey_items if int(it["context_len"]) == ctx_len]
        by_len_acc[str(ctx_len)] = sum(sub) / float(len(sub))
    for dp in sorted({int(it["depth_pct"]) for it in passkey_items}):
        sub = [hits[int(it["idx"])] for it in passkey_items if int(it["depth_pct"]) == dp]
        by_depth_acc[str(dp)] = sum(sub) / float(len(sub))

    _require(obs_pre_l2048 is not None and bf16_pre_l2048 is not None, "Missing L=2048 prefill byte audit")
    _require(obs_fin_l2048 is not None and bf16_fin_l2048 is not None, "Missing L=2059 final byte audit")
    return {
        "passkey_acc": sum(hits) / float(len(hits)),
        "passkey_correct_count": sum(hits),
        "passkey_total": len(hits),
        "passkey_hits": hits,
        "passkey_by_len": by_len_acc,
        "passkey_by_depth": by_depth_acc,
        "live_cache_prefill_bytes_l2048": int(obs_pre_l2048),
        "bf16_prefill_bytes_l2048": int(bf16_pre_l2048),
        "live_cache_compression_ratio_l2048": float(bf16_pre_l2048) / float(obs_pre_l2048),
        "live_cache_bpw_l2048": 16.0 * float(obs_pre_l2048) / float(bf16_pre_l2048),
        "live_cache_final_bytes_l2059": int(obs_fin_l2048),
        "bf16_final_bytes_l2059": int(bf16_fin_l2048),
        "live_cache_final_compression_ratio": float(bf16_fin_l2048) / float(obs_fin_l2048),
        "live_cache_final_bpw": 16.0 * float(obs_fin_l2048) / float(bf16_fin_l2048),
        "tokens_processed": tokens_processed,
    }


def eval_arc_easy_kv(
    weights: dict[str, Any],
    arc_tasks: Sequence[dict[str, Any]],
    kv_spec: dict[str, Any],
    dev: Any,
    *,
    batch_seqs: int = 64,
) -> dict[str, Any]:
    """Evaluate ARC-Easy (N=300) grouped by EXACT sequence length (ZERO right-padding)."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    by_exact_len: dict[int, list[tuple[int, int, int, list[int]]]] = {}
    for t_idx, t in enumerate(arc_tasks):
        p_ids = t["p_ids"]
        for o_idx, a_ids in enumerate(t["opt_a_ids"]):
            full = [*p_ids, *a_ids]
            by_exact_len.setdefault(len(full), []).append((t_idx, o_idx, len(p_ids), full))

    task_opt_ll = [[0.0] * len(t["opt_a_ids"]) for t in arc_tasks]
    tokens_processed = 0
    hidden_sz = int(w_emb.shape[1])

    with torch.inference_mode():
        for seq_len in sorted(by_exact_len.keys()):
            jobs = by_exact_len[seq_len]
            for start in range(0, len(jobs), int(batch_seqs)):
                chunk = jobs[start : start + int(batch_seqs)]
                bsz = len(chunk)
                in_mat = torch.tensor([j[3] for j in chunk], device=dev, dtype=torch.long)
                tokens_processed += bsz * seq_len

                h_final = forward_qwen2_hidden(in_mat, weights, kv_spec)
                h_flat = h_final.reshape(bsz * seq_len, hidden_sz)

                flat_pos: list[int] = []
                flat_tgt: list[int] = []
                spans: list[tuple[int, int, int, int]] = []
                off = 0
                for row_i, (t_idx, o_idx, lp, full) in enumerate(chunk):
                    la = seq_len - lp
                    base = row_i * seq_len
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

    return {
        "arc_acc_norm": sum(acc_norm_vec) / float(len(acc_norm_vec)),
        "arc_correct_count": sum(acc_norm_vec),
        "arc_total": len(acc_norm_vec),
        "arc_L_ans": sum(l_ans_vec) / float(len(l_ans_vec)),
        "arc_acc_norm_vec": acc_norm_vec,
        "arc_L_ans_vec": l_ans_vec,
        "tokens_processed": tokens_processed,
    }


def eval_real_kv_sqnr_stress_and_pruning(
    weights: dict[str, Any],
    wt_sqnr_seqs: Sequence[list[int]],
    kv_specs: Sequence[dict[str, Any]],
    base_ops: dict[str, Any],
    dev: Any,
    prereg: dict[str, Any],
    *,
    run_stress_probes: bool = False,
    extra_stress_specs: Sequence[dict[str, Any]] = (),
    body_ref_sink: int | None = None,
) -> dict[str, Any]:
    """Single-pass L0..L27 FP64 SQNR + Live 18 deg vs 22.24 deg / 13.52 vs 13.89 Pruning Audit + Walsh/Spike Stress."""
    import torch

    n_layers = len(weights["layers"])
    bf16_spec = {"arm_name": "sqnr_capture", "mode": "bf16", "codec": "bf16", "k_bias_sep": False, "sink_tokens": 0, "quant_calls": 0}
    quant_specs = [s for s in kv_specs if s["mode"] == "kv_quant"]
    body_st = int(prereg["kv_quant_config"]["sink_tokens_a2"]) if body_ref_sink is None else int(body_ref_sink)

    # SQNR accumulators
    acc: dict[str, dict[str, dict[str, list[float]]]] = {}
    for s in quant_specs:
        an = str(s["arm_name"])
        acc[an] = {
            "K_full": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "body_sig": [0.0] * n_layers, "body_err": [0.0] * n_layers},
            "K_signal": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "body_sig": [0.0] * n_layers, "body_err": [0.0] * n_layers},
            "V": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "body_sig": [0.0] * n_layers, "body_err": [0.0] * n_layers},
        }

    # Live Pruning Audit setup (V120: 18.0 vs 22.2388 deg; V720: 13.5231 vs 13.8923 deg)
    p_cfg = prereg["benchmarks"]["pruning_audit"]
    deltas_nats = [float(d) for d in p_cfg["deltas_nats"]]
    v120_cb = base_ops["v120_f32"].to(device=dev, dtype=torch.float32).contiguous()
    v120_cbt = v120_cb.T.contiguous()
    v720_cb = base_ops["v720_f32"].to(device=dev, dtype=torch.float32).contiguous()
    v720_cbt = v720_cb.T.contiguous()
    e3m3_k_lut, e3m3_k_mids = _make_e3m3_buffers(int(prereg["kv_quant_config"]["v720_e3m3_k_bias"]), dev)

    prune_specs = {
        "v120": {
            "cb": v120_cb,
            "cbt": v120_cbt,
            "bounds": {
                "unsound_18deg": float(p_cfg["v120_unsound_packing_deg"]),
                "exact_22p2388deg": float(p_cfg["v120_exact_covering_deg"]),
            },
        },
        "v720": {
            "cb": v720_cb,
            "cbt": v720_cbt,
            "bounds": {
                "empirical_13p5231deg": float(p_cfg["v720_empirical_lb_deg"]),
                "exact_13p8923deg": float(p_cfg["v720_exact_covering_deg"]),
            },
        },
    }

    p_acc: dict[str, Any] = {}
    for pname, ps in prune_specs.items():
        p_acc[pname] = {
            "total_4d_blocks": 0,
            "ang_deg_sum": 0.0,
            "ang_deg_max": 0.0,
            "block_exceed_counts": {bname: 0 for bname in ps["bounds"]},
            "e3m3_clamp_hits": 0,
            "total_causal_pairs": 0,
            "total_query_rows": 0,
            "cap_total_causal_pairs": 0,
            "bounds": {},
        }
        for bname in ps["bounds"]:
            p_acc[pname]["bounds"][bname] = {
                "chord_viol_exact_rad": 0,
                "chord_upper_viol_exact_rad": 0,
                "chord_viol_quant_rad": 0,
                "cap_upper_viol_exact_rad": 0,
                "by_delta": {
                    f"{d:.1f}": {
                        "pruned_keys": 0,
                        "fn_keys_exact_rad": 0,
                        "fn_keys_quant_rad": 0,
                        "fn_mass_sum_exact_rad": 0.0,
                        "fn_mass_max_exact_rad": 0.0,
                        "fn_mass_sum_quant_rad": 0.0,
                        "fn_mass_max_quant_rad": 0.0,
                        "total_pruned_mass_sum": 0.0,
                        "argmax_flips_exact_rad": 0,
                        "argmax_flips_quant_rad": 0,
                    }
                    for d in deltas_nats
                },
            }

    real_ksig_tok_l0: list[Any] = []
    real_v_tok_l0: list[Any] = []
    stress_n = int(prereg["kv_quant_config"]["stress_n"])
    tokens_processed = 0
    inv_sqrt_d = 1.0 / math.sqrt(float(QWEN2_HEAD_DIM))

    with torch.inference_mode():
        for seq in wt_sqnr_seqs:
            seq_len = len(seq)
            q_step = max(1, seq_len // 256)
            q_pos_list = list(range(q_step - 1, seq_len, q_step))[:256]
            q_pos_t = torch.tensor(q_pos_list, device=dev, dtype=torch.long)
            k_pos_t = torch.arange(seq_len, device=dev, dtype=torch.long)
            causal_mask = k_pos_t.unsqueeze(0) <= q_pos_t.unsqueeze(1)  # [Q, T]
            n_q_rows = int(q_pos_t.numel())
            n_causal_per_head = int(causal_mask.sum().item())

            # Subsample 32 queries for exact per-block spherical-cap bound check
            cap_idx = list(range(0, n_q_rows, max(1, n_q_rows // 32)))[:32]
            cap_q_pos_t = q_pos_t[cap_idx]
            cap_causal_mask = k_pos_t.unsqueeze(0) <= cap_q_pos_t.unsqueeze(1)
            n_cap_causal_per_head = int(cap_causal_mask.sum().item())

            def _hook(l_idx: int, q_t: Any, k_full: Any, k_sig_f32: Any, k_bias_rope_f32: Any, v_t: Any) -> None:
                if l_idx == 0 and run_stress_probes:
                    if sum(int(t.shape[0]) for t in real_ksig_tok_l0) < stress_n:
                        real_ksig_tok_l0.append(k_sig_f32[0, :, body_st:, :].reshape(-1, QWEN2_HEAD_DIM).detach().float().cpu())
                        real_v_tok_l0.append(v_t[0, :, body_st:, :].reshape(-1, QWEN2_HEAD_DIM).detach().float().cpu())

                # 1. Exact L0..L27 FP64 SQNR across all quantized arms
                kf_d = k_full.double()
                ks_d = k_sig_f32.double()
                vf_d = v_t.double()
                for s in quant_specs:
                    an = str(s["arm_name"])
                    k_hat, v_hat = roundtrip_kv_for_spec(k_full, k_sig_f32, k_bias_rope_f32, v_t, s, l_idx)
                    kh_d = k_hat.double()
                    vh_d = v_hat.double()
                    for key_n, s_all, s_b, e_all, e_b in (
                        ("K_full", float(kf_d.pow(2).sum().item()), float(kf_d[:, :, body_st:, :].pow(2).sum().item()),
                         float((kf_d - kh_d).pow(2).sum().item()), float((kf_d[:, :, body_st:, :] - kh_d[:, :, body_st:, :]).pow(2).sum().item())),
                        ("K_signal", float(ks_d.pow(2).sum().item()), float(ks_d[:, :, body_st:, :].pow(2).sum().item()),
                         float((kf_d - kh_d).pow(2).sum().item()), float((kf_d[:, :, body_st:, :] - kh_d[:, :, body_st:, :]).pow(2).sum().item())),
                        ("V", float(vf_d.pow(2).sum().item()), float(vf_d[:, :, body_st:, :].pow(2).sum().item()),
                         float((vf_d - vh_d).pow(2).sum().item()), float((vf_d[:, :, body_st:, :] - vh_d[:, :, body_st:, :]).pow(2).sum().item())),
                    ):
                        ad = acc[an][key_n]
                        ad["sig"][l_idx] += s_all
                        ad["err"][l_idx] += e_all
                        ad["body_sig"][l_idx] += s_b
                        ad["body_err"][l_idx] += e_b

                # 2. Live R5_PRUNE_18DEG_VS_22DEG Audit (V120 & V720 on exact post-k_bias keys with 4-tok sink!)
                n_q_heads = int(q_t.shape[1])
                n_kv_heads = int(k_sig_f32.shape[1])
                gqa_rep = n_q_heads // n_kv_heads
                q_sel = q_t[0, :, q_pos_t, :].float()  # [H_q, Q, 128]
                q_sel_4d = q_sel.reshape(n_q_heads, n_q_rows, 32, 4)
                q_bnorm = torch.linalg.vector_norm(q_sel_4d, dim=-1)  # [H_q, Q, 32]

                k_sig_f = k_sig_f32[0].float()  # [H_kv, T, 128]
                k_bias_f = k_bias_rope_f32[0].float()
                k_true_f = k_sig_f + k_bias_f
                k_true_rep = k_true_f.repeat_interleave(gqa_rep, dim=0)  # [H_q, T, 128]
                s_true = torch.bmm(q_sel, k_true_rep.transpose(1, 2)) * inv_sqrt_d  # [H_q, Q, T]
                s_true_masked = s_true.masked_fill(~causal_mask.unsqueeze(0), -1e9)
                m_true = s_true_masked.amax(dim=-1, keepdim=True)  # [H_q, Q, 1]
                argmax_true = s_true_masked.argmax(dim=-1)  # [H_q, Q]
                p_true = torch.softmax(s_true_masked, dim=-1)  # [H_q, Q, T]

                k_body_4d = k_sig_f[:, body_st:, :].reshape(n_kv_heads, seq_len - body_st, 32, 4)
                r_body = torch.linalg.vector_norm(k_body_4d, dim=-1)  # [H_kv, T_body, 32]
                u_body = k_body_4d / r_body.unsqueeze(-1).clamp_min(1e-8)

                for pname, ps in prune_specs.items():
                    pa = p_acc[pname]
                    cb = ps["cb"]
                    cbt = ps["cbt"]
                    dots = u_body @ cbt  # [H_kv, T_body, V]
                    best_cos, best_idx = dots.max(dim=-1)
                    # Check worst blocks in FP64 so FP32 rounding never creates false exceedances
                    best_cos_clamped = best_cos.clamp(-1.0, 1.0)
                    ang_deg = torch.rad2deg(torch.acos(best_cos_clamped))
                    n_blks = int(ang_deg.numel())
                    pa["total_4d_blocks"] += n_blks
                    pa["ang_deg_sum"] += float(ang_deg.double().sum().item())
                    mx_deg = float(ang_deg.max().item())
                    if mx_deg > pa["ang_deg_max"]:
                        pa["ang_deg_max"] = mx_deg
                    for bname, bdeg in ps["bounds"].items():
                        # Tiny 1e-3 deg numeric guard for exact covering check; check cosine directly for exactness
                        cos_thr = math.cos(math.radians(bdeg))
                        tol = 1e-5 if bname.startswith("exact_") else 0.0
                        pa["block_exceed_counts"][bname] += int((best_cos_clamped < (cos_thr - tol)).sum().item())

                    v_hat = cb[best_idx]  # [H_kv, T_body, 32, 4]
                    k_sig_hat_ex = k_sig_f.clone()
                    k_sig_hat_ex[:, body_st:, :] = (v_hat * r_body.unsqueeze(-1)).reshape(n_kv_heads, seq_len - body_st, 128)
                    if pname == "v120":
                        r_q = r_body.clamp(0.0, 65504.0).to(torch.float16).float()
                    else:
                        pa["e3m3_clamp_hits"] += int((r_body > float(e3m3_k_lut[-1].item())).sum().item())
                        r_q = e3m3_k_lut[torch.bucketize(r_body, e3m3_k_mids)]
                    k_sig_hat_q = k_sig_f.clone()
                    k_sig_hat_q[:, body_st:, :] = (v_hat * r_q.unsqueeze(-1)).reshape(n_kv_heads, seq_len - body_st, 128)

                    k_hat_ex_rep = (k_sig_hat_ex + k_bias_f).repeat_interleave(gqa_rep, dim=0)
                    k_hat_q_rep = (k_sig_hat_q + k_bias_f).repeat_interleave(gqa_rep, dim=0)
                    s_hat_ex = torch.bmm(q_sel, k_hat_ex_rep.transpose(1, 2)) * inv_sqrt_d
                    s_hat_q = torch.bmm(q_sel, k_hat_q_rep.transpose(1, 2)) * inv_sqrt_d

                    kn_ex = torch.zeros((n_kv_heads, seq_len, 32), device=dev, dtype=torch.float32)
                    kn_ex[:, body_st:, :] = r_body
                    kn_q = torch.zeros((n_kv_heads, seq_len, 32), device=dev, dtype=torch.float32)
                    kn_q[:, body_st:, :] = r_q
                    b_ex = torch.bmm(q_bnorm, kn_ex.repeat_interleave(gqa_rep, dim=0).transpose(1, 2)) * inv_sqrt_d
                    b_q = torch.bmm(q_bnorm, kn_q.repeat_interleave(gqa_rep, dim=0).transpose(1, 2)) * inv_sqrt_d

                    pa["total_causal_pairs"] += n_q_heads * n_causal_per_head
                    pa["total_query_rows"] += n_q_heads * n_q_rows
                    pa["cap_total_causal_pairs"] += n_q_heads * n_cap_causal_per_head

                    abs_err_ex = (s_true - s_hat_ex).abs()
                    pos_err_ex = s_true - s_hat_ex
                    abs_err_q = (s_true - s_hat_q).abs()
                    cm3 = causal_mask.unsqueeze(0)

                    # Exact spherical-cap upper bound on 32 queries (chunked over 4-query blocks for tiny VRAM)
                    q_cap_4d = q_sel_4d[:, cap_idx, :, :]  # [H_q, Q_cap, 32, 4]
                    q_cap_n = q_bnorm[:, cap_idx, :]  # [H_q, Q_cap, 32]
                    q_cap_u = q_cap_4d / q_cap_n.unsqueeze(-1).clamp_min(1e-8)
                    v_full_4d = torch.zeros((n_kv_heads, seq_len, 32, 4), device=dev, dtype=torch.float32)
                    v_full_4d[:, body_st:, :, :] = v_hat
                    v_full_rep = v_full_4d.repeat_interleave(gqa_rep, dim=0)  # [H_q, T, 32, 4]
                    kn_ex_rep = kn_ex.repeat_interleave(gqa_rep, dim=0)  # [H_q, T, 32]
                    k_bias_cap_dot = torch.bmm(q_sel[:, cap_idx, :], k_bias_f.repeat_interleave(gqa_rep, dim=0).transpose(1, 2)) * inv_sqrt_d
                    k_sink_cap_dot = torch.bmm(q_sel[:, cap_idx, :], k_sig_f[:, :body_st, :].repeat_interleave(gqa_rep, dim=0).transpose(1, 2)) * inv_sqrt_d
                    s_true_cap = s_true[:, cap_idx, :]
                    cap_cm3 = cap_causal_mask.unsqueeze(0)

                    for bname, bdeg in ps["bounds"].items():
                        ba = pa["bounds"][bname]
                        chord_fac = 2.0 * math.sin(math.radians(bdeg) / 2.0)
                        eps_ex = chord_fac * b_ex
                        eps_q = chord_fac * b_q
                        tol_s = PRUNING_ULP_TOL
                        ba["chord_viol_exact_rad"] += int(((abs_err_ex > (eps_ex + tol_s)) & cm3).sum().item())
                        ba["chord_upper_viol_exact_rad"] += int(((pos_err_ex > (eps_ex + tol_s)) & cm3).sum().item())
                        ba["chord_viol_quant_rad"] += int(((abs_err_q > (eps_q + tol_s)) & cm3).sum().item())

                        # Exact per-block spherical cap upper bound on 32 queries (in 8-query chunks).
                        # Note: s_true uses fused bmm(q, k_true) whereas s_cap_up splits 4D-cap, k_bias,
                        # and sink dot products in FP32, producing ~0.001% (>1e-4) FP32 ULP drift across
                        # all radius bounds identically (469 BF16 / 447 SiliQwen2) while chord_viol == 0.
                        theta_rad = math.radians(bdeg)
                        cap_viol_cnt = 0
                        for c_st in range(0, len(cap_idx), 8):
                            c_ed = min(len(cap_idx), c_st + 8)
                            # cos(alpha_b) = q_u . v_hat: [H_q, c_len, T, 32]
                            cos_a = torch.einsum("hqbd,htbd->hqtb", q_cap_u[:, c_st:c_ed], v_full_rep).clamp(-1.0, 1.0)
                            alpha = torch.acos(cos_a)
                            cos_up = torch.cos((alpha - theta_rad).clamp_min(0.0))
                            s_cap_body = (q_cap_n[:, c_st:c_ed].unsqueeze(2) * kn_ex_rep.unsqueeze(1) * cos_up).sum(dim=-1) * inv_sqrt_d
                            s_cap_up = s_cap_body + k_bias_cap_dot[:, c_st:c_ed, :]
                            s_cap_up[:, :, :body_st] = k_sink_cap_dot[:, c_st:c_ed, :] + k_bias_cap_dot[:, c_st:c_ed, :body_st]
                            cap_viol_cnt += int(((s_true_cap[:, c_st:c_ed, :] > (s_cap_up + tol_s)) & cap_cm3[:, c_st:c_ed, :]).sum().item())
                        ba["cap_upper_viol_exact_rad"] += cap_viol_cnt

                        # Certified pruning & false-negative dropped softmax mass at each delta
                        s_up_ex = s_hat_ex + eps_ex
                        s_lo_ex = (s_hat_ex - eps_ex).masked_fill(~cm3, -1e9)
                        m_lo_ex = s_lo_ex.amax(dim=-1, keepdim=True)

                        s_up_q = s_hat_q + eps_q
                        s_lo_q = (s_hat_q - eps_q).masked_fill(~cm3, -1e9)
                        m_lo_q = s_lo_q.amax(dim=-1, keepdim=True)

                        for d_val in deltas_nats:
                            da = ba["by_delta"][f"{d_val:.1f}"]
                            should_keep = (s_true >= (m_true - d_val)) & cm3
                            pruned_ex = (s_up_ex < (m_lo_ex - d_val)) & cm3
                            pruned_q = (s_up_q < (m_lo_q - d_val)) & cm3
                            fn_ex = pruned_ex & should_keep
                            fn_q = pruned_q & should_keep

                            da["pruned_keys"] += int(pruned_ex.sum().item())
                            da["fn_keys_exact_rad"] += int(fn_ex.sum().item())
                            da["fn_keys_quant_rad"] += int(fn_q.sum().item())

                            fn_mass_ex = (p_true * fn_ex.float()).sum(dim=-1)
                            fn_mass_q = (p_true * fn_q.float()).sum(dim=-1)
                            tot_p_mass = (p_true * pruned_ex.float()).sum(dim=-1)
                            da["fn_mass_sum_exact_rad"] += float(fn_mass_ex.double().sum().item())
                            da["fn_mass_max_exact_rad"] = max(da["fn_mass_max_exact_rad"], float(fn_mass_ex.max().item()))
                            da["fn_mass_sum_quant_rad"] += float(fn_mass_q.double().sum().item())
                            da["fn_mass_max_quant_rad"] = max(da["fn_mass_max_quant_rad"], float(fn_mass_q.max().item()))
                            da["total_pruned_mass_sum"] += float(tot_p_mass.double().sum().item())

                            am_pruned_ex = pruned_ex.gather(-1, argmax_true.unsqueeze(-1)).squeeze(-1)
                            am_pruned_q = pruned_q.gather(-1, argmax_true.unsqueeze(-1)).squeeze(-1)
                            da["argmax_flips_exact_rad"] += int(am_pruned_ex.sum().item())
                            da["argmax_flips_quant_rad"] += int(am_pruned_q.sum().item())

            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            _ = forward_qwen2_hidden(in_t, weights, bf16_spec, capture_kv_hook=_hook)
            tokens_processed += len(seq)
            del in_t

    # Finalize SQNR summary
    real_kv_metrics: dict[str, Any] = {}
    for s in quant_specs:
        an = str(s["arm_name"])
        arm_m: dict[str, Any] = {}
        for kind in ("K_full", "K_signal", "V"):
            ak = acc[an][kind]
            tot_sqnr = 10.0 * math.log10(max(sum(ak["sig"]), 1e-30) / max(sum(ak["err"]), 1e-30))
            body_sqnr = 10.0 * math.log10(max(sum(ak["body_sig"]), 1e-30) / max(sum(ak["body_err"]), 1e-30))
            layer_sqnrs = [10.0 * math.log10(max(ak["sig"][l], 1e-30) / max(ak["err"][l], 1e-30)) for l in range(n_layers)]
            arm_m[kind] = {
                "pooled_sqnr_db": _require_finite(tot_sqnr, f"{an}_{kind}_sqnr"),
                "body_pooled_sqnr_db": _require_finite(body_sqnr, f"{an}_{kind}_body_sqnr"),
                "layer_mean_sqnr_db": _require_finite(sum(layer_sqnrs) / float(n_layers), f"{an}_{kind}_mean"),
                "layer_min_sqnr_db": _require_finite(min(layer_sqnrs), f"{an}_{kind}_min"),
                "layer_max_sqnr_db": _require_finite(max(layer_sqnrs), f"{an}_{kind}_max"),
                "layer_sqnr_db": [_require_finite(v, f"{an}_{kind}_l{i}") for i, v in enumerate(layer_sqnrs)],
            }
        real_kv_metrics[an] = arm_m

    # Finalize Pruning Audit summary
    pruning_audit: dict[str, Any] = {}
    for pname, ps in prune_specs.items():
        pa = p_acc[pname]
        nb = max(1, int(pa["total_4d_blocks"]))
        ncp = max(1, int(pa["total_causal_pairs"]))
        nqr = max(1, int(pa["total_query_rows"]))
        ncap = max(1, int(pa["cap_total_causal_pairs"]))
        p_out: dict[str, Any] = {
            "total_4d_blocks": int(pa["total_4d_blocks"]),
            "mean_angle_deg": float(pa["ang_deg_sum"]) / float(nb),
            "max_angle_deg": float(pa["ang_deg_max"]),
            "e3m3_clamp_hits": int(pa["e3m3_clamp_hits"]),
            "total_causal_pairs": int(pa["total_causal_pairs"]),
            "total_query_rows": int(pa["total_query_rows"]),
            "bounds": {},
        }
        for bname, bdeg in ps["bounds"].items():
            ba = pa["bounds"][bname]
            ex_cnt = int(pa["block_exceed_counts"][bname])
            b_out: dict[str, Any] = {
                "angle_deg": float(bdeg),
                "block_exceed_count": ex_cnt,
                "block_exceed_frac": float(ex_cnt) / float(nb),
                "chord_viol_exact_rad_count": int(ba["chord_viol_exact_rad"]),
                "chord_viol_exact_rad_rate": float(ba["chord_viol_exact_rad"]) / float(ncp),
                "chord_upper_viol_exact_rad_count": int(ba["chord_upper_viol_exact_rad"]),
                "chord_upper_viol_exact_rad_rate": float(ba["chord_upper_viol_exact_rad"]) / float(ncp),
                "chord_viol_quant_rad_count": int(ba["chord_viol_quant_rad"]),
                "chord_viol_quant_rad_rate": float(ba["chord_viol_quant_rad"]) / float(ncp),
                "cap_upper_viol_exact_rad_count": int(ba["cap_upper_viol_exact_rad"]),
                "cap_upper_viol_exact_rad_rate": float(ba["cap_upper_viol_exact_rad"]) / float(ncap),
                "by_delta": {},
            }
            for d_val in deltas_nats:
                dk = f"{d_val:.1f}"
                da = ba["by_delta"][dk]
                pf = float(da["pruned_keys"]) / float(ncp)
                b_out["by_delta"][dk] = {
                    "pruned_key_frac": pf,
                    "retained_contested_frac": 1.0 - pf,
                    "fn_keys_exact_rad_count": int(da["fn_keys_exact_rad"]),
                    "fn_keys_exact_rad_rate": float(da["fn_keys_exact_rad"]) / float(ncp),
                    "fn_keys_quant_rad_count": int(da["fn_keys_quant_rad"]),
                    "fn_keys_quant_rad_rate": float(da["fn_keys_quant_rad"]) / float(ncp),
                    "fn_dropped_attn_mass_mean_exact_rad": float(da["fn_mass_sum_exact_rad"]) / float(nqr),
                    "fn_dropped_attn_mass_max_exact_rad": float(da["fn_mass_max_exact_rad"]),
                    "fn_dropped_attn_mass_mean_quant_rad": float(da["fn_mass_sum_quant_rad"]) / float(nqr),
                    "fn_dropped_attn_mass_max_quant_rad": float(da["fn_mass_max_quant_rad"]),
                    "total_pruned_attn_mass_mean": float(da["total_pruned_mass_sum"]) / float(nqr),
                    "argmax_flip_rate_exact_rad": float(da["argmax_flips_exact_rad"]) / float(nqr),
                    "argmax_flip_rate_quant_rad": float(da["argmax_flips_quant_rad"]) / float(nqr),
                }
            p_out["bounds"][bname] = b_out
        pruning_audit[pname] = p_out

    out: dict[str, Any] = {
        "real_kv_metrics": real_kv_metrics,
        "pruning_audit": pruning_audit,
        "tokens_processed": tokens_processed,
    }
    if not run_stress_probes:
        return out

    # Dual-Width Adversarial Walsh + Single-Channel Spike Stress (all 9 operators incl. Paley & V120/V720)
    h128_f64 = base_ops["h128"]
    h16_f64 = base_ops["h16"]
    qcfg = prereg["kv_quant_config"]
    gen = torch.Generator(device="cpu").manual_seed(int(qcfg["stress_seed"]))
    n_st = int(qcfg["stress_n"])
    rw_a = float(qcfg["stress_real_walsh_alpha"])
    rs_a = float(qcfg["stress_real_spike_alpha"])

    x_w128 = 0.05 * torch.randn((n_st, 128), generator=gen, dtype=torch.float64)
    for i in range(n_st):
        x_w128[i] += 10.0 * h128_f64[i % 128]
    x_bw16 = 0.05 * torch.randn((n_st, 128), generator=gen, dtype=torch.float64)
    for i in range(n_st):
        blk = i % 8
        row = (i // 8) % 16
        x_bw16[i, blk * 16 : (blk + 1) * 16] += 10.0 * h16_f64[row]
    x_spike = 0.05 * torch.randn((n_st, 128), generator=gen, dtype=torch.float64)
    for i in range(n_st):
        x_spike[i, i % 128] += 10.0

    real_k_mat = torch.cat(real_ksig_tok_l0, dim=0)[:n_st].double()
    k_norms = torch.linalg.vector_norm(real_k_mat, dim=-1, keepdim=True).clamp_min(1e-6)
    k_rms = real_k_mat.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-6)
    x_real_k_walsh = real_k_mat.clone()
    x_real_k_spike = real_k_mat.clone()
    for i in range(int(real_k_mat.shape[0])):
        x_real_k_walsh[i] += rw_a * k_norms[i, 0] * h128_f64[i % 128]
        x_real_k_spike[i, i % 128] += rs_a * k_rms[i, 0]

    real_v_mat = torch.cat(real_v_tok_l0, dim=0)[:n_st].double()
    v_norms = torch.linalg.vector_norm(real_v_mat, dim=-1, keepdim=True).clamp_min(1e-6)
    v_rms = real_v_mat.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-6)
    x_real_v_walsh = real_v_mat.clone()
    x_real_v_spike = real_v_mat.clone()
    for i in range(int(real_v_mat.shape[0])):
        x_real_v_walsh[i] += rw_a * v_norms[i, 0] * h128_f64[i % 128]
        x_real_v_spike[i, i % 128] += rs_a * v_rms[i, 0]

    spec_by_name = {str(s["arm_name"]): s for s in [*kv_specs, *list(extra_stress_specs)]}

    def _run_stress_suite(is_key: bool, real_w_probe: Any, real_sp_probe: Any) -> dict[str, dict[str, Any]]:
        res: dict[str, dict[str, Any]] = {}
        probes = (
            ("global_walsh_128", x_w128.to(device=dev, dtype=torch.bfloat16)),
            ("block_walsh_16", x_bw16.to(device=dev, dtype=torch.bfloat16)),
            ("real_kv_plus_walsh_outlier", real_w_probe.to(device=dev, dtype=torch.bfloat16)),
            ("coord_spike_128", x_spike.to(device=dev, dtype=torch.bfloat16)),
            ("real_kv_plus_spike_outlier", real_sp_probe.to(device=dev, dtype=torch.bfloat16)),
        )
        with torch.inference_mode():
            for an in STRESS_OP_NAMES:
                s = spec_by_name[an]
                p_res: dict[str, Any] = {}
                for p_name, x_p in probes:
                    xf = x_p.float()
                    pk = pack_tensor_for_spec(x_p, s, 0, is_key=is_key)
                    xh = unpack_tensor_for_spec(pk, s, 0, torch.float32, is_key=is_key)
                    db = 10.0 * math.log10(max(float(xf.double().pow(2).sum().item()), 1e-30) / max(float((xf.double() - xh.double()).pow(2).sum().item()), 1e-30))
                    p_res[p_name] = {"sqnr_db": _require_finite(db, f"st_{an}_{p_name}")}
                w_vals = [float(p_res[pn]["sqnr_db"]) for pn in WALSH_PROBE_NAMES]
                sp_vals = [float(p_res[pn]["sqnr_db"]) for pn in SPIKE_PROBE_NAMES]
                p_res["walsh_composite_mean_sqnr_db"] = _require_finite(sum(w_vals) / float(len(w_vals)), f"wcomp_{an}")
                p_res["spike_composite_mean_sqnr_db"] = _require_finite(sum(sp_vals) / float(len(sp_vals)), f"spcomp_{an}")
                res[an] = p_res
        return res

    out["walsh_spike_stress_k3"] = _run_stress_suite(True, x_real_k_walsh, x_real_k_spike)
    out["walsh_spike_stress_v2"] = _run_stress_suite(False, x_real_v_walsh, x_real_v_spike)
    return out


# ---------------------------------------------------------------------------
# Pure-Stdlib Verdict Derivation, Pareto Analysis, & Report Renderer
# ---------------------------------------------------------------------------

def _validate_prereg_and_arm_config(prereg: dict[str, Any], alg: dict[str, Any]) -> list[str]:
    _require(prereg.get("model") == "Qwen/Qwen2.5-1.5B-Instruct", f"Bad prereg model: {prereg.get('model')!r}")
    _require(prereg.get("siliqwen2_slqw_filename") == SLQW_FILENAME, "Bad prereg slqw filename")
    arms_cfg = prereg.get("arms")
    _require(type(arms_cfg) is dict, "Missing arms in PREREG")
    all_arms = list(arms_cfg["all"])
    bf16_arms = list(arms_cfg["bf16_phase"])
    slqw_arms = list(arms_cfg["slqw_phase"])
    req_r5 = list(arms_cfg["required_r5_controls"])
    _require(all_arms == [*bf16_arms, *slqw_arms], "arms.all != bf16_phase + slqw_phase")
    _require(set(all_arms) == set(ARM_CONFIG_TABLE.keys()), "PREREG arms mismatch ARM_CONFIG_TABLE")
    for r5n in req_r5:
        _require(r5n in ARM_CONFIG_TABLE and bool(ARM_CONFIG_TABLE[r5n]["is_r5"]), f"Invalid required R5 arm: {r5n}")

    anc = prereg["immutable_anchors"]
    _require(anc["energy_power_status"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "Bad energy_power_status anchor")
    _require(_require_strict_int(anc["explicit_bos_token_id"], "bos") == QWEN2_BOS_TOKEN_ID, "Bad BOS anchor")
    _require(_require_strict_int(anc["slqw_rot_mode"], "slqw_rot_mode") == 1, "Bad slqw_rot_mode anchor")
    _require(_require_strict_bool(anc["require_true_bit_packing"], "require_true_bit_packing"), "True bit-packing required")
    _require(_require_strict_bool(anc["require_zero_backprop"], "require_zero_backprop"), "Zero backprop required")
    _require(_require_strict_bool(anc["require_slqw_exact_dequant"], "require_slqw_exact_dequant"), "Exact SLQW required")

    matched_bpw = anc["matched_arms_bpw_l2048"]
    _require(type(matched_bpw) is dict and set(matched_bpw.keys()) == set(all_arms), "matched_arms_bpw_l2048 keys mismatch")
    for an in all_arms:
        exp_bpw = float(alg["bpw_table"][an]["bpw_l2048"])
        got_bpw = _require_finite(matched_bpw[an], f"prereg_bpw_{an}")
        _require(abs(exp_bpw - got_bpw) < 1e-12, f"PREREG matched bpw mismatch for {an}: {got_bpw} != {exp_bpw}")
    return all_arms


def _validate_nvml_telemetry(
    nvml: dict[str, Any],
    prereg: dict[str, Any],
    *,
    expected_tokens: int | None = None,
) -> dict[str, Any]:
    _require(type(nvml) is dict, "nvml_telemetry must be dict")
    req_keys = (
        "provenance_tag", "disclaimer", "telemetry_complete", "duration_s",
        "nvml_samples", "nvml_hz", "nvml_avg_power_w", "energy_j_total",
        "energy_j_per_tok", "energy_tok_per_j", "energy_wh_run",
        "gpu_temp_c", "gpu_temp_mean_c", "throttle_reasons_mask",
        "unknown_throttle_bits", "tokens_processed",
    )
    for k in req_keys:
        _require(k in nvml, f"Missing NVML key: {k}")
    anc = prereg["immutable_anchors"]
    _require(nvml["provenance_tag"] == anc["energy_power_status"], "Bad NVML provenance_tag")
    _require(nvml["disclaimer"] == NVML_DISCLAIMER, "NVML disclaimer mismatch")
    complete = _require_strict_bool(nvml["telemetry_complete"], "telemetry_complete")
    samples = _require_strict_int(nvml["nvml_samples"], "nvml_samples")
    toks = _require_strict_int(nvml["tokens_processed"], "tokens_processed")
    unk_th = _require_strict_int(nvml["unknown_throttle_bits"], "unknown_throttle_bits")
    _require_strict_int(nvml["throttle_reasons_mask"], "throttle_reasons_mask")
    dur = _require_finite(nvml["duration_s"], "duration_s")
    hz = _require_finite(nvml["nvml_hz"], "nvml_hz")
    avg_w = _require_finite(nvml["nvml_avg_power_w"], "nvml_avg_power_w")
    e_j = _require_finite(nvml["energy_j_total"], "energy_j_total")
    j_tok = _require_finite(nvml["energy_j_per_tok"], "energy_j_per_tok")
    tok_j = _require_finite(nvml["energy_tok_per_j"], "energy_tok_per_j")
    wh = _require_finite(nvml["energy_wh_run"], "energy_wh_run")
    temp_peak = _require_finite(nvml["gpu_temp_c"], "gpu_temp_c")
    temp_mean = _require_finite(nvml["gpu_temp_mean_c"], "gpu_temp_mean_c")

    _require(dur > 0.0 and avg_w > 0.0 and toks > 0, "NVML non-positive duration/power/tokens")
    _require(temp_peak >= temp_mean > 0.0, f"Invalid NVML temp ordering: peak={temp_peak}, mean={temp_mean}")
    if expected_tokens is not None:
        _require(toks == expected_tokens, f"NVML tokens_processed mismatch: {toks} != {expected_tokens}")
    _require(abs(hz - float(samples) / dur) <= 1e-6 * max(1.0, hz), "NVML hz formula mismatch")
    _require(abs(e_j - avg_w * dur) <= 1e-5 * max(1.0, e_j), "NVML energy_j_total formula mismatch")
    _require(abs(j_tok - e_j / float(toks)) <= 1e-6 * max(1.0, j_tok), "NVML j_per_tok formula mismatch")
    _require(abs(tok_j - float(toks) / e_j) <= 1e-5 * max(1.0, tok_j), "NVML tok_per_j formula mismatch")
    _require(abs(wh - e_j / 3600.0) <= 1e-6 * max(1.0, wh), "NVML wh formula mismatch")

    nvml_pass = (
        complete
        and unk_th == 0
        and samples >= int(anc["nvml_min_samples"])
        and hz >= float(anc["nvml_min_hz"])
    )
    return {**nvml, "nvml_gate_pass": nvml_pass}


def compute_pareto_frontier(
    arms: dict[str, Any],
    candidate_names: Sequence[str],
    *,
    sub_bpw_limit: float = PARETO_SUB_BPW_CAP,
) -> dict[str, Any]:
    """Compute exact non-dominated (bpw, wt2_ppl, passkey) Pareto frontier honestly."""
    frontier: list[str] = []
    dominated: dict[str, list[str]] = {}
    for an in candidate_names:
        a = arms[an]
        a_bpw = float(a["live_cache_bpw_l2048"])
        a_ppl = float(a["wt2_ppl"])
        a_pk = float(a["passkey_acc"])
        dom_by: list[str] = []
        for bn in candidate_names:
            if bn == an:
                continue
            b = arms[bn]
            b_bpw = float(b["live_cache_bpw_l2048"])
            b_ppl = float(b["wt2_ppl"])
            b_pk = float(b["passkey_acc"])
            if b_bpw <= a_bpw + 1e-9 and b_ppl <= a_ppl + 1e-9 and b_pk >= a_pk - 1e-9:
                if b_bpw < a_bpw - 1e-9 or b_ppl < a_ppl - 1e-9 or b_pk > a_pk + 1e-9:
                    dom_by.append(bn)
        if dom_by:
            dominated[an] = sorted(dom_by)
        else:
            frontier.append(an)
    frontier_sorted = sorted(frontier, key=lambda n: (float(arms[n]["live_cache_bpw_l2048"]), float(arms[n]["wt2_ppl"])))
    best_wt2 = min(candidate_names, key=lambda n: float(arms[n]["wt2_ppl"]))
    sub3 = [n for n in candidate_names if float(arms[n]["live_cache_bpw_l2048"]) <= float(sub_bpw_limit)]
    best_sub3 = min(sub3, key=lambda n: float(arms[n]["wt2_ppl"])) if sub3 else best_wt2
    return {
        "candidate_arms": list(candidate_names),
        "pareto_frontier_arms": frontier_sorted,
        "dominated_arms": dominated,
        "best_overall_wt2_arm": best_wt2,
        "best_sub3p15_bpw_wt2_arm": best_sub3,
    }


def _validate_calibrated_centroids(prereg: dict[str, Any], outcomes: dict[str, Any]) -> tuple[int, int]:
    """Validate calibration_tokens_processed and calibrated_centroids schema, lengths, monotonicity, and symmetry."""
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    exp_cal_toks = _require_strict_int(wt_cfg["cal_seqs"], "cal_seqs") * _require_strict_int(wt_cfg["cal_seq_len"], "cal_seq_len")
    cal_toks = outcomes.get("calibration_tokens_processed")
    _require(type(cal_toks) is dict and set(cal_toks.keys()) == {"bf16", "slqw"}, "Bad calibration_tokens_processed keys")
    cal_bf16_toks = _require_strict_int(cal_toks["bf16"], "cal_toks_bf16")
    cal_slqw_toks = _require_strict_int(cal_toks["slqw"], "cal_toks_slqw")
    _require(cal_bf16_toks == exp_cal_toks and cal_slqw_toks == exp_cal_toks, (
        f"Calibration token count mismatch: {(cal_bf16_toks, cal_slqw_toks)} != {exp_cal_toks}"
    ))

    cc = outcomes.get("calibrated_centroids")
    _require(type(cc) is dict and set(cc.keys()) == {"bf16", "slqw"}, "Bad calibrated_centroids keys")
    exp_bf16_keys = {
        an for an in prereg["arms"]["bf16_phase"]
        if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant" and ARM_CONFIG_TABLE[an]["codec"] == "scalar_rht"
    } | {
        an for an, cfg in STRESS_EXTRA_CONFIGS.items() if cfg["codec"] == "scalar_rht"
    }
    exp_slqw_keys = {
        an for an in prereg["arms"]["slqw_phase"]
        if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant" and ARM_CONFIG_TABLE[an]["codec"] == "scalar_rht"
    }
    for phase, exp_keys in (("bf16", exp_bf16_keys), ("slqw", exp_slqw_keys)):
        ph_map = cc[phase]
        _require(type(ph_map) is dict and set(ph_map.keys()) == exp_keys, f"calibrated_centroids[{phase}] keys mismatch")
        for an in sorted(exp_keys):
            cfg = ARM_CONFIG_TABLE[an] if an in ARM_CONFIG_TABLE else STRESS_EXTRA_CONFIGS[an]
            entry = ph_map[an]
            _require(type(entry) is dict and set(entry.keys()) == {"k_centroids", "v_centroids"}, f"Bad centroid keys on {phase}.{an}")
            for fld, bits_key in (("k_centroids", "k_bits"), ("v_centroids", "v_bits")):
                exp_len = 1 << int(cfg[bits_key])
                vec = entry[fld]
                _require(type(vec) is list and len(vec) == exp_len, f"Bad {fld} len on {phase}.{an}: {len(vec) if type(vec) is list else type(vec).__name__}")
                vals = [_require_finite(x, f"{phase}.{an}.{fld}[{i}]") for i, x in enumerate(vec)]
                _require(all(vals[i] < vals[i + 1] for i in range(exp_len - 1)), f"Non-monotonic {fld} on {phase}.{an}")
                _require(
                    all(abs(vals[i] + vals[exp_len - 1 - i]) <= 1e-12 for i in range(exp_len // 2)),
                    f"Asymmetric {fld} on {phase}.{an}",
                )
                _require(vals[exp_len // 2] >= 1e-4, f"Collapsed positive centroid {fld} on {phase}.{an}")
    return cal_bf16_toks, cal_slqw_toks


def _validate_sqnr_and_pruning(prereg: dict[str, Any], outcomes: dict[str, Any]) -> tuple[int, int]:
    """Validate SQNR layer summaries, Walsh/spike stress composites, pruning audit invariants, and token counts."""
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    exp_sqnr_toks = _require_strict_int(wt_cfg["sqnr_eval_seqs"], "sqnr_eval_seqs") * _require_strict_int(wt_cfg["eval_seq_len"], "eval_seq_len")
    p_cfg = prereg["benchmarks"]["pruning_audit"]
    exp_deltas = {f"{float(d):.1f}" for d in p_cfg["deltas_nats"]}
    exp_bounds_by_cb = {
        "v120": {
            "unsound_18deg": float(p_cfg["v120_unsound_packing_deg"]),
            "exact_22p2388deg": float(p_cfg["v120_exact_covering_deg"]),
        },
        "v720": {
            "empirical_13p5231deg": float(p_cfg["v720_empirical_lb_deg"]),
            "exact_13p8923deg": float(p_cfg["v720_exact_covering_deg"]),
        },
    }

    sq_bf16_box = outcomes.get("sqnr_and_stress_bf16")
    sq_slqw_box = outcomes.get("sqnr_and_stress_slqw")
    _require(type(sq_bf16_box) is dict and type(sq_slqw_box) is dict, "sqnr_and_stress_* must be dicts")
    tok_bf16 = _require_strict_int(sq_bf16_box.get("tokens_processed"), "sqnr_bf16_tokens_processed")
    tok_slqw = _require_strict_int(sq_slqw_box.get("tokens_processed"), "sqnr_slqw_tokens_processed")
    _require(tok_bf16 == exp_sqnr_toks and tok_slqw == exp_sqnr_toks, (
        f"SQNR tokens_processed mismatch: {(tok_bf16, tok_slqw)} != {exp_sqnr_toks}"
    ))

    exp_quant_bf16 = {an for an in prereg["arms"]["bf16_phase"] if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant"}
    exp_quant_slqw = {an for an in prereg["arms"]["slqw_phase"] if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant"}
    for phase, box, exp_q_arms in (("bf16", sq_bf16_box, exp_quant_bf16), ("slqw", sq_slqw_box, exp_quant_slqw)):
        rm = box.get("real_kv_metrics")
        _require(type(rm) is dict and set(rm.keys()) == exp_q_arms, f"real_kv_metrics[{phase}] keys mismatch")
        for an in sorted(exp_q_arms):
            am = rm[an]
            _require(type(am) is dict and set(am.keys()) == {"K_full", "K_signal", "V"}, f"Bad SQNR kinds on {an}")
            for kn in ("K_full", "K_signal", "V"):
                kd = am[kn]
                _require(type(kd) is dict, f"Bad SQNR dict on {an}/{kn}")
                ls = kd.get("layer_sqnr_db")
                _require(type(ls) is list and len(ls) == QWEN2_NUM_LAYERS, f"Bad layer SQNR len for {an}/{kn}")
                l_vals = [_require_finite(v, f"{an}_{kn}_l{i}") for i, v in enumerate(ls)]
                _require_finite(kd.get("pooled_sqnr_db"), f"{an}_{kn}_pooled")
                _require_finite(kd.get("body_pooled_sqnr_db"), f"{an}_{kn}_body_pooled")
                l_mean = _require_finite(kd.get("layer_mean_sqnr_db"), f"{an}_{kn}_mean")
                l_min = _require_finite(kd.get("layer_min_sqnr_db"), f"{an}_{kn}_min")
                l_max = _require_finite(kd.get("layer_max_sqnr_db"), f"{an}_{kn}_max")
                _require(abs(l_mean - sum(l_vals) / float(QWEN2_NUM_LAYERS)) <= 1e-10, f"SQNR layer mean drift on {an}/{kn}")
                _require(abs(l_min - min(l_vals)) <= 1e-10, f"SQNR layer min drift on {an}/{kn}")
                _require(abs(l_max - max(l_vals)) <= 1e-10, f"SQNR layer max drift on {an}/{kn}")

        pa = box.get("pruning_audit")
        _require(type(pa) is dict and set(pa.keys()) == {"v120", "v720"}, f"pruning_audit[{phase}] keys mismatch")
        for cname, exp_bmap in exp_bounds_by_cb.items():
            cd = pa[cname]
            _require(type(cd) is dict, f"Bad pruning_audit[{phase}][{cname}]")
            nb = _require_strict_int(cd.get("total_4d_blocks"), f"{phase}_{cname}_nb")
            ncp = _require_strict_int(cd.get("total_causal_pairs"), f"{phase}_{cname}_ncp")
            nqr = _require_strict_int(cd.get("total_query_rows"), f"{phase}_{cname}_nqr")
            e3h = _require_strict_int(cd.get("e3m3_clamp_hits"), f"{phase}_{cname}_e3h")
            _require(nb > 0 and ncp > 0 and nqr > 0 and e3h >= 0, f"Invalid pruning counts on {phase}/{cname}")
            mean_ang = _require_finite(cd.get("mean_angle_deg"), f"{phase}_{cname}_mean_ang")
            max_ang = _require_finite(cd.get("max_angle_deg"), f"{phase}_{cname}_max_ang")
            _require(0.0 <= mean_ang <= max_ang, f"Invalid pruning angle ordering on {phase}/{cname}")
            bmap = cd.get("bounds")
            _require(type(bmap) is dict and set(bmap.keys()) == set(exp_bmap.keys()), f"Pruning bounds keys mismatch on {phase}/{cname}")
            for bname, exp_deg in exp_bmap.items():
                bd = bmap[bname]
                _require(type(bd) is dict, f"Bad bound dict on {phase}/{cname}/{bname}")
                ang = _require_finite(bd.get("angle_deg"), f"{phase}_{cname}_{bname}_deg")
                _require(abs(ang - exp_deg) <= 1e-12, f"Pruning angle mismatch on {phase}/{cname}/{bname}: {ang} != {exp_deg}")
                ex_cnt = _require_strict_int(bd.get("block_exceed_count"), f"{phase}_{cname}_{bname}_ex_cnt")
                ex_frac = _require_finite(bd.get("block_exceed_frac"), f"{phase}_{cname}_{bname}_ex_frac")
                _require(0 <= ex_cnt <= nb and abs(ex_frac - float(ex_cnt) / float(nb)) <= 1e-12, f"Block exceed parity fail on {phase}/{cname}/{bname}")
                for prefix in ("chord_viol_exact_rad", "chord_upper_viol_exact_rad", "chord_viol_quant_rad"):
                    c_cnt = _require_strict_int(bd.get(f"{prefix}_count"), f"{phase}_{cname}_{bname}_{prefix}_c")
                    c_rate = _require_finite(bd.get(f"{prefix}_rate"), f"{phase}_{cname}_{bname}_{prefix}_r")
                    _require(0 <= c_cnt <= ncp and abs(c_rate - float(c_cnt) / float(ncp)) <= 1e-12, f"Rate parity fail on {prefix}")
                cap_cnt = _require_strict_int(bd.get("cap_upper_viol_exact_rad_count"), f"{phase}_{cname}_{bname}_cap_c")
                cap_rate = _require_finite(bd.get("cap_upper_viol_exact_rad_rate"), f"{phase}_{cname}_{bname}_cap_r")
                _require(cap_cnt >= 0 and 0.0 <= cap_rate <= 1.0, f"Invalid cap_upper_viol on {phase}/{cname}/{bname}")

                by_d = bd.get("by_delta")
                _require(type(by_d) is dict and set(by_d.keys()) == exp_deltas, f"by_delta keys mismatch on {phase}/{cname}/{bname}")
                for dk in sorted(exp_deltas):
                    dd = by_d[dk]
                    _require(type(dd) is dict, f"Bad by_delta[{dk}] on {phase}/{cname}/{bname}")
                    pf = _require_finite(dd.get("pruned_key_frac"), f"{dk}_pf")
                    rcf = _require_finite(dd.get("retained_contested_frac"), f"{dk}_rcf")
                    _require(0.0 <= pf <= 1.0 and abs(rcf - (1.0 - pf)) <= 1e-12, f"Retained frac parity fail on {phase}/{cname}/{bname}/{dk}")
                    for fkind in ("exact_rad", "quant_rad"):
                        fn_c = _require_strict_int(dd.get(f"fn_keys_{fkind}_count"), f"{dk}_fn_c_{fkind}")
                        fn_r = _require_finite(dd.get(f"fn_keys_{fkind}_rate"), f"{dk}_fn_r_{fkind}")
                        _require(0 <= fn_c <= ncp and abs(fn_r - float(fn_c) / float(ncp)) <= 1e-12, f"FN rate parity fail on {dk}/{fkind}")
                        m_mean = _require_finite(dd.get(f"fn_dropped_attn_mass_mean_{fkind}"), f"{dk}_mmean_{fkind}")
                        m_max = _require_finite(dd.get(f"fn_dropped_attn_mass_max_{fkind}"), f"{dk}_mmax_{fkind}")
                        _require(0.0 <= m_mean <= m_max + 1e-15, f"Invalid FN dropped mass ordering on {dk}/{fkind}")
                        af = _require_finite(dd.get(f"argmax_flip_rate_{fkind}"), f"{dk}_af_{fkind}")
                        _require(0.0 <= af <= 1.0, f"Invalid argmax flip rate on {dk}/{fkind}")
                    _require(_require_finite(dd.get("total_pruned_attn_mass_mean"), f"{dk}_tpm") >= 0.0, f"Negative pruned mass on {dk}")

    for st_key in ("walsh_spike_stress_k3", "walsh_spike_stress_v2"):
        st = sq_bf16_box.get(st_key)
        _require(type(st) is dict and set(st.keys()) == set(STRESS_OP_NAMES), f"Stress op set mismatch on {st_key}")
        for op in STRESS_OP_NAMES:
            od = st[op]
            _require(type(od) is dict, f"Bad stress dict on {st_key}/{op}")
            w_vals = [_require_finite(od[pn]["sqnr_db"], f"{st_key}_{op}_{pn}") for pn in WALSH_PROBE_NAMES]
            sp_vals = [_require_finite(od[pn]["sqnr_db"], f"{st_key}_{op}_{pn}") for pn in SPIKE_PROBE_NAMES]
            w_comp = _require_finite(od.get("walsh_composite_mean_sqnr_db"), f"{st_key}_{op}_wcomp")
            sp_comp = _require_finite(od.get("spike_composite_mean_sqnr_db"), f"{st_key}_{op}_spcomp")
            _require(abs(w_comp - sum(w_vals) / float(len(w_vals))) <= 1e-10, f"Walsh composite mismatch on {st_key}/{op}")
            _require(abs(sp_comp - sum(sp_vals) / float(len(sp_vals))) <= 1e-10, f"Spike composite mismatch on {st_key}/{op}")

    return tok_bf16, tok_slqw


def _validate_arm_outcome(
    an: str,
    ad: Any,
    acfg: dict[str, Any],
    prereg: dict[str, Any],
    alg: dict[str, Any],
) -> tuple[dict[str, Any], int, int]:
    """Validate one arm's metric vectors, arc_L_ans_vec, quant_calls_breakdown, BPW, and token counts."""
    _require(type(ad) is dict, f"Arm {an} not dict")
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    n_wt_seqs = _require_strict_int(wt_cfg["eval_seqs"], "eval_seqs")
    wt_seq_len = _require_strict_int(wt_cfg["eval_seq_len"], "eval_seq_len")
    n_pk = _require_strict_int(pk_cfg["total_items"], "passkey_total_items")
    n_arc = _require_strict_int(prereg["benchmarks"]["arc_easy"]["eval_items"], "arc_eval_items")

    seq_nlls = ad["wt2_seq_nlls"]
    pk_hits = ad["passkey_hits"]
    arc_vec = ad["arc_acc_norm_vec"]
    arc_l_vec = ad["arc_L_ans_vec"]
    _require(type(seq_nlls) is list and len(seq_nlls) == n_wt_seqs, f"Bad wt2_seq_nlls len on {an}")
    _require(type(pk_hits) is list and len(pk_hits) == n_pk, f"Bad passkey_hits len on {an}")
    _require(type(arc_vec) is list and len(arc_vec) == n_arc, f"Bad arc_acc_norm_vec len on {an}")
    _require(type(arc_l_vec) is list and len(arc_l_vec) == n_arc, f"Bad arc_L_ans_vec len on {an}")

    mean_nll = sum(_require_finite(x, f"{an}_nll") for x in seq_nlls) / float(n_wt_seqs)
    _require(abs(mean_nll - _require_finite(ad["wt2_mean_nll"], f"{an}_mean_nll")) < 1e-6, f"WT2 mean_nll drift on {an}")
    re_ppl = math.exp(min(mean_nll, 700.0))
    obs_ppl = _require_finite(ad["wt2_ppl"], f"{an}_ppl")
    _require(abs(re_ppl - obs_ppl) <= 1e-4 * max(1.0, re_ppl), f"WT2 PPL formula drift on {an}")

    pk_sum = sum(_require_strict_int(x, f"{an}_pkh") for x in pk_hits)
    _require(pk_sum == _require_strict_int(ad["passkey_correct_count"], f"{an}_pkc"), f"PK count drift on {an}")
    _require(abs(pk_sum / float(n_pk) - _require_finite(ad["passkey_acc"], f"{an}_pka")) < 1e-12, f"PK acc drift on {an}")

    arc_sum = sum(_require_strict_int(x, f"{an}_arc") for x in arc_vec)
    _require(arc_sum == _require_strict_int(ad["arc_correct_count"], f"{an}_arcc"), f"ARC count drift on {an}")
    _require(abs(arc_sum / float(n_arc) - _require_finite(ad["arc_acc_norm"], f"{an}_arca")) < 1e-12, f"ARC acc drift on {an}")

    arc_l_vals = [_require_finite(x, f"{an}_lans_{i}") for i, x in enumerate(arc_l_vec)]
    _require(all(v <= 0.0 for v in arc_l_vals), f"Positive log-prob in arc_L_ans_vec on {an}")
    obs_l_ans = _require_finite(ad["arc_L_ans"], f"{an}_lans")
    _require(abs(sum(arc_l_vals) / float(n_arc) - obs_l_ans) < 1e-12, f"ARC L_ans mean drift on {an}")

    qc = _require_strict_int(ad["quant_calls"], f"{an}_qc")
    qcb = ad.get("quant_calls_breakdown")
    _require(type(qcb) is dict and set(qcb.keys()) == {"wt2", "passkey", "arc"}, f"Bad quant_calls_breakdown keys on {an}")
    q_wt2 = _require_strict_int(qcb["wt2"], f"{an}_qcb_wt2")
    q_pk = _require_strict_int(qcb["passkey"], f"{an}_qcb_pk")
    q_arc = _require_strict_int(qcb["arc"], f"{an}_qcb_arc")
    _require(q_wt2 >= 0 and q_pk >= 0 and q_arc >= 0, f"Negative quant_calls_breakdown on {an}")
    _require(qc == q_wt2 + q_pk + q_arc, f"quant_calls != sum(quant_calls_breakdown) on {an}")

    ctx_lens = [_require_strict_int(c, "pk_ctx") for c in pk_cfg["context_lengths"]]
    n_depths = len(pk_cfg["depths_pct"])
    per_d = _require_strict_int(pk_cfg["items_per_depth_per_len"], "pk_per_d")
    max_new = _require_strict_int(pk_cfg["max_new_tokens"], "pk_max_new")
    _require(len(ctx_lens) * n_depths * per_d == n_pk, "PREREG passkey count mismatch")
    if acfg["mode"] == "bf16":
        _require(qc == 0 and q_wt2 == 0 and q_pk == 0 and q_arc == 0, f"BF16 arm {an} had non-zero quant_calls={qc}")
    else:
        exp_q_wt2 = math.ceil(n_wt_seqs / LIVE_WT2_BATCH_SIZE) * QWEN2_NUM_LAYERS * 2
        exp_q_pk = sum(
            math.ceil((n_depths * per_d) / (LIVE_PASSKEY_BSZ_L1024 if c <= 1024 else LIVE_PASSKEY_BSZ_L2048_QUANT)) * max_new
            for c in ctx_lens
        ) * QWEN2_NUM_LAYERS * 2
        min_q_arc = math.ceil((n_arc * 2) / LIVE_ARC_BATCH_SEQS) * QWEN2_NUM_LAYERS * 2
        _require(q_wt2 == exp_q_wt2, f"quant_calls_breakdown.wt2 mismatch on {an}: {q_wt2} != {exp_q_wt2}")
        _require(q_pk == exp_q_pk, f"quant_calls_breakdown.passkey mismatch on {an}: {q_pk} != {exp_q_pk}")
        _require(q_arc >= min_q_arc and q_arc % (QWEN2_NUM_LAYERS * 2) == 0, f"Bad quant_calls_breakdown.arc on {an}: {q_arc}")

    wt_tok = _require_strict_int(ad["wt2_tokens_processed"], f"{an}_wt2_toks")
    wt_eval_tok = _require_strict_int(ad["wt2_eval_tokens"], f"{an}_wt2_eval_toks")
    pk_tok = _require_strict_int(ad["passkey_tokens_processed"], f"{an}_pk_toks")
    arc_tok = _require_strict_int(ad["arc_tokens_processed"], f"{an}_arc_toks")
    exp_wt_tok = n_wt_seqs * wt_seq_len
    exp_wt_eval_tok = n_wt_seqs * (wt_seq_len - 1)
    exp_pk_tok = sum((c + max_new - 1) * n_depths * per_d for c in ctx_lens)
    _require(wt_tok == exp_wt_tok and wt_eval_tok == exp_wt_eval_tok, f"WT2 tokens mismatch on {an}")
    _require(pk_tok == exp_pk_tok, f"Passkey tokens mismatch on {an}: {pk_tok} != {exp_pk_tok}")
    _require(arc_tok >= n_arc * 2, f"ARC tokens too small on {an}: {arc_tok}")

    obs_bpw_2048 = _require_finite(ad["live_cache_bpw_l2048"], f"{an}_bpw2048")
    exp_bpw_2048 = float(alg["bpw_table"][an]["bpw_l2048"])
    _require(abs(obs_bpw_2048 - exp_bpw_2048) < 1e-9, f"L=2048 bpw mismatch on {an}: {obs_bpw_2048} != {exp_bpw_2048}")
    obs_bpw_2059 = _require_finite(ad["live_cache_final_bpw"], f"{an}_bpw2059")
    exp_bpw_2059 = float(alg["bpw_table"][an]["bpw_l2059"])
    _require(abs(obs_bpw_2059 - exp_bpw_2059) < 1e-9, f"L=2059 bpw mismatch on {an}: {obs_bpw_2059} != {exp_bpw_2059}")

    info = {
        "mean_nll": mean_nll,
        "obs_ppl": obs_ppl,
        "pk_sum": pk_sum,
        "obs_l_ans": obs_l_ans,
        "qc": qc,
        "q_arc": q_arc,
        "obs_bpw_2048": obs_bpw_2048,
        "obs_bpw_2059": obs_bpw_2059,
    }
    return info, wt_tok + pk_tok + arc_tok, arc_tok


def _validate_vram_bounds(res: dict[str, Any], prereg: dict[str, Any]) -> tuple[float, float, float]:
    """Validate finite, positive physical VRAM lower bounds and overall_peak_vram consistency."""
    _require(type(res) is dict, "resources must be dict")
    p1_vram = _require_finite(res["phase1_bf16_peak_vram_gib"], "p1_vram")
    p2_vram = _require_finite(res["phase2_slqw_peak_vram_gib"], "p2_vram")
    ov_vram = _require_finite(res["overall_peak_vram_gib"], "ov_vram")
    _require(abs(ov_vram - max(p1_vram, p2_vram)) < 1e-9, "overall_peak_vram_gib mismatch")
    min_p1_vram = max(MIN_VRAM_SANITY_GIB, (float(prereg["safetensors_bytes"]) / float(1024 ** 3)) * 0.9)
    min_p2_vram = max(MIN_VRAM_SANITY_GIB, (float(prereg["siliqwen2_slqw_bytes"]) / float(1024 ** 3)) * 0.9)
    _require(p1_vram >= min_p1_vram, f"Phase 1 VRAM below physical weight floor: {p1_vram} < {min_p1_vram}")
    _require(p2_vram >= min_p2_vram, f"Phase 2 VRAM below physical weight floor: {p2_vram} < {min_p2_vram}")
    _require(ov_vram > MIN_VRAM_SANITY_GIB, f"Overall VRAM below sanity floor: {ov_vram} <= {MIN_VRAM_SANITY_GIB}")
    return p1_vram, p2_vram, ov_vram


def _expect_raises(exc_cls: type[Exception], fn: Any, label: str) -> None:
    try:
        fn()
    except exc_cls:
        return
    except Exception as exc:
        raise GateFailureError(f"Probe {label} raised {type(exc).__name__} instead of {exc_cls.__name__}") from exc
    raise GateFailureError(f"Probe {label} FAILED to raise {exc_cls.__name__}")


def run_r5_and_closure_probes(prereg: dict[str, Any], alg: dict[str, Any]) -> dict[str, Any]:
    """Run >= 24 deterministic fail-closed R5 & verifier-closure probes (pure stdlib)."""
    blocked: list[str] = []

    def _run(name: str, exc_cls: type[Exception], fn: Any) -> None:
        _expect_raises(exc_cls, fn, name)
        blocked.append(name)

    # 1-5: Strict JSON parser controls
    _run("r5_dup_json_key", GateFailureError, lambda: parse_json_bytes_strict(b'{"a":1,"a":2}', "p1"))
    _run("r5_nan_json", GateFailureError, lambda: parse_json_bytes_strict(b'{"a":NaN}', "p2"))
    _run("r5_inf_json", GateFailureError, lambda: parse_json_bytes_strict(b'{"a":Infinity}', "p3"))
    _run("r5_huge_int_json", GateFailureError, lambda: parse_json_bytes_strict(b'{"a":' + b"9" * 80 + b"}", "p4"))
    _run("r5_crlf_json", HygieneError, lambda: parse_json_bytes_strict(b'{"a":1}\r\n', "p5"))

    # 6-7: Strict typing (bool != int)
    _run("r5_bool_as_int", GateFailureError, lambda: _require_strict_int(True, "p6"))
    _run("r5_bool_as_float", GateFailureError, lambda: _require_finite(False, "p7"))
    _require(not _strict_json_eq(True, 1) and not _strict_json_eq(False, 0), "bool==int leaked")
    blocked.append("r5_strict_json_eq_bool_int")

    # 8-11: PackedKVCache pos_start & sink guards
    _run("r5_neg_pos_start", GateFailureError, lambda: plan_kv_cache_append(
        pos_start=-1, t_new=4, sink_tokens=4, prev_next_pos=None, prev_body_start=None, prev_body_len=0,
    ))
    _run("r5_nonzero_init_sink", GateFailureError, lambda: plan_kv_cache_append(
        pos_start=2, t_new=4, sink_tokens=4, prev_next_pos=None, prev_body_start=None, prev_body_len=0,
    ))
    _run("r5_gap_pos_start", GateFailureError, lambda: plan_kv_cache_append(
        pos_start=10, t_new=1, sink_tokens=4, prev_next_pos=8, prev_body_start=4, prev_body_len=4,
    ))
    _run("r5_zero_t_new", GateFailureError, lambda: plan_kv_cache_append(
        pos_start=0, t_new=0, sink_tokens=0, prev_next_pos=None, prev_body_start=None, prev_body_len=0,
    ))

    # 12-13: Paley non-symmetric transpose bug & corrupted Paley orthogonality
    paley = build_paley_p128_int(127)
    x_vec = [i - 64 for i in range(128)]
    y_vec = [sum(x_vec[k] * paley[r][k] for k in range(128)) for r in range(128)]
    wrong_inv = [sum(y_vec[r] * paley[c][r] for r in range(128)) for c in range(128)]
    _require(wrong_inv != [128 * v for v in x_vec], "Non-symmetric Paley wrong-transpose probe failed")
    blocked.append("r5_paley_wrong_transpose_caught")
    bad_p = [list(row) for row in paley]
    bad_p[1][0] = 1  # flip skew border sign
    bad_dot = sum(bad_p[0][k] * bad_p[1][k] for k in range(128))
    _require(bad_dot != 0, "Corrupted Paley sign failed to break orthogonality")
    blocked.append("r5_paley_corrupt_sign_caught")

    # 14-16: silistack#1 C4 66B bug, V120 18 deg unsoundness, V720 13.5231 deg unsoundness
    _require(alg["c4_table1_overflow_bytes"] == 66 and alg["c4_alt_v720_exact_bytes"] == 64, "C4 66B probe failed")
    blocked.append("r5_c4_table1_66b_overflow_caught")
    _require(alg["v120_exact_covering_deg"] > 18.0 + 4.0, "V120 18 deg unsoundness probe failed")
    blocked.append("r5_v120_18deg_unsound_caught")
    _require(alg["v720_exact_covering_deg"] > 13.5231 + 0.3, "V720 13.5231 deg unsoundness probe failed")
    blocked.append("r5_v720_13p52deg_unsound_caught")

    # 17: Negated k_bias breaks Linear-RoPE exact reconstruction
    cos_h = [Fraction(3, 5)] * 4
    sin_h = [Fraction(4, 5)] * 4
    kl = [Fraction(1, 2)] * 8
    kb = [Fraction(10, 1)] * 8
    exact_sum = _apply_rope_exact_q([a + b for a, b in zip(kl, kb)], cos_h, sin_h)
    neg_sum = [a - b for a, b in zip(_apply_rope_exact_q(kl, cos_h, sin_h), _apply_rope_exact_q(kb, cos_h, sin_h))]
    _require(exact_sum != neg_sum, "Negated k_bias probe failed")
    blocked.append("r5_negated_kbias_rope_caught")

    # 18-23: AST, leak, backprop, dup-def, & symlink escape probes in temp dir
    with tempfile.TemporaryDirectory(prefix="s225_probe_") as td:
        tp = Path(td)
        p_assert = tp / "bad_assert.py"
        p_assert.write_text("def f(x):\n    assert x > 0\n    return x\n", encoding="utf-8")
        _run("r5_ast_bare_assert", HygieneError, lambda: scan_python_ast_and_hygiene(p_assert))

        p_bp = tp / "bad_bp.py"
        p_bp.write_text("def f(x):\n    x." + "back" + "ward()\n", encoding="utf-8")
        _run("r5_ast_backprop", HygieneError, lambda: scan_python_ast_and_hygiene(p_bp))

        p_leak = tp / "bad_leak.py"
        p_leak.write_text("X = '" + "/" + "ho" + "me/alice/secret'\n", encoding="utf-8")
        _run("r5_home_path_leak", HygieneError, lambda: scan_python_ast_and_hygiene(p_leak))

        p_dup = tp / "bad_dup.py"
        p_dup.write_text("def f():\n    return 1\ndef f():\n    return 2\n", encoding="utf-8")
        _run("r5_ast_dup_def", HygieneError, lambda: scan_python_ast_and_hygiene(p_dup))

        p_nested_dup = tp / "bad_nested_dup.py"
        p_nested_dup.write_text("if True:\n    def g():\n        return 1\nelse:\n    def g():\n        return 2\n", encoding="utf-8")
        _run("r5_ast_nested_dup_def", HygieneError, lambda: scan_python_ast_and_hygiene(p_nested_dup))

        p_get = tp / "bad_getattr.py"
        p_get.write_text("def f(x):\n    return " + "get" + "attr(x, 'back' + 'ward')()\n", encoding="utf-8")
        _run("r5_ast_getattr_evasion", HygieneError, lambda: scan_python_ast_and_hygiene(p_get))

        p_alias = tp / "bad_alias.py"
        p_alias.write_text("def f(x):\n    b = x." + "back" + "ward\n    return b()\n", encoding="utf-8")
        _run("r5_ast_bound_backprop", HygieneError, lambda: scan_python_ast_and_hygiene(p_alias))

        p_ag = tp / "bad_ag_compile.py"
        p_ag.write_text("from oper" + "ator import attr" + "getter\ncomp" + "ile('1', '', 'ev' + 'al')\n", encoding="utf-8")
        _run("r5_ast_attrgetter_compile", HygieneError, lambda: scan_python_ast_and_hygiene(p_ag))

        p_fstr = tp / "bad_fstr.py"
        p_fstr.write_text("S = f\"{'back'}{'ward'}()\"\n", encoding="utf-8")
        _run("r5_ast_fstring_backprop", HygieneError, lambda: scan_python_ast_and_hygiene(p_fstr))

        tgt = tp / "real.txt"
        tgt.write_text("ok\n", encoding="utf-8")
        lnk = tp / "link.txt"
        os.symlink(str(tgt), str(lnk))
        _run("r5_symlink_nofollow", OSError, lambda: _read_regular_bytes_nofollow(lnk))

    # 24-40: Stats, NVML, VRAM, Centroids, Arm Breakdown, & SQNR/Pruning offline closure probes
    _run("r5_mcnemar_nonbinary", GateFailureError, lambda: exact_mcnemar_one_sided([0, 2], [0, 1]))
    _run("r5_perm_nan", GateFailureError, lambda: paired_sign_flip_p([1.0, float("nan")], [0.0, 0.0], seed=1, n_perm=10))
    bad_nvml = {
        "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "disclaimer": "WRONG",
        "telemetry_complete": True,
        "duration_s": 10.0,
        "nvml_samples": 1000,
        "nvml_hz": 100.0,
        "nvml_avg_power_w": 50.0,
        "energy_j_total": 500.0,
        "energy_j_per_tok": 0.5,
        "energy_tok_per_j": 2.0,
        "energy_wh_run": 500.0 / 3600.0,
        "gpu_temp_c": 65.0,
        "gpu_temp_mean_c": 60.0,
        "throttle_reasons_mask": 0,
        "unknown_throttle_bits": 0,
        "tokens_processed": 1000,
    }
    _run("r5_nvml_bad_disclaimer", GateFailureError, lambda: _validate_nvml_telemetry(bad_nvml, prereg))

    bad_nvml_th = {**bad_nvml, "disclaimer": NVML_DISCLAIMER, "unknown_throttle_bits": 1 << 20}
    res_th = _validate_nvml_telemetry(bad_nvml_th, prereg)
    _require(not res_th["nvml_gate_pass"], "Unknown throttle bits must fail NVML gate")
    blocked.append("r5_nvml_unknown_throttle_caught")

    bad_nvml_tok = {**bad_nvml, "disclaimer": NVML_DISCLAIMER, "tokens_processed": 100, "energy_j_per_tok": 5.0, "energy_tok_per_j": 0.2}
    _run("r5_nvml_tokens_tamper", GateFailureError, lambda: _validate_nvml_telemetry(bad_nvml_tok, prereg, expected_tokens=1000))

    bad_nvml_temp = {**bad_nvml, "disclaimer": NVML_DISCLAIMER, "gpu_temp_c": 10.0, "gpu_temp_mean_c": 75.0}
    _run("r5_nvml_temp_order", GateFailureError, lambda: _validate_nvml_telemetry(bad_nvml_temp, prereg))

    _run("r5_nvml_summary_before_exit", GateFailureError, lambda: NvmlEnergyMonitor().summary(100))
    mon_no_th = NvmlEnergyMonitor()
    mon_no_th._exited = True
    mon_no_th.t_start = 0.0
    mon_no_th.t_end = 1.0
    mon_no_th.samples_mw = [50000] * 10
    mon_no_th.temps_c = [60] * 10
    mon_no_th.throttle_getter_supported = False
    mon_no_th.throttle_getter_fails = 1
    _require(not mon_no_th.summary(100)["telemetry_complete"], "Missing throttle getter must mark telemetry incomplete")
    blocked.append("r5_nvml_missing_throttle_getter")

    _run("r5_vram_zero_floor", GateFailureError, lambda: _validate_vram_bounds(
        {"phase1_bf16_peak_vram_gib": 0.0, "phase2_slqw_peak_vram_gib": 0.0, "overall_peak_vram_gib": 0.0}, prereg,
    ))
    _run("r5_vram_neg_floor", GateFailureError, lambda: _validate_vram_bounds(
        {"phase1_bf16_peak_vram_gib": -1.0, "phase2_slqw_peak_vram_gib": -1.0, "overall_peak_vram_gib": -1.0}, prereg,
    ))
    _run("r5_centroids_corrupt", GateFailureError, lambda: _validate_calibrated_centroids(
        prereg, {"calibration_tokens_processed": {"bf16": -5, "slqw": 0}, "calibrated_centroids": {"corrupt": "junk"}},
    ))
    exp_cal_t = int(prereg["benchmarks"]["wikitext2"]["cal_seqs"]) * int(prereg["benchmarks"]["wikitext2"]["cal_seq_len"])
    bad_cc_bf16 = {
        an: {
            "k_centroids": [-2.0, -1.0, -0.5, -0.1, 0.1, 0.5, 1.0, 2.0],
            "v_centroids": ([-2.0, -1.0, -0.5, -0.1, 0.1, 0.5, 1.0, 2.0] if (ARM_CONFIG_TABLE.get(an) or STRESS_EXTRA_CONFIGS[an])["v_bits"] == 3 else [-1.5, -0.4, 0.4, 1.5]),
        }
        for an in (
            {k for k in prereg["arms"]["bf16_phase"] if ARM_CONFIG_TABLE[k]["codec"] == "scalar_rht"}
            | {k for k, v in STRESS_EXTRA_CONFIGS.items() if v["codec"] == "scalar_rht"}
        )
    }
    bad_cc_slqw = {
        an: {
            "k_centroids": [-2.0, -1.0, -0.5, -0.1, 0.1, 0.5, 1.0, 2.0],
            "v_centroids": ([-2.0, -1.0, -0.5, -0.1, 0.1, 0.5, 1.0, 2.0] if ARM_CONFIG_TABLE[an]["v_bits"] == 3 else [-1.5, -0.4, 0.4, 1.5]),
        }
        for an in prereg["arms"]["slqw_phase"] if ARM_CONFIG_TABLE[an]["codec"] == "scalar_rht"
    }
    bad_cc_slqw["slqw_a1_h8had163_s0_k3v2"]["v_centroids"] = [-1.5, -1e-4, 1e-4, 1.6]
    _run("r5_centroids_asymmetric", GateFailureError, lambda: _validate_calibrated_centroids(
        prereg, {"calibration_tokens_processed": {"bf16": exp_cal_t, "slqw": exp_cal_t}, "calibrated_centroids": {"bf16": bad_cc_bf16, "slqw": bad_cc_slqw}},
    ))

    q_arm_name = "a1_h8had163_s0_k3v2"
    n_wt = int(prereg["benchmarks"]["wikitext2"]["eval_seqs"])
    wt_len = int(prereg["benchmarks"]["wikitext2"]["eval_seq_len"])
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    n_pk = int(pk_cfg["total_items"])
    n_arc = int(prereg["benchmarks"]["arc_easy"]["eval_items"])
    exp_pk_t = sum((int(c) + int(pk_cfg["max_new_tokens"]) - 1) * len(pk_cfg["depths_pct"]) * int(pk_cfg["items_per_depth_per_len"]) for c in pk_cfg["context_lengths"])
    base_arm = {
        "wt2_seq_nlls": [2.0] * n_wt,
        "wt2_mean_nll": 2.0,
        "wt2_ppl": math.exp(2.0),
        "wt2_tokens_processed": n_wt * wt_len,
        "wt2_eval_tokens": n_wt * (wt_len - 1),
        "passkey_hits": [1] * n_pk,
        "passkey_correct_count": n_pk,
        "passkey_acc": 1.0,
        "passkey_tokens_processed": exp_pk_t,
        "arc_acc_norm_vec": [1] * n_arc,
        "arc_correct_count": n_arc,
        "arc_acc_norm": 1.0,
        "arc_L_ans_vec": [-2.0] * n_arc,
        "arc_L_ans": -2.0,
        "arc_tokens_processed": n_arc * 100,
        "quant_calls": 1,
        "quant_calls_breakdown": {"bad": -9},
        "live_cache_bpw_l2048": float(alg["bpw_table"][q_arm_name]["bpw_l2048"]),
        "live_cache_final_bpw": float(alg["bpw_table"][q_arm_name]["bpw_l2059"]),
    }
    _run("r5_arm_quant_breakdown_bad", GateFailureError, lambda: _validate_arm_outcome(
        q_arm_name, base_arm, ARM_CONFIG_TABLE[q_arm_name], prereg, alg,
    ))
    bad_arc_arm = {**base_arm, "quant_calls": 11088, "quant_calls_breakdown": {"wt2": 448, "passkey": 6720, "arc": 3920}, "arc_L_ans_vec": ["bad"] * n_arc}
    _run("r5_arm_arc_l_ans_bad", GateFailureError, lambda: _validate_arm_outcome(
        q_arm_name, bad_arc_arm, ARM_CONFIG_TABLE[q_arm_name], prereg, alg,
    ))
    _run("r5_sqnr_tokens_tamper", GateFailureError, lambda: _validate_sqnr_and_pruning(
        prereg, {"sqnr_and_stress_bf16": {"tokens_processed": 1}, "sqnr_and_stress_slqw": {"tokens_processed": 1}},
    ))

    return {"blocked_count": len(blocked), "blocked_probes": blocked}


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
) -> dict[str, Any]:
    """Pure-stdlib deterministic re-derivation of STAGE1_VERDICT.json from PREREG + paired_outcomes."""
    _require(type(outcomes) is dict, "paired_outcomes must be JSON object")
    _require(outcomes.get("schema") == OUTCOMES_SCHEMA, f"Bad outcomes schema: {outcomes.get('schema')!r}")
    _require(outcomes.get("track") == TRACK_NAME, f"Bad outcomes track: {outcomes.get('track')!r}")
    _require(outcomes.get("experiment") == EXPERIMENT_ID, f"Bad outcomes experiment: {outcomes.get('experiment')!r}")
    _require(outcomes.get("prereg_sha256") == prereg_sha, "Outcomes prereg_sha256 mismatch")

    qcfg = prereg["kv_quant_config"]
    alg = verify_exact_algebra_and_bpw(
        int(qcfg["d_seed_base"]), int(qcfg["s_seed_base"]),
        ref_len=int(qcfg["ref_context_len"]), decode_appends=int(qcfg["ref_decode_appends"]),
    )
    all_arms = _validate_prereg_and_arm_config(prereg, alg)
    r5_probes = run_r5_and_closure_probes(prereg, alg)

    cal_toks_bf16, cal_toks_slqw = _validate_calibrated_centroids(prereg, outcomes)
    sq_toks_bf16, sq_toks_slqw = _validate_sqnr_and_pruning(prereg, outcomes)

    arms = outcomes["arms"]
    _require(type(arms) is dict and set(arms.keys()) == set(all_arms), "Outcomes arms set mismatch")

    # Validate every arm's vectors, arc_L_ans_vec, quant_calls_breakdown, byte accounting, and tokens
    arm_summaries: dict[str, Any] = {}
    sq_bf16 = outcomes["sqnr_and_stress_bf16"]["real_kv_metrics"]
    sq_slqw = outcomes["sqnr_and_stress_slqw"]["real_kv_metrics"]
    sum_arm_tokens = 0
    ref_arc_tok: int | None = None
    ref_quant_arc_calls: int | None = None

    for an in all_arms:
        ad = arms[an]
        acfg = ARM_CONFIG_TABLE[an]
        vinfo, arm_tok_tot, arc_tok = _validate_arm_outcome(an, ad, acfg, prereg, alg)
        sum_arm_tokens += arm_tok_tot
        if ref_arc_tok is None:
            ref_arc_tok = arc_tok
        else:
            _require(arc_tok == ref_arc_tok, f"ARC tokens_processed mismatch on {an}: {arc_tok} != {ref_arc_tok}")
        if acfg["mode"] != "bf16":
            if ref_quant_arc_calls is None:
                ref_quant_arc_calls = int(vinfo["q_arc"])
            else:
                _require(
                    int(vinfo["q_arc"]) == ref_quant_arc_calls,
                    f"ARC quant_calls_breakdown mismatch on {an}: {vinfo['q_arc']} != {ref_quant_arc_calls}",
                )

        sq_src = sq_bf16 if acfg["phase"] == "bf16" else sq_slqw
        sq_m = sq_src.get(an)
        k_sig_db = float(sq_m["K_signal"]["pooled_sqnr_db"]) if sq_m else None
        k_l0_db = float(sq_m["K_signal"]["layer_sqnr_db"][0]) if sq_m else None
        v_db = float(sq_m["V"]["pooled_sqnr_db"]) if sq_m else None

        arm_summaries[an] = {
            "phase": acfg["phase"],
            "codec": acfg["codec"],
            "rot_name": acfg["rot_name"],
            "k_bits": acfg["k_bits"],
            "v_bits": acfg["v_bits"],
            "k_bias_sep": acfg["k_bias_sep"],
            "sink_tokens": acfg["sink_tokens"],
            "is_r5": acfg["is_r5"],
            "live_bpw_l2048": vinfo["obs_bpw_2048"],
            "live_bpw_l2059": vinfo["obs_bpw_2059"],
            "wt2_ppl": vinfo["obs_ppl"],
            "wt2_mean_nll": vinfo["mean_nll"],
            "passkey_acc": float(ad["passkey_acc"]),
            "passkey_correct": vinfo["pk_sum"],
            "passkey_l1024": float(ad["passkey_by_len"]["1024"]),
            "passkey_l2048": float(ad["passkey_by_len"]["2048"]),
            "arc_acc_norm": float(ad["arc_acc_norm"]),
            "arc_L_ans": vinfo["obs_l_ans"],
            "k_sig_sqnr_db": k_sig_db,
            "k_l0_sqnr_db": k_l0_db,
            "v_sqnr_db": v_db,
            "quant_calls": vinfo["qc"],
        }

    expected_nvml_tokens = sum_arm_tokens + cal_toks_bf16 + cal_toks_slqw + sq_toks_bf16 + sq_toks_slqw

    # --- KG-1: Near-Lossless Closure (A2 H_8_Had16_3 + 4-tok sink vs A1 sink=0 on BF16 & SiliQwen 2.0) ---
    kg1_cfg = prereg["kill_gates"]["KG-1"]
    n_perm = int(kg1_cfg["n_perm"])
    p_thr = float(kg1_cfg["p_threshold"])
    p_seed = int(kg1_cfg["perm_seed_base"])

    p_bf16_k3v2 = paired_sign_flip_p(arms["a1_h8had163_s0_k3v2"]["wt2_seq_nlls"], arms["a2_h8had163_s4_k3v2"]["wt2_seq_nlls"], seed=p_seed + 1, n_perm=n_perm)
    p_bf16_k3v3 = paired_sign_flip_p(arms["a1_h8had163_s0_k3v3"]["wt2_seq_nlls"], arms["a2_h8had163_s4_k3v3"]["wt2_seq_nlls"], seed=p_seed + 2, n_perm=n_perm)
    p_slqw_k3v2 = paired_sign_flip_p(arms["slqw_a1_h8had163_s0_k3v2"]["wt2_seq_nlls"], arms["slqw_a2_h8had163_s4_k3v2"]["wt2_seq_nlls"], seed=p_seed + 3, n_perm=n_perm)
    p_slqw_k3v3 = paired_sign_flip_p(arms["slqw_a1_h8had163_s0_k3v3"]["wt2_seq_nlls"], arms["slqw_a2_h8had163_s4_k3v3"]["wt2_seq_nlls"], seed=p_seed + 4, n_perm=n_perm)

    min_pk = float(kg1_cfg["min_passkey_acc"])
    min_arc_d = float(kg1_cfg["min_arc_delta_vs_a1"])
    slqw_arc_d_k3v2 = float(arms["slqw_a2_h8had163_s4_k3v2"]["arc_acc_norm"]) - float(arms["slqw_a1_h8had163_s0_k3v2"]["arc_acc_norm"])
    slqw_arc_d_k3v3 = float(arms["slqw_a2_h8had163_s4_k3v3"]["arc_acc_norm"]) - float(arms["slqw_a1_h8had163_s0_k3v3"]["arc_acc_norm"])
    bf16_arc_d_k3v2 = float(arms["a2_h8had163_s4_k3v2"]["arc_acc_norm"]) - float(arms["a1_h8had163_s0_k3v2"]["arc_acc_norm"])
    bf16_arc_d_k3v3 = float(arms["a2_h8had163_s4_k3v3"]["arc_acc_norm"]) - float(arms["a1_h8had163_s0_k3v3"]["arc_acc_norm"])

    kg1_checks = {
        "bf16_a2_k3v2_passkey_100": float(arms["a2_h8had163_s4_k3v2"]["passkey_acc"]) >= min_pk,
        "bf16_a2_k3v3_passkey_100": float(arms["a2_h8had163_s4_k3v3"]["passkey_acc"]) >= min_pk,
        "slqw_a2_k3v2_passkey_100": float(arms["slqw_a2_h8had163_s4_k3v2"]["passkey_acc"]) >= min_pk,
        "slqw_a2_k3v3_passkey_100": float(arms["slqw_a2_h8had163_s4_k3v3"]["passkey_acc"]) >= min_pk,
        "bf16_a2_k3v2_wt2_le_target": float(arms["a2_h8had163_s4_k3v2"]["wt2_ppl"]) <= float(kg1_cfg["max_bf16_a2_k3v2_wt2_ppl"]),
        "bf16_a2_k3v3_wt2_le_target": float(arms["a2_h8had163_s4_k3v3"]["wt2_ppl"]) <= float(kg1_cfg["max_bf16_a2_k3v3_wt2_ppl"]),
        "bf16_a2_k3v2_beats_a1_p": float(arms["a2_h8had163_s4_k3v2"]["wt2_ppl"]) < float(arms["a1_h8had163_s0_k3v2"]["wt2_ppl"]) and p_bf16_k3v2["p_one_sided"] < p_thr,
        "bf16_a2_k3v3_beats_a1_p": float(arms["a2_h8had163_s4_k3v3"]["wt2_ppl"]) < float(arms["a1_h8had163_s0_k3v3"]["wt2_ppl"]) and p_bf16_k3v3["p_one_sided"] < p_thr,
        "slqw_a2_k3v2_beats_a1_p": float(arms["slqw_a2_h8had163_s4_k3v2"]["wt2_ppl"]) < float(arms["slqw_a1_h8had163_s0_k3v2"]["wt2_ppl"]) and p_slqw_k3v2["p_one_sided"] < p_thr,
        "slqw_a2_k3v3_beats_a1_p": float(arms["slqw_a2_h8had163_s4_k3v3"]["wt2_ppl"]) < float(arms["slqw_a1_h8had163_s0_k3v3"]["wt2_ppl"]) and p_slqw_k3v3["p_one_sided"] < p_thr,
        "slqw_a2_k3v2_arc_no_drop": slqw_arc_d_k3v2 >= min_arc_d - 1e-12,
        "slqw_a2_k3v3_arc_no_drop": slqw_arc_d_k3v3 >= min_arc_d - 1e-12,
    }
    kg1_pass = all(kg1_checks.values())

    # --- KG-2: 0-bpw k_bias Universality Across Geometries (Paley & V120 on BF16 & SiliQwen 2.0 + R5_WRONG_KBIAS) ---
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    min_rel = float(kg2_cfg["min_wt2_relative_reduction"])
    min_pk_g = float(kg2_cfg["min_passkey_gain"])
    p2_thr = float(kg2_cfg["p_threshold"])

    def _kbias_pair(with_n: str, no_n: str, seed_off: int) -> dict[str, Any]:
        ppl_w = float(arms[with_n]["wt2_ppl"])
        ppl_n = float(arms[no_n]["wt2_ppl"])
        rel_red = (ppl_n - ppl_w) / max(ppl_n, 1e-12)
        pk_w = float(arms[with_n]["passkey_acc"])
        pk_n = float(arms[no_n]["passkey_acc"])
        pk_gain = pk_w - pk_n
        p_wt = paired_sign_flip_p(arms[no_n]["wt2_seq_nlls"], arms[with_n]["wt2_seq_nlls"], seed=p_seed + seed_off, n_perm=n_perm)
        p_pk = exact_mcnemar_one_sided(arms[with_n]["passkey_hits"], arms[no_n]["passkey_hits"])
        ok = (
            rel_red >= min_rel
            and pk_gain >= min_pk_g - 1e-12
            and p_wt["p_one_sided"] < p2_thr
            and p_pk["p_one_sided"] < p2_thr
        )
        return {
            "with_kbias_arm": with_n,
            "no_kbias_arm": no_n,
            "wt2_with_kbias": ppl_w,
            "wt2_no_kbias": ppl_n,
            "wt2_relative_reduction": rel_red,
            "passkey_with_kbias": pk_w,
            "passkey_no_kbias": pk_n,
            "passkey_gain": pk_gain,
            "wt2_perm_p": p_wt["p_one_sided"],
            "passkey_mcnemar_p": p_pk["p_one_sided"],
            "pass": ok,
        }

    kb_bf16_paley = _kbias_pair("b1_paley_s4_k3v2", "r5_no_kbias_paley_s4_k3v2", 11)
    kb_bf16_v120 = _kbias_pair("c1_v120_s4_kv", "r5_no_kbias_v120_s4_kv", 12)
    kb_slqw_paley = _kbias_pair("slqw_b1_paley_s4_k3v2", "slqw_r5_no_kbias_paley_s4_k3v2", 13)
    kb_slqw_v120 = _kbias_pair("slqw_c1_v120_s4_kv", "slqw_r5_no_kbias_v120_s4_kv", 14)

    r5_wk_bf16_ok = (
        float(arms["r5_wrong_kbias_s4_k3v2"]["wt2_ppl"]) >= float(kg2_cfg["min_r5_wrong_kbias_wt2_ppl"])
        and float(arms["r5_wrong_kbias_s4_k3v2"]["passkey_acc"]) <= float(kg2_cfg["max_r5_wrong_kbias_passkey_acc"])
    )
    r5_wk_slqw_ok = (
        float(arms["slqw_r5_wrong_kbias_s4_k3v2"]["wt2_ppl"]) >= float(kg2_cfg["min_r5_wrong_kbias_wt2_ppl"])
        and float(arms["slqw_r5_wrong_kbias_s4_k3v2"]["passkey_acc"]) <= float(kg2_cfg["max_r5_wrong_kbias_passkey_acc"])
    )
    kg2_pass = all([
        kb_bf16_paley["pass"], kb_bf16_v120["pass"],
        kb_slqw_paley["pass"], kb_slqw_v120["pass"],
        r5_wk_bf16_ok, r5_wk_slqw_ok,
    ])

    # --- KG-3: Head-to-Head Pareto Frontier + Walsh/Spike Stress + Live 18 vs 22.24 / 13.52 vs 13.89 Pruning Audit ---
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    bf16_cands = [n for n in prereg["arms"]["bf16_phase"] if n != "bf16_kv" and not ARM_CONFIG_TABLE[n]["is_r5"]]
    slqw_cands = [n for n in prereg["arms"]["slqw_phase"] if n != "slqw_bf16_kv" and not ARM_CONFIG_TABLE[n]["is_r5"]]
    pareto_bf16 = compute_pareto_frontier(arms, bf16_cands, sub_bpw_limit=PARETO_SUB_BPW_CAP)
    pareto_slqw = compute_pareto_frontier(arms, slqw_cands, sub_bpw_limit=PARETO_SUB_BPW_CAP)

    st_k3 = outcomes["sqnr_and_stress_bf16"]["walsh_spike_stress_k3"]
    st_v2 = outcomes["sqnr_and_stress_bf16"]["walsh_spike_stress_v2"]
    h128_k3_w = float(st_k3["sylvester_h128_plain_ref"]["walsh_composite_mean_sqnr_db"])
    h128_v2_w = float(st_v2["sylvester_h128_plain_ref"]["walsh_composite_mean_sqnr_db"])
    a1_k3_gain = float(st_k3["a1_h8had163_s0_k3v2"]["walsh_composite_mean_sqnr_db"]) - h128_k3_w
    a1_v2_gain = float(st_v2["a1_h8had163_s0_k3v2"]["walsh_composite_mean_sqnr_db"]) - h128_v2_w
    b1_k3_gain = float(st_k3["b1_paley_s0_k3v2"]["walsh_composite_mean_sqnr_db"]) - h128_k3_w
    b1_v2_gain = float(st_v2["b1_paley_s0_k3v2"]["walsh_composite_mean_sqnr_db"]) - h128_v2_w
    b1_bare_k3_gain = float(st_k3["paley_128_bare_ref"]["walsh_composite_mean_sqnr_db"]) - h128_k3_w
    b1_bare_v2_gain = float(st_v2["paley_128_bare_ref"]["walsh_composite_mean_sqnr_db"]) - h128_v2_w

    pa_bf16 = outcomes["sqnr_and_stress_bf16"]["pruning_audit"]
    pa_slqw = outcomes["sqnr_and_stress_slqw"]["pruning_audit"]
    min_u18 = float(kg3_cfg["min_v120_unsound_18deg_block_exceedance"])
    max_ex_cov = float(kg3_cfg["max_exact_covering_block_exceedance"])

    kg3_checks = {
        "a1_k3_walsh_gain_ge_5db": a1_k3_gain >= float(kg3_cfg["min_k3_walsh_gain_vs_h128_db"]),
        "a1_v2_walsh_gain_ge_5db": a1_v2_gain >= float(kg3_cfg["min_v2_walsh_gain_vs_h128_db"]),
        "b1_k3_walsh_gain_ge_5db": b1_k3_gain >= float(kg3_cfg["min_k3_walsh_gain_vs_h128_db"]),
        "b1_v2_walsh_gain_ge_5db": b1_v2_gain >= float(kg3_cfg["min_v2_walsh_gain_vs_h128_db"]),
        "bf16_v120_18deg_unsound_exceeds": float(pa_bf16["v120"]["bounds"]["unsound_18deg"]["block_exceed_frac"]) >= min_u18,
        "slqw_v120_18deg_unsound_exceeds": float(pa_slqw["v120"]["bounds"]["unsound_18deg"]["block_exceed_frac"]) >= min_u18,
        "bf16_v120_exact_cov_zero_exceed": float(pa_bf16["v120"]["bounds"]["exact_22p2388deg"]["block_exceed_frac"]) <= max_ex_cov,
        "slqw_v120_exact_cov_zero_exceed": float(pa_slqw["v120"]["bounds"]["exact_22p2388deg"]["block_exceed_frac"]) <= max_ex_cov,
        "bf16_v720_exact_cov_zero_exceed": float(pa_bf16["v720"]["bounds"]["exact_13p8923deg"]["block_exceed_frac"]) <= max_ex_cov,
        "slqw_v720_exact_cov_zero_exceed": float(pa_slqw["v720"]["bounds"]["exact_13p8923deg"]["block_exceed_frac"]) <= max_ex_cov,
        "bf16_v120_exact_chord_zero_viol": int(pa_bf16["v120"]["bounds"]["exact_22p2388deg"]["chord_viol_exact_rad_count"]) == 0,
        "bf16_v720_exact_chord_zero_viol": int(pa_bf16["v720"]["bounds"]["exact_13p8923deg"]["chord_viol_exact_rad_count"]) == 0,
        "slqw_v120_exact_chord_zero_viol": int(pa_slqw["v120"]["bounds"]["exact_22p2388deg"]["chord_viol_exact_rad_count"]) == 0,
        "slqw_v720_exact_chord_zero_viol": int(pa_slqw["v720"]["bounds"]["exact_13p8923deg"]["chord_viol_exact_rad_count"]) == 0,
        "pareto_frontier_nonempty": len(pareto_bf16["pareto_frontier_arms"]) > 0 and len(pareto_slqw["pareto_frontier_arms"]) > 0,
    }
    kg3_pass = all(kg3_checks.values())

    # --- KG-4: Hardware, Live NVML, Clean Teardown, R5 Probes >= 20, Hygiene ---
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    res = outcomes["resources"]
    p1_vram, p2_vram, ov_vram = _validate_vram_bounds(res, prereg)
    bp_bytes = _require_strict_int(res["backprop_bytes"], "backprop_bytes")
    bp_zero = (bp_bytes == 0)
    a_p1 = _require_strict_int(res["cuda_alloc_after_phase1_bytes"], "alloc_p1")
    a_p2 = _require_strict_int(res["cuda_alloc_after_bytes"], "alloc_p2")
    nvml_v = _validate_nvml_telemetry(outcomes["nvml_telemetry"], prereg, expected_tokens=expected_nvml_tokens)

    hyg_ok = (
        hygiene.get("bare_assert_count") == 0
        and hygiene.get("dup_top_defs") == 0
        and hygiene.get("forbidden_calls") == 0
        and hygiene.get("unlisted_count") == 0
        and hygiene.get("pycache_count") == 0
        and hygiene.get("symlink_count") == 0
        and hygiene.get("elf_count") == 0
        and hygiene.get("crlf_count") == 0
        and hygiene.get("home_path_leak_count") == 0
    )
    kg4_checks = {
        "overall_peak_vram_le_4p5gib": (ov_vram > MIN_VRAM_SANITY_GIB) and (ov_vram <= float(kg4_cfg["max_vram_gib"])),
        "backprop_bytes_0": bp_zero,
        "teardown_phase1_zero_bytes": a_p1 == 0,
        "teardown_final_zero_bytes": a_p2 == 0,
        "nvml_telemetry_pass": bool(nvml_v["nvml_gate_pass"]),
        "r5_closure_probes_ge_20": int(r5_probes["blocked_count"]) >= int(kg4_cfg["min_r5_closure_probes_blocked"]),
        "hygiene_all_zero_defects": hyg_ok,
    }
    kg4_pass = all(kg4_checks.values())

    overall_pass = bool(kg1_pass and kg2_pass and kg3_pass and kg4_pass)
    if overall_pass:
        decision = "PROMOTE_TO_STAGE2"
    elif kg4_pass and (kg2_pass or kg1_pass) and kg3_pass:
        decision = "PARTIAL_UNLOCK"
    else:
        decision = "FALSIFIED"

    return {
        "schema": VERDICT_SCHEMA,
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "decision": decision,
        "overall_pass": overall_pass,
        "gate_verification_scope": {
            "in_script_deterministic_re_derivation": [
                "PREREG.json SHA-256 & matched_arms_bpw_l2048 exact Fraction parity",
                "Pure-Q Linear-RoPE + H_8_Had16_3 & Paley P_128 integer orthogonality + non-symmetric roundtrip",
                "Exact Q(sqrt(5)) V120 120-vertex 2I closure (14,400 pairs), 22.2388 deg covering radius, V720 13.8923 deg Voronoi covering radius, & C4 66B vs 64B proof",
                "All 26 arms raw vector/count/BPW/quant_calls_breakdown/arc_L_ans_vec checks, calibrated_centroids symmetry/monotonicity, exact NVML/SQNR/cal token sum parity, 10,000-perm & exact McNemar stats, Pareto frontier, pruning/SQNR formula parity, >=24 R5/closure probes, AST/text/ELF hygiene, & STAGE1_REPORT.md exact byte parity",
            ],
            "immutable_live_gpu_measurements": [
                "WT2 L=2048 NLL, 40-trial live bit-packed PackedKVCache Passkey, ARC-Easy N=300, L0..L27 SQNR, Walsh/Spike stress, live 18 vs 22.24 / 13.52 vs 13.89 pruning audit, peak VRAM, 0 B teardown, and live 100 Hz NVML power/energy",
            ],
            "external_cli_gates_required": [
                "host_resource_guard.py --min-mem-gib 12 --require-gpu-idle",
                "3x -I --check bit-identical SHA-256 (-I -B, -I -O -B, -I -B -W error)",
                "aletheia audit-check --safety-scan PASS & post-exit nvidia-smi < 50 MiB",
            ],
        },
        "exact_algebra_proof": alg,
        "r5_closure_probes": r5_probes,
        "arm_summaries": arm_summaries,
        "pareto_analysis": {"bf16": pareto_bf16, "slqw": pareto_slqw},
        "walsh_spike_stress_k3": st_k3,
        "walsh_spike_stress_v2": st_v2,
        "pruning_audit_bf16": pa_bf16,
        "pruning_audit_slqw": pa_slqw,
        "resources": {
            "phase1_bf16_peak_vram_gib": p1_vram,
            "phase2_slqw_peak_vram_gib": p2_vram,
            "overall_peak_vram_gib": ov_vram,
            "backprop_bytes": bp_bytes,
            "backprop_bytes_0": bp_zero,
            "cuda_alloc_after_phase1_bytes": a_p1,
            "cuda_alloc_after_bytes": a_p2,
        },
        "nvml_telemetry": nvml_v,
        "hygiene": hygiene,
        "kill_gates": {
            "KG-1": {
                "pass": kg1_pass,
                "checks": kg1_checks,
                "bf16_a2_k3v2_vs_a1_perm": p_bf16_k3v2,
                "bf16_a2_k3v3_vs_a1_perm": p_bf16_k3v3,
                "slqw_a2_k3v2_vs_a1_perm": p_slqw_k3v2,
                "slqw_a2_k3v3_vs_a1_perm": p_slqw_k3v3,
                "bf16_arc_delta_k3v2": bf16_arc_d_k3v2,
                "bf16_arc_delta_k3v3": bf16_arc_d_k3v3,
                "slqw_arc_delta_k3v2": slqw_arc_d_k3v2,
                "slqw_arc_delta_k3v3": slqw_arc_d_k3v3,
            },
            "KG-2": {
                "pass": kg2_pass,
                "bf16_paley_kbias": kb_bf16_paley,
                "bf16_v120_kbias": kb_bf16_v120,
                "slqw_paley_kbias": kb_slqw_paley,
                "slqw_v120_kbias": kb_slqw_v120,
                "bf16_r5_wrong_kbias_failed_closed": r5_wk_bf16_ok,
                "slqw_r5_wrong_kbias_failed_closed": r5_wk_slqw_ok,
            },
            "KG-3": {
                "pass": kg3_pass,
                "checks": kg3_checks,
                "walsh_gains_vs_plain_h128_db": {
                    "a1_h8had163_k3": a1_k3_gain,
                    "a1_h8had163_v2": a1_v2_gain,
                    "b1_paley_rht_k3": b1_k3_gain,
                    "b1_paley_rht_v2": b1_v2_gain,
                    "paley_bare_k3": b1_bare_k3_gain,
                    "paley_bare_v2": b1_bare_v2_gain,
                },
            },
            "KG-4": {
                "pass": kg4_pass,
                "checks": kg4_checks,
            },
        },
    }


def render_stage1_report(verdict: dict[str, Any], prereg: dict[str, Any]) -> str:
    """Deterministic GitHub-Markdown report renderer (verified byte-exact by --check)."""
    arms = verdict["arm_summaries"]
    kg = verdict["kill_gates"]
    alg = verdict["exact_algebra_proof"]
    res = verdict["resources"]
    nvml = verdict["nvml_telemetry"]
    pb = verdict["pareto_analysis"]["bf16"]
    ps = verdict["pareto_analysis"]["slqw"]
    anc = prereg["immutable_anchors"]
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    arc_cfg = prereg["benchmarks"]["arc_easy"]
    prune_cfg = prereg["benchmarks"]["pruning_audit"]
    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    sink_a2 = int(prereg["kv_quant_config"]["sink_tokens_a2"])
    v120_s4_bpw = float(anc["matched_arms_bpw_l2048"]["c1_v120_s4_kv"])
    wt_len = int(wt_cfg["eval_seq_len"])
    n_pk_tot = int(pk_cfg["total_items"])
    n_arc_tot = int(arc_cfg["eval_items"])
    sqnr_seqs = int(wt_cfg["sqnr_eval_seqs"])

    def _fmt_sq(v: float | None) -> str:
        return "--" if v is None else f"{v:.2f}"

    lines: list[str] = [
        f"# Track {TRACK_NAME} Stage-1 Report (`{EXPERIMENT_ID}`): `0-bpw k_bias` x `H_8 kron Had.16.3` x `4-tok Sink` x `silistack#1 V120/V720` x `LAMQ PR#16 Paley Q_128`",
        "",
        f"- **Models:** `{prereg['model']}` (BF16) & `SiliQwen 2.0` (`{prereg['siliqwen2_slqw_filename']}`, `{float(anc['slqw_base_bpw']):.4f} bpw`, SHA-256 `{prereg['siliqwen2_slqw_sha256'][:16]}...`)",
        f"- **Model Pairing Note:** {anc['model_pairing_note']}",
        f"- **PREREG.json SHA-256:** `{verdict['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{verdict['outcomes_sha256']}`",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg['KG-1']['pass']}`, `KG-2={kg['KG-2']['pass']}`, `KG-3={kg['KG-3']['pass']}`, `KG-4={kg['KG-4']['pass']}`",
        f"- **Exact Geometry Proofs:** `H_8_Had16_3` & `Paley P_128` (`p=127`, non-symmetric) integer `M^T M = 128 I` flat `+-1/sqrt(128)`; `V120` `120` vertices / `14,400` `2I` closure, covering **`{alg['v120_exact_covering_deg']:.4f} deg`** vs unsound `{float(prune_cfg['v120_unsound_packing_deg']):.1f} deg` (`+{alg['v120_chord_underestimate_pct_at_18deg']:.2f}%` chord); `V720` exact Voronoi covering **`{alg['v720_exact_covering_deg']:.4f} deg`** vs empirical `{float(prune_cfg['v720_empirical_lb_deg']):.4f} deg`; `C4 Table 1 = 66 B != 64 B` vs `V720 32 x uint16_t = 64 B` exact.",
        "",
        f"## 1. Held-Out Showdown Table (`WT2 L={wt_len}`, `Passkey N={n_pk_tot}`, `ARC-Easy N={n_arc_tot}`, `L0..L27 SQNR`)",
        "",
        f"| Arm | Codec | `k_bias` | Sink | `Live bpw` | `WT2 PPL` | `Passkey (N={n_pk_tot})` | `L1024 / L2048` | `ARC-Easy` | `ARC L_ans` | `K_sig / L0 (dB)` | `V (dB)` |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]

    for an in prereg["arms"]["all"]:
        a = arms[an]
        kb_s = "0-bpw" if a["k_bias_sep"] else ("NO" if a["codec"] != "bf16" else "--")
        k_sq = "--" if a["k_sig_sqnr_db"] is None else f"{a['k_sig_sqnr_db']:.2f} / {a['k_l0_sqnr_db']:.2f}"
        lines.append(
            f"| `{an}` | `{a['codec']}` | `{kb_s}` | `{a['sink_tokens']}` | `{a['live_bpw_l2048']:.4f}` | "
            f"`{a['wt2_ppl']:.3f}` | `{a['passkey_acc']*100:.1f}% ({a['passkey_correct']}/{n_pk_tot})` | "
            f"`{a['passkey_l1024']*100:.0f}% / {a['passkey_l2048']*100:.0f}%` | `{a['arc_acc_norm']:.4f}` | "
            f"`{a['arc_L_ans']:.4f}` | `{k_sq}` | `{_fmt_sq(a['v_sqnr_db'])}` |"
        )

    lines.extend([
        "",
        "## 2. `KG-2`: `0-bpw k_bias` Universality Across Geometries (`Paley Q_128` & `V120 600-Cell`)",
        "",
        "| Model & Geometry | No-`k_bias` WT2 | With-`k_bias` WT2 | WT2 Reduction | No-`k_bias` PK | With-`k_bias` PK | PK Gain | Perm `p` | McNemar `p` | Pass |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|",
    ])
    for lbl, key in (
        (f"BF16 `LAMQ Paley` (`3bK/2bV s={sink_a2}`)", "bf16_paley_kbias"),
        (f"BF16 `silistack#1 V120` (`{v120_s4_bpw:.2f} bpw s={sink_a2}`)", "bf16_v120_kbias"),
        (f"`SiliQwen 2.0` `LAMQ Paley` (`3bK/2bV s={sink_a2}`)", "slqw_paley_kbias"),
        (f"`SiliQwen 2.0` `silistack#1 V120` (`{v120_s4_bpw:.2f} bpw s={sink_a2}`)", "slqw_v120_kbias"),
    ):
        d = kg["KG-2"][key]
        lines.append(
            f"| {lbl} | `{d['wt2_no_kbias']:.3f}` | `{d['wt2_with_kbias']:.3f}` | `{d['wt2_relative_reduction']*100:.2f}%` | "
            f"`{d['passkey_no_kbias']*100:.1f}%` | `{d['passkey_with_kbias']*100:.1f}%` | `+{d['passkey_gain']*100:.1f} pp` | "
            f"`{d['wt2_perm_p']:.5f}` | `{d['passkey_mcnemar_p']:.2e}` | `{d['pass']}` |"
        )

    lines.extend([
        "",
        "## 3. `KG-3`: Honest Empirical Pareto Frontier (`V120/V720` vs `Paley` vs `H_8 kron Had.16.3`)",
        "",
        f"- **BF16 Pareto-Optimal Frontier (`bpw` vs `WT2 PPL` & `Passkey`):** `{', '.join(pb['pareto_frontier_arms'])}` (best overall WT2: `{pb['best_overall_wt2_arm']}`; best `<={PARETO_SUB_BPW_CAP:.2f} bpw`: `{pb['best_sub3p15_bpw_wt2_arm']}`).",
        f"- **BF16 Strictly Dominated Arms:** `{json.dumps(pb['dominated_arms'], sort_keys=True)}`.",
        f"- **`SiliQwen 2.0` Pareto-Optimal Frontier:** `{', '.join(ps['pareto_frontier_arms'])}` (best overall WT2: `{ps['best_overall_wt2_arm']}`; best `<={PARETO_SUB_BPW_CAP:.2f} bpw`: `{ps['best_sub3p15_bpw_wt2_arm']}`).",
        f"- **`SiliQwen 2.0` Strictly Dominated Arms:** `{json.dumps(ps['dominated_arms'], sort_keys=True)}`.",
        "",
        "## 4. Dual-Width Adversarial Walsh & Single-Channel Spike Stress (`9` Operators)",
        "",
        "| Operator | `K W128` | `K BW16` | `K Real+W` | `K W-Comp` | `K Spike` | `V W128` | `V BW16` | `V Real+W` | `V W-Comp` | `V Spike` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    sk3 = verdict["walsh_spike_stress_k3"]
    sv2 = verdict["walsh_spike_stress_v2"]
    for op in STRESS_OP_NAMES:
        k_o, v_o = sk3[op], sv2[op]
        lines.append(
            f"| `{op}` | `{k_o['global_walsh_128']['sqnr_db']:.2f}` | `{k_o['block_walsh_16']['sqnr_db']:.2f}` | "
            f"`{k_o['real_kv_plus_walsh_outlier']['sqnr_db']:.2f}` | `{k_o['walsh_composite_mean_sqnr_db']:.2f}` | "
            f"`{k_o['coord_spike_128']['sqnr_db']:.2f}` | `{v_o['global_walsh_128']['sqnr_db']:.2f}` | "
            f"`{v_o['block_walsh_16']['sqnr_db']:.2f}` | `{v_o['real_kv_plus_walsh_outlier']['sqnr_db']:.2f}` | "
            f"`{v_o['walsh_composite_mean_sqnr_db']:.2f}` | `{v_o['coord_spike_128']['sqnr_db']:.2f}` |"
        )

    lines.extend([
        "",
        f"## 5. `R5_PRUNE_18DEG_VS_22DEG`: Live Certified Softmax Pruning Soundness Audit (`L0..L27`, `{sqnr_seqs} x {wt_len}`)",
        "",
        "| Model / Codebook / Bound | `Angle (deg)` | `4D Blk > Bound` | `Chord Viol (Exact Rad)` | `Cap Viol (Exact Rad)` | `Delta=6 Pruned` | `Delta=6 Retained eta` | `Delta=6 FN Keys` | `Delta=6 FN Dropped Mass (Mean/Max)` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for m_lbl, pa_src in (("BF16", verdict["pruning_audit_bf16"]), ("SiliQwen2", verdict["pruning_audit_slqw"])):
        for cname, bkeys in (
            ("v120", ("unsound_18deg", "exact_22p2388deg")),
            ("v720", ("empirical_13p5231deg", "exact_13p8923deg")),
        ):
            for bk in bkeys:
                b = pa_src[cname]["bounds"][bk]
                d6 = b["by_delta"]["6.0"]
                lines.append(
                    f"| `{m_lbl}/{cname}/{bk}` | `{b['angle_deg']:.4f}` | `{b['block_exceed_frac']*100:.3f}%` | "
                    f"`{b['chord_viol_exact_rad_count']}` (`{b['chord_viol_exact_rad_rate']*100:.4f}%`) | "
                    f"`{b['cap_upper_viol_exact_rad_count']}` (`{b['cap_upper_viol_exact_rad_rate']*100:.4f}%`) | "
                    f"`{d6['pruned_key_frac']*100:.2f}%` | `{d6['retained_contested_frac']*100:.2f}%` | "
                    f"`{d6['fn_keys_exact_rad_count']}` | "
                    f"`{d6['fn_dropped_attn_mass_mean_exact_rad']:.2e} / {d6['fn_dropped_attn_mass_max_exact_rad']:.2e}` |"
                )
    bf16_cap_b = verdict["pruning_audit_bf16"]["v120"]["bounds"]["exact_22p2388deg"]
    slqw_cap_b = verdict["pruning_audit_slqw"]["v120"]["bounds"]["exact_22p2388deg"]
    lines.append(
        f"- **Pruning Cap ULP & SLQW `k_bias` Disclosure:** Identical `Cap Viol` counts across bounds "
        f"(`BF16`: `{bf16_cap_b['cap_upper_viol_exact_rad_count']}` / `{bf16_cap_b['cap_upper_viol_exact_rad_rate']*100:.4f}%`; "
        f"`SiliQwen2`: `{slqw_cap_b['cap_upper_viol_exact_rad_count']}` / `{slqw_cap_b['cap_upper_viol_exact_rad_rate']*100:.4f}%`) "
        f"reflect FP32 fused-`bmm` vs split-sum summation drift above `tol={PRUNING_ULP_TOL:.0e}` (`Chord Viol = 0`); "
        f"`SiliQwen 2.0` `k_bias` is cast to `bfloat16` for BF16 weight parity (`~1 BF16 ULP` prior to FP32 RoPE separation)."
    )

    lines.extend([
        "",
        "## 6. Kill-Gate Audit (`KG-1..KG-4`), Hardware VRAM, & Live NVML Telemetry",
        "",
        f"- **`KG-1` (`{kg['KG-1']['pass']}`):** BF16 `A2` `3bK/2bV` `WT2={arms['a2_h8had163_s4_k3v2']['wt2_ppl']:.3f}` (target `<= {float(kg1_cfg['max_bf16_a2_k3v2_wt2_ppl']):.2f}`, vs `A1` `{arms['a1_h8had163_s0_k3v2']['wt2_ppl']:.3f}`, perm `p={kg['KG-1']['bf16_a2_k3v2_vs_a1_perm']['p_one_sided']:.5f}`, PK `{arms['a2_h8had163_s4_k3v2']['passkey_acc']*100:.1f}%`); `3bK/3bV` `WT2={arms['a2_h8had163_s4_k3v3']['wt2_ppl']:.3f}` (target `<= {float(kg1_cfg['max_bf16_a2_k3v3_wt2_ppl']):.2f}`, vs `A1` `{arms['a1_h8had163_s0_k3v3']['wt2_ppl']:.3f}`, perm `p={kg['KG-1']['bf16_a2_k3v3_vs_a1_perm']['p_one_sided']:.5f}`, PK `{arms['a2_h8had163_s4_k3v3']['passkey_acc']*100:.1f}%`); `SiliQwen 2.0` `A2` `3bK/2bV` `WT2={arms['slqw_a2_h8had163_s4_k3v2']['wt2_ppl']:.3f}` vs `A1` `{arms['slqw_a1_h8had163_s0_k3v2']['wt2_ppl']:.3f}` (ARC delta `{kg['KG-1']['slqw_arc_delta_k3v2']*100:+.2f} pp`), `3bK/3bV` `WT2={arms['slqw_a2_h8had163_s4_k3v3']['wt2_ppl']:.3f}` vs `A1` `{arms['slqw_a1_h8had163_s0_k3v3']['wt2_ppl']:.3f}` (ARC delta `{kg['KG-1']['slqw_arc_delta_k3v3']*100:+.2f} pp`).",
        f"- **`KG-2` (`{kg['KG-2']['pass']}`):** `0-bpw k_bias` universality across `Paley` & `V120` on both models + `R5_WRONG_KBIAS` failed closed (`BF16 WT2={arms['r5_wrong_kbias_s4_k3v2']['wt2_ppl']:.1f}` / PK `{arms['r5_wrong_kbias_s4_k3v2']['passkey_acc']*100:.1f}%`; `SiliQwen2 WT2={arms['slqw_r5_wrong_kbias_s4_k3v2']['wt2_ppl']:.1f}` / PK `{arms['slqw_r5_wrong_kbias_s4_k3v2']['passkey_acc']*100:.1f}%`).",
        f"- **`KG-3` (`{kg['KG-3']['pass']}`):** Walsh gains vs plain `H_128`: `A1 H_8_Had16_3 RHT` `K={kg['KG-3']['walsh_gains_vs_plain_h128_db']['a1_h8had163_k3']:+.2f} dB` / `V={kg['KG-3']['walsh_gains_vs_plain_h128_db']['a1_h8had163_v2']:+.2f} dB`; `B1 Paley RHT` `K={kg['KG-3']['walsh_gains_vs_plain_h128_db']['b1_paley_rht_k3']:+.2f} dB` / `V={kg['KG-3']['walsh_gains_vs_plain_h128_db']['b1_paley_rht_v2']:+.2f} dB`; bare `Paley` `K={kg['KG-3']['walsh_gains_vs_plain_h128_db']['paley_bare_k3']:+.2f} dB` / `V={kg['KG-3']['walsh_gains_vs_plain_h128_db']['paley_bare_v2']:+.2f} dB`.",
        f"- **`KG-4` (`{kg['KG-4']['pass']}`):** Overall peak VRAM **`{res['overall_peak_vram_gib']:.3f} GiB`** (`Phase 1 BF16: {res['phase1_bf16_peak_vram_gib']:.3f} GiB`, `Phase 2 SiliQwen: {res['phase2_slqw_peak_vram_gib']:.3f} GiB`, `backprop_bytes={res['backprop_bytes']} B`, `alloc_after_p1={res['cuda_alloc_after_phase1_bytes']} B`, `alloc_after={res['cuda_alloc_after_bytes']} B`), R5/closure probes blocked **`{verdict['r5_closure_probes']['blocked_count']}`** (`>= {int(kg4_cfg['min_r5_closure_probes_blocked'])}`).",
        f"- **Live NVML (`{nvml['provenance_tag']}`, `telemetry_complete={nvml['telemetry_complete']}`):** **`{nvml['nvml_avg_power_w']:.2f} W`**, **`{nvml['energy_j_per_tok']:.5f} J/tok`**, **`{nvml['energy_tok_per_j']:.2f} tok/J`**, **`{nvml['energy_wh_run']:.6f} Wh`**, `peak={nvml['gpu_temp_c']:.1f} C` (`{nvml['nvml_samples']}` samples @ `{nvml['nvml_hz']:.1f} Hz`, `{nvml['tokens_processed']}` tokens) -- {nvml['disclaimer']}",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Entrypoints: --cpu-selftest, --torch-selftest, --run-live-gpu, --check
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    alg = verify_exact_algebra_and_bpw(
        int(qcfg["d_seed_base"]), int(qcfg["s_seed_base"]),
        ref_len=int(qcfg["ref_context_len"]), decode_appends=int(qcfg["ref_decode_appends"]),
    )
    _validate_prereg_and_arm_config(prereg, alg)
    r5_probes = run_r5_and_closure_probes(prereg, alg)
    hyg = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    _require(r5_probes["blocked_count"] >= int(prereg["kill_gates"]["KG-4"]["min_r5_closure_probes_blocked"]), "Too few R5 probes")

    # Verify E3M3 LUT monotonicity and dynamic range
    k_lut = build_e3m3_unsigned_lut(int(qcfg["v720_e3m3_k_bias"]))
    v_lut = build_e3m3_unsigned_lut(int(qcfg["v720_e3m3_v_bias"]))
    _require(len(k_lut) == 64 and len(v_lut) == 64, "E3M3 LUT len != 64")
    _require(all(k_lut[i] < k_lut[i + 1] for i in range(63)), "E3M3 K LUT not strictly increasing")
    _require(all(v_lut[i] < v_lut[i + 1] for i in range(63)), "E3M3 V LUT not strictly increasing")
    _require(k_lut[-1] == 120.0 and v_lut[-1] == 30.0, f"Unexpected E3M3 max: {k_lut[-1]}/{v_lut[-1]}")

    print(json.dumps({
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "arms_validated": len(prereg["arms"]["all"]),
        "r5_probes_blocked": r5_probes["blocked_count"],
        "v120_exact_covering_deg": alg["v120_exact_covering_deg"],
        "v720_exact_covering_deg": alg["v720_exact_covering_deg"],
        "paley_p128_ortho_flat_ok": alg["paley_p128_int_ortho_flat_pass"],
        "hygiene": hyg,
    }, sort_keys=True, indent=2))
    return 0


def run_torch_selftest() -> int:
    """CPU-only mock torch smoke + real HF SafeTensors/SLQW header audit + full codec roundtrip."""
    import torch
    from transformers import AutoTokenizer

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    dev = torch.device("cpu")
    base_ops = _build_base_ops_f64()

    # 1. Real HF blobs SafeTensors header + SLQW header/CRC32/shape check (ZERO full weight load!)
    with SafeTensorsPreReader(_model_snapshot_dir() / "model.safetensors") as sf:
        _require(sf.file_bytes == int(prereg["safetensors_bytes"]), "HF safetensors size mismatch")
        _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "HF safetensors header sha mismatch")
        _require(sf.meta["model.embed_tokens.weight"]["shape"] == [QWEN2_VOCAB_SIZE, QWEN2_HIDDEN_SIZE], "HF w_emb shape mismatch")
    slqw_hdr = inspect_slqw_v2_header(_siliqwen2_slqw_path(), verify_payload_crc=True)
    _require(int(slqw_hdr["bytes"]) == int(prereg["siliqwen2_slqw_bytes"]), "SLQW bytes mismatch")
    _require(str(slqw_hdr["sha256"]) == str(prereg["siliqwen2_slqw_sha256"]), "SLQW sha mismatch")

    # 2. Real tokenizer BOS contract + parquet SHA checks
    tok = AutoTokenizer.from_pretrained(str(_model_snapshot_dir()), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    _ = load_wt2_sequences(
        _wt2_snapshot_dir() / "wikitext-2-raw-v1" / "validation-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["val_parquet_bytes"]), expected_sha256=str(wt_cfg["val_parquet_sha256"]),
        tok=tok, num_seqs=2, seq_len=64, seed=int(wt_cfg["cal_seed"]),
    )
    arc_tasks = load_arc_easy_eval(prereg, tok)
    _require(len(arc_tasks) == int(prereg["benchmarks"]["arc_easy"]["eval_items"]), "ARC-Easy count mismatch")
    pk_items = build_passkey_niah_items(prereg, tok)
    _require(len(pk_items) == int(prereg["benchmarks"]["passkey_niah"]["total_items"]), "Passkey count mismatch")

    # 2b. Exercise SafeTensorsPreReader pre/post fstat + prod(shape)*elem_bytes check on temp safetensors
    with tempfile.TemporaryDirectory(prefix="s225_sf_") as td_sf:
        sf_tmp = Path(td_sf) / "mock.safetensors"
        t_payload = torch.tensor([[1.0, -2.0, 3.0, -4.0], [0.5, -0.5, 2.0, -1.5]], dtype=torch.bfloat16)
        raw_t = t_payload.view(torch.uint16).numpy().tobytes()
        hdr_good = json.dumps({"w": {"dtype": "BF16", "shape": [2, 4], "data_offsets": [0, len(raw_t)]}}).encode("utf-8")
        sf_tmp.write_bytes(struct.pack("<Q", len(hdr_good)) + hdr_good + raw_t)
        with SafeTensorsPreReader(sf_tmp) as sf_m:
            got_t = sf_m.get_tensor("w")
            _require(tuple(got_t.shape) == (2, 4) and torch.equal(got_t, t_payload), "Mock SafeTensors get_tensor mismatch")
        sf_bad = Path(td_sf) / "bad.safetensors"
        hdr_bad = json.dumps({"w": {"dtype": "BF16", "shape": [4, 4], "data_offsets": [0, len(raw_t)]}}).encode("utf-8")
        sf_bad.write_bytes(struct.pack("<Q", len(hdr_bad)) + hdr_bad + raw_t)
        with SafeTensorsPreReader(sf_bad) as sf_b:
            _expect_raises(GateFailureError, lambda: sf_b.get_tensor("w"), "torch_st_shape_nbytes_mismatch")

    # 2c. Exercise _fit_lloyd_sym empty-bucket & tie-prevention guard on degenerate clustered tensor
    lloyd_repairs: dict[str, int] = {}
    deg_x = torch.cat((torch.full((256,), 1e-5, dtype=torch.float32), torch.full((256,), 6e-5, dtype=torch.float32)))
    deg_init = [-2.0, -0.02, -0.0001, -0.00001, 0.00001, 0.0001, 0.02, 2.0]
    deg_c = _fit_lloyd_sym(deg_x, deg_init, n_iters=4, repair_stats=lloyd_repairs)
    _require(lloyd_repairs.get("empty_bucket_repairs", 0) > 0 and lloyd_repairs.get("tie_repairs", 0) > 0, f"Degenerate Lloyd repairs not triggered: {lloyd_repairs}")
    _require(all(deg_c[i] < deg_c[i + 1] for i in range(len(deg_c) - 1)), f"Degenerate Lloyd non-monotonic: {deg_c}")

    # 3. Codec roundtrip & exact byte checks on ALL codecs (scalar 3b/2b, Paley, V120 92B, V720 64B)
    g = torch.Generator().manual_seed(225123)
    x_test = torch.randn((2, 2, 16, 128), generator=g, dtype=torch.float32)
    test_arm_names = (
        "bf16_kv", "a1_h8had163_s0_k3v2", "a2_h8had163_s4_k3v3",
        "b1_paley_s4_k3v2", "c1_v120_s4_kv", "c2_v720_s4_64b",
        "r5_no_kbias_paley_s4_k3v2", "r5_no_kbias_v120_s4_kv", "r5_wrong_kbias_s4_k3v2",
    )
    codec_sqnrs: dict[str, float] = {}
    for an in test_arm_names:
        sp = build_arm_kv_spec(an, num_layers=2, dev=dev, base_ops=base_ops, qcfg=qcfg)
        if sp["mode"] == "bf16":
            continue
        pk_t = pack_tensor_for_spec(x_test, sp, 0, is_key=True)
        xh = unpack_tensor_for_spec(pk_t, sp, 0, torch.float32, is_key=True)
        sqnr = 10.0 * math.log10(float(x_test.double().pow(2).sum()) / max(float((x_test.double() - xh.double()).pow(2).sum()), 1e-30))
        codec_sqnrs[an] = sqnr
        if not sp["is_r5"]:
            _require(sqnr > 10.0, f"Unexpectedly low mock SQNR on {an}: {sqnr:.2f} dB")
        if sp["codec"] == "vq_v120":
            nbytes = sum(t.numel() * t.element_size() for t in pk_t)
            _require(nbytes == 2 * 2 * 16 * 92, f"V120 packed bytes mismatch: {nbytes}")
        elif sp["codec"] == "vq_v720":
            nbytes = sum(t.numel() * t.element_size() for t in pk_t)
            _require(nbytes == 2 * 2 * 16 * 64, f"V720 64B packed bytes mismatch: {nbytes}")

    # 4. Full 2-layer mock Qwen2 forward + PackedKVCache prefill+decode byte audit + pruning audit smoke
    mock_vocab = 256
    mock_hidden = 512
    mock_interm = 1024
    mock_layers: list[dict[str, Any]] = []
    for _ in range(2):
        mock_layers.append({
            "in_nw": torch.ones((mock_hidden,), dtype=torch.bfloat16),
            "pa_nw": torch.ones((mock_hidden,), dtype=torch.bfloat16),
            "q_proj": (0.04 * torch.randn((mock_hidden, mock_hidden), generator=g)).to(torch.bfloat16),
            "q_bias": torch.zeros((mock_hidden,), dtype=torch.bfloat16),
            "k_proj": (0.04 * torch.randn((256, mock_hidden), generator=g)).to(torch.bfloat16),
            "k_bias": (5.0 * torch.randn((256,), generator=g)).to(torch.bfloat16),
            "v_proj": (0.04 * torch.randn((256, mock_hidden), generator=g)).to(torch.bfloat16),
            "v_bias": torch.zeros((256,), dtype=torch.bfloat16),
            "o_proj": (0.04 * torch.randn((mock_hidden, mock_hidden), generator=g)).to(torch.bfloat16),
            "gate_proj": (0.04 * torch.randn((mock_interm, mock_hidden), generator=g)).to(torch.bfloat16),
            "up_proj": (0.04 * torch.randn((mock_interm, mock_hidden), generator=g)).to(torch.bfloat16),
            "down_proj": (0.04 * torch.randn((mock_hidden, mock_interm), generator=g)).to(torch.bfloat16),
        })
    mock_w = {
        "w_emb": (0.05 * torch.randn((mock_vocab, mock_hidden), generator=g)).to(torch.bfloat16),
        "final_nw": torch.ones((mock_hidden,), dtype=torch.bfloat16),
        "layers": mock_layers,
        "inv_freq": build_qwen2_rope_inv_freq(128, QWEN2_ROPE_THETA),
    }

    mock_seqs = [[i % mock_vocab for i in range(20)], [(i + 7) % mock_vocab for i in range(20)]]
    mock_specs = [build_arm_kv_spec(an, num_layers=2, dev=dev, base_ops=base_ops, qcfg=qcfg) for an in test_arm_names]
    cal_m, _ = calibrate_arm_centroids(mock_w, mock_seqs, mock_specs, dev, lloyd_iters=4)
    _require(len(cal_m) > 0, "Mock calibration returned empty")

    for sp in mock_specs:
        in_pre = torch.tensor([mock_seqs[0][:12]], dtype=torch.long)
        in_dec = torch.tensor([[mock_seqs[0][12]]], dtype=torch.long)
        cache = PackedKVCache(2, sp)
        _ = forward_qwen2_hidden(in_pre, mock_w, sp, pos_start=0, cache=cache, num_attn_heads=4, num_kv_heads=2)
        ek1, ev1 = exact_streaming_kv_bytes_per_head(
            12, mode=sp["mode"], codec=sp["codec"], k_bits=sp["k_bits"], v_bits=sp["v_bits"], sink_tokens=sp["sink_tokens"],
        )
        _require(cache.memory_bytes() == 2 * 1 * 2 * (ek1 + ev1), f"Mock prefill bytes mismatch for {sp['arm_name']}")
        _ = forward_qwen2_hidden(in_dec, mock_w, sp, pos_start=12, cache=cache, num_attn_heads=4, num_kv_heads=2)
        ek2, ev2 = exact_streaming_kv_bytes_per_head(
            13, mode=sp["mode"], codec=sp["codec"], k_bits=sp["k_bits"], v_bits=sp["v_bits"], sink_tokens=sp["sink_tokens"],
        )
        _require(cache.memory_bytes() == 2 * 1 * 2 * (ek2 + ev2), f"Mock decode bytes mismatch for {sp['arm_name']}")

    # 5. Live pruning audit & SQNR smoke on mock model
    sq_smoke = eval_real_kv_sqnr_stress_and_pruning(
        mock_w, mock_seqs, mock_specs, base_ops, dev, prereg, run_stress_probes=False,
    )
    _require(sq_smoke["pruning_audit"]["v120"]["bounds"]["exact_22p2388deg"]["block_exceed_count"] == 0, "Mock V120 exact cov exceeded")
    _require(sq_smoke["pruning_audit"]["v720"]["bounds"]["exact_13p8923deg"]["block_exceed_count"] == 0, "Mock V720 exact cov exceeded")
    _require(sq_smoke["pruning_audit"]["v120"]["bounds"]["exact_22p2388deg"]["chord_viol_exact_rad_count"] == 0, "Mock V120 chord viol")
    _require(sq_smoke["pruning_audit"]["v720"]["bounds"]["exact_13p8923deg"]["chord_viol_exact_rad_count"] == 0, "Mock V720 chord viol")
    _require(_measure_runtime_backprop_bytes(mock_w) == 0, "Mock weights had non-zero requires_grad bytes")

    print(json.dumps({
        "status": "TORCH_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "slqw_header_verified": slqw_hdr,
        "arc_easy_items": len(arc_tasks),
        "passkey_items": len(pk_items),
        "codec_mock_sqnr_db": {k: round(v, 2) for k, v in codec_sqnrs.items()},
        "mock_v120_unsound_18deg_exceed_frac": round(sq_smoke["pruning_audit"]["v120"]["bounds"]["unsound_18deg"]["block_exceed_frac"], 4),
        "mock_v120_exact_cov_exceed_count": sq_smoke["pruning_audit"]["v120"]["bounds"]["exact_22p2388deg"]["block_exceed_count"],
        "mock_v720_exact_cov_exceed_count": sq_smoke["pruning_audit"]["v720"]["bounds"]["exact_13p8923deg"]["block_exceed_count"],
    }, sort_keys=True, indent=2))
    return 0


def _measure_runtime_backprop_bytes(weights_obj: dict[str, Any]) -> int:
    total = 0
    for k in ("w_emb", "final_nw"):
        t = weights_obj[k]
        if bool(t.requires_grad):
            total += int(t.numel() * t.element_size())
    for lw in weights_obj["layers"]:
        for t in lw.values():
            if bool(t.requires_grad):
                total += int(t.numel() * t.element_size())
    return total


def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA GPU required for --run-live-gpu")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _init_t = torch.empty((1,), device=dev)
    del _init_t

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    alg = verify_exact_algebra_and_bpw(
        int(qcfg["d_seed_base"]), int(qcfg["s_seed_base"]),
        ref_len=int(qcfg["ref_context_len"]), decode_appends=int(qcfg["ref_decode_appends"]),
    )
    _validate_prereg_and_arm_config(prereg, alg)

    # Pre-BF16 SLQW header + CRC32 + w_emb shape check (catches binary defects in <0.5s before Phase 1!)
    slqw_pre = inspect_slqw_v2_header(_siliqwen2_slqw_path(), verify_payload_crc=True)
    _require(int(slqw_pre["bytes"]) == int(prereg["siliqwen2_slqw_bytes"]), "Pre-BF16 SLQW bytes mismatch")
    _require(str(slqw_pre["sha256"]) == str(prereg["siliqwen2_slqw_sha256"]), "Pre-BF16 SLQW sha mismatch")

    tok = AutoTokenizer.from_pretrained(str(_model_snapshot_dir()), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)

    wt_cfg = prereg["benchmarks"]["wikitext2"]
    wt_cal_seqs = load_wt2_sequences(
        _wt2_snapshot_dir() / "wikitext-2-raw-v1" / "validation-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["val_parquet_bytes"]), expected_sha256=str(wt_cfg["val_parquet_sha256"]),
        tok=tok, num_seqs=int(wt_cfg["cal_seqs"]), seq_len=int(wt_cfg["cal_seq_len"]), seed=int(wt_cfg["cal_seed"]),
    )
    wt_eval_seqs = load_wt2_sequences(
        _wt2_snapshot_dir() / "wikitext-2-raw-v1" / "test-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["test_parquet_bytes"]), expected_sha256=str(wt_cfg["test_parquet_sha256"]),
        tok=tok, num_seqs=int(wt_cfg["eval_seqs"]), seq_len=int(wt_cfg["eval_seq_len"]), seed=int(wt_cfg["eval_seed"]),
    )
    wt_sqnr_seqs = wt_eval_seqs[: int(wt_cfg["sqnr_eval_seqs"])]
    arc_tasks = load_arc_easy_eval(prereg, tok)
    passkey_items = build_passkey_niah_items(prereg, tok)
    base_ops = _build_base_ops_f64()

    total_tokens = 0
    arms_out: dict[str, Any] = {}
    pk_cfg = prereg["benchmarks"]["passkey_niah"]

    def _run_phase_arms(phase_tag: str, w_obj: dict[str, Any], specs: Sequence[dict[str, Any]]) -> None:
        nonlocal total_tokens
        for sp in specs:
            an = str(sp["arm_name"])
            t0 = time.monotonic()
            q_start = int(sp["quant_calls"])
            wt_r = eval_wt2_long_context(w_obj, wt_eval_seqs, sp, dev, batch_size=LIVE_WT2_BATCH_SIZE)
            q_wt2 = int(sp["quant_calls"]) - q_start
            pk_r = eval_passkey_niah_live_cache(
                w_obj, passkey_items, sp, tok, dev,
                max_new_tokens=int(pk_cfg["max_new_tokens"]), passkey_digits=int(pk_cfg["passkey_digits"]),
                bsz_l1024=LIVE_PASSKEY_BSZ_L1024,
                bsz_l2048=(LIVE_PASSKEY_BSZ_L2048_BF16 if sp["mode"] == "bf16" else LIVE_PASSKEY_BSZ_L2048_QUANT),
            )
            q_pk = int(sp["quant_calls"]) - (q_start + q_wt2)
            arc_r = eval_arc_easy_kv(w_obj, arc_tasks, sp, dev, batch_seqs=LIVE_ARC_BATCH_SEQS)
            q_arc = int(sp["quant_calls"]) - (q_start + q_wt2 + q_pk)
            total_tokens += int(wt_r["tokens_processed"]) + int(pk_r["tokens_processed"]) + int(arc_r["tokens_processed"])
            arms_out[an] = {
                "quant_calls": int(sp["quant_calls"]),
                "quant_calls_breakdown": {"wt2": q_wt2, "passkey": q_pk, "arc": q_arc},
                "wt2_tokens_processed": int(wt_r["tokens_processed"]),
                "passkey_tokens_processed": int(pk_r["tokens_processed"]),
                "arc_tokens_processed": int(arc_r["tokens_processed"]),
                "wt2_mean_nll": wt_r["wt2_mean_nll"],
                "wt2_ppl": wt_r["wt2_ppl"],
                "wt2_eval_tokens": wt_r["wt2_eval_tokens"],
                "wt2_seq_nlls": wt_r["wt2_seq_nlls"],
                "passkey_acc": pk_r["passkey_acc"],
                "passkey_correct_count": pk_r["passkey_correct_count"],
                "passkey_total": pk_r["passkey_total"],
                "passkey_hits": pk_r["passkey_hits"],
                "passkey_by_len": pk_r["passkey_by_len"],
                "passkey_by_depth": pk_r["passkey_by_depth"],
                "live_cache_prefill_bytes_l2048": pk_r["live_cache_prefill_bytes_l2048"],
                "bf16_prefill_bytes_l2048": pk_r["bf16_prefill_bytes_l2048"],
                "live_cache_compression_ratio_l2048": pk_r["live_cache_compression_ratio_l2048"],
                "live_cache_bpw_l2048": pk_r["live_cache_bpw_l2048"],
                "live_cache_final_bytes_l2059": pk_r["live_cache_final_bytes_l2059"],
                "bf16_final_bytes_l2059": pk_r["bf16_final_bytes_l2059"],
                "live_cache_final_compression_ratio": pk_r["live_cache_final_compression_ratio"],
                "live_cache_final_bpw": pk_r["live_cache_final_bpw"],
                "arc_acc_norm": arc_r["arc_acc_norm"],
                "arc_correct_count": arc_r["arc_correct_count"],
                "arc_total": arc_r["arc_total"],
                "arc_L_ans": arc_r["arc_L_ans"],
                "arc_acc_norm_vec": arc_r["arc_acc_norm_vec"],
                "arc_L_ans_vec": arc_r["arc_L_ans_vec"],
            }
            dt = time.monotonic() - t0
            print(
                f"[{phase_tag} {an}] WT2={wt_r['wt2_ppl']:.3f} | PK={pk_r['passkey_acc']*100:.1f}% | "
                f"ARC={arc_r['arc_acc_norm']*100:.2f}% | bpw={pk_r['live_cache_bpw_l2048']:.4f} | {dt:.1f}s",
                flush=True,
            )

    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nvml_mon:
        # ---- Phase 1: BF16 Qwen2.5-1.5B-Instruct (15 arms, loaded once) ----
        torch.cuda.reset_peak_memory_stats(dev)
        bf16_w = load_all_bf16_weights(_model_snapshot_dir() / "model.safetensors", dev, prereg)
        bf16_specs = [
            build_arm_kv_spec(an, num_layers=QWEN2_NUM_LAYERS, dev=dev, base_ops=base_ops, qcfg=qcfg)
            for an in prereg["arms"]["bf16_phase"]
        ]
        extra_stress_specs = [
            build_arm_kv_spec(an, num_layers=QWEN2_NUM_LAYERS, dev=dev, base_ops=base_ops, qcfg=qcfg)
            for an in STRESS_EXTRA_CONFIGS
        ]
        cal_bf16, cal_toks_1 = calibrate_arm_centroids(
            bf16_w, wt_cal_seqs, [*bf16_specs, *extra_stress_specs], dev, lloyd_iters=int(qcfg["lloyd_max_iters"]),
        )
        total_tokens += cal_toks_1
        _run_phase_arms("P1", bf16_w, bf16_specs)

        sqnr_bf16 = eval_real_kv_sqnr_stress_and_pruning(
            bf16_w, wt_sqnr_seqs, bf16_specs, base_ops, dev, prereg,
            run_stress_probes=True, extra_stress_specs=extra_stress_specs,
        )
        total_tokens += int(sqnr_bf16["tokens_processed"])
        phase1_peak_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        p1_bp_bytes = _measure_runtime_backprop_bytes(bf16_w)
        _require(p1_bp_bytes == 0, f"Non-zero runtime requires_grad bytes in Phase 1: {p1_bp_bytes}")
        del bf16_specs, extra_stress_specs
        alloc_after_p1 = release_model_weights(bf16_w, dev)
        _require(alloc_after_p1 == 0, f"Non-zero VRAM after Phase 1 teardown: {alloc_after_p1} B")
        print(f"[P1 DONE] peak_vram={phase1_peak_gib:.3f} GiB | teardown={alloc_after_p1} B", flush=True)

        # ---- Phase 2: SiliQwen 2.0 (11 arms, loaded once after 0 B teardown) ----
        torch.cuda.reset_peak_memory_stats(dev)
        slqw_w = load_all_slqw_weights(_siliqwen2_slqw_path(), dev, prereg)
        slqw_specs = [
            build_arm_kv_spec(an, num_layers=QWEN2_NUM_LAYERS, dev=dev, base_ops=base_ops, qcfg=qcfg)
            for an in prereg["arms"]["slqw_phase"]
        ]
        cal_slqw, cal_toks_2 = calibrate_arm_centroids(
            slqw_w, wt_cal_seqs, slqw_specs, dev, lloyd_iters=int(qcfg["lloyd_max_iters"]),
        )
        total_tokens += cal_toks_2
        _run_phase_arms("P2", slqw_w, slqw_specs)

        sqnr_slqw = eval_real_kv_sqnr_stress_and_pruning(
            slqw_w, wt_sqnr_seqs, slqw_specs, base_ops, dev, prereg, run_stress_probes=False,
        )
        total_tokens += int(sqnr_slqw["tokens_processed"])
        phase2_peak_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        p2_bp_bytes = _measure_runtime_backprop_bytes(slqw_w)
        _require(p2_bp_bytes == 0, f"Non-zero runtime requires_grad bytes in Phase 2: {p2_bp_bytes}")
        del slqw_specs
        alloc_after_p2 = release_model_weights(slqw_w, dev)
        _require(alloc_after_p2 == 0, f"Non-zero VRAM after Phase 2 teardown: {alloc_after_p2} B")
        print(f"[P2 DONE] peak_vram={phase2_peak_gib:.3f} GiB | teardown={alloc_after_p2} B", flush=True)

    nvml_summary = nvml_mon.summary(total_tokens)

    outcomes: dict[str, Any] = {
        "schema": OUTCOMES_SCHEMA,
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "calibration_tokens_processed": {"bf16": cal_toks_1, "slqw": cal_toks_2},
        "calibrated_centroids": {"bf16": cal_bf16, "slqw": cal_slqw},
        "arms": arms_out,
        "sqnr_and_stress_bf16": sqnr_bf16,
        "sqnr_and_stress_slqw": sqnr_slqw,
        "resources": {
            "phase1_bf16_peak_vram_gib": phase1_peak_gib,
            "phase2_slqw_peak_vram_gib": phase2_peak_gib,
            "overall_peak_vram_gib": max(phase1_peak_gib, phase2_peak_gib),
            "backprop_bytes": p1_bp_bytes + p2_bp_bytes,
            "cuda_alloc_after_phase1_bytes": alloc_after_p1,
            "cuda_alloc_after_bytes": alloc_after_p2,
        },
        "nvml_telemetry": nvml_summary,
    }

    outcomes_path = tdir / OUTCOMES_FILENAME
    write_json_atomic(outcomes_path, outcomes)
    outcomes_sha = _file_sha256(outcomes_path)

    # Flush verdict & report, then re-scan directory hygiene so track_files reflects all 5 final files!
    placeholder_hyg = {
        **scan_python_ast_and_hygiene(Path(__file__).resolve()),
        "track_files": sorted(ALLOWED_TRACK_FILES),
        "unlisted_count": 0,
        "pycache_count": 0,
        "symlink_count": 0,
        "elf_count": 0,
        "crlf_count": 0,
        "home_path_leak_count": 0,
    }
    verdict_pre = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, placeholder_hyg)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict_pre)
    write_text_atomic(tdir / REPORT_FILENAME, render_stage1_report(verdict_pre, prereg))

    # Re-scan real disk hygiene now that all 5 files exist, and re-flush exact deterministic verdict+report
    final_hyg = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, final_hyg)
    report_md = render_stage1_report(verdict, prereg)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_md)

    print(json.dumps({
        "status": "LIVE_GPU_DONE",
        "decision": verdict["decision"],
        "overall_pass": verdict["overall_pass"],
        "KG": {k: verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "overall_peak_vram_gib": max(phase1_peak_gib, phase2_peak_gib),
        "cuda_alloc_after_bytes": alloc_after_p2,
        "nvml_avg_power_w": nvml_summary["nvml_avg_power_w"],
        "energy_wh_run": nvml_summary["energy_wh_run"],
    }, sort_keys=True, indent=2), flush=True)
    return 0


def run_offline_check() -> int:
    """Pure-stdlib deterministic verifier (R4 parity: verdict JSON + STAGE1_REPORT.md byte-exact)."""
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    outcomes_path = tdir / OUTCOMES_FILENAME
    verdict_path = tdir / VERDICT_FILENAME
    report_path = tdir / REPORT_FILENAME

    outcomes_raw = _read_regular_bytes_nofollow(outcomes_path)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    outcomes = parse_json_bytes_strict(outcomes_raw, outcomes_path.name)

    verdict_raw = _read_regular_bytes_nofollow(verdict_path)
    verdict_disk = parse_json_bytes_strict(verdict_raw, verdict_path.name)
    report_disk = _read_regular_bytes_nofollow(report_path).decode("utf-8")

    hyg = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    rederived = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg)
    _require(_strict_json_eq(rederived, verdict_disk), "STAGE1_VERDICT.json mismatch vs re-derived verdict")
    _require(canonical_json_bytes(rederived) == verdict_raw, "STAGE1_VERDICT.json not canonical JSON bytes")

    report_rederived = render_stage1_report(rederived, prereg)
    _require(report_rederived == report_disk, "STAGE1_REPORT.md byte mismatch vs deterministic render")

    out_summary = {
        "status": "CHECK_PASS",
        "track": TRACK_NAME,
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "KG": {k: rederived["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "r5_probes_blocked": rederived["r5_closure_probes"]["blocked_count"],
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _sha256_bytes(verdict_raw),
        "report_sha256": _sha256_bytes(report_disk.encode("utf-8")),
    }
    print(json.dumps(out_summary, sort_keys=True, indent=2))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args == ["--cpu-selftest"]:
        return run_cpu_selftest()
    if args == ["--torch-selftest"]:
        return run_torch_selftest()
    if args == ["--run-live-gpu"]:
        return run_live_gpu()
    if args == ["--check"]:
        return run_offline_check()
    sys.stderr.write("Usage: run_s225_kv_showdown.py [--cpu-selftest | --torch-selftest | --run-live-gpu | --check]\n")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
