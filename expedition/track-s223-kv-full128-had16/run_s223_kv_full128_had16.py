#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S223 (EXP-Q105f / S222 SOP-22 Full-128D Unlock):
Full-128D H_8_Had16_3 = (H_8 kron I_16) . diag(s) . (I_8 kron Had.16.3) RHT
(exact orthogonal Q^T Q = I_128, flat +-1/sqrt(128) entries, spike crest = 1.0)
at 3b K / 2b V (2.5625 bpw, 6.2439x) and 3b K / 3b V (3.0625 bpw, 5.2245x, ZERO sink)
with exact 0-bpw Linear-RoPE k_bias separation on RTX 3080 Qwen2.5-1.5B & SiliQwen 2.0.

MANDATORY K-06 LIVE GPU WRAPPER:
  time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    python3 -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/Projects/expedition/track-s223-kv-full128-had16/run_s223_kv_full128_had16.py" \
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

TRACK_NAME = "S223"
EXPERIMENT_ID = "EXP-Q105f"
PREREG_FILENAME = "PREREGISTRATION.md"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "b05956c50fd4b6f57140232255bafc000c702b2efe1ec60e6b7756bb3e5a05ef"
PINNED_ARC_PARQUET_SHA256 = "62f03257e737aed263f55c6abf87c7bb0028a44a6bdd2a26eb1279eb42c1d1e9"
PINNED_ARC_EVAL_SEED = 206004
PINNED_ARC_EVAL_ITEMS = 300
PINNED_ARC_EXACT_LEN_BATCHES = 98
PINNED_ARC_TOKENS_PER_ARM = 47741
PREREG_SCHEMA = "aletheia.prereg.w26.s223_kv_full128_had16.v1"
OUTCOMES_SCHEMA = "aletheia.outcomes.w26.s223_kv_full128_had16.v1"
VERDICT_SCHEMA = "aletheia.verdict.w26.s223_kv_full128_had16.v1"
MAX_JSON_NUM_CHARS = 64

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
    """Raised when explicit-BOS contract is violated."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _require_finite(val: Any, label: str) -> float:
    _require(not isinstance(val, bool) and isinstance(val, (int, float)), f"Non-numeric {label}: {val!r}")
    out = float(val)
    _require(math.isfinite(out), f"Non-finite {label}: {val!r}")
    return out


def _require_strict_int(val: Any, label: str) -> int:
    _require(type(val) is int, f"Non-integer {label}: {val!r} ({type(val).__name__})")
    return val


def _require_strict_bool(val: Any, label: str) -> bool:
    _require(type(val) is bool, f"Non-boolean {label}: {val!r} ({type(val).__name__})")
    return val


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        return math.isfinite(a) and math.isfinite(b) and a == b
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
    st = os.lstat(str(resolved))
    _require(stat.S_ISREG(st.st_mode), f"Invalid HF blob target: {path.name}", HygieneError)
    fd = _open_regular_nofollow(resolved, os.O_RDONLY)
    os.close(fd)
    return resolved


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(k not in out, f"Duplicate JSON key: {k}", HygieneError)
        out[k] = v
    return out


def _reject_nonfinite_const(tok: str) -> Any:
    raise HygieneError(f"Non-finite JSON constant rejected: {tok}")


def _parse_json_int_bounded(tok: str) -> int:
    _require(len(tok) <= MAX_JSON_NUM_CHARS, f"Oversized JSON integer token ({len(tok)} chars)", HygieneError)
    return int(tok)


def _parse_json_float_bounded(tok: str) -> float:
    _require(len(tok) <= MAX_JSON_NUM_CHARS, f"Oversized JSON float token ({len(tok)} chars)", HygieneError)
    val = float(tok)
    _require(math.isfinite(val), f"Non-finite JSON float token: {tok}", HygieneError)
    return val


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    try:
        return json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
            parse_int=_parse_json_int_bounded,
            parse_float=_parse_json_float_bounded,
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
    _require(isinstance(cfg, dict), f"PREREG JSON root must be object in {md_path.name}")
    _require(cfg.get("schema") == PREREG_SCHEMA, f"PREREG schema mismatch: {cfg.get('schema')!r}")
    _require(cfg.get("track") == TRACK_NAME, f"PREREG track mismatch: {cfg.get('track')!r}")
    _require(cfg.get("experiment") == EXPERIMENT_ID, f"PREREG experiment mismatch: {cfg.get('experiment')!r}")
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
        dir_fd = _open_dir_nofollow(parent)
        try:
            os.fsync(dir_fd)
        finally:
            os.close(dir_fd)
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
# Hardened AST & Recursive/ELF Text Hygiene Scanners (AUDIT-S220-R1 Day 1)
# ---------------------------------------------------------------------------

def _leak_needles() -> tuple[str, ...]:
    user_name = Path.home().name
    return (
        "/ho" + "me/" + user_name,
        "/Us" + "ers/" + user_name,
    )


def _backprop_needles() -> tuple[str, ...]:
    return ("back" + "ward(", "auto" + "grad.grad(")


def _iter_compound_blocks(st: ast.stmt) -> list[Sequence[ast.stmt]]:
    blocks: list[Sequence[ast.stmt]] = []
    if isinstance(st, (ast.If, ast.For, ast.AsyncFor, ast.While)):
        blocks.extend((st.body, st.orelse))
    elif isinstance(st, (ast.With, ast.AsyncWith)):
        blocks.append(st.body)
    elif isinstance(st, ast.Try) or (hasattr(ast, "TryStar") and isinstance(st, ast.TryStar)):
        blocks.append(st.body)
        for handler in st.handlers:
            blocks.append(handler.body)
        blocks.extend((st.orelse, st.finalbody))
    elif hasattr(ast, "Match") and isinstance(st, ast.Match):
        for case in st.cases:
            blocks.append(case.body)
    return blocks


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

        def _scan_block(block: Sequence[ast.stmt]) -> None:
            for st in block:
                if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    if st.name in seen:
                        dup_defs.append(f"{scope_prefix}{st.name}")
                    seen.add(st.name)
                    _check_scope(st.body, f"{scope_prefix}{st.name}.")
                else:
                    for child_block in _iter_compound_blocks(st):
                        _scan_block(child_block)

        _scan_block(stmts)

    _check_scope(tree.body, "")

    def _joined_str_const(js: ast.JoinedStr) -> str:
        def _const_str(expr: ast.AST) -> str:
            if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
                return expr.value
            if isinstance(expr, ast.FormattedValue):
                return _const_str(expr.value)
            if isinstance(expr, ast.JoinedStr):
                return "".join(_const_str(v) for v in expr.values)
            if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
                return _const_str(expr.left) + _const_str(expr.right)
            return ""

        return "".join(_const_str(v) for v in js.values)

    bw_name = "back" + "ward"
    ag_name = "auto" + "grad"
    forbidden_attrs = {bw_name, "grad", ag_name}
    forbidden_dynamic = {
        "getattr", "setattr", "delattr", "__import__",
        "attrgetter", "import_module", "__getattribute__",
        "eval", "exec", "compile",
    }
    re_shadowed = False
    allowed_getattr_name_ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id == "re" and isinstance(node.ctx, ast.Store):
            re_shadowed = True
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            if any(alias.asname == "re" for alias in node.names):
                re_shadowed = True
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "getattr":
            if (
                not node.keywords
                and len(node.args) >= 2
                and isinstance(node.args[1], ast.Constant)
                and isinstance(node.args[1].value, str)
                and node.args[1].value not in forbidden_attrs
            ):
                allowed_getattr_name_ids.add(id(node.func))

    def _is_safe_re_compile(attr_node: ast.Attribute) -> bool:
        return (
            not re_shadowed
            and attr_node.attr == "compile"
            and isinstance(attr_node.value, ast.Name)
            and attr_node.value.id == "re"
        )

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Attribute) and node.attr in forbidden_attrs | forbidden_dynamic:
            if not _is_safe_re_compile(node):
                bad_calls += 1
        elif isinstance(node, ast.Name):
            if node.id in (bw_name, ag_name):
                bad_calls += 1
            elif node.id in forbidden_dynamic and id(node) not in allowed_getattr_name_ids:
                bad_calls += 1
        elif isinstance(node, ast.Import):
            if any(
                ag_name in alias.name
                or any(part in forbidden_attrs | forbidden_dynamic for part in alias.name.split("."))
                or (alias.asname is not None and alias.asname in forbidden_attrs | forbidden_dynamic)
                for alias in node.names
            ):
                bad_calls += 1
        elif isinstance(node, ast.ImportFrom):
            mod_parts = set(node.module.split(".")) if node.module else set()
            if (
                (node.module and ag_name in node.module)
                or not mod_parts.isdisjoint(forbidden_attrs | forbidden_dynamic)
                or any(
                    alias.name in forbidden_attrs | forbidden_dynamic
                    or (alias.asname is not None and alias.asname in forbidden_attrs | forbidden_dynamic)
                    for alias in node.names
                )
            ):
                bad_calls += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            if node.value in (bw_name, ag_name, f"{ag_name}.grad"):
                bad_calls += 1
        elif isinstance(node, ast.JoinedStr):
            joined_const = _joined_str_const(node)
            if bw_name in joined_const or ag_name in joined_const or f"{ag_name}.grad" in joined_const:
                bad_calls += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Attribute) and fn.attr in forbidden_attrs | forbidden_dynamic:
                if not _is_safe_re_compile(fn):
                    bad_calls += 1
            elif isinstance(fn, ast.Name) and fn.id in forbidden_dynamic and id(fn) not in allowed_getattr_name_ids:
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
    _require(not tdir.is_symlink() and tdir.is_dir(), f"Invalid track dir: {tdir}", HygieneError)
    dir_fd = _open_dir_nofollow(tdir)
    os.close(dir_fd)

    weight_exts = {
        ".slgb", ".slqw", ".safetensors", ".bin", ".pt", ".pth",
        ".gguf", ".slqi", ".ckpt", ".onnx", ".npy", ".npz", ".pkl", ".pickle",
    }
    text_exts = {".py", ".json", ".md", ".sh", ".txt", ".yaml", ".yml", ".toml", ".cfg", ".ini", ".csv", ".tsv"}
    needles = _leak_needles()
    needle_bytes = tuple(n.encode("utf-8") for n in needles)

    for dirpath, dirnames, filenames in os.walk(str(tdir), topdown=True, followlinks=False):
        dirnames[:] = sorted(dirnames)
        for dname in dirnames:
            dp = Path(dirpath) / dname
            rel_d = dp.relative_to(tdir)
            if dname.lower() == "__pycache__":
                raise HygieneError(f"Forbidden pycache artifact in track dir: {rel_d}")
            _require(not dp.is_symlink(), f"Symlink forbidden in track dir: {rel_d}", HygieneError)
        for fname in sorted(filenames):
            fp = Path(dirpath) / fname
            rel_f = fp.relative_to(tdir)
            if fname.lower().endswith((".pyc", ".pyo")):
                raise HygieneError(f"Forbidden pycache artifact in track dir: {rel_f}")
            _require(not fp.is_symlink(), f"Symlink forbidden in track dir: {rel_f}", HygieneError)
            _require(fp.suffix.lower() not in weight_exts, f"Weight binary forbidden in track dir: {rel_f}", HygieneError)
            raw = _read_regular_bytes_nofollow(fp)
            _require(not raw.startswith(b"\x7fELF"), f"ELF binary forbidden in track dir: {rel_f}", HygieneError)
            _require(b"\r" not in raw, f"CR byte found in {rel_f}", HygieneError)
            for nb in needle_bytes:
                _require(nb not in raw, f"Home path leak found in {rel_f}", HygieneError)
            if fp.suffix.lower() in text_exts:
                txt = raw.decode("utf-8")
                for needle in needles:
                    _require(needle not in txt, f"Home path leak found in {rel_f}", HygieneError)
            elif b"\x00" not in raw:
                try:
                    txt = raw.decode("utf-8")
                except UnicodeDecodeError:
                    txt = ""
                if txt:
                    for needle in needles:
                        _require(needle not in txt, f"Home path leak found in {rel_f}", HygieneError)
    return {
        "zero_home_leaks_dir": True,
        "zero_crlf_dir": True,
        "zero_weight_files_in_track": True,
        "zero_pycache": True,
    }


# ---------------------------------------------------------------------------
# Pure-Stdlib Exact Algebra Proofs (Linear-RoPE, Full-128D H_8_Had16_3, bpw)
# ---------------------------------------------------------------------------

def splitmix64_next(state: int) -> tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = z ^ (z >> 31)
    return state, z


def make_rademacher_diag(seed: int, n: int) -> list[int]:
    st = int(seed) & 0xFFFFFFFFFFFFFFFF
    out: list[int] = []
    for _ in range(int(n)):
        st, val = splitmix64_next(st)
        out.append(1 if (val & 1) == 0 else -1)
    return out


def _apply_rope_exact_q(vec: Sequence[Fraction], cos_h: Sequence[Fraction], sin_h: Sequence[Fraction]) -> list[Fraction]:
    half = len(vec) // 2
    out = [Fraction(0)] * len(vec)
    for i in range(half):
        x0 = vec[i]
        x1 = vec[i + half]
        c = cos_h[i]
        s = sin_h[i]
        out[i] = x0 * c - x1 * s
        out[i + half] = x1 * c + x0 * s
    return out


def exact_streaming_kv_bytes_per_head(
    seq_len: int,
    *,
    mode: str,
    k_bits: int,
    v_bits: int,
    k_layout: str,
    sink_tokens: int,
) -> tuple[int, int]:
    """Exact analytical K and V bytes per (layer, batch, kv_head) at seq_len."""
    l_tot = _require_strict_int(seq_len, "seq_len")
    _require(l_tot >= 0, f"Negative seq_len forbidden: {l_tot}")
    if mode == "bf16":
        return l_tot * 256, l_tot * 256
    sn = _require_strict_int(sink_tokens, "sink_tokens")
    _require(0 <= sn <= l_tot, f"Invalid sink_tokens={sn} for seq_len={l_tot}")
    body = l_tot - sn
    _require(k_layout == "per_token", f"Expected per_token layout, got {k_layout}")
    _require(k_bits in (2, 3), f"Unsupported k_bits: {k_bits}")
    _require(v_bits in (2, 3), f"Unsupported v_bits: {v_bits}")
    k_vec_b = 49 if k_bits == 3 else 33
    v_vec_b = 49 if v_bits == 3 else 33
    return sn * 256 + body * k_vec_b, sn * 256 + body * v_vec_b


def exact_streaming_kv_bytes_per_head_after_decode(
    prefill_len: int,
    decode_appends: int,
    *,
    mode: str,
    k_bits: int,
    v_bits: int,
    k_layout: str,
    sink_tokens: int,
) -> tuple[int, int]:
    """Exact analytical K and V bytes per head after prefill_len + decode_appends appends."""
    l_pre = _require_strict_int(prefill_len, "prefill_len")
    n_dec = _require_strict_int(decode_appends, "decode_appends")
    _require(l_pre >= 0 and n_dec >= 0, f"Negative decode lengths forbidden: {l_pre}, {n_dec}")
    return exact_streaming_kv_bytes_per_head(
        l_pre + n_dec,
        mode=mode,
        k_bits=k_bits,
        v_bits=v_bits,
        k_layout=k_layout,
        sink_tokens=sink_tokens,
    )


def verify_exact_algebra_and_bpw(
    d_seed_base: int,
    s_seed_base: int,
    ref_len: int = 2048,
    decode_appends: int = 11,
) -> dict[str, Any]:
    """Pure-stdlib exact proof of Linear-RoPE, Full-128D H_8_Had16_3 flatness+ortho, S222 crest, and exact bpw."""
    # 1. Exact Q Linear-RoPE identity
    st = 223001
    pythag = (
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(15, 17)),
        (Fraction(7, 25), Fraction(24, 25)),
    )
    for t_idx in range(6):
        w_vec: list[Fraction] = []
        b_vec: list[Fraction] = []
        for _ in range(128):
            st, r1 = splitmix64_next(st)
            st, r2 = splitmix64_next(st)
            w_vec.append(Fraction((int(r1 % 201) - 100), 16))
            b_vec.append(Fraction((int(r2 % 2001) - 1000), 8))
        cos_h = [pythag[(t_idx + i) % 4][0] for i in range(64)]
        sin_h = [pythag[(t_idx + i) % 4][1] for i in range(64)]
        lhs = _apply_rope_exact_q([w + b for w, b in zip(w_vec, b_vec)], cos_h, sin_h)
        rhs = [a + b for a, b in zip(_apply_rope_exact_q(w_vec, cos_h, sin_h), _apply_rope_exact_q(b_vec, cos_h, sin_h))]
        _require(lhs == rhs, f"Exact Q Linear-RoPE violation at trial {t_idx}")

    # 2. Exact 16D Had.16.3 orthogonality & Sylvester Walsh-16 row overlap count
    for i in range(16):
        for j in range(16):
            d_h163 = sum(SLOANE_HAD_16_3_INT[i][k] * SLOANE_HAD_16_3_INT[j][k] for k in range(16))
            _require(d_h163 == (16 if i == j else 0), f"Had.16.3 orthogonality failed at ({i},{j})")
    sylv_row_set = {tuple(row) for row in SYLVESTER_H16_INT}
    shared_walsh_rows = sum(1 for row in SLOANE_HAD_16_3_INT if tuple(row) in sylv_row_set)
    _require(shared_walsh_rows == 9, f"Unexpected Had.16.3 shared Walsh-16 rows: {shared_walsh_rows}")

    # 3. Exact Full-128D H_8_Had16_3 bare & RHT integer orthogonality and flat +-1 entries
    s_diag = make_rademacher_diag(int(s_seed_base), 128)
    d_diag = make_rademacher_diag(int(d_seed_base), 128)

    m_bare: list[list[int]] = [[0] * 128 for _ in range(128)]
    m_rht: list[list[int]] = [[0] * 128 for _ in range(128)]
    for b_r in range(8):
        for r_in in range(16):
            row_idx = b_r * 16 + r_in
            for b_c in range(8):
                h8_s = SYLVESTER_H8_INT[b_r][b_c] * s_diag[b_c * 16 + r_in]
                for c_in in range(16):
                    col_idx = b_c * 16 + c_in
                    v_bare = h8_s * SLOANE_HAD_16_3_INT[r_in][c_in]
                    v_rht = v_bare * d_diag[col_idx]
                    _require(v_bare in (-1, 1) and v_rht in (-1, 1), f"Non-flat entry at ({row_idx},{col_idx})")
                    m_bare[row_idx][col_idx] = v_bare
                    m_rht[row_idx][col_idx] = v_rht

    for i in range(128):
        for j in range(128):
            dot_b = sum(m_bare[i][k] * m_bare[j][k] for k in range(128))
            dot_r = sum(m_rht[i][k] * m_rht[j][k] for k in range(128))
            dot_rt = sum(m_rht[k][i] * m_rht[k][j] for k in range(128))
            tgt = 128 if i == j else 0
            _require(dot_b == tgt, f"H_8_Had16_3 bare ortho failed at ({i},{j}): {dot_b}")
            _require(dot_r == tgt and dot_rt == tgt, f"H_8_Had16_3 RHT ortho failed at ({i},{j}): {dot_r}/{dot_rt}")

    # 4. Exact S222 (H_8 kron Had.16.3) * diag(d) * (I_8 kron H_16) ortho & max spike crest
    m_s222: list[list[int]] = [[0] * 128 for _ in range(128)]
    max_s222_abs = 0
    for b_r in range(8):
        for r_in in range(16):
            row_idx = b_r * 16 + r_in
            for b_c in range(8):
                h8_val = SYLVESTER_H8_INT[b_r][b_c]
                for c_in in range(16):
                    s_val = 0
                    for m_idx in range(16):
                        s_val += SLOANE_HAD_16_3_INT[r_in][m_idx] * d_diag[b_c * 16 + m_idx] * SYLVESTER_H16_INT[m_idx][c_in]
                    v_s = h8_val * s_val
                    m_s222[row_idx][b_c * 16 + c_in] = v_s
                    if abs(v_s) > max_s222_abs:
                        max_s222_abs = abs(v_s)
    for i in range(128):
        for j in range(128):
            dot_s = sum(m_s222[i][k] * m_s222[j][k] for k in range(128))
            _require(dot_s == (2048 if i == j else 0), f"S222 128D ortho failed at ({i},{j}): {dot_s}")
    # Since column L2^2 = 2048 -> RMS = sqrt(2048/128) = 4, spike crest = max_s222_abs / 4
    s222_max_spike_crest = float(Fraction(max_s222_abs, 4))
    _require(s222_max_spike_crest >= 2.0, f"Expected S222 non-flat spike crest >= 2.0, got {s222_max_spike_crest}")

    # 5. Exact 3-bit & 2-bit bit-packing bijections
    for trial in range(16):
        c3 = [(trial * 7 + k * 3 + 1) & 7 for k in range(8)]
        bits24 = 0
        for k, qv in enumerate(c3):
            bits24 |= qv << (3 * k)
        b0, b1, b2 = bits24 & 0xFF, (bits24 >> 8) & 0xFF, (bits24 >> 16) & 0xFF
        rec24 = b0 | (b1 << 8) | (b2 << 16)
        _require([(rec24 >> (3 * k)) & 7 for k in range(8)] == c3, f"3-bit pack bijection failed at {trial}")
        c2 = [(trial * 5 + k) & 3 for k in range(4)]
        byte8 = c2[0] | (c2[1] << 2) | (c2[2] << 4) | (c2[3] << 6)
        _require([byte8 & 3, (byte8 >> 2) & 3, (byte8 >> 4) & 3, (byte8 >> 6) & 3] == c2, f"2-bit pack bijection failed at {trial}")

    # 6. Exact bpw / compression arithmetic (3bK/2bV and 3bK/3bV, sink=0)
    bf16_l = int(ref_len) * 512
    bf16_fin = (int(ref_len) + int(decode_appends)) * 512

    k3_pre, v2_pre = exact_streaming_kv_bytes_per_head(
        ref_len, mode="kv_quant", k_bits=3, v_bits=2, k_layout="per_token", sink_tokens=0
    )
    k3_fin, v2_fin = exact_streaming_kv_bytes_per_head_after_decode(
        ref_len, decode_appends, mode="kv_quant", k_bits=3, v_bits=2, k_layout="per_token", sink_tokens=0
    )
    p_bpw_q = Fraction((k3_pre + v2_pre) * 16, bf16_l)
    p_comp_q = Fraction(bf16_l, k3_pre + v2_pre)
    p_fin_q = Fraction((k3_fin + v2_fin) * 16, bf16_fin)
    _require(p_bpw_q == Fraction(41, 16) and p_fin_q == Fraction(41, 16), f"Primary 3b/2b bpw != 41/16: {p_bpw_q}")
    _require(p_comp_q == Fraction(256, 41), f"Primary 3b/2b comp != 256/41: {p_comp_q}")

    k3c_pre, v3c_pre = exact_streaming_kv_bytes_per_head(
        ref_len, mode="kv_quant", k_bits=3, v_bits=3, k_layout="per_token", sink_tokens=0
    )
    k3c_fin, v3c_fin = exact_streaming_kv_bytes_per_head_after_decode(
        ref_len, decode_appends, mode="kv_quant", k_bits=3, v_bits=3, k_layout="per_token", sink_tokens=0
    )
    c_bpw_q = Fraction((k3c_pre + v3c_pre) * 16, bf16_l)
    c_comp_q = Fraction(bf16_l, k3c_pre + v3c_pre)
    c_fin_q = Fraction((k3c_fin + v3c_fin) * 16, bf16_fin)
    _require(c_bpw_q == Fraction(49, 16) and c_fin_q == Fraction(49, 16), f"Ceiling 3b/3b bpw != 49/16: {c_bpw_q}")
    _require(c_comp_q == Fraction(256, 49), f"Ceiling 3b/3b comp != 256/49: {c_comp_q}")

    return {
        "linear_rope_exact_q_verified": True,
        "had163_16d_exact_orthogonal": True,
        "had163_walsh_shared_rows": shared_walsh_rows,
        "h8_had163_bare_exact_orthogonal": True,
        "h8_had163_rht_exact_orthogonal": True,
        "h8_had163_flat_pm1_entries_verified": True,
        "h8_had163_max_spike_crest": 1.0,
        "s222_had163_128d_exact_orthogonal": True,
        "s222_max_spike_crest": s222_max_spike_crest,
        "pack_3bit_bijection_verified": True,
        "pack_2bit_bijection_verified": True,
        "k_bias_extra_bpw": 0.0,
        "primary_k_bpw": 3.0625,
        "primary_v_bpw": 2.0625,
        "primary_kv_bpw": float(p_bpw_q),
        "primary_kv_bpw_exact": f"{p_bpw_q.numerator}/{p_bpw_q.denominator}",
        "primary_compression": float(p_comp_q),
        "primary_l2048_kv_bytes_per_head": k3_pre + v2_pre,
        "primary_l2059_kv_bytes_per_head": k3_fin + v2_fin,
        "ceiling_k_bpw": 3.0625,
        "ceiling_v_bpw": 3.0625,
        "ceiling_kv_bpw": float(c_bpw_q),
        "ceiling_kv_bpw_exact": f"{c_bpw_q.numerator}/{c_bpw_q.denominator}",
        "ceiling_compression": float(c_comp_q),
        "ceiling_l2048_kv_bytes_per_head": k3c_pre + v3c_pre,
        "ceiling_l2059_kv_bytes_per_head": k3c_fin + v3c_fin,
    }


def exact_mcnemar_one_sided_gt(a_bits: Sequence[int], b_bits: Sequence[int]) -> dict[str, Any]:
    """Exact one-sided McNemar binomial test for H1: P(A=1,B=0) > P(A=0,B=1)."""
    _require(len(a_bits) == len(b_bits) and len(a_bits) > 0, "Mismatched binary outcome lengths")
    n = len(a_bits)
    b_cnt = 0
    c_cnt = 0
    for a, b in zip(a_bits, b_bits):
        ai = _require_strict_int(a, "mcnemar_a")
        bi = _require_strict_int(b, "mcnemar_b")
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
    mean_a = sum(_require_strict_int(x, "mcnemar_a") for x in a_bits) / float(n)
    mean_b = sum(_require_strict_int(x, "mcnemar_b") for x in b_bits) / float(n)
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
# Hardened Live NVML Energy Telemetry Monitor (M6 + L5)
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler with thread-safe lock and bounded join prior to nvmlShutdown."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        _require(math.isfinite(self.sample_hz) and self.sample_hz > 0.0, "NVML sample_hz must be > 0")
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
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
        rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
        if rc != 0:
            lib.nvmlShutdown()
            raise GateFailureError("nvmlDeviceGetHandleByIndex_v2 failed")
        self._lib = lib
        self._stop_event.clear()
        with self._lock:
            self.samples_mw.clear()
            self.temps_c.clear()
        self._exited = False
        self.t_start = time.monotonic()

        def _poll() -> None:
            pw = ctypes.c_uint()
            tp = ctypes.c_uint()
            period = 1.0 / self.sample_hz
            while not self._stop_event.is_set():
                if lib.nvmlDeviceGetPowerUsage(self._handle, ctypes.byref(pw)) == 0:
                    with self._lock:
                        self.samples_mw.append(int(pw.value))
                if lib.nvmlDeviceGetTemperature(self._handle, ctypes.c_uint(0), ctypes.byref(tp)) == 0:
                    with self._lock:
                        self.temps_c.append(int(tp.value))
                self._stop_event.wait(period)

        self._thread = threading.Thread(target=_poll, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop_event.set()
        hung = False
        if self._thread is not None:
            deadline = time.monotonic() + 5.0
            while self._thread.is_alive() and time.monotonic() < deadline:
                self._thread.join(timeout=min(0.5, max(0.0, deadline - time.monotonic())))
            hung = self._thread.is_alive()
        self.t_end = time.monotonic()
        if hung:
            raise GateFailureError("NVML poller thread hung prior to nvmlShutdown")
        if self._lib is not None:
            rc = int(self._lib.nvmlShutdown())
            self._lib = None
            if exc_type is None:
                _require(rc == 0, f"nvmlShutdown failed with rc={rc}")
        self._exited = True

    def summary(self, tokens: int) -> dict[str, Any]:
        _require(self._exited, "NvmlEnergyMonitor.summary() must run strictly AFTER __exit__")
        _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps")
        tok = _require_strict_int(tokens, "nvml_tokens")
        _require(tok > 0, f"NVML tokens must be > 0, got {tok}")
        dur = float(self.t_end - self.t_start)
        _require(dur > 0.0, f"NVML duration must be > 0, got {dur}")
        with self._lock:
            samples = list(self.samples_mw)
            temps = list(self.temps_c)
        n_samp = len(samples)
        _require(n_samp >= 1, "Zero NVML samples captured")
        _require(len(temps) >= 1, "Zero NVML temperature samples captured")
        avg_w = (sum(samples) / float(n_samp)) * 1e-3
        _require(avg_w > 0.0, f"NVML avg power must be > 0, got {avg_w}")
        energy_j = avg_w * dur
        _require(energy_j > 0.0, f"NVML energy must be > 0, got {energy_j}")
        peak_t = float(max(temps))
        mean_t = float(sum(temps) / float(len(temps)))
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
            "energy_tok_per_j": float(tok) / energy_j,
            "energy_wh_run": energy_j / 3600.0,
            "gpu_temp_c": peak_t,
            "gpu_temp_mean_c": mean_t,
        }


# ---------------------------------------------------------------------------
# Hardened SafeTensors Reader & Exact .slqw v2 Dequant Loader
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

        _require(name in self.header, f"Missing tensor {name} in safetensors header")
        meta = self.header[name]
        _require(isinstance(meta, dict), f"Bad metadata for {name}")
        _require(meta.get("dtype") == "BF16", f"Expected BF16 tensor for {name}, got {meta.get('dtype')}")
        shape_raw = meta.get("shape")
        _require(isinstance(shape_raw, list) and len(shape_raw) >= 1, f"Invalid shape for {name}")
        shape = [_require_strict_int(d, f"{name}.shape") for d in shape_raw]
        _require(all(d > 0 for d in shape), f"Non-positive shape dim for {name}: {shape}")
        offsets = meta.get("data_offsets")
        _require(isinstance(offsets, list) and len(offsets) == 2, f"Invalid data_offsets for {name}")
        off0 = _require_strict_int(offsets[0], f"{name}.offset0")
        off1 = _require_strict_int(offsets[1], f"{name}.offset1")
        nbytes = off1 - off0
        _require(off0 >= 0 and nbytes > 0 and self.data_base + off1 <= self.file_bytes, f"Invalid offsets for {name}")
        _require(nbytes == math.prod(shape) * 2, f"Shape/bytes mismatch for {name}: {nbytes} vs {math.prod(shape) * 2}")
        raw = bytearray(nbytes)
        mv = memoryview(raw)
        got = 0
        while got < nbytes:
            chunk = os.pread(self.fd, min(nbytes - got, 16 << 20), self.data_base + off0 + got)
            _require(bool(chunk), f"Short pread on {name}")
            mv[got : got + len(chunk)] = chunk
            got += len(chunk)
        arr = np.frombuffer(raw, dtype=np.uint16).reshape(tuple(shape))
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
        _require(math.isfinite(_rms_eps) and abs(_rms_eps - QWEN2_RMS_NORM_EPS) < 1e-9, f"Bad SLQW rms_eps: {_rms_eps}")
        _require(math.isfinite(_rope_theta) and abs(_rope_theta - QWEN2_ROPE_THETA) < 1e-3, f"Bad SLQW rope_theta: {_rope_theta}")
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
        _require(
            float((inv_freq_cpu - build_qwen2_rope_inv_freq()).abs().max().item()) < 1e-6,
            "SLQW inv_freq mismatch vs Qwen2.5 theta=1e6",
        )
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
        if dev.type == "cuda":
            torch.cuda.empty_cache()
        layers: list[dict[str, Any]] = []
        for l_idx in range(QWEN2_NUM_LAYERS):
            lay = layers_meta[l_idx]
            layers.append(
                {
                    "in_nw": nb_f32[lay[10] : lay[10] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "pa_nw": nb_f32[lay[11] : lay[11] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    # Keep BF16 bias parity with BF16 Qwen2.5 weights before FP32 RoPE separation.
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
# Arm Config Table, Full-128D H_8_Had16_3 Operators, Exact 3b/2b Packers
# ---------------------------------------------------------------------------

ARM_CONFIG_TABLE: dict[str, dict[str, Any]] = {
    "bf16_kv": {
        "mode": "bf16", "k_bits": 16, "v_bits": 16, "k_layout": "none",
        "k_rot": "none", "v_rot": "none", "k_bias_sep": False, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "s222_blk16_had163_k3v2": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "had163_s222", "v_rot": "had163_s222", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "sylv_rht_h128_k3v2": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "sylvester_rht", "v_rot": "sylvester_rht", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "primary_full128_h8had163_k3v2": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "h8_had163_rht", "v_rot": "h8_had163_rht", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "ceiling_full128_h8had163_k3v3": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 3, "k_layout": "per_token",
        "k_rot": "h8_had163_rht", "v_rot": "h8_had163_rht", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "r5_wrong_inv_decoy_k3v2": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "r5_decoy", "v_rot": "r5_decoy", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": -1.0,
    },
    "slqw_bf16_kv": {
        "mode": "bf16", "k_bits": 16, "v_bits": 16, "k_layout": "none",
        "k_rot": "none", "v_rot": "none", "k_bias_sep": False, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "slqw_primary_full128_h8had163_k3v2": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "h8_had163_rht", "v_rot": "h8_had163_rht", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "slqw_ceiling_full128_h8had163_k3v3": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 3, "k_layout": "per_token",
        "k_rot": "h8_had163_rht", "v_rot": "h8_had163_rht", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "slqw_r5_wrong_inv_decoy_k3v2": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "r5_decoy", "v_rot": "r5_decoy", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": -1.0,
    },
    # Diagnostic stress-probe reference operators (not evaluated as full LLM arms)
    "unrot_k3v2_ref": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "unrot", "v_rot": "unrot", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "sylvester_h128_plain_ref": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "sylvester_h128", "v_rot": "sylvester_h128", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
    "h8_had163_bare_ref": {
        "mode": "kv_quant", "k_bits": 3, "v_bits": 2, "k_layout": "per_token",
        "k_rot": "h8_had163_bare", "v_rot": "h8_had163_bare", "k_bias_sep": True, "sink_tokens": 0, "bias_sign": 1.0,
    },
}


def _build_base_hadamard_tensors_f64() -> tuple[Any, Any, Any, Any, Any, Any]:
    import torch

    h8 = torch.tensor(SYLVESTER_H8_INT, dtype=torch.float64) / math.sqrt(8.0)
    h16 = torch.tensor(SYLVESTER_H16_INT, dtype=torch.float64) / 4.0
    h163 = torch.tensor(SLOANE_HAD_16_3_INT, dtype=torch.float64) / 4.0
    eye8 = torch.eye(8, dtype=torch.float64)
    eye16 = torch.eye(16, dtype=torch.float64)
    h128 = torch.kron(h8, h16)
    h8_kron_i16 = torch.kron(h8, eye16)
    i8_kron_h163 = torch.kron(eye8, h163)
    outer_had163_128 = torch.kron(h8, h163)
    inner_blk_h16 = torch.kron(eye8, h16)
    return h128, h8_kron_i16, i8_kron_h163, outer_had163_128, inner_blk_h16, h16


def _build_single_128d_op(
    rot_name: str,
    *,
    seed_d: int,
    seed_s: int,
    seed_r5: int,
    h128: Any,
    h8_kron_i16: Any,
    i8_kron_h163: Any,
    outer_had163_128: Any,
    inner_blk_h16: Any,
    eye128: Any,
    dev: Any,
) -> tuple[Any | None, Any | None, float, float, float]:
    import torch

    if rot_name == "unrot":
        return None, None, 0.0, 0.0, math.sqrt(128.0)
    if rot_name == "sylvester_h128":
        r_f64 = h128
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        sc = float((r_f64.abs().amax(dim=0) / r_f64.pow(2).mean(dim=0).sqrt()).max().item())
        r_t = r_f64.to(device=dev, dtype=torch.float32).contiguous()
        return r_t, r_t, o_e, o_e, sc
    if rot_name == "sylvester_rht":
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        r_f64 = h128 * d_vec.unsqueeze(0)
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        sc = float((r_f64.abs().amax(dim=0) / r_f64.pow(2).mean(dim=0).sqrt()).max().item())
        r_t = r_f64.to(device=dev, dtype=torch.float32).contiguous()
        return r_t, r_t, o_e, o_e, sc
    if rot_name == "had163_s222":
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        r_f64 = (outer_had163_128 * d_vec.unsqueeze(0)) @ inner_blk_h16
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        sc = float((r_f64.abs().amax(dim=0) / r_f64.pow(2).mean(dim=0).sqrt()).max().item())
        r_t = r_f64.to(device=dev, dtype=torch.float32).contiguous()
        return r_t, r_t, o_e, o_e, sc
    if rot_name == "h8_had163_bare":
        s_vec = torch.tensor(make_rademacher_diag(seed_s, 128), dtype=torch.float64)
        r_f64 = (h8_kron_i16 * s_vec.unsqueeze(0)) @ i8_kron_h163
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        sc = float((r_f64.abs().amax(dim=0) / r_f64.pow(2).mean(dim=0).sqrt()).max().item())
        r_t = r_f64.to(device=dev, dtype=torch.float32).contiguous()
        return r_t, r_t, o_e, o_e, sc
    if rot_name == "h8_had163_rht":
        s_vec = torch.tensor(make_rademacher_diag(seed_s, 128), dtype=torch.float64)
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        r_f64 = ((h8_kron_i16 * s_vec.unsqueeze(0)) @ i8_kron_h163) * d_vec.unsqueeze(0)
        o_e = float(torch.linalg.matrix_norm(r_f64.T @ r_f64 - eye128, ord="fro").item())
        sc = float((r_f64.abs().amax(dim=0) / r_f64.pow(2).mean(dim=0).sqrt()).max().item())
        r_t = r_f64.to(device=dev, dtype=torch.float32).contiguous()
        return r_t, r_t, o_e, o_e, sc
    if rot_name == "r5_decoy":
        s_vec = torch.tensor(make_rademacher_diag(seed_s, 128), dtype=torch.float64)
        d_vec = torch.tensor(make_rademacher_diag(seed_d, 128), dtype=torch.float64)
        base_r = ((h8_kron_i16 * s_vec.unsqueeze(0)) @ i8_kron_h163) * d_vec.unsqueeze(0)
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


def build_arm_kv_spec(
    arm_name: str,
    *,
    num_layers: int,
    dev: Any,
    d_seed_base: int,
    s_seed_base: int,
    r5_seed: int,
    lloyd_2b_init: Sequence[float],
    lloyd_3b_init: Sequence[float],
    opt_scale_iters: int = 2,
) -> dict[str, Any]:
    """Construct exact per-layer K/V rotation operators, bit-widths, and initial centroids."""
    import torch

    _require(arm_name in ARM_CONFIG_TABLE, f"Unknown arm_name: {arm_name}")
    acfg = ARM_CONFIG_TABLE[arm_name]
    if acfg["mode"] == "bf16":
        return {
            "arm_name": arm_name,
            "mode": "bf16",
            "k_bits": 16,
            "v_bits": 16,
            "k_layout": "none",
            "k_rot": "none",
            "v_rot": "none",
            "k_bias_sep": False,
            "sink_tokens": 0,
            "bias_sign": 1.0,
            "quant_calls": 0,
        }

    k_bits = int(acfg["k_bits"])
    v_bits = int(acfg["v_bits"])
    k_layout = str(acfg["k_layout"])
    k_rot = str(acfg["k_rot"])
    v_rot = str(acfg["v_rot"])

    h128, h8_kron_i16, i8_kron_h163, outer_had163_128, inner_blk_h16, _ = _build_base_hadamard_tensors_f64()
    eye128 = torch.eye(128, dtype=torch.float64)

    k_fwd: list[Any] = []
    k_inv: list[Any] = []
    v_fwd: list[Any] = []
    v_inv: list[Any] = []
    max_ortho_err = 0.0
    max_inv_err = 0.0
    max_spike_crest = 0.0

    for l_idx in range(num_layers):
        kf, ki, ko, kinv_e, ksc = _build_single_128d_op(
            k_rot,
            seed_d=int(d_seed_base) + l_idx * 2 + 0,
            seed_s=int(s_seed_base) + l_idx * 2 + 0,
            seed_r5=int(r5_seed) + l_idx * 2 + 0,
            h128=h128, h8_kron_i16=h8_kron_i16, i8_kron_h163=i8_kron_h163,
            outer_had163_128=outer_had163_128, inner_blk_h16=inner_blk_h16,
            eye128=eye128, dev=dev,
        )
        vf, vi, vo, vinv_e, vsc = _build_single_128d_op(
            v_rot,
            seed_d=int(d_seed_base) + l_idx * 2 + 1,
            seed_s=int(s_seed_base) + l_idx * 2 + 1,
            seed_r5=int(r5_seed) + l_idx * 2 + 1,
            h128=h128, h8_kron_i16=h8_kron_i16, i8_kron_h163=i8_kron_h163,
            outer_had163_128=outer_had163_128, inner_blk_h16=inner_blk_h16,
            eye128=eye128, dev=dev,
        )
        k_fwd.append(kf)
        k_inv.append(ki)
        v_fwd.append(vf)
        v_inv.append(vi)
        max_ortho_err = max(max_ortho_err, ko, vo)
        max_inv_err = max(max_inv_err, kinv_e, vinv_e)
        max_spike_crest = max(max_spike_crest, ksc, vsc)

    if k_rot == "r5_decoy":
        _require(max_ortho_err > 5.0 and max_inv_err > 5.0, f"R5 decoy unexpectedly orthogonal: {max_ortho_err}/{max_inv_err}")
    elif k_rot != "unrot" or v_rot != "unrot":
        _require(max_ortho_err < 1e-12 and max_inv_err < 1e-12, f"Orthogonality violation for {arm_name}: {max_ortho_err}/{max_inv_err}")
        if k_rot in ("h8_had163_rht", "h8_had163_bare", "sylvester_rht", "sylvester_h128"):
            _require(abs(max_spike_crest - 1.0) < 1e-12, f"Expected exact flat spike crest 1.0 for {arm_name}, got {max_spike_crest}")

    kc_init = [float(x) for x in (lloyd_3b_init if k_bits == 3 else lloyd_2b_init)]
    vc_init = [float(x) for x in (lloyd_3b_init if v_bits == 3 else lloyd_2b_init)]
    return {
        "arm_name": arm_name,
        "mode": "kv_quant",
        "k_bits": k_bits,
        "v_bits": v_bits,
        "k_layout": k_layout,
        "k_rot": k_rot,
        "v_rot": v_rot,
        "k_bias_sep": bool(acfg["k_bias_sep"]),
        "sink_tokens": int(acfg["sink_tokens"]),
        "bias_sign": float(acfg["bias_sign"]),
        "k_fwd": k_fwd,
        "k_inv": k_inv,
        "v_fwd": v_fwd,
        "v_inv": v_inv,
        "k_centroids": torch.tensor(kc_init, device=dev, dtype=torch.float32),
        "v_centroids": torch.tensor(vc_init, device=dev, dtype=torch.float32),
        "k_centroids_list": list(kc_init),
        "v_centroids_list": list(vc_init),
        "opt_scale_iters": int(opt_scale_iters),
        "max_ortho_err_f64": max_ortho_err,
        "max_inv_err_f64": max_inv_err,
        "max_spike_crest_f64": max_spike_crest,
        "quant_calls": 0,
    }


def _quant_pack_2bit_last_dim(y: Any, centroids: Any, *, opt_scale_iters: int = 2) -> tuple[Any, Any]:
    """2-bit symmetric Lloyd-Max quantize & pack along last dim + FP8 E5M2 scale (zero-preserving clamp)."""
    import torch

    _require(int(centroids.numel()) == 4, f"Expected 4 centroids for 2-bit, got {int(centroids.numel())}")
    n_last = int(y.shape[-1])
    _require(n_last % 4 == 0, f"2-bit packer expects last dim divisible by 4, got {n_last}")
    c_lo = float(centroids[2].item())
    c_hi = float(centroids[3].item())
    t_mid = 0.5 * (c_lo + c_hi)

    s = y.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
    for _ in range(int(opt_scale_iters)):
        yn = y / s.clamp_min(1e-8)
        q = (yn >= -t_mid).to(torch.uint8) + (yn >= 0.0).to(torch.uint8) + (yn >= t_mid).to(torch.uint8)
        c = centroids[q.long()]
        denom = c.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
        s = (y * c).sum(dim=-1, keepdim=True) / denom

    min_e5m2 = 2.0 ** -16
    nonzero_mask = y.abs().amax(dim=-1, keepdim=True) > 0.0
    s_bounded = torch.where(nonzero_mask, s.clamp(min_e5m2, 57344.0), torch.zeros_like(s))
    scale_e5m2 = s_bounded.to(torch.float8_e5m2)
    s_deq = scale_e5m2.to(torch.float32)
    s_q = torch.where(s_deq > 0.0, s_deq, torch.ones_like(s_deq))
    yn_q = y / s_q
    q_final = (yn_q >= -t_mid).to(torch.uint8) + (yn_q >= 0.0).to(torch.uint8) + (yn_q >= t_mid).to(torch.uint8)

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


def _quant_pack_3bit_last_dim(y: Any, centroids: Any, *, opt_scale_iters: int = 2) -> tuple[Any, Any]:
    """3-bit symmetric Lloyd-Max quantize & pack (8x3b -> 3B, 48B/128) + 1B FP8 E4M3FN scale = 49 B."""
    import torch

    _require(int(centroids.numel()) == 8, f"Expected 8 centroids for 3-bit, got {int(centroids.numel())}")
    n_last = int(y.shape[-1])
    _require(n_last % 8 == 0, f"3-bit packer expects last dim divisible by 8, got {n_last}")
    ts = [0.5 * (float(centroids[i].item()) + float(centroids[i + 1].item())) for i in range(7)]

    s = y.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
    for _ in range(int(opt_scale_iters)):
        yn = y / s.clamp_min(1e-8)
        q = (
            (yn >= ts[0]).to(torch.uint8)
            + (yn >= ts[1]).to(torch.uint8)
            + (yn >= ts[2]).to(torch.uint8)
            + (yn >= ts[3]).to(torch.uint8)
            + (yn >= ts[4]).to(torch.uint8)
            + (yn >= ts[5]).to(torch.uint8)
            + (yn >= ts[6]).to(torch.uint8)
        )
        c = centroids[q.long()]
        denom = c.pow(2).sum(dim=-1, keepdim=True).clamp_min(1e-8)
        s = (y * c).sum(dim=-1, keepdim=True) / denom

    min_e4m3 = 2.0 ** -9
    nonzero_mask = y.abs().amax(dim=-1, keepdim=True) > 0.0
    s_bounded = torch.where(nonzero_mask, s.clamp(min_e4m3, 448.0), torch.zeros_like(s))
    scale_e4m3 = s_bounded.to(torch.float8_e4m3fn)
    s_deq = scale_e4m3.to(torch.float32)
    s_q = torch.where(s_deq > 0.0, s_deq, torch.ones_like(s_deq))
    yn_q = y / s_q
    q_final = (
        (yn_q >= ts[0]).to(torch.int32)
        + (yn_q >= ts[1]).to(torch.int32)
        + (yn_q >= ts[2]).to(torch.int32)
        + (yn_q >= ts[3]).to(torch.int32)
        + (yn_q >= ts[4]).to(torch.int32)
        + (yn_q >= ts[5]).to(torch.int32)
        + (yn_q >= ts[6]).to(torch.int32)
    )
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


def pack_pertoken(x: Any, r_fwd: Any | None, centroids: Any, *, bits: int, opt_scale_iters: int = 2) -> tuple[Any, Any]:
    y = x.float() if r_fwd is None else (x.float() @ r_fwd.T)
    if bits == 3:
        return _quant_pack_3bit_last_dim(y, centroids, opt_scale_iters=opt_scale_iters)
    _require(bits == 2, f"Unsupported per-token bitwidth: {bits}")
    return _quant_pack_2bit_last_dim(y, centroids, opt_scale_iters=opt_scale_iters)


def unpack_pertoken(packed_u8: Any, scale_u8: Any, r_inv: Any | None, centroids: Any, out_dtype: Any, *, bits: int) -> Any:
    if bits == 3:
        y_hat = _unpack_3bit_last_dim(packed_u8, scale_u8, centroids)
    else:
        _require(bits == 2, f"Unsupported per-token bitwidth: {bits}")
        y_hat = _unpack_2bit_last_dim(packed_u8, scale_u8, centroids)
    x_hat = y_hat if r_inv is None else (y_hat @ r_inv)
    return x_hat.to(out_dtype)


def rms_norm_exact(x: Any, weight: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    inv_rms = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + float(eps))
    return (xf * inv_rms * weight.float()).to(x.dtype)


def apply_rope_qwen2_f32(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    xf = x.float()
    half = int(xf.shape[-1]) // 2
    rot = torch.cat((-xf[..., half:], xf[..., :half]), dim=-1)
    return xf * cos.float() + rot * sin.float()


def apply_rope_qwen2(x: Any, cos: Any, sin: Any) -> Any:
    return apply_rope_qwen2_f32(x, cos, sin).to(x.dtype)


def _rope_cos_sin_range(pos_start: int, seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(pos_start, pos_start + seq_len, device=inv_freq.device, dtype=torch.float32)
    freqs = torch.outer(pos, inv_freq.float())
    emb = torch.cat((freqs, freqs), dim=-1)
    cos = emb.cos().unsqueeze(0).expand(batch_sz, -1, -1)
    sin = emb.sin().unsqueeze(0).expand(batch_sz, -1, -1)
    return cos, sin


def roundtrip_kv_for_spec(
    k_full: Any,
    k_sig_f32: Any | None,
    k_bias_rope_f32: Any | None,
    v_full: Any,
    kv_spec: dict[str, Any],
    layer_idx: int,
) -> tuple[Any, Any]:
    """Full-sequence KV quantize->pack->unpack with exact 0-bpw k_bias-sep + optional sink."""
    import torch

    if kv_spec["mode"] == "bf16":
        return k_full, v_full

    t_len = int(v_full.shape[2])
    sink_n = _require_strict_int(int(kv_spec["sink_tokens"]), "sink_tokens")
    _require(sink_n >= 0 and t_len > sink_n, f"Invalid roundtrip seq_len={t_len} for sink_tokens={sink_n}")

    kv_spec["quant_calls"] = int(kv_spec.get("quant_calls", 0)) + 2
    out_dtype = v_full.dtype
    k_bias_sep = bool(kv_spec["k_bias_sep"])
    opt_iters = int(kv_spec["opt_scale_iters"])
    k_bits = int(kv_spec["k_bits"])
    v_bits = int(kv_spec["v_bits"])

    if k_bias_sep:
        _require(k_sig_f32 is not None and k_bias_rope_f32 is not None, "Missing k_sig/k_bias_rope for k_bias_sep")
        kp, ks = pack_pertoken(k_sig_f32[:, :, sink_n:, :], kv_spec["k_fwd"][layer_idx], kv_spec["k_centroids"], bits=k_bits, opt_scale_iters=opt_iters)
        k_sig_hat = unpack_pertoken(kp, ks, kv_spec["k_inv"][layer_idx], kv_spec["k_centroids"], torch.float32, bits=k_bits)
        k_body = (k_sig_hat + float(kv_spec["bias_sign"]) * k_bias_rope_f32[:, :, sink_n:, :]).to(out_dtype)
    else:
        kp, ks = pack_pertoken(k_full[:, :, sink_n:, :], kv_spec["k_fwd"][layer_idx], kv_spec["k_centroids"], bits=k_bits, opt_scale_iters=opt_iters)
        k_body = unpack_pertoken(kp, ks, kv_spec["k_inv"][layer_idx], kv_spec["k_centroids"], out_dtype, bits=k_bits)

    vp, vs = pack_pertoken(v_full[:, :, sink_n:, :], kv_spec["v_fwd"][layer_idx], kv_spec["v_centroids"], bits=v_bits, opt_scale_iters=opt_iters)
    v_body = unpack_pertoken(vp, vs, kv_spec["v_inv"][layer_idx], kv_spec["v_centroids"], out_dtype, bits=v_bits)

    if sink_n > 0:
        return torch.cat((k_full[:, :, :sink_n, :], k_body), dim=2), torch.cat((v_full[:, :, :sink_n, :], v_body), dim=2)
    return k_body, v_body


def plan_kv_cache_append(
    *,
    pos_start: int,
    t_new: int,
    sink_tokens: int,
    prev_next_pos: int | None,
    prev_body_start: int | None,
    prev_body_len: int,
) -> tuple[int, int, int | None, int, int]:
    """Pure-Python cache slice planner supporting non-zero pos_start & contiguous streams (M7)."""
    p_start = _require_strict_int(pos_start, "pos_start")
    t_cnt = _require_strict_int(t_new, "t_new")
    sink_n = _require_strict_int(sink_tokens, "sink_tokens")
    p_body_len = _require_strict_int(prev_body_len, "prev_body_len")
    _require(p_start >= 0, f"Negative pos_start forbidden: {p_start}")
    _require(t_cnt > 0, f"Append length must be > 0, got {t_cnt}")
    _require(sink_n >= 0, f"Negative sink_tokens forbidden: {sink_n}")
    _require(p_body_len >= 0, f"Negative prev_body_len forbidden: {p_body_len}")
    if prev_next_pos is not None:
        _require_strict_int(prev_next_pos, "prev_next_pos")
        _require(p_start == prev_next_pos, f"Non-contiguous PackedKVCache append: {p_start} != {prev_next_pos}")

    n_sink_in = max(0, min(t_cnt, sink_n - p_start))
    n_body_in = t_cnt - n_sink_in
    body_start = prev_body_start
    new_body_len = p_body_len
    if n_body_in > 0:
        in_body_pos = p_start + n_sink_in
        if body_start is None:
            _require(p_body_len == 0, "Non-zero prev_body_len with None prev_body_start")
            body_start = in_body_pos
        else:
            _require_strict_int(body_start, "prev_body_start")
            _require(
                in_body_pos == body_start + p_body_len,
                f"Non-contiguous body append: {in_body_pos} != {body_start + p_body_len}",
            )
        new_body_len = p_body_len + n_body_in
    return n_sink_in, n_body_in, body_start, new_body_len, p_start + t_cnt


class PackedKVCache:
    """Live incremental KV cache supporting streaming 3b/2b and 3b/3b per-token packing."""

    def __init__(self, num_layers: int, kv_spec: dict[str, Any]) -> None:
        self.num_layers = int(num_layers)
        self.kv_spec = kv_spec
        self.mode = str(kv_spec["mode"])
        self.k_bits = int(kv_spec.get("k_bits", 16))
        self.v_bits = int(kv_spec.get("v_bits", 16))
        self.k_layout = str(kv_spec.get("k_layout", "none"))
        self.k_bias_sep = bool(kv_spec.get("k_bias_sep", False))
        self.sink_tokens = int(kv_spec.get("sink_tokens", 0))
        self.bias_sign = float(kv_spec.get("bias_sign", 1.0))
        self.seq_len = 0
        self.k_sink: list[Any] = [None] * self.num_layers
        self.v_sink: list[Any] = [None] * self.num_layers
        self.k_body_tok: list[Any] = [None] * self.num_layers
        self.v_body: list[Any] = [None] * self.num_layers
        self.layer_next_pos: list[int | None] = [None] * self.num_layers
        self.body_pos_start: list[int | None] = [None] * self.num_layers
        self.body_len: list[int] = [0] * self.num_layers
        self.layer_lens: list[int] = [0] * self.num_layers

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
            opt_iters = int(spec["opt_scale_iters"])
            v_pack_in = v_new[:, :, n_sink_in:, :]
            vp, vs = pack_pertoken(v_pack_in, spec["v_fwd"][layer_idx], spec["v_centroids"], bits=self.v_bits, opt_scale_iters=opt_iters)
            spec["quant_calls"] = int(spec.get("quant_calls", 0)) + 1
            if self.v_body[layer_idx] is None:
                self.v_body[layer_idx] = (vp, vs)
            else:
                ovp, ovs = self.v_body[layer_idx]
                self.v_body[layer_idx] = (torch.cat((ovp, vp), dim=2), torch.cat((ovs, vs), dim=2))

            if self.k_bias_sep:
                _require(k_sig_f32 is not None, "Missing k_sig_f32 in PackedKVCache")
                k_in = k_sig_f32[:, :, n_sink_in:, :]
            else:
                k_in = k_full_or_sink[:, :, n_sink_in:, :]

            _require(self.k_layout == "per_token", f"Unsupported k_layout: {self.k_layout}")
            kp, ks = pack_pertoken(k_in, spec["k_fwd"][layer_idx], spec["k_centroids"], bits=self.k_bits, opt_scale_iters=opt_iters)
            spec["quant_calls"] = int(spec.get("quant_calls", 0)) + 1
            if self.k_body_tok[layer_idx] is None:
                self.k_body_tok[layer_idx] = (kp, ks)
            else:
                okp, oks = self.k_body_tok[layer_idx]
                self.k_body_tok[layer_idx] = (torch.cat((okp, kp), dim=2), torch.cat((oks, ks), dim=2))

        k_parts: list[Any] = []
        v_parts: list[Any] = []
        if self.k_sink[layer_idx] is not None:
            k_parts.append(self.k_sink[layer_idx])
            v_parts.append(self.v_sink[layer_idx])

        k_deq_dtype = torch.float32 if self.k_bias_sep else out_dtype
        if self.k_body_tok[layer_idx] is not None:
            akp, aks = self.k_body_tok[layer_idx]
            k_body_raw = unpack_pertoken(akp, aks, spec["k_inv"][layer_idx], spec["k_centroids"], k_deq_dtype, bits=self.k_bits)
            body_len = int(k_body_raw.shape[2])
            _require(body_len == self.body_len[layer_idx], f"Body len mismatch: {body_len} != {self.body_len[layer_idx]}")
            if self.k_bias_sep:
                _require(k_bias_view is not None, "Missing k_bias_view on PackedKVCache unpack")
                b_start = self.body_pos_start[layer_idx]
                _require(b_start is not None, "Missing body_pos_start in PackedKVCache")
                _require(
                    int(cos_all.shape[1]) >= b_start + body_len and int(sin_all.shape[1]) >= b_start + body_len,
                    f"cos/sin range too short for body_pos_start={b_start}, body_len={body_len}",
                )
                cos_b = cos_all[:, b_start : b_start + body_len, :].unsqueeze(1)
                sin_b = sin_all[:, b_start : b_start + body_len, :].unsqueeze(1)
                kb_rope = apply_rope_qwen2_f32(k_bias_view, cos_b, sin_b)
                k_parts.append((k_body_raw + self.bias_sign * kb_rope).to(out_dtype))
            else:
                k_parts.append(k_body_raw.to(out_dtype))

        if self.v_body[layer_idx] is not None:
            avp, avs = self.v_body[layer_idx]
            v_parts.append(unpack_pertoken(avp, avs, spec["v_inv"][layer_idx], spec["v_centroids"], out_dtype, bits=self.v_bits))

        k_use = k_parts[0] if len(k_parts) == 1 else torch.cat(k_parts, dim=2)
        v_use = v_parts[0] if len(v_parts) == 1 else torch.cat(v_parts, dim=2)
        return k_use, v_use

    def memory_bytes(self) -> int:
        total = 0
        for store in (self.k_sink, self.v_sink):
            for item in store:
                if item is not None:
                    total += int(item.numel() * item.element_size())
        for store in (self.k_body_tok, self.v_body):
            for item in store:
                if item is not None:
                    total += int(item[0].numel() * item[0].element_size() + item[1].numel() * item[1].element_size())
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
        capture_kv_hook(layer_idx, k_full, k_sig_f32, k_bias_rope_f32, v)

    if cache is not None:
        prev_len = int(cache.layer_lens[layer_idx])
        k_use, v_use = cache.append_and_get(
            layer_idx,
            k_full,
            k_sig_f32,
            v,
            pos_start=pos_start,
            cos_all=cos_all,
            sin_all=sin_all,
            k_bias_view=k_bias_view,
        )
        kv_len = int(k_use.shape[2])
        if prev_len == 0 and t_len > 1:
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=True, enable_gqa=True)
        elif t_len == 1:
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=False, enable_gqa=True)
        else:
            q_idx = torch.arange(prev_len, kv_len, device=q.device).unsqueeze(1)
            k_idx = torch.arange(kv_len, device=q.device).unsqueeze(0)
            attn_mask = k_idx <= q_idx
            ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=attn_mask, is_causal=False, enable_gqa=True)
    else:
        k_use, v_use = roundtrip_kv_for_spec(k_full, k_sig_f32, k_bias_rope_f32, v, kv_spec, layer_idx)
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
    _b_sz, t_len = token_ids.shape
    h = weights["w_emb"][token_ids]
    total_len = int(pos_start) + int(t_len)
    cos_all, sin_all = _rope_cos_sin_range(0, total_len, weights["inv_freq"], 1)
    cos_cur = cos_all[:, pos_start:total_len, :]
    sin_cur = sin_all[:, pos_start:total_len, :]
    for l_idx, lw in enumerate(weights["layers"]):
        h = eval_qwen2_layer_kv(
            h, lw, cos_cur, sin_cur, cos_all, sin_all, l_idx, kv_spec,
            pos_start=pos_start,
            cache=cache,
            capture_kv_hook=capture_kv_hook,
            num_attn_heads=num_attn_heads,
            num_kv_heads=num_kv_heads,
            head_dim=head_dim,
        )
    return rms_norm_exact(h, weights["final_nw"])


# ---------------------------------------------------------------------------
# Strict WT2_cal Centroid Calibration (2-bit & 3-bit Symmetric Lloyd-Max)
# ---------------------------------------------------------------------------

def _fit_lloyd_sym(
    all_abs_gpu: Any,
    pos_inits: Sequence[float],
    lloyd_iters: int,
    *,
    repair_stats: dict[str, int] | None = None,
) -> list[float]:
    import torch

    pos = [float(v) for v in pos_inits]
    m = len(pos)
    _require(m >= 1, "Empty pos_inits in _fit_lloyd_sym")
    _require(all(math.isfinite(v) for v in pos) and pos[0] > 0.0, f"Invalid initial positive centroids: {pos}")
    _require(all(pos[k] > pos[k - 1] for k in range(1, m)), f"Non-monotonic initial centroids: {pos}")
    empty_buckets = 0
    clamp_repairs = 0
    for _ in range(int(lloyd_iters)):
        ts = [0.5 * (pos[j] + pos[j + 1]) for j in range(m - 1)]
        bucket = torch.zeros(all_abs_gpu.shape, device=all_abs_gpu.device, dtype=torch.uint8)
        for tj in ts:
            bucket = bucket + (all_abs_gpu >= tj).to(torch.uint8)
        for k in range(m):
            mask_k = bucket == k
            if bool(mask_k.any().item()):
                pos[k] = float(all_abs_gpu[mask_k].double().mean().item())
            else:
                empty_buckets += 1
        if pos[0] <= 1e-6:
            pos[0] = 1e-6
            clamp_repairs += 1
        for k in range(1, m):
            if pos[k] <= pos[k - 1] + 1e-4:
                pos[k] = pos[k - 1] + 0.25
                clamp_repairs += 1
    _require(all(math.isfinite(v) for v in pos) and pos[0] > 0.0, f"Degenerate fitted centroids: {pos}")
    _require(all(pos[k] > pos[k - 1] for k in range(1, m)), f"Non-monotonic fitted centroids: {pos}")
    if repair_stats is not None:
        repair_stats["empty_buckets"] = empty_buckets
        repair_stats["clamp_repairs"] = clamp_repairs
    return [*[-v for v in reversed(pos)], *pos]


def calibrate_arm_centroids(
    weights: dict[str, Any],
    wt_cal_seqs: Sequence[list[int]],
    kv_specs: Sequence[dict[str, Any]],
    dev: Any,
    *,
    lloyd_iters: int = 16,
    tokens_per_seq: int = 256,
) -> tuple[dict[str, dict[str, list[float]]], int]:
    """Capture clean K_full, K_sig, V on WT2_cal once; fit symmetric 2b/3b Lloyd-Max per arm."""
    import torch

    n_layers = len(weights["layers"])
    bf16_ref = {"arm_name": "cal_capture", "mode": "bf16", "k_bias_sep": False, "sink_tokens": 0, "quant_calls": 0}
    captured_kfull: list[list[Any]] = [[] for _ in range(n_layers)]
    captured_ksig: list[list[Any]] = [[] for _ in range(n_layers)]
    captured_v: list[list[Any]] = [[] for _ in range(n_layers)]
    tokens_processed = 0

    with torch.inference_mode():
        for seq in wt_cal_seqs:
            def _hook(l_idx: int, k_full: Any, k_sig_f32: Any, _kb_rope: Any, v_t: Any) -> None:
                captured_kfull[l_idx].append(k_full[0].detach().to(device="cpu", dtype=torch.bfloat16))
                captured_ksig[l_idx].append(k_sig_f32[0].detach().to(device="cpu", dtype=torch.float32))
                captured_v[l_idx].append(v_t[0].detach().to(device="cpu", dtype=torch.bfloat16))

            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            _ = forward_qwen2_hidden(in_t, weights, bf16_ref, capture_kv_hook=_hook)
            tokens_processed += len(seq)
            del in_t

    def _gather_pertoken(chunks_seq: list[Any], sink_n: int) -> Any:
        parts: list[Any] = []
        for ch in chunks_seq:
            t_len = int(ch.shape[1])
            st = min(int(sink_n), max(0, t_len - 1))
            avail = t_len - st
            stride = max(1, avail // int(tokens_per_seq))
            idx = list(range(st, t_len, stride))[: int(tokens_per_seq)]
            parts.append(ch[:, idx, :].reshape(-1, QWEN2_HEAD_DIM))
        return torch.cat(parts, dim=0)

    cal_summary: dict[str, dict[str, list[float]]] = {}
    with torch.inference_mode():
        for spec in kv_specs:
            if spec["mode"] != "kv_quant" or spec["k_rot"] == "r5_decoy":
                continue
            aname = str(spec["arm_name"])
            sink_n = int(spec["sink_tokens"])
            k_src = captured_ksig if bool(spec["k_bias_sep"]) else captured_kfull
            k_bits = int(spec["k_bits"])
            v_bits = int(spec["v_bits"])

            # 1. Calibrate K centroids (3b or 2b)
            k_abs_chunks: list[Any] = []
            for l_idx in range(n_layers):
                r_fwd = spec["k_fwd"][l_idx]
                x_gpu = _gather_pertoken(k_src[l_idx], sink_n).to(device=dev, dtype=torch.float32)
                y_gpu = x_gpu if r_fwd is None else (x_gpu @ r_fwd.T)
                rms = y_gpu.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
                k_abs_chunks.append((y_gpu / rms).abs().reshape(-1).cpu())
                del x_gpu, y_gpu, rms
            all_abs_k = torch.cat(k_abs_chunks, dim=0).to(dev)
            del k_abs_chunks
            k_pos_init = [float(x) for x in spec["k_centroids_list"][len(spec["k_centroids_list"]) // 2 :]]
            k_repairs: dict[str, int] = {}
            k_clist = _fit_lloyd_sym(all_abs_k, k_pos_init, lloyd_iters, repair_stats=k_repairs)
            del all_abs_k
            _require(len(k_clist) == (8 if k_bits == 3 else 4), f"Bad K centroid len for {aname}")
            spec["k_centroids"] = torch.tensor(k_clist, device=dev, dtype=torch.float32)
            spec["k_centroids_list"] = k_clist

            # 2. Calibrate V centroids (supports BOTH 2-bit and 3-bit!)
            v_abs_chunks: list[Any] = []
            for l_idx in range(n_layers):
                x_gpu = _gather_pertoken(captured_v[l_idx], sink_n).to(device=dev, dtype=torch.float32)
                r_fwd = spec["v_fwd"][l_idx]
                y_gpu = x_gpu if r_fwd is None else (x_gpu @ r_fwd.T)
                rms = y_gpu.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-8)
                v_abs_chunks.append((y_gpu / rms).abs().reshape(-1).cpu())
                del x_gpu, y_gpu, rms
            all_abs_v = torch.cat(v_abs_chunks, dim=0).to(dev)
            del v_abs_chunks
            v_pos_init = [float(x) for x in spec["v_centroids_list"][len(spec["v_centroids_list"]) // 2 :]]
            v_repairs: dict[str, int] = {}
            v_clist = _fit_lloyd_sym(all_abs_v, v_pos_init, lloyd_iters, repair_stats=v_repairs)
            del all_abs_v
            _require(len(v_clist) == (8 if v_bits == 3 else 4), f"Bad V centroid len for {aname}")
            spec["v_centroids"] = torch.tensor(v_clist, device=dev, dtype=torch.float32)
            spec["v_centroids_list"] = v_clist
            spec["lloyd_repair_stats"] = {"K": k_repairs, "V": v_repairs}

            cal_summary[aname] = {"K": list(k_clist), "V": list(v_clist)}

        # Copy primary 3b/2b centroids to matching phase's R5 wrong-inverse decoy
        for prim_name, r5_name in (
            ("primary_full128_h8had163_k3v2", "r5_wrong_inv_decoy_k3v2"),
            ("slqw_primary_full128_h8had163_k3v2", "slqw_r5_wrong_inv_decoy_k3v2"),
        ):
            prim = next((s for s in kv_specs if s["arm_name"] == prim_name), None)
            r5 = next((s for s in kv_specs if s["arm_name"] == r5_name), None)
            if prim is not None and r5 is not None:
                r5["k_centroids"] = prim["k_centroids"].clone()
                r5["v_centroids"] = prim["v_centroids"].clone()
                r5["k_centroids_list"] = list(prim["k_centroids_list"])
                r5["v_centroids_list"] = list(prim["v_centroids_list"])
                cal_summary[r5_name] = {"K": list(r5["k_centroids_list"]), "V": list(r5["v_centroids_list"])}

    del captured_kfull, captured_ksig, captured_v
    gc.collect()
    return cal_summary, tokens_processed


# ---------------------------------------------------------------------------
# Offline Dataset Loaders (WT2, Exact-Length ARC-Challenge, Passkey NIAH)
# ---------------------------------------------------------------------------

def verify_tokenizer_bos_contract(tok: Any, expected_bos_id: int = QWEN2_BOS_TOKEN_ID) -> None:
    cfg_bos = getattr(tok, "bos_token_id", None)
    if cfg_bos is not None:
        _require(int(cfg_bos) == expected_bos_id, f"Unexpected tokenizer bos_token_id: {cfg_bos}", BosContractError)
    enc = tok.encode("Hello world", add_special_tokens=False)
    _require(len(enc) > 0 and enc[0] != expected_bos_id, "Tokenizer unexpectedly auto-prepended BOS", BosContractError)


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
# Held-Out Evaluation Suites (WT2, Live Packed Passkey, Exact-Len ARC, SQNR+Stress)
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
                seq_nll += float(f_nn.cross_entropy(logits, targets, reduction="sum").item())
                del logits
            del in_t, h_final
            nll_sum_total += seq_nll
            tok_count_total += seq_toks
            seq_nlls.append(_require_finite(seq_nll / float(seq_toks), "wt2_seq_nll"))

    mean_nll = _require_finite(nll_sum_total / float(tok_count_total), "wt2_mean_nll")
    _require(mean_nll <= 700.0, f"WT2 mean_nll overflow limit exceeded: {mean_nll}")
    ppl = _require_finite(math.exp(mean_nll), "wt2_ppl")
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
    """TRUE prefill + incremental bit-packed PackedKVCache greedy decode with byte-exact audit."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    n_layers = len(weights["layers"])
    by_len: dict[int, list[dict[str, Any]]] = {}
    for item in passkey_items:
        by_len.setdefault(int(item["context_len"]), []).append(item)

    results_by_idx: dict[int, dict[str, Any]] = {}
    tokens_processed = 0
    observed_prefill_bytes_l2048: int | None = None
    bf16_prefill_bytes_l2048: int | None = None
    observed_final_bytes_l2048: int | None = None
    bf16_final_bytes_l2048: int | None = None
    digit_re = re.compile(r"(?<!\d)\d{" + str(int(passkey_digits)) + r"}(?!\d)")

    with torch.inference_mode():
        for ctx_len in sorted(by_len.keys()):
            group = by_len[ctx_len]
            bsz_max = 4 if ctx_len <= 1024 else 2
            for start in range(0, len(group), bsz_max):
                batch = group[start : start + bsz_max]
                bsz = len(batch)
                in_t = torch.tensor([it["input_ids"] for it in batch], device=dev, dtype=torch.long)
                cache = PackedKVCache(n_layers, kv_spec)

                h_pre = forward_qwen2_hidden(in_t, weights, kv_spec, pos_start=0, cache=cache)
                tokens_processed += bsz * ctx_len

                ek_p, ev_p = exact_streaming_kv_bytes_per_head(
                    ctx_len,
                    mode=str(kv_spec["mode"]),
                    k_bits=int(kv_spec["k_bits"]),
                    v_bits=int(kv_spec["v_bits"]),
                    k_layout=str(kv_spec["k_layout"]),
                    sink_tokens=int(kv_spec["sink_tokens"]),
                )
                obs_pre_b = cache.memory_bytes()
                expected_b = n_layers * bsz * QWEN2_NUM_KV_HEADS * (ek_p + ev_p)
                _require(
                    obs_pre_b == expected_b,
                    f"Live L={ctx_len} prefill bytes mismatch for {kv_spec['arm_name']}: {obs_pre_b} != {expected_b}",
                )
                if ctx_len == 2048 and observed_prefill_bytes_l2048 is None:
                    observed_prefill_bytes_l2048 = obs_pre_b
                    bf16_prefill_bytes_l2048 = n_layers * bsz * QWEN2_NUM_KV_HEADS * ctx_len * 512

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
                _require(
                    total_t == ctx_len + int(max_new_tokens) - 1,
                    f"Unexpected cache seq_len for {kv_spec['arm_name']}: {total_t}",
                )
                ek_f, ev_f = exact_streaming_kv_bytes_per_head_after_decode(
                    ctx_len,
                    int(max_new_tokens) - 1,
                    mode=str(kv_spec["mode"]),
                    k_bits=int(kv_spec["k_bits"]),
                    v_bits=int(kv_spec["v_bits"]),
                    k_layout=str(kv_spec["k_layout"]),
                    sink_tokens=int(kv_spec["sink_tokens"]),
                )
                expected_fb = n_layers * bsz * QWEN2_NUM_KV_HEADS * (ek_f + ev_f)
                _require(
                    obs_fin_b == expected_fb,
                    f"Live L={ctx_len} final bytes mismatch for {kv_spec['arm_name']}: {obs_fin_b} != {expected_fb}",
                )
                if ctx_len == 2048 and observed_final_bytes_l2048 is None:
                    observed_final_bytes_l2048 = obs_fin_b
                    bf16_final_bytes_l2048 = n_layers * bsz * QWEN2_NUM_KV_HEADS * total_t * 512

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

    _require(
        observed_prefill_bytes_l2048 is not None
        and bf16_prefill_bytes_l2048 is not None
        and observed_final_bytes_l2048 is not None
        and bf16_final_bytes_l2048 is not None,
        f"Missing L=2048 live byte verification for {kv_spec['arm_name']}",
    )
    prefill_comp = float(bf16_prefill_bytes_l2048) / float(observed_prefill_bytes_l2048)
    final_comp = float(bf16_final_bytes_l2048) / float(observed_final_bytes_l2048)
    return {
        "passkey_acc": _require_finite(acc, "passkey_acc"),
        "passkey_correct_count": sum(hits),
        "passkey_total": len(hits),
        "passkey_hits": hits,
        "passkey_by_len": by_ctx,
        "passkey_by_depth": by_depth,
        "live_cache_prefill_bytes_l2048": int(observed_prefill_bytes_l2048),
        "bf16_prefill_bytes_l2048": int(bf16_prefill_bytes_l2048),
        "live_cache_compression_ratio_l2048": _require_finite(prefill_comp, "live_comp_l2048"),
        "live_cache_bpw_l2048": _require_finite(16.0 / prefill_comp, "live_bpw_l2048"),
        "live_cache_final_bytes_l2059": int(observed_final_bytes_l2048),
        "bf16_final_bytes_l2059": int(bf16_final_bytes_l2048),
        "live_cache_final_compression_ratio": _require_finite(final_comp, "live_comp_final"),
        "live_cache_final_bpw": _require_finite(16.0 / final_comp, "live_bpw_final"),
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
    """Evaluate ARC-Challenge (N=300) grouped by EXACT sequence length (ZERO right-pad tokens!)."""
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

    with torch.inference_mode():
        for seq_len in sorted(by_exact_len.keys()):
            jobs = by_exact_len[seq_len]
            for start in range(0, len(jobs), int(batch_seqs)):
                chunk = jobs[start : start + int(batch_seqs)]
                bsz = len(chunk)
                in_mat = torch.tensor([j[3] for j in chunk], device=dev, dtype=torch.long)
                tokens_processed += bsz * seq_len

                h_final = forward_qwen2_hidden(in_mat, weights, kv_spec)
                h_flat = h_final.reshape(bsz * seq_len, QWEN2_HIDDEN_SIZE)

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


STRESS_OP_NAMES: tuple[str, ...] = (
    "unrot_k3v2_ref",
    "sylvester_h128_plain_ref",
    "h8_had163_bare_ref",
    "s222_blk16_had163_k3v2",
    "sylv_rht_h128_k3v2",
    "primary_full128_h8had163_k3v2",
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


def eval_real_kv_sqnr_and_stress(
    weights: dict[str, Any],
    wt_sqnr_seqs: Sequence[list[int]],
    kv_specs: Sequence[dict[str, Any]],
    dev: Any,
    *,
    run_stress_probes: bool = False,
    stress_n: int = 512,
    stress_seed: int = 223601,
    real_walsh_alpha: float = 2.0,
    real_spike_alpha: float = 10.0,
    extra_stress_specs: Sequence[dict[str, Any]] = (),
    body_ref_sink: int = 4,
) -> dict[str, Any]:
    """Measure L0..L27 K_full/K_sig/V SQNR + Dual-Width Walsh & Spike Outlier Stress (3b K & 2b V)."""
    import torch

    body_st = _require_strict_int(body_ref_sink, "body_ref_sink")
    _require(body_st >= 0, f"Negative body_ref_sink forbidden: {body_st}")
    # body_ref_sink=4 retains cross-track t>=4 body SQNR/crest parity against S220/S222 despite sink_tokens=0.
    n_layers = len(weights["layers"])
    bf16_spec = {"arm_name": "sqnr_capture", "mode": "bf16", "k_bias_sep": False, "sink_tokens": 0, "quant_calls": 0}
    quant_specs = [s for s in kv_specs if s["mode"] == "kv_quant"]

    acc: dict[str, dict[str, dict[str, list[float]]]] = {}
    for s in quant_specs:
        an = str(s["arm_name"])
        acc[an] = {
            "K_full": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "body_sig": [0.0] * n_layers, "body_err": [0.0] * n_layers},
            "K_signal": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "body_sig": [0.0] * n_layers, "body_err": [0.0] * n_layers, "crest_sum": [0.0] * n_layers, "crest_cnt": [0.0] * n_layers},
            "V": {"sig": [0.0] * n_layers, "err": [0.0] * n_layers, "body_sig": [0.0] * n_layers, "body_err": [0.0] * n_layers, "crest_sum": [0.0] * n_layers, "crest_cnt": [0.0] * n_layers},
        }

    real_ksig_tok_l0: list[Any] = []
    real_v_tok_l0: list[Any] = []
    tokens_processed = 0

    with torch.inference_mode():
        for seq in wt_sqnr_seqs:
            def _hook(l_idx: int, k_full: Any, k_sig_f32: Any, k_bias_rope_f32: Any, v_t: Any) -> None:
                if l_idx == 0 and run_stress_probes:
                    if sum(int(t.shape[0]) for t in real_ksig_tok_l0) < int(stress_n):
                        real_ksig_tok_l0.append(k_sig_f32[0, :, body_st:, :].reshape(-1, QWEN2_HEAD_DIM).detach().float().cpu())
                        real_v_tok_l0.append(v_t[0, :, body_st:, :].reshape(-1, QWEN2_HEAD_DIM).detach().float().cpu())

                kf_d = k_full.double()
                ks_d = k_sig_f32.double()
                vf_d = v_t.double()
                for s in quant_specs:
                    an = str(s["arm_name"])
                    k_hat, v_hat = roundtrip_kv_for_spec(k_full, k_sig_f32, k_bias_rope_f32, v_t, s, l_idx)
                    kh_d = k_hat.double()
                    vh_d = v_hat.double()

                    k_err_all = float((kf_d - kh_d).pow(2).sum().item())
                    k_err_body = float((kf_d[:, :, body_st:, :] - kh_d[:, :, body_st:, :]).pow(2).sum().item())
                    v_err_all = float((vf_d - vh_d).pow(2).sum().item())
                    v_err_body = float((vf_d[:, :, body_st:, :] - vh_d[:, :, body_st:, :]).pow(2).sum().item())

                    kf_sig_all = float(kf_d.pow(2).sum().item())
                    kf_sig_body = float(kf_d[:, :, body_st:, :].pow(2).sum().item())
                    ks_sig_all = float(ks_d.pow(2).sum().item())
                    ks_sig_body = float(ks_d[:, :, body_st:, :].pow(2).sum().item())
                    v_sig_all = float(vf_d.pow(2).sum().item())
                    v_sig_body = float(vf_d[:, :, body_st:, :].pow(2).sum().item())

                    # K_signal measures signal energy ||k_sig||^2 vs total reconstructed error ||k_full - k_hat||^2
                    # so R5 wrong-sign bias restoration (-2*RoPE(b_k)) is reflected directly in K_signal SQNR.
                    for key_n, s_all, s_b, e_all, e_b in (
                        ("K_full", kf_sig_all, kf_sig_body, k_err_all, k_err_body),
                        ("K_signal", ks_sig_all, ks_sig_body, k_err_all, k_err_body),
                        ("V", v_sig_all, v_sig_body, v_err_all, v_err_body),
                    ):
                        ad = acc[an][key_n]
                        ad["sig"][l_idx] += s_all
                        ad["err"][l_idx] += e_all
                        ad["body_sig"][l_idx] += s_b
                        ad["body_err"][l_idx] += e_b

                    k_in_body = k_sig_f32[:, :, body_st:, :].float() if bool(s["k_bias_sep"]) else k_full[:, :, body_st:, :].float()
                    rk = s["k_fwd"][l_idx]
                    yk = k_in_body if rk is None else (k_in_body @ rk.T)
                    ck = yk.abs().amax(dim=-1) / yk.pow(2).mean(dim=-1).sqrt().clamp_min(1e-8)
                    acc[an]["K_signal"]["crest_sum"][l_idx] += float(ck.double().sum().item())
                    acc[an]["K_signal"]["crest_cnt"][l_idx] += float(ck.numel())

                    v_in_body = v_t[:, :, body_st:, :].float()
                    rv = s["v_fwd"][l_idx]
                    yv = v_in_body if rv is None else (v_in_body @ rv.T)
                    cv = yv.abs().amax(dim=-1) / yv.pow(2).mean(dim=-1).sqrt().clamp_min(1e-8)
                    acc[an]["V"]["crest_sum"][l_idx] += float(cv.double().sum().item())
                    acc[an]["V"]["crest_cnt"][l_idx] += float(cv.numel())

            in_t = torch.tensor([seq], device=dev, dtype=torch.long)
            _ = forward_qwen2_hidden(in_t, weights, bf16_spec, capture_kv_hook=_hook)
            tokens_processed += len(seq)
            del in_t

    real_kv_metrics: dict[str, Any] = {}
    for s in quant_specs:
        an = str(s["arm_name"])
        arm_m: dict[str, Any] = {}
        for kind in ("K_full", "K_signal", "V"):
            ak = acc[an][kind]
            tot_sqnr = 10.0 * math.log10(max(sum(ak["sig"]), 1e-30) / max(sum(ak["err"]), 1e-30))
            body_sqnr = 10.0 * math.log10(max(sum(ak["body_sig"]), 1e-30) / max(sum(ak["body_err"]), 1e-30))
            layer_sqnrs = [10.0 * math.log10(max(ak["sig"][l], 1e-30) / max(ak["err"][l], 1e-30)) for l in range(n_layers)]
            entry: dict[str, Any] = {
                "pooled_sqnr_db": _require_finite(tot_sqnr, f"{an}_{kind}_sqnr"),
                "body_pooled_sqnr_db": _require_finite(body_sqnr, f"{an}_{kind}_body_sqnr"),
                "layer_mean_sqnr_db": _require_finite(sum(layer_sqnrs) / float(n_layers), f"{an}_{kind}_mean"),
                "layer_min_sqnr_db": _require_finite(min(layer_sqnrs), f"{an}_{kind}_min"),
                "layer_max_sqnr_db": _require_finite(max(layer_sqnrs), f"{an}_{kind}_max"),
                "layer_sqnr_db": [_require_finite(v, f"{an}_{kind}_l{i}") for i, v in enumerate(layer_sqnrs)],
            }
            if "crest_sum" in ak:
                entry["mean_crest_factor"] = _require_finite(sum(ak["crest_sum"]) / max(sum(ak["crest_cnt"]), 1.0), f"{an}_{kind}_crest")
            arm_m[kind] = entry
        real_kv_metrics[an] = arm_m

    out: dict[str, Any] = {"real_kv_metrics": real_kv_metrics, "tokens_processed": tokens_processed}
    if not run_stress_probes:
        return out

    # Dual-Width Adversarial Walsh + Single-Channel Spike Stress (3-bit K & 2-bit V)
    h128_f64, _, _, _, _, h16_f64 = _build_base_hadamard_tensors_f64()
    gen = torch.Generator(device="cpu").manual_seed(int(stress_seed))
    n_st = int(stress_n)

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
        x_real_k_walsh[i] += float(real_walsh_alpha) * k_norms[i, 0] * h128_f64[i % 128]
        x_real_k_spike[i, i % 128] += float(real_spike_alpha) * k_rms[i, 0]

    real_v_mat = torch.cat(real_v_tok_l0, dim=0)[:n_st].double()
    v_norms = torch.linalg.vector_norm(real_v_mat, dim=-1, keepdim=True).clamp_min(1e-6)
    v_rms = real_v_mat.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp_min(1e-6)
    x_real_v_walsh = real_v_mat.clone()
    x_real_v_spike = real_v_mat.clone()
    for i in range(int(real_v_mat.shape[0])):
        x_real_v_walsh[i] += float(real_walsh_alpha) * v_norms[i, 0] * h128_f64[i % 128]
        x_real_v_spike[i, i % 128] += float(real_spike_alpha) * v_rms[i, 0]

    spec_by_name = {str(s["arm_name"]): s for s in [*kv_specs, *list(extra_stress_specs)]}

    def _run_stress_suite(bits: int, real_walsh_probe: Any, real_spike_probe: Any) -> dict[str, dict[str, Any]]:
        res: dict[str, dict[str, Any]] = {}
        probes = (
            ("global_walsh_128", x_w128.to(device=dev, dtype=torch.bfloat16)),
            ("block_walsh_16", x_bw16.to(device=dev, dtype=torch.bfloat16)),
            ("real_kv_plus_walsh_outlier", real_walsh_probe.to(device=dev, dtype=torch.bfloat16)),
            ("coord_spike_128", x_spike.to(device=dev, dtype=torch.bfloat16)),
            ("real_kv_plus_spike_outlier", real_spike_probe.to(device=dev, dtype=torch.bfloat16)),
        )
        with torch.inference_mode():
            for an in STRESS_OP_NAMES:
                s = spec_by_name[an]
                r_fwd = s["k_fwd"][0] if bits == 3 else s["v_fwd"][0]
                r_inv = s["k_inv"][0] if bits == 3 else s["v_inv"][0]
                cent = s["k_centroids"] if bits == 3 else s["v_centroids"]
                p_res: dict[str, Any] = {}
                for p_name, x_p in probes:
                    xf = x_p.float()
                    yf = xf if r_fwd is None else (xf @ r_fwd.T)
                    crest = float((yf.abs().amax(dim=-1) / yf.pow(2).mean(dim=-1).sqrt().clamp_min(1e-8)).double().mean().item())
                    pk, sc = pack_pertoken(x_p, r_fwd, cent, bits=bits, opt_scale_iters=int(s["opt_scale_iters"]))
                    xh = unpack_pertoken(pk, sc, r_inv, cent, torch.float32, bits=bits)
                    db = 10.0 * math.log10(max(float(xf.double().pow(2).sum().item()), 1e-30) / max(float((xf.double() - xh.double()).pow(2).sum().item()), 1e-30))
                    p_res[p_name] = {"sqnr_db": _require_finite(db, f"s{bits}_{an}_{p_name}"), "mean_crest": _require_finite(crest, f"sc{bits}_{an}_{p_name}")}
                w_vals = [float(p_res[pn]["sqnr_db"]) for pn in WALSH_PROBE_NAMES]
                sp_vals = [float(p_res[pn]["sqnr_db"]) for pn in SPIKE_PROBE_NAMES]
                p_res["walsh_composite_mean_sqnr_db"] = _require_finite(sum(w_vals) / float(len(w_vals)), f"w{bits}_comp_{an}")
                p_res["spike_composite_mean_sqnr_db"] = _require_finite(sum(sp_vals) / float(len(sp_vals)), f"sp{bits}_comp_{an}")
                res[an] = p_res
        return res

    out["walsh_spike_stress_k3"] = _run_stress_suite(3, x_real_k_walsh, x_real_k_spike)
    out["walsh_spike_stress_v2"] = _run_stress_suite(2, x_real_v_walsh, x_real_v_spike)
    return out


# ---------------------------------------------------------------------------
# Pure-Stdlib Hardened Verdict & Report Derivation (--check & --run-live-gpu)
# ---------------------------------------------------------------------------

def _validate_prereg_and_arm_config(prereg: dict[str, Any], alg: dict[str, Any]) -> list[str]:
    _require(isinstance(prereg, dict), "prereg must be a dict")
    _require(prereg.get("schema") == PREREG_SCHEMA, f"Bad prereg schema: {prereg.get('schema')!r}")
    _require(prereg.get("track") == TRACK_NAME, f"Bad prereg track: {prereg.get('track')!r}")
    _require(prereg.get("experiment") == EXPERIMENT_ID, f"Bad prereg experiment: {prereg.get('experiment')!r}")
    _require(prereg.get("model") == "Qwen/Qwen2.5-1.5B-Instruct", f"Bad prereg model: {prereg.get('model')!r}")
    _require(prereg.get("model_snapshot") == MODEL_SNAPSHOT_SHA, "Bad prereg model_snapshot")
    _require(prereg.get("siliqwen2_slqw_filename") == SLQW_FILENAME, "Bad prereg siliqwen2_slqw_filename")

    qcfg = prereg["kv_quant_config"]
    _require(_require_strict_int(qcfg.get("bf16_bytes_per_head_vec"), "bf16_vec") == 256, "Bad bf16 vec bytes")
    _require(_require_strict_int(qcfg.get("k3_bytes_per_head_vec"), "k3_vec") == 49, "Bad k3 vec bytes")
    _require(_require_strict_int(qcfg.get("v2_bytes_per_head_vec"), "v2_vec") == 33, "Bad v2 vec bytes")
    _require(_require_strict_int(qcfg.get("v3_bytes_per_head_vec"), "v3_vec") == 49, "Bad v3 vec bytes")
    _require(_require_strict_int(qcfg.get("primary_kv_bytes_per_head_tok"), "primary_kv_b") == 82, "Bad primary kv bytes")
    _require(_require_strict_int(qcfg.get("ceiling_kv_bytes_per_head_tok"), "ceiling_kv_b") == 98, "Bad ceiling kv bytes")
    _require(_require_strict_int(qcfg.get("ref_context_len"), "ref_context_len") == 2048, "Bad ref_context_len")
    _require(_require_strict_int(qcfg.get("ref_decode_appends"), "ref_decode_appends") == 11, "Bad ref_decode_appends")
    _require(qcfg.get("k3_scale_format") == "float8_e4m3fn", "Bad k3_scale_format")
    _require(qcfg.get("v2_scale_format") == "float8_e5m2", "Bad v2_scale_format")
    _require(qcfg.get("v3_scale_format") == "float8_e4m3fn", "Bad v3_scale_format")
    _require(_require_finite(qcfg.get("k_bias_extra_bpw"), "k_bias_extra_bpw") == 0.0, "Expected 0-bpw k_bias")
    _require(abs(_require_finite(qcfg.get("primary_kv_bpw"), "primary_kv_bpw") - float(alg["primary_kv_bpw"])) < 1e-12, "primary_kv_bpw mismatch")
    _require(abs(_require_finite(qcfg.get("ceiling_kv_bpw"), "ceiling_kv_bpw") - float(alg["ceiling_kv_bpw"])) < 1e-12, "ceiling_kv_bpw mismatch")

    anch = prereg["immutable_anchors"]
    _require(anch.get("energy_power_status") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "Bad energy_power_status")
    _require(_require_strict_int(anch.get("explicit_bos_token_id"), "explicit_bos_token_id") == QWEN2_BOS_TOKEN_ID, "Bad BOS anchor")
    _require(_require_finite(anch.get("nvml_min_hz"), "nvml_min_hz") == 50.0, "Bad nvml_min_hz")
    _require(_require_strict_int(anch.get("nvml_min_samples"), "nvml_min_samples") == 10, "Bad nvml_min_samples")
    _require(_require_strict_bool(anch.get("require_slqw_exact_dequant"), "require_slqw_exact_dequant") is True, "Bad slqw anchor")
    _require(_require_strict_bool(anch.get("require_true_bit_packing"), "require_true_bit_packing") is True, "Bad bit_packing anchor")
    _require(_require_strict_bool(anch.get("require_zero_backprop"), "require_zero_backprop") is True, "Bad zero_backprop anchor")
    _require(abs(_require_finite(anch.get("slqw_base_bpw"), "slqw_base_bpw") - 4.7304) < 1e-9, "Bad slqw_base_bpw")
    _require(_require_strict_int(anch.get("slqw_rot_mode"), "slqw_rot_mode") == 1, "Bad slqw_rot_mode")

    arms_cfg = prereg["arms"]
    bf16_phase = list(arms_cfg["bf16_phase"])
    slqw_phase = list(arms_cfg["slqw_phase"])
    arms_req = list(arms_cfg["all"])
    _require(all(type(x) is str for x in [*bf16_phase, *slqw_phase, *arms_req]), "Non-string arm name")
    _require(len(bf16_phase) == len(set(bf16_phase)) == 6, "Bad bf16_phase list")
    _require(len(slqw_phase) == len(set(slqw_phase)) == 4, "Bad slqw_phase list")
    _require(set(bf16_phase).isdisjoint(set(slqw_phase)), "Overlapping phase arm lists")
    _require(arms_req == [*bf16_phase, *slqw_phase], "arms.all != bf16_phase + slqw_phase")

    expected_specs: dict[str, tuple[str, int, int, str, str, str, bool, int, float]] = {
        "bf16_kv": ("bf16", 16, 16, "none", "none", "none", False, 0, 1.0),
        "s222_blk16_had163_k3v2": ("kv_quant", 3, 2, "per_token", "had163_s222", "had163_s222", True, 0, 1.0),
        "sylv_rht_h128_k3v2": ("kv_quant", 3, 2, "per_token", "sylvester_rht", "sylvester_rht", True, 0, 1.0),
        "primary_full128_h8had163_k3v2": ("kv_quant", 3, 2, "per_token", "h8_had163_rht", "h8_had163_rht", True, 0, 1.0),
        "ceiling_full128_h8had163_k3v3": ("kv_quant", 3, 3, "per_token", "h8_had163_rht", "h8_had163_rht", True, 0, 1.0),
        "r5_wrong_inv_decoy_k3v2": ("kv_quant", 3, 2, "per_token", "r5_decoy", "r5_decoy", True, 0, -1.0),
        "slqw_bf16_kv": ("bf16", 16, 16, "none", "none", "none", False, 0, 1.0),
        "slqw_primary_full128_h8had163_k3v2": ("kv_quant", 3, 2, "per_token", "h8_had163_rht", "h8_had163_rht", True, 0, 1.0),
        "slqw_ceiling_full128_h8had163_k3v3": ("kv_quant", 3, 3, "per_token", "h8_had163_rht", "h8_had163_rht", True, 0, 1.0),
        "slqw_r5_wrong_inv_decoy_k3v2": ("kv_quant", 3, 2, "per_token", "r5_decoy", "r5_decoy", True, 0, -1.0),
    }
    _require(
        set(ARM_CONFIG_TABLE.keys()) == set(arms_req) | {"unrot_k3v2_ref", "sylvester_h128_plain_ref", "h8_had163_bare_ref"},
        "ARM_CONFIG_TABLE keys mismatch",
    )
    for an in arms_req:
        c = ARM_CONFIG_TABLE[an]
        e = expected_specs[an]
        _require(
            (c["mode"], c["k_bits"], c["v_bits"], c["k_layout"], c["k_rot"], c["v_rot"], c["k_bias_sep"], c["sink_tokens"], c["bias_sign"]) == e,
            f"ARM_CONFIG_TABLE tampering detected for {an}: {c}",
        )
    return arms_req


def _validate_arm_vectors_and_cache(an: str, ad: dict[str, Any], acfg: dict[str, Any], prereg: dict[str, Any]) -> int | None:
    _require(isinstance(ad, dict), f"Arm {an} must be dict")
    qcfg = prereg["kv_quant_config"]
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    pk_cfg = prereg["benchmarks"]["passkey_niah"]
    arc_cfg = prereg["benchmarks"]["arc_challenge"]

    wt2_seqs = _require_strict_int(wt_cfg["eval_seqs"], "wt2.eval_seqs")
    wt2_slen = _require_strict_int(wt_cfg["eval_seq_len"], "wt2.eval_seq_len")
    pk_total = _require_strict_int(pk_cfg["total_items"], "pk.total_items")
    ctx_lens = [_require_strict_int(x, "pk.ctx_lens") for x in pk_cfg["context_lengths"]]
    depths_pct = [_require_strict_int(x, "pk.depths_pct") for x in pk_cfg["depths_pct"]]
    per_cell = _require_strict_int(pk_cfg["items_per_depth_per_len"], "pk.per_cell")
    pk_max_new = _require_strict_int(pk_cfg["max_new_tokens"], "pk.max_new_tokens")
    _require(pk_total == len(ctx_lens) * len(depths_pct) * per_cell, "Prereg passkey count inconsistent")
    arc_total_exp = _require_strict_int(arc_cfg["eval_items"], "arc.eval_items")

    n_per_len = len(depths_pct) * per_cell
    exp_wt2_qcalls = wt2_seqs * QWEN2_NUM_LAYERS * 2
    pk_batches = sum((n_per_len + (4 if cl <= 1024 else 2) - 1) // (4 if cl <= 1024 else 2) for cl in ctx_lens)
    exp_pk_qcalls = pk_batches * pk_max_new * QWEN2_NUM_LAYERS * 2
    is_pinned_arc = (
        arc_cfg.get("test_parquet_sha256") == PINNED_ARC_PARQUET_SHA256
        and _require_strict_int(arc_cfg.get("eval_seed"), "arc.eval_seed") == PINNED_ARC_EVAL_SEED
        and arc_total_exp == PINNED_ARC_EVAL_ITEMS
        and bool(arc_cfg.get("exact_length_batching")) is True
    )
    exp_arc_qcalls = (PINNED_ARC_EXACT_LEN_BATCHES * QWEN2_NUM_LAYERS * 2) if is_pinned_arc else None
    exp_qcalls = (exp_wt2_qcalls + exp_pk_qcalls + exp_arc_qcalls) if exp_arc_qcalls is not None else None

    q_calls = _require_strict_int(ad.get("quant_calls"), f"{an}.quant_calls")
    if acfg["mode"] == "kv_quant":
        if exp_qcalls is not None:
            _require(q_calls == exp_qcalls, f"Expected quant_calls == {exp_qcalls} for {an}, got {q_calls}")
        else:
            arc_rem = q_calls - exp_wt2_qcalls - exp_pk_qcalls
            _require(
                arc_rem >= QWEN2_NUM_LAYERS * 2 and arc_rem % (QWEN2_NUM_LAYERS * 2) == 0,
                f"Expected quant_calls >= {exp_wt2_qcalls + exp_pk_qcalls + QWEN2_NUM_LAYERS * 2} for {an}, got {q_calls}",
            )
    else:
        _require(q_calls == 0, f"Expected quant_calls == 0 for {an}, got {q_calls}")

    if "quant_calls_breakdown" in ad:
        qbd = ad["quant_calls_breakdown"]
        _require(
            isinstance(qbd, dict) and set(qbd.keys()) == {"wt2", "passkey", "arc"},
            f"Invalid quant_calls_breakdown keys for {an}",
        )
        qb_wt2 = _require_strict_int(qbd["wt2"], f"{an}.qbd.wt2")
        qb_pk = _require_strict_int(qbd["passkey"], f"{an}.qbd.passkey")
        qb_arc = _require_strict_int(qbd["arc"], f"{an}.qbd.arc")
        if acfg["mode"] == "kv_quant":
            _require(qb_wt2 == exp_wt2_qcalls, f"{an}.qbd.wt2 mismatch: {qb_wt2} != {exp_wt2_qcalls}")
            _require(qb_pk == exp_pk_qcalls, f"{an}.qbd.passkey mismatch: {qb_pk} != {exp_pk_qcalls}")
            if exp_arc_qcalls is not None:
                _require(qb_arc == exp_arc_qcalls, f"{an}.qbd.arc mismatch: {qb_arc} != {exp_arc_qcalls}")
            else:
                _require(qb_arc >= QWEN2_NUM_LAYERS * 2 and qb_arc % (QWEN2_NUM_LAYERS * 2) == 0, f"{an}.qbd.arc invalid: {qb_arc}")
        else:
            _require(qb_wt2 == 0 and qb_pk == 0 and qb_arc == 0, f"Expected zero quant_calls_breakdown for {an}")
        _require(qb_wt2 + qb_pk + qb_arc == q_calls, f"quant_calls_breakdown sum mismatch for {an}")

    ref_len = _require_strict_int(qcfg["ref_context_len"], "ref_context_len")
    dec_app = _require_strict_int(qcfg["ref_decode_appends"], "ref_decode_appends")
    live_pre_b = _require_strict_int(ad.get("live_cache_prefill_bytes_l2048"), f"{an}.live_pre_b")
    bf16_pre_b = _require_strict_int(ad.get("bf16_prefill_bytes_l2048"), f"{an}.bf16_pre_b")
    live_fin_b = _require_strict_int(ad.get("live_cache_final_bytes_l2059"), f"{an}.live_fin_b")
    bf16_fin_b = _require_strict_int(ad.get("bf16_final_bytes_l2059"), f"{an}.bf16_fin_b")

    per_batch_bf16_pre = QWEN2_NUM_LAYERS * QWEN2_NUM_KV_HEADS * ref_len * 512
    _require(bf16_pre_b > 0 and bf16_pre_b % per_batch_bf16_pre == 0, f"Invalid bf16_prefill_bytes_l2048 for {an}")
    bsz = bf16_pre_b // per_batch_bf16_pre
    exp_bsz_2048 = min(2, n_per_len)
    _require(bsz == exp_bsz_2048, f"Expected Passkey L={ref_len} batch size {exp_bsz_2048} for {an}, got {bsz}")
    _require(bf16_fin_b == bsz * QWEN2_NUM_LAYERS * QWEN2_NUM_KV_HEADS * (ref_len + dec_app) * 512, f"Invalid bf16_final_bytes_l2059 for {an}")

    ek_p, ev_p = exact_streaming_kv_bytes_per_head(
        ref_len, mode=str(acfg["mode"]), k_bits=int(acfg["k_bits"]), v_bits=int(acfg["v_bits"]),
        k_layout=str(acfg["k_layout"]), sink_tokens=int(acfg["sink_tokens"]),
    )
    ek_f, ev_f = exact_streaming_kv_bytes_per_head_after_decode(
        ref_len, dec_app, mode=str(acfg["mode"]), k_bits=int(acfg["k_bits"]), v_bits=int(acfg["v_bits"]),
        k_layout=str(acfg["k_layout"]), sink_tokens=int(acfg["sink_tokens"]),
    )
    exp_pre_b = bsz * QWEN2_NUM_LAYERS * QWEN2_NUM_KV_HEADS * (ek_p + ev_p)
    exp_fin_b = bsz * QWEN2_NUM_LAYERS * QWEN2_NUM_KV_HEADS * (ek_f + ev_f)
    _require(live_pre_b == exp_pre_b, f"Live prefill bytes mismatch for {an}: {live_pre_b} != {exp_pre_b}")
    _require(live_fin_b == exp_fin_b, f"Live final bytes mismatch for {an}: {live_fin_b} != {exp_fin_b}")

    exp_pre_comp = float(Fraction(bf16_pre_b, exp_pre_b))
    exp_pre_bpw = float(Fraction(exp_pre_b * 16, bf16_pre_b))
    exp_fin_comp = float(Fraction(bf16_fin_b, exp_fin_b))
    exp_fin_bpw = float(Fraction(exp_fin_b * 16, bf16_fin_b))
    _require(abs(_require_finite(ad.get("live_cache_bpw_l2048"), f"{an}.pre_bpw") - exp_pre_bpw) < 1e-9, f"pre bpw mismatch for {an}")
    _require(abs(_require_finite(ad.get("live_cache_compression_ratio_l2048"), f"{an}.pre_comp") - exp_pre_comp) < 1e-9, f"pre comp mismatch for {an}")
    _require(abs(_require_finite(ad.get("live_cache_final_bpw"), f"{an}.fin_bpw") - exp_fin_bpw) < 1e-9, f"fin bpw mismatch for {an}")
    _require(abs(_require_finite(ad.get("live_cache_final_compression_ratio"), f"{an}.fin_comp") - exp_fin_comp) < 1e-9, f"fin comp mismatch for {an}")

    seq_nlls = ad.get("wt2_seq_nlls")
    _require(isinstance(seq_nlls, list) and len(seq_nlls) == wt2_seqs, f"Bad wt2_seq_nlls len for {an}")
    nlls_f = [_require_finite(x, f"{an}.wt2_seq_nlls") for x in seq_nlls]
    _require(_require_strict_int(ad.get("wt2_eval_tokens"), f"{an}.wt2_toks") == wt2_seqs * (wt2_slen - 1), f"Bad wt2_eval_tokens for {an}")
    calc_mean_nll = sum(nlls_f) / float(wt2_seqs)
    _require(calc_mean_nll <= 700.0, f"WT2 NLL overflow for {an}")
    _require(abs(_require_finite(ad.get("wt2_mean_nll"), f"{an}.wt2_mean_nll") - calc_mean_nll) <= 1e-12, f"wt2_mean_nll mismatch for {an}")
    calc_ppl = math.exp(calc_mean_nll)
    _require(abs(_require_finite(ad.get("wt2_ppl"), f"{an}.wt2_ppl") - calc_ppl) <= 1e-11 * max(1.0, calc_ppl), f"wt2_ppl mismatch for {an}")

    pk_hits = ad.get("passkey_hits")
    _require(isinstance(pk_hits, list) and len(pk_hits) == pk_total, f"Bad passkey_hits len for {an}")
    hits_i = [_require_strict_int(x, f"{an}.passkey_hits") for x in pk_hits]
    _require(all(x in (0, 1) for x in hits_i), f"Non-binary passkey_hits for {an}")
    _require(_require_strict_int(ad.get("passkey_total"), f"{an}.pk_tot") == pk_total, f"pk_total mismatch for {an}")
    _require(_require_strict_int(ad.get("passkey_correct_count"), f"{an}.pk_corr") == sum(hits_i), f"pk_corr mismatch for {an}")
    _require(abs(_require_finite(ad.get("passkey_acc"), f"{an}.pk_acc") - (sum(hits_i) / float(pk_total))) <= 1e-12, f"pk_acc mismatch for {an}")

    by_len = ad.get("passkey_by_len")
    by_depth = ad.get("passkey_by_depth")
    _require(isinstance(by_len, dict) and set(by_len.keys()) == {str(cl) for cl in ctx_lens}, f"Bad passkey_by_len for {an}")
    _require(isinstance(by_depth, dict) and set(by_depth.keys()) == {str(d) for d in depths_pct}, f"Bad passkey_by_depth for {an}")
    for li, cl in enumerate(ctx_lens):
        sub = hits_i[li * n_per_len : (li + 1) * n_per_len]
        _require(abs(_require_finite(by_len[str(cl)], f"{an}.by_len.{cl}") - (sum(sub) / float(n_per_len))) <= 1e-12, f"by_len mismatch for {an}.{cl}")
    for di, dp in enumerate(depths_pct):
        sub_d: list[int] = []
        for li in range(len(ctx_lens)):
            st = li * n_per_len + di * per_cell
            sub_d.extend(hits_i[st : st + per_cell])
        _require(abs(_require_finite(by_depth[str(dp)], f"{an}.by_depth.{dp}") - (sum(sub_d) / float(len(sub_d)))) <= 1e-12, f"by_depth mismatch for {an}.{dp}")

    arc_vec = ad.get("arc_acc_norm_vec")
    _require(isinstance(arc_vec, list) and len(arc_vec) == arc_total_exp, f"Bad arc_acc_norm_vec len for {an}")
    arc_i = [_require_strict_int(x, f"{an}.arc_vec") for x in arc_vec]
    _require(all(x in (0, 1) for x in arc_i), f"Non-binary arc_vec for {an}")
    _require(_require_strict_int(ad.get("arc_total"), f"{an}.arc_tot") == arc_total_exp, f"arc_tot mismatch for {an}")
    _require(_require_strict_int(ad.get("arc_correct_count"), f"{an}.arc_corr") == sum(arc_i), f"arc_corr mismatch for {an}")
    _require(abs(_require_finite(ad.get("arc_acc_norm"), f"{an}.arc_acc") - (sum(arc_i) / float(arc_total_exp))) <= 1e-12, f"arc_acc mismatch for {an}")
    lans_vec = ad.get("arc_L_ans_vec")
    _require(isinstance(lans_vec, list) and len(lans_vec) == arc_total_exp, f"Bad arc_L_ans_vec len for {an}")
    lans_f = [_require_finite(x, f"{an}.arc_L_ans_vec") for x in lans_vec]
    _require(abs(_require_finite(ad.get("arc_L_ans"), f"{an}.arc_L_ans") - (sum(lans_f) / float(arc_total_exp))) <= 1e-12, f"arc_L_ans mismatch for {an}")

    exp_wt2_toks = wt2_seqs * wt2_slen
    exp_pk_toks = sum(n_per_len * (cl + pk_max_new - 1) for cl in ctx_lens)
    exp_arc_toks = PINNED_ARC_TOKENS_PER_ARM if is_pinned_arc else None
    if "wt2_tokens_processed" in ad:
        _require(
            _require_strict_int(ad["wt2_tokens_processed"], f"{an}.wt2_tokens_processed") == exp_wt2_toks,
            f"{an}.wt2_tokens_processed mismatch",
        )
    if "passkey_tokens_processed" in ad:
        _require(
            _require_strict_int(ad["passkey_tokens_processed"], f"{an}.passkey_tokens_processed") == exp_pk_toks,
            f"{an}.passkey_tokens_processed mismatch",
        )
    if "arc_tokens_processed" in ad:
        arc_toks_val = _require_strict_int(ad["arc_tokens_processed"], f"{an}.arc_tokens_processed")
        if exp_arc_toks is not None:
            _require(arc_toks_val == exp_arc_toks, f"{an}.arc_tokens_processed mismatch: {arc_toks_val} != {exp_arc_toks}")
        else:
            _require(arc_toks_val >= arc_total_exp * 2, f"{an}.arc_tokens_processed too small: {arc_toks_val}")
            exp_arc_toks = arc_toks_val
    return None if exp_arc_toks is None else (exp_wt2_toks + exp_pk_toks + exp_arc_toks)


def _validate_calibrated_centroids(prereg: dict[str, Any], outcomes: dict[str, Any]) -> None:
    cal = outcomes.get("calibrated_centroids")
    _require(isinstance(cal, dict) and set(cal.keys()) == {"bf16", "slqw"}, "Invalid calibrated_centroids top-level keys")

    exp_bf16 = {
        an for an in prereg["arms"]["bf16_phase"] if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant"
    } | {"unrot_k3v2_ref", "sylvester_h128_plain_ref", "h8_had163_bare_ref"}
    exp_slqw = {
        an for an in prereg["arms"]["slqw_phase"] if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant"
    }

    for phase, exp_arms in (("bf16", exp_bf16), ("slqw", exp_slqw)):
        p_dict = cal.get(phase)
        _require(isinstance(p_dict, dict) and set(p_dict.keys()) == exp_arms, f"calibrated_centroids.{phase} arm set mismatch")
        for an in sorted(exp_arms):
            ad = p_dict[an]
            _require(isinstance(ad, dict) and set(ad.keys()) == {"K", "V"}, f"calibrated_centroids.{phase}.{an} must have K and V")
            acfg = ARM_CONFIG_TABLE[an]
            for kv_key, bits_key in (("K", "k_bits"), ("V", "v_bits")):
                exp_len = 1 << int(acfg[bits_key])
                vec = ad[kv_key]
                _require(isinstance(vec, list) and len(vec) == exp_len, f"Bad centroid len for {phase}.{an}.{kv_key}")
                vals = [_require_finite(x, f"cal.{phase}.{an}.{kv_key}") for x in vec]
                half = exp_len // 2
                _require(all(vals[i] < vals[i + 1] for i in range(exp_len - 1)), f"Non-monotonic centroids for {phase}.{an}.{kv_key}")
                _require(vals[half] > 0.0, f"Non-positive upper centroids for {phase}.{an}.{kv_key}")
                _require(all(vals[i] == -vals[-1 - i] for i in range(half)), f"Asymmetric centroids for {phase}.{an}.{kv_key}")

    _require(
        _strict_json_eq(cal["bf16"]["r5_wrong_inv_decoy_k3v2"], cal["bf16"]["primary_full128_h8had163_k3v2"]),
        "BF16 R5 decoy centroids mismatch primary",
    )
    _require(
        _strict_json_eq(cal["slqw"]["slqw_r5_wrong_inv_decoy_k3v2"], cal["slqw"]["slqw_primary_full128_h8had163_k3v2"]),
        "SLQW R5 decoy centroids mismatch primary",
    )


def _validate_sqnr_and_stress(
    prereg: dict[str, Any],
    outcomes: dict[str, Any],
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any], int, int]:
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    exp_sqnr_toks = _require_strict_int(wt_cfg["sqnr_eval_seqs"], "wt2.sqnr_eval_seqs") * _require_strict_int(wt_cfg["eval_seq_len"], "wt2.eval_seq_len")
    sq_bf16_root = outcomes.get("sqnr_and_stress_bf16", {})
    sq_slqw_root = outcomes.get("sqnr_and_stress_slqw", {})
    _require(isinstance(sq_bf16_root, dict) and isinstance(sq_slqw_root, dict), "Missing sqnr_and_stress dicts")
    sq_bf16_toks = _require_strict_int(sq_bf16_root.get("tokens_processed"), "sqnr_bf16.tokens_processed")
    sq_slqw_toks = _require_strict_int(sq_slqw_root.get("tokens_processed"), "sqnr_slqw.tokens_processed")
    _require(sq_bf16_toks == exp_sqnr_toks, f"sqnr_and_stress_bf16.tokens_processed mismatch: {sq_bf16_toks} != {exp_sqnr_toks}")
    _require(sq_slqw_toks == exp_sqnr_toks, f"sqnr_and_stress_slqw.tokens_processed mismatch: {sq_slqw_toks} != {exp_sqnr_toks}")

    bf16_q = {an for an in prereg["arms"]["bf16_phase"] if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant"}
    slqw_q = {an for an in prereg["arms"]["slqw_phase"] if ARM_CONFIG_TABLE[an]["mode"] == "kv_quant"}
    sq_bf16 = sq_bf16_root.get("real_kv_metrics")
    sq_slqw = sq_slqw_root.get("real_kv_metrics")
    _require(isinstance(sq_bf16, dict) and set(sq_bf16.keys()) == bf16_q, "Mismatch in sqnr_and_stress_bf16.real_kv_metrics")
    _require(isinstance(sq_slqw, dict) and set(sq_slqw.keys()) == slqw_q, "Mismatch in sqnr_and_stress_slqw.real_kv_metrics")
    _require(set(sq_bf16.keys()).isdisjoint(set(sq_slqw.keys())), "Overlapping SQNR keys")

    if "sqnr_quant_calls" in sq_bf16_root:
        exp_sq_q = _require_strict_int(wt_cfg["sqnr_eval_seqs"], "wt2.sqnr_eval_seqs") * QWEN2_NUM_LAYERS * 2
        sq_qc_1 = sq_bf16_root["sqnr_quant_calls"]
        _require(isinstance(sq_qc_1, dict) and set(sq_qc_1.keys()) == bf16_q, "Bad sqnr_bf16.sqnr_quant_calls keys")
        for an in bf16_q:
            _require(_require_strict_int(sq_qc_1[an], f"sqnr_qc.{an}") == exp_sq_q, f"Bad sqnr_quant_calls for {an}")
    if "sqnr_quant_calls" in sq_slqw_root:
        exp_sq_q = _require_strict_int(wt_cfg["sqnr_eval_seqs"], "wt2.sqnr_eval_seqs") * QWEN2_NUM_LAYERS * 2
        sq_qc_2 = sq_slqw_root["sqnr_quant_calls"]
        _require(isinstance(sq_qc_2, dict) and set(sq_qc_2.keys()) == slqw_q, "Bad sqnr_slqw.sqnr_quant_calls keys")
        for an in slqw_q:
            _require(_require_strict_int(sq_qc_2[an], f"sqnr_qc.{an}") == exp_sq_q, f"Bad sqnr_quant_calls for {an}")

    all_sqnr = {**sq_bf16, **sq_slqw}
    for an, arm_sq in all_sqnr.items():
        _require(isinstance(arm_sq, dict), f"Bad SQNR dict for {an}")
        for kind in ("K_full", "K_signal", "V"):
            d = arm_sq.get(kind)
            _require(isinstance(d, dict), f"Missing {kind} SQNR for {an}")
            _require_finite(d.get("pooled_sqnr_db"), f"{an}.{kind}.pooled")
            _require_finite(d.get("body_pooled_sqnr_db"), f"{an}.{kind}.body")
            lsq = d.get("layer_sqnr_db")
            _require(isinstance(lsq, list) and len(lsq) == QWEN2_NUM_LAYERS, f"Bad layer_sqnr_db len for {an}.{kind}")
            lsq_f = [_require_finite(v, f"{an}.{kind}.l") for v in lsq]
            _require(abs(_require_finite(d.get("layer_mean_sqnr_db"), f"{an}.{kind}.mean") - (sum(lsq_f) / float(QWEN2_NUM_LAYERS))) <= 1e-12, f"SQNR mean mismatch {an}.{kind}")
            _require(abs(_require_finite(d.get("layer_min_sqnr_db"), f"{an}.{kind}.min") - min(lsq_f)) <= 1e-12, f"SQNR min mismatch {an}.{kind}")
            _require(abs(_require_finite(d.get("layer_max_sqnr_db"), f"{an}.{kind}.max") - max(lsq_f)) <= 1e-12, f"SQNR max mismatch {an}.{kind}")
            if kind in ("K_signal", "V"):
                _require(_require_finite(d.get("mean_crest_factor"), f"{an}.{kind}.crest") >= 1.0, f"Invalid crest factor < 1.0 for {an}.{kind}")

    wk3 = sq_bf16_root.get("walsh_spike_stress_k3")
    wv2 = sq_bf16_root.get("walsh_spike_stress_v2")
    for wlabel, wdict in (("walsh_spike_stress_k3", wk3), ("walsh_spike_stress_v2", wv2)):
        _require(isinstance(wdict, dict) and set(wdict.keys()) == set(STRESS_OP_NAMES), f"Bad {wlabel} keys")
        for req_w in STRESS_OP_NAMES:
            wd = wdict[req_w]
            w_vals = [_require_finite(wd.get(pk, {}).get("sqnr_db"), f"{wlabel}.{req_w}.{pk}") for pk in WALSH_PROBE_NAMES]
            sp_vals = [_require_finite(wd.get(pk, {}).get("sqnr_db"), f"{wlabel}.{req_w}.{pk}") for pk in SPIKE_PROBE_NAMES]
            for pk in (*WALSH_PROBE_NAMES, *SPIKE_PROBE_NAMES):
                _require(_require_finite(wd[pk].get("mean_crest"), f"{wlabel}.{req_w}.{pk}.crest") >= 1.0, f"Invalid stress crest < 1.0 for {wlabel}.{req_w}.{pk}")
            _require(abs(_require_finite(wd.get("walsh_composite_mean_sqnr_db"), f"{wlabel}.{req_w}.wcomp") - (sum(w_vals) / float(len(w_vals)))) <= 1e-12, f"{wlabel} wcomp mismatch")
            _require(abs(_require_finite(wd.get("spike_composite_mean_sqnr_db"), f"{wlabel}.{req_w}.spcomp") - (sum(sp_vals) / float(len(sp_vals)))) <= 1e-12, f"{wlabel} spcomp mismatch")
    return all_sqnr, wk3, wv2, sq_bf16_toks, sq_slqw_toks


def _validate_nvml_telemetry(
    nvml: dict[str, Any],
    prereg: dict[str, Any],
    *,
    expected_tokens: int | None = None,
) -> bool:
    _require(isinstance(nvml, dict), "Missing nvml_telemetry dict")
    dur = _require_finite(nvml.get("duration_s"), "nvml.duration_s")
    toks = _require_strict_int(nvml.get("tokens_processed"), "nvml.tokens_processed")
    nsamp = _require_strict_int(nvml.get("nvml_samples"), "nvml.nvml_samples")
    hz = _require_finite(nvml.get("nvml_hz"), "nvml.nvml_hz")
    avg_w = _require_finite(nvml.get("nvml_avg_power_w"), "nvml.nvml_avg_power_w")
    ej_tot = _require_finite(nvml.get("energy_j_total"), "nvml.energy_j_total")
    ej_tok = _require_finite(nvml.get("energy_j_per_tok"), "nvml.energy_j_per_tok")
    tok_ej = _require_finite(nvml.get("energy_tok_per_j"), "nvml.energy_tok_per_j")
    ewh = _require_finite(nvml.get("energy_wh_run"), "nvml.energy_wh_run")
    temp_pk = _require_finite(nvml.get("gpu_temp_c"), "nvml.gpu_temp_c")
    temp_mn = _require_finite(nvml.get("gpu_temp_mean_c"), "nvml.gpu_temp_mean_c")

    _require(
        dur > 0.0 and toks > 0 and nsamp > 0 and avg_w > 0.0 and ej_tot > 0.0 and temp_pk > 0.0 and temp_mn > 0.0,
        "Non-positive NVML telemetry field",
    )
    _require(temp_pk >= temp_mn, f"NVML peak temp < mean temp: {temp_pk} < {temp_mn}")
    if expected_tokens is not None:
        _require(toks == expected_tokens, f"NVML tokens_processed mismatch: {toks} != {expected_tokens}")
    _require(abs(hz - (float(nsamp) / dur)) <= 1e-9 * max(1.0, hz), "NVML hz formula mismatch")
    _require(abs(ej_tot - (avg_w * dur)) <= 1e-9 * max(1.0, ej_tot), "NVML energy_j_total formula mismatch")
    _require(abs(ej_tok - (ej_tot / float(toks))) <= 1e-12 * max(1.0, ej_tok), "NVML energy_j_per_tok formula mismatch")
    _require(abs(tok_ej - (float(toks) / ej_tot)) <= 1e-9 * max(1.0, tok_ej), "NVML energy_tok_per_j formula mismatch")
    _require(abs(ewh - (ej_tot / 3600.0)) <= 1e-12 * max(1.0, ewh), "NVML energy_wh_run formula mismatch")

    anch = prereg["immutable_anchors"]
    return (
        nvml.get("provenance_tag") == str(anch["energy_power_status"])
        and nvml.get("disclaimer") == NVML_DISCLAIMER
        and nsamp >= int(anch["nvml_min_samples"])
        and hz >= float(anch["nvml_min_hz"])
    )


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
) -> dict[str, Any]:
    """Pure-stdlib deterministic derivation of STAGE1_VERDICT.json from PREREG + paired_outcomes."""
    _require(isinstance(outcomes, dict), "outcomes must be a dict")
    _require(outcomes.get("schema") == OUTCOMES_SCHEMA, f"Bad outcomes schema: {outcomes.get('schema')!r}")
    _require(outcomes.get("track") == TRACK_NAME, f"Bad outcomes track: {outcomes.get('track')!r}")
    _require(outcomes.get("experiment") == EXPERIMENT_ID, f"Bad outcomes experiment: {outcomes.get('experiment')!r}")
    _require(outcomes.get("prereg_sha256") == prereg_sha, "outcomes.prereg_sha256 mismatch")

    qcfg = prereg["kv_quant_config"]
    alg = verify_exact_algebra_and_bpw(
        int(qcfg["d_seed_base"]),
        int(qcfg["s_seed_base"]),
        ref_len=int(qcfg["ref_context_len"]),
        decode_appends=int(qcfg["ref_decode_appends"]),
    )
    arms_req = _validate_prereg_and_arm_config(prereg, alg)

    arms = outcomes.get("arms")
    _require(isinstance(arms, dict) and set(arms.keys()) == set(arms_req), "Arm set mismatch in outcomes")
    arm_tok_totals = [
        _validate_arm_vectors_and_cache(an, arms[an], ARM_CONFIG_TABLE[an], prereg) for an in arms_req
    ]

    _validate_calibrated_centroids(prereg, outcomes)
    all_sqnr, wk3, wv2, sq_bf16_toks, sq_slqw_toks = _validate_sqnr_and_stress(prereg, outcomes)

    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    n_perm = _require_strict_int(kg1_cfg["n_perm"], "kg1.n_perm")
    p_thr = _require_finite(kg1_cfg["p_threshold"], "kg1.p_threshold")
    p_seed = _require_strict_int(kg1_cfg["perm_seed_base"], "kg1.perm_seed_base")

    bf16 = arms["bf16_kv"]
    s222 = arms["s222_blk16_had163_k3v2"]
    sylv = arms["sylv_rht_h128_k3v2"]
    prim = arms["primary_full128_h8had163_k3v2"]
    ceil = arms["ceiling_full128_h8had163_k3v3"]
    r5 = arms["r5_wrong_inv_decoy_k3v2"]

    sl_bf16 = arms["slqw_bf16_kv"]
    sl_prim = arms["slqw_primary_full128_h8had163_k3v2"]
    sl_ceil = arms["slqw_ceiling_full128_h8had163_k3v3"]
    sl_r5 = arms["slqw_r5_wrong_inv_decoy_k3v2"]

    # Paired statistical tests (WT2: A - B > 0 means B has strictly lower NLL/PPL than A)
    stat_prim_vs_s222_wt2 = paired_sign_flip_p(s222["wt2_seq_nlls"], prim["wt2_seq_nlls"], seed=p_seed + 1, n_perm=n_perm)
    stat_prim_vs_r5_wt2 = paired_sign_flip_p(r5["wt2_seq_nlls"], prim["wt2_seq_nlls"], seed=p_seed + 2, n_perm=n_perm)
    stat_prim_vs_r5_pk = exact_mcnemar_one_sided_gt(prim["passkey_hits"], r5["passkey_hits"])
    stat_ceil_vs_prim_wt2 = paired_sign_flip_p(prim["wt2_seq_nlls"], ceil["wt2_seq_nlls"], seed=p_seed + 3, n_perm=n_perm)
    stat_prim_vs_sylv_wt2 = paired_sign_flip_p(sylv["wt2_seq_nlls"], prim["wt2_seq_nlls"], seed=p_seed + 4, n_perm=n_perm)
    stat_prim_vs_s222_arc = exact_mcnemar_one_sided_gt(prim["arc_acc_norm_vec"], s222["arc_acc_norm_vec"])

    stat_sl_prim_vs_r5_wt2 = paired_sign_flip_p(sl_r5["wt2_seq_nlls"], sl_prim["wt2_seq_nlls"], seed=p_seed + 5, n_perm=n_perm)
    stat_sl_prim_vs_r5_pk = exact_mcnemar_one_sided_gt(sl_prim["passkey_hits"], sl_r5["passkey_hits"])
    stat_sl_ceil_vs_prim_wt2 = paired_sign_flip_p(sl_prim["wt2_seq_nlls"], sl_ceil["wt2_seq_nlls"], seed=p_seed + 6, n_perm=n_perm)

    # KG-1: Primary Full-128D H_8_Had16_3 3bK/2bV (2.5625 bpw, sink=0) on BF16
    kg1_bpw_ok = (
        abs(float(prim["live_cache_bpw_l2048"]) - float(kg1_cfg["exact_primary_bpw"])) < 1e-9
        and abs(float(prim["live_cache_final_bpw"]) - float(kg1_cfg["exact_primary_bpw"])) < 1e-9
        and abs(float(prim["live_cache_compression_ratio_l2048"]) - float(kg1_cfg["exact_primary_compression"])) < 1e-6
    )
    kg1_quality_ok = (
        float(prim["wt2_ppl"]) <= float(kg1_cfg["max_primary_wt2_ppl"])
        and float(prim["passkey_acc"]) >= float(kg1_cfg["min_primary_passkey_acc"])
        and float(prim["arc_acc_norm"]) >= float(kg1_cfg["min_primary_arc_acc_norm"])
    )
    kg1_beats_s222 = (
        float(prim["wt2_ppl"]) < float(s222["wt2_ppl"])
        and float(stat_prim_vs_s222_wt2["p_one_sided"]) < p_thr
        and float(prim["arc_acc_norm"]) > float(s222["arc_acc_norm"])
    )
    kg1_beats_r5 = (
        float(prim["wt2_ppl"]) < float(r5["wt2_ppl"])
        and float(stat_prim_vs_r5_wt2["p_one_sided"]) < p_thr
        and float(stat_prim_vs_r5_pk["p_one_sided"]) < p_thr
        and float(r5["wt2_ppl"]) > float(kg1_cfg["min_r5_decoy_wt2_ppl"])
        and float(r5["passkey_acc"]) <= float(kg1_cfg["max_r5_decoy_passkey_acc"])
    )
    kg1_pass = bool(kg1_bpw_ok and kg1_quality_ok and kg1_beats_s222 and kg1_beats_r5)

    # KG-2: Near-Lossless 3bK/3bV (3.0625 bpw) Ceiling & SiliQwen 2.0 Full Stack < 4.0 GiB VRAM
    res = outcomes.get("resources", {})
    _require(isinstance(res, dict), "Missing resources dict")
    p1_vram = _require_finite(res.get("phase1_bf16_peak_vram_gib"), "phase1_peak_vram_gib")
    p2_vram = _require_finite(res.get("phase2_slqw_peak_vram_gib"), "phase2_peak_vram_gib")
    overall_vram = _require_finite(res.get("overall_peak_vram_gib"), "overall_peak_vram_gib")
    _require(
        p1_vram > 0.0 and p2_vram > 0.0 and overall_vram > 0.0,
        f"Non-positive peak VRAM GiB: p1={p1_vram}, p2={p2_vram}, overall={overall_vram}",
    )
    _require(
        p1_vram > 0.5 and p2_vram > 0.5,
        f"Peak VRAM below 0.5 GiB model-weight floor: p1={p1_vram}, p2={p2_vram}",
    )
    _require(abs(overall_vram - max(p1_vram, p2_vram)) < 1e-9, "overall_peak_vram_gib mismatch")
    backprop_b = _require_strict_int(res.get("backprop_bytes"), "backprop_bytes")
    alloc_p1 = _require_strict_int(res.get("cuda_alloc_after_phase1_bytes"), "cuda_alloc_after_phase1_bytes")
    alloc_end = _require_strict_int(res.get("cuda_alloc_after_bytes"), "cuda_alloc_after_bytes")
    _require(backprop_b >= 0 and alloc_p1 >= 0 and alloc_end >= 0, "Negative resource byte counter")

    p2_thr = float(kg2_cfg["p_threshold"])
    kg2_bpw_ok = (
        abs(float(ceil["live_cache_bpw_l2048"]) - float(kg2_cfg["exact_ceiling_bpw"])) < 1e-9
        and abs(float(ceil["live_cache_final_bpw"]) - float(kg2_cfg["exact_ceiling_bpw"])) < 1e-9
        and abs(float(ceil["live_cache_compression_ratio_l2048"]) - float(kg2_cfg["exact_ceiling_compression"])) < 1e-6
        and abs(float(sl_prim["live_cache_bpw_l2048"]) - float(kg1_cfg["exact_primary_bpw"])) < 1e-9
        and abs(float(sl_ceil["live_cache_bpw_l2048"]) - float(kg2_cfg["exact_ceiling_bpw"])) < 1e-9
        and abs(float(sl_ceil["live_cache_final_bpw"]) - float(kg2_cfg["exact_ceiling_bpw"])) < 1e-9
    )
    kg2_bf16_ceil_ok = (
        float(ceil["wt2_ppl"]) <= float(kg2_cfg["max_bf16_ceiling_wt2_ppl"])
        and float(ceil["passkey_acc"]) >= float(kg2_cfg["min_bf16_ceiling_passkey_acc"])
        and float(ceil["arc_acc_norm"]) >= float(kg2_cfg["min_bf16_ceiling_arc_acc_norm"])
        and float(ceil["wt2_ppl"]) < float(prim["wt2_ppl"])
        and float(stat_ceil_vs_prim_wt2["p_one_sided"]) < p2_thr
    )
    kg2_slqw_ok = (
        float(sl_bf16["passkey_acc"]) >= float(kg2_cfg["min_slqw_bf16_passkey_anchor"])
        and float(sl_prim["wt2_ppl"]) <= float(kg2_cfg["max_slqw_primary_wt2_ppl"])
        and float(sl_prim["passkey_acc"]) >= float(kg2_cfg["min_slqw_primary_passkey_acc"])
        and float(sl_prim["arc_acc_norm"]) >= float(kg2_cfg["min_slqw_primary_arc_acc_norm"])
        and float(sl_prim["wt2_ppl"]) < float(sl_r5["wt2_ppl"])
        and float(stat_sl_prim_vs_r5_wt2["p_one_sided"]) < p2_thr
        and float(stat_sl_prim_vs_r5_pk["p_one_sided"]) < p2_thr
        and float(sl_r5["wt2_ppl"]) > float(kg2_cfg["min_r5_decoy_wt2_ppl"])
        and float(sl_r5["passkey_acc"]) <= float(kg2_cfg["max_r5_decoy_passkey_acc"])
        and float(sl_ceil["wt2_ppl"]) <= float(kg2_cfg["max_slqw_ceiling_wt2_ppl"])
        and float(sl_ceil["passkey_acc"]) >= float(kg2_cfg["min_slqw_ceiling_passkey_acc"])
        and float(sl_ceil["arc_acc_norm"]) >= float(kg2_cfg["min_slqw_ceiling_arc_acc_norm"])
        and float(sl_ceil["wt2_ppl"]) < float(sl_prim["wt2_ppl"])
        and float(stat_sl_ceil_vs_prim_wt2["p_one_sided"]) < p2_thr
        and p2_vram < float(kg2_cfg["max_slqw_vram_gib"])
    )
    kg2_pass = bool(kg2_bpw_ok and kg2_bf16_ceil_ok and kg2_slqw_ok)

    # KG-3: Walsh Stress >= +5 dB vs H_128 + Spike Anti-Collapse Fix vs S222 + Real Parity vs Sylvester RHT
    k3_gain_vs_h128 = float(wk3["primary_full128_h8had163_k3v2"]["walsh_composite_mean_sqnr_db"]) - float(wk3["sylvester_h128_plain_ref"]["walsh_composite_mean_sqnr_db"])
    v2_gain_vs_h128 = float(wv2["primary_full128_h8had163_k3v2"]["walsh_composite_mean_sqnr_db"]) - float(wv2["sylvester_h128_plain_ref"]["walsh_composite_mean_sqnr_db"])
    k3_bare_vs_h128 = float(wk3["h8_had163_bare_ref"]["walsh_composite_mean_sqnr_db"]) - float(wk3["sylvester_h128_plain_ref"]["walsh_composite_mean_sqnr_db"])
    v2_bare_vs_h128 = float(wv2["h8_had163_bare_ref"]["walsh_composite_mean_sqnr_db"]) - float(wv2["sylvester_h128_plain_ref"]["walsh_composite_mean_sqnr_db"])

    k3_spike_gain_vs_s222 = float(wk3["primary_full128_h8had163_k3v2"]["coord_spike_128"]["sqnr_db"]) - float(wk3["s222_blk16_had163_k3v2"]["coord_spike_128"]["sqnr_db"])
    v2_spike_gain_vs_s222 = float(wv2["primary_full128_h8had163_k3v2"]["coord_spike_128"]["sqnr_db"]) - float(wv2["s222_blk16_had163_k3v2"]["coord_spike_128"]["sqnr_db"])

    full128_vs_sylv_wt2_delta = float(prim["wt2_ppl"]) - float(sylv["wt2_ppl"])
    full128_vs_sylv_pk_delta = float(prim["passkey_acc"]) - float(sylv["passkey_acc"])
    full128_vs_s222_wt2_delta = float(prim["wt2_ppl"]) - float(s222["wt2_ppl"])
    full128_vs_s222_arc_delta = float(prim["arc_acc_norm"]) - float(s222["arc_acc_norm"])

    kg3_pass = bool(
        k3_gain_vs_h128 >= float(kg3_cfg["min_k3_comp_gain_vs_sylv_h128_db"])
        and v2_gain_vs_h128 >= float(kg3_cfg["min_v2_comp_gain_vs_sylv_h128_db"])
        and k3_spike_gain_vs_s222 >= float(kg3_cfg["min_k3_spike_gain_vs_s222_db"])
        and v2_spike_gain_vs_s222 >= float(kg3_cfg["min_v2_spike_gain_vs_s222_db"])
        and full128_vs_sylv_wt2_delta <= float(kg3_cfg["max_full128_vs_sylv_wt2_delta"])
        and full128_vs_sylv_pk_delta >= -float(kg3_cfg["max_full128_vs_sylv_pk_drop"])
    )

    # KG-4: VRAM / NVML / Clean Teardown / Hygiene
    wt_cfg = prereg["benchmarks"]["wikitext2"]
    exp_cal_toks_phase = _require_strict_int(wt_cfg["cal_seqs"], "wt2.cal_seqs") * _require_strict_int(wt_cfg["cal_seq_len"], "wt2.cal_seq_len")
    if "calibration_tokens_processed" in outcomes:
        cal_toks_obj = outcomes["calibration_tokens_processed"]
        _require(isinstance(cal_toks_obj, dict) and set(cal_toks_obj.keys()) == {"bf16", "slqw"}, "Bad calibration_tokens_processed keys")
        _require(_require_strict_int(cal_toks_obj["bf16"], "cal_toks.bf16") == exp_cal_toks_phase, "Bad bf16 calibration tokens")
        _require(_require_strict_int(cal_toks_obj["slqw"], "cal_toks.slqw") == exp_cal_toks_phase, "Bad slqw calibration tokens")
    exp_total_toks = None
    if all(t is not None for t in arm_tok_totals):
        exp_total_toks = (2 * exp_cal_toks_phase) + sq_bf16_toks + sq_slqw_toks + sum(int(t) for t in arm_tok_totals if t is not None)
    nvml = outcomes.get("nvml_telemetry", {})
    nvml_ok = _validate_nvml_telemetry(nvml, prereg, expected_tokens=exp_total_toks)
    hyg_ok = bool(
        hygiene.get("py_ast_clean") is True
        and hygiene.get("zero_bare_asserts") is True
        and hygiene.get("zero_backprop_calls") is True
        and hygiene.get("zero_home_leaks_py") is True
        and hygiene.get("zero_crlf_py") is True
        and hygiene.get("zero_home_leaks_dir") is True
        and hygiene.get("zero_crlf_dir") is True
        and hygiene.get("zero_weight_files_in_track") is True
        and hygiene.get("zero_pycache") is True
    )
    kg4_pass = bool(
        overall_vram < float(kg4_cfg["max_vram_gib"])
        and backprop_b == 0
        and alloc_p1 == 0
        and alloc_end == 0
        and nvml_ok
        and hyg_ok
    )

    if kg1_pass and kg2_pass and kg3_pass and kg4_pass:
        decision = "PROMOTE_TO_STAGE2"
        overall_pass = True
    elif (
        kg4_pass
        and (float(prim["wt2_ppl"]) < float(s222["wt2_ppl"]) - 0.15 or float(ceil["wt2_ppl"]) <= float(kg2_cfg["max_bf16_ceiling_wt2_ppl"]))
        and float(prim["passkey_acc"]) >= 0.95
    ):
        decision = "PARTIAL_UNLOCK"
        overall_pass = False
    else:
        decision = "FALSIFIED"
        overall_pass = False

    arm_summaries: dict[str, Any] = {}
    for an in arms_req:
        ad = arms[an]
        acfg = ARM_CONFIG_TABLE[an]
        wt2_ek, wt2_ev = exact_streaming_kv_bytes_per_head(
            int(qcfg["ref_context_len"]),
            mode=str(acfg["mode"]),
            k_bits=int(acfg["k_bits"]),
            v_bits=int(acfg["v_bits"]),
            k_layout=str(acfg["k_layout"]),
            sink_tokens=int(acfg["sink_tokens"]),
        )
        wt2_bpw = float(Fraction((wt2_ek + wt2_ev) * 16, int(qcfg["ref_context_len"]) * 512))
        sq = all_sqnr.get(an)
        arm_summaries[an] = {
            "k_bits": int(acfg["k_bits"]),
            "v_bits": int(acfg["v_bits"]),
            "k_layout": str(acfg["k_layout"]),
            "k_rot": str(acfg["k_rot"]),
            "sink_tokens": int(acfg["sink_tokens"]),
            "k_bias_sep": bool(acfg["k_bias_sep"]),
            "wt2_bpw_l2048": wt2_bpw,
            "live_bpw_l2048": float(ad["live_cache_bpw_l2048"]),
            "live_compression_l2048": float(ad["live_cache_compression_ratio_l2048"]),
            "live_final_bpw_l2059": float(ad["live_cache_final_bpw"]),
            "live_final_compression_l2059": float(ad["live_cache_final_compression_ratio"]),
            "quant_calls": int(ad["quant_calls"]),
            "wt2_ppl": float(ad["wt2_ppl"]),
            "wt2_mean_nll": float(ad["wt2_mean_nll"]),
            "passkey_acc": float(ad["passkey_acc"]),
            "passkey_correct": int(ad["passkey_correct_count"]),
            "passkey_total": int(ad["passkey_total"]),
            "passkey_by_len": dict(ad["passkey_by_len"]),
            "passkey_by_depth": dict(ad["passkey_by_depth"]),
            "arc_acc_norm": float(ad["arc_acc_norm"]),
            "arc_correct": int(ad["arc_correct_count"]),
            "arc_L_ans": float(ad["arc_L_ans"]),
            "k_full_pooled_sqnr_db": float(sq["K_full"]["pooled_sqnr_db"]) if sq else None,
            "k_sig_pooled_sqnr_db": float(sq["K_signal"]["pooled_sqnr_db"]) if sq else None,
            "k_sig_l0_sqnr_db": float(sq["K_signal"]["layer_sqnr_db"][0]) if sq else None,
            "k_sig_layer_mean_sqnr_db": float(sq["K_signal"]["layer_mean_sqnr_db"]) if sq else None,
            "k_sig_layer_min_sqnr_db": float(sq["K_signal"]["layer_min_sqnr_db"]) if sq else None,
            "k_sig_layer_max_sqnr_db": float(sq["K_signal"]["layer_max_sqnr_db"]) if sq else None,
            "v_pooled_sqnr_db": float(sq["V"]["pooled_sqnr_db"]) if sq else None,
            "v_layer_mean_sqnr_db": float(sq["V"]["layer_mean_sqnr_db"]) if sq else None,
            "v_layer_min_sqnr_db": float(sq["V"]["layer_min_sqnr_db"]) if sq else None,
            "v_layer_max_sqnr_db": float(sq["V"]["layer_max_sqnr_db"]) if sq else None,
            "k_sig_layer_sqnr_spotlight": (
                {f"L{idx}": float(sq["K_signal"]["layer_sqnr_db"][idx]) for idx in (0, 1, 7, 15, 27)}
                if sq else None
            ),
        }

    return {
        "schema": VERDICT_SCHEMA,
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "decision": decision,
        "overall_pass": overall_pass,
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "exact_algebra_proof": alg,
        "kill_gates": {
            "KG-1": {
                "pass": kg1_pass,
                "bpw_exact_ok": kg1_bpw_ok,
                "quality_ok": kg1_quality_ok,
                "beats_s222_ok": kg1_beats_s222,
                "beats_r5_ok": kg1_beats_r5,
                "bf16_wt2_ppl": float(bf16["wt2_ppl"]),
                "s222_blk16_wt2_ppl": float(s222["wt2_ppl"]),
                "s222_blk16_arc_acc_norm": float(s222["arc_acc_norm"]),
                "primary_wt2_ppl": float(prim["wt2_ppl"]),
                "primary_passkey_acc": float(prim["passkey_acc"]),
                "primary_arc_acc_norm": float(prim["arc_acc_norm"]),
                "primary_vs_s222_wt2_delta": full128_vs_s222_wt2_delta,
                "primary_vs_s222_arc_delta": full128_vs_s222_arc_delta,
                "primary_vs_s222_wt2_perm": stat_prim_vs_s222_wt2,
                "primary_vs_s222_arc_mcnemar": stat_prim_vs_s222_arc,
                "primary_vs_r5_wt2_perm": stat_prim_vs_r5_wt2,
                "primary_vs_r5_pk_mcnemar": stat_prim_vs_r5_pk,
            },
            "KG-2": {
                "pass": kg2_pass,
                "bpw_exact_ok": kg2_bpw_ok,
                "bf16_ceiling_ok": kg2_bf16_ceil_ok,
                "slqw_stack_ok": kg2_slqw_ok,
                "bf16_ceiling_wt2_ppl": float(ceil["wt2_ppl"]),
                "bf16_ceiling_passkey_acc": float(ceil["passkey_acc"]),
                "bf16_ceiling_arc_acc_norm": float(ceil["arc_acc_norm"]),
                "bf16_ceil_vs_prim_wt2_perm": stat_ceil_vs_prim_wt2,
                "slqw_bf16_wt2_ppl": float(sl_bf16["wt2_ppl"]),
                "slqw_bf16_passkey_acc": float(sl_bf16["passkey_acc"]),
                "slqw_primary_wt2_ppl": float(sl_prim["wt2_ppl"]),
                "slqw_primary_passkey_acc": float(sl_prim["passkey_acc"]),
                "slqw_primary_arc_acc_norm": float(sl_prim["arc_acc_norm"]),
                "slqw_ceiling_wt2_ppl": float(sl_ceil["wt2_ppl"]),
                "slqw_ceiling_passkey_acc": float(sl_ceil["passkey_acc"]),
                "slqw_ceiling_arc_acc_norm": float(sl_ceil["arc_acc_norm"]),
                "slqw_r5_wt2_ppl": float(sl_r5["wt2_ppl"]),
                "slqw_r5_passkey_acc": float(sl_r5["passkey_acc"]),
                "slqw_prim_vs_r5_wt2_perm": stat_sl_prim_vs_r5_wt2,
                "slqw_prim_vs_r5_pk_mcnemar": stat_sl_prim_vs_r5_pk,
                "slqw_ceil_vs_prim_wt2_perm": stat_sl_ceil_vs_prim_wt2,
                "phase2_slqw_peak_vram_gib": p2_vram,
            },
            "KG-3": {
                "pass": kg3_pass,
                "k3_walsh_gain_vs_h128_db": k3_gain_vs_h128,
                "v2_walsh_gain_vs_h128_db": v2_gain_vs_h128,
                "k3_bare_walsh_gain_vs_h128_db": k3_bare_vs_h128,
                "v2_bare_walsh_gain_vs_h128_db": v2_bare_vs_h128,
                "k3_spike_gain_vs_s222_db": k3_spike_gain_vs_s222,
                "v2_spike_gain_vs_s222_db": v2_spike_gain_vs_s222,
                "real_wt2_delta_full128_minus_sylv_rht": full128_vs_sylv_wt2_delta,
                "real_pk_delta_full128_minus_sylv_rht": full128_vs_sylv_pk_delta,
                "real_wt2_perm_sylv_minus_full128": stat_prim_vs_sylv_wt2,
            },
            "KG-4": {
                "pass": kg4_pass,
                "overall_peak_vram_gib": overall_vram,
                "phase1_bf16_peak_vram_gib": p1_vram,
                "phase2_slqw_peak_vram_gib": p2_vram,
                "backprop_bytes": backprop_b,
                "cuda_alloc_after_phase1_bytes": alloc_p1,
                "cuda_alloc_after_bytes": alloc_end,
                "nvml_valid": nvml_ok,
                "hygiene_valid": hyg_ok,
            },
        },
        "arm_summaries": arm_summaries,
        "walsh_spike_stress_k3": wk3,
        "walsh_spike_stress_v2": wv2,
        "nvml_telemetry": nvml,
        "hygiene": hygiene,
        "gate_verification_scope": (
            "--check verifies PREREGISTRATION.md SHA-256, schema/anchors/ARM_CONFIG_TABLE, "
            "pure-Q Linear-RoPE, 128D H_8_Had16_3 bare & RHT exact integer orthogonality + flat +-1/sqrt(128) entries (spike crest=1.0), "
            "S222 128D orthogonality + non-flat spike crest, 3b/2b (41/16) & 3b/3b (49/16) bit-packing byte accounting at L=2048 & L=2059, "
            "all-arm quant_calls & raw vectors, L0..L27 SQNR + dual-width Walsh/spike stress, NVML formulas, "
            "exact McNemar + 10,000-perm KG-1..KG-4, STAGE1_REPORT.md exact byte parity, and compound-AST + recursive/ELF hygiene in pure stdlib; "
            "live GPU benchmark outcomes, SQNR, VRAM, teardown, and NVML telemetry are immutable live-GPU measurements."
        ),
    }


def render_stage1_report(verdict: dict[str, Any], prereg: dict[str, Any] | None = None) -> str:
    """Deterministically render STAGE1_REPORT.md from derived STAGE1_VERDICT.json."""
    if prereg is None:
        prereg, _ = load_prereg_from_markdown(_track_dir() / PREREG_FILENAME)
    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    anch_cfg = prereg["immutable_anchors"]
    slqw_bpw_str = f"{float(anch_cfg['slqw_base_bpw']):.4f}"
    prim_wt2_tgt = f"{float(kg1_cfg['max_primary_wt2_ppl']):.2f}"
    bf16_ceil_tgt = f"{float(kg2_cfg['max_bf16_ceiling_wt2_ppl']):.2f}"
    slqw_vram_tgt = f"{float(kg2_cfg['max_slqw_vram_gib']):.1f}"
    slqw_ceil_tgt = f"{float(kg2_cfg['max_slqw_ceiling_wt2_ppl']):.2f}"
    walsh_gain_tgt = f"+{float(kg3_cfg['min_k3_comp_gain_vs_sylv_h128_db']):g}"

    kg1 = verdict["kill_gates"]["KG-1"]
    kg2 = verdict["kill_gates"]["KG-2"]
    kg3 = verdict["kill_gates"]["KG-3"]
    kg4 = verdict["kill_gates"]["KG-4"]
    alg = verdict["exact_algebra_proof"]
    nvml = verdict["nvml_telemetry"]
    arms = verdict["arm_summaries"]

    lines: list[str] = [
        "# Track S223 Stage-1 Report (`EXP-Q105f` / `S222` `SOP-22` Full-128D Unlock): `H_8_Had16_3 = (H_8 ⊗ I_16) · diag(s) · (I_8 ⊗ Had.16.3)` Full-128D Orthogonal RHT (`3bK/2bV` `2.5625 bpw` & `3bK/3bV` `3.0625 bpw`)",
        "",
        f"- **Models:** `Qwen/Qwen2.5-1.5B-Instruct` (BF16) & `SiliQwen 2.0` (`siliqwen_2.0_u1_mxfp8.slqw`, `{slqw_bpw_str} bpw`, SHA-256 `b3746ebdf3a2bc68...`)",
        f"- **PREREGISTRATION.md SHA-256:** `{verdict['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{verdict['outcomes_sha256']}`",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg1['pass']}`, `KG-2={kg2['pass']}`, `KG-3={kg3['pass']}`, `KG-4={kg4['pass']}`",
        (
            f"- **Exact Bitwidth Accounting (`sink=0`, ZERO residual):** Primary `3bK/2bV`: **`{alg['primary_kv_bpw']:.4f} bpw` (`{alg['primary_kv_bpw_exact']}`, `{alg['primary_compression']:.4f}x`)** "
            f"| Ceiling `3bK/3bV`: **`{alg['ceiling_kv_bpw']:.4f} bpw` (`{alg['ceiling_kv_bpw_exact']}`, `{alg['ceiling_compression']:.4f}x`)** at `L=2048` & `L=2059` "
            f"| Flat spike crest: `H_8_Had16_3 = {alg['h8_had163_max_spike_crest']:.1f}` vs S222 `Had.16.3*D*H_16 = {alg['s222_max_spike_crest']:.1f}`."
        ),
        "",
        "## 1. Held-Out Benchmark Summary (`WT2 L=2048`, `Passkey N=40`, Exact-Len `ARC N=300`, `L0..L27 SQNR`)",
        "",
        "| Arm | `K/V Bits` | `Live bpw` | `WT2 PPL` | `Passkey (N=40)` | `L1024 / L2048` | `ARC acc_norm` | `ARC L_ans` | `K_sig / L0 (dB)` | `V (dB)` |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    highlight = {
        "primary_full128_h8had163_k3v2",
        "ceiling_full128_h8had163_k3v3",
        "slqw_primary_full128_h8had163_k3v2",
        "slqw_ceiling_full128_h8had163_k3v3",
    }
    for an, s in arms.items():
        tag = f"**{an}**" if an in highlight else an
        kv_bits = f"{s['k_bits']}b/{s['v_bits']}b"
        p1024 = s["passkey_by_len"]["1024"] * 100.0
        p2048 = s["passkey_by_len"]["2048"] * 100.0
        ks_str = "--" if s["k_sig_pooled_sqnr_db"] is None else f"{s['k_sig_pooled_sqnr_db']:.2f} / {s['k_sig_l0_sqnr_db']:.2f}"
        v_str = "--" if s["v_pooled_sqnr_db"] is None else f"{s['v_pooled_sqnr_db']:.2f}"
        lines.append(
            f"| `{tag}` | `{kv_bits}` | `{s['live_bpw_l2048']:.4f}` | `{s['wt2_ppl']:.3f}` | "
            f"`{s['passkey_acc'] * 100.0:.1f}% ({s['passkey_correct']}/{s['passkey_total']})` | `{p1024:.0f}% / {p2048:.0f}%` | "
            f"`{s['arc_acc_norm']:.4f}` | `{s['arc_L_ans']:.4f}` | `{ks_str}` | `{v_str}` |"
        )

    lines.extend([
        "",
        "## 2. Per-Layer `L0..L27` Key & Value SQNR Spotlight (`WT2_eval`)",
        "",
        "| Arm | `L0 K_sig` | `L1 K_sig` | `L7 K_sig` | `L15 K_sig` | `L27 K_sig` | `K_sig Min / Mean / Max` | `V Min / Mean / Max` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for an, s in arms.items():
        sp = s["k_sig_layer_sqnr_spotlight"]
        if sp is None:
            continue
        lines.append(
            f"| `{an}` | `{sp['L0']:.2f}` | `{sp['L1']:.2f}` | `{sp['L7']:.2f}` | `{sp['L15']:.2f}` | `{sp['L27']:.2f}` | "
            f"`{s['k_sig_layer_min_sqnr_db']:.2f} / {s['k_sig_layer_mean_sqnr_db']:.2f} / {s['k_sig_layer_max_sqnr_db']:.2f}` | "
            f"`{s['v_layer_min_sqnr_db']:.2f} / {s['v_layer_mean_sqnr_db']:.2f} / {s['v_layer_max_sqnr_db']:.2f}` |"
        )

    lines.extend([
        "",
        "## 3. Dual-Width Adversarial Walsh & Single-Channel Spike Stress (`3-bit K` & `2-bit V`)",
        "",
        "| Operator (`3-bit K` / `2-bit V`) | `3b W128` | `3b BW16` | `3b Real+W` | `3b W-Comp` | `3b Spike` | `2b W128` | `2b BW16` | `2b Real+W` | `2b W-Comp` | `2b Spike` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for op in STRESS_OP_NAMES:
        k3d = verdict["walsh_spike_stress_k3"][op]
        v2d = verdict["walsh_spike_stress_v2"][op]
        lines.append(
            f"| `{op}` | `{k3d['global_walsh_128']['sqnr_db']:.2f}` | `{k3d['block_walsh_16']['sqnr_db']:.2f}` | "
            f"`{k3d['real_kv_plus_walsh_outlier']['sqnr_db']:.2f}` | `{k3d['walsh_composite_mean_sqnr_db']:.2f}` | "
            f"`{k3d['coord_spike_128']['sqnr_db']:.2f}` | "
            f"`{v2d['global_walsh_128']['sqnr_db']:.2f}` | `{v2d['block_walsh_16']['sqnr_db']:.2f}` | "
            f"`{v2d['real_kv_plus_walsh_outlier']['sqnr_db']:.2f}` | `{v2d['walsh_composite_mean_sqnr_db']:.2f}` | "
            f"`{v2d['coord_spike_128']['sqnr_db']:.2f}` |"
        )

    lines.extend([
        "",
        "## 4. Kill-Gate Verification (`KG-1..KG-4`)",
        "",
        f"- **`KG-1` (`{kg1['pass']}`, Primary Full-128D `H_8_Had16_3` `3bK/2bV` `2.5625 bpw` on BF16):**",
        (
            f"  - `primary_full128_h8had163_k3v2`: `WT2 PPL={kg1['primary_wt2_ppl']:.3f}` (target `<= {prim_wt2_tgt}`, vs S222 Block-16 `{kg1['s222_blk16_wt2_ppl']:.3f}`, "
            f"delta `{kg1['primary_vs_s222_wt2_delta']:+.3f}`, perm `p={kg1['primary_vs_s222_wt2_perm']['p_one_sided']:.5f}`), "
            f"Passkey **`{kg1['primary_passkey_acc'] * 100.0:.1f}%`**, ARC **`{kg1['primary_arc_acc_norm'] * 100.0:.2f}%`** "
            f"(vs S222 `{kg1['s222_blk16_arc_acc_norm'] * 100.0:.2f}%`, delta `{kg1['primary_vs_s222_arc_delta'] * 100.0:+.2f} pp`)."
        ),
        f"  - R5 decoy control: WT2 `p={kg1['primary_vs_r5_wt2_perm']['p_one_sided']:.5f}`, Passkey McNemar `p={kg1['primary_vs_r5_pk_mcnemar']['p_one_sided']:.2e}`.",
        f"- **`KG-2` (`{kg2['pass']}`, Near-Lossless `3bK/3bV` `3.0625 bpw` Ceiling & `SiliQwen 2.0` Full Stack `< {slqw_vram_tgt} GiB` VRAM):**",
        (
            f"  - BF16 `ceiling_full128_h8had163_k3v3` (`3.0625 bpw`, `5.22x`): `WT2 PPL={kg2['bf16_ceiling_wt2_ppl']:.3f}` (target `<= {bf16_ceil_tgt}`, perm vs 3b/2b `p={kg2['bf16_ceil_vs_prim_wt2_perm']['p_one_sided']:.5f}`), "
            f"Passkey **`{kg2['bf16_ceiling_passkey_acc'] * 100.0:.1f}%`**, ARC **`{kg2['bf16_ceiling_arc_acc_norm'] * 100.0:.2f}%`**."
        ),
        (
            f"  - `SiliQwen 2.0` (Phase-2 peak VRAM **`{kg2['phase2_slqw_peak_vram_gib']:.3f} GiB`** `< {slqw_vram_tgt} GiB`): "
            f"BF16-KV `WT2={kg2['slqw_bf16_wt2_ppl']:.3f}` / PK `{kg2['slqw_bf16_passkey_acc'] * 100.0:.1f}%`; "
            f"Primary `3bK/2bV` `WT2={kg2['slqw_primary_wt2_ppl']:.3f}` / PK **`{kg2['slqw_primary_passkey_acc'] * 100.0:.1f}%`** / ARC **`{kg2['slqw_primary_arc_acc_norm'] * 100.0:.2f}%`**; "
            f"Ceiling `3bK/3bV` `WT2={kg2['slqw_ceiling_wt2_ppl']:.3f}` (target `<= {slqw_ceil_tgt}`) / PK **`{kg2['slqw_ceiling_passkey_acc'] * 100.0:.1f}%`** / ARC **`{kg2['slqw_ceiling_arc_acc_norm'] * 100.0:.2f}%`**; "
            f"R5 decoy `WT2={kg2['slqw_r5_wt2_ppl']:.1f}` / PK `{kg2['slqw_r5_passkey_acc'] * 100.0:.1f}%` (WT2 `p={kg2['slqw_prim_vs_r5_wt2_perm']['p_one_sided']:.5f}`, PK `p={kg2['slqw_prim_vs_r5_pk_mcnemar']['p_one_sided']:.2e}`)."
        ),
        f"- **`KG-3` (`{kg3['pass']}`, Walsh `>= {walsh_gain_tgt} dB` vs `H_128`, Spike Fix vs S222 & Real Parity vs `Sylvester H_128 RHT`):**",
        (
            f"  - Walsh composite vs plain `H_128`: `3b K` **`{kg3['k3_walsh_gain_vs_h128_db']:+.2f} dB`** (bare `{kg3['k3_bare_walsh_gain_vs_h128_db']:+.2f} dB`), "
            f"`2b V` **`{kg3['v2_walsh_gain_vs_h128_db']:+.2f} dB`** (bare `{kg3['v2_bare_walsh_gain_vs_h128_db']:+.2f} dB`)."
        ),
        (
            f"  - Single-channel spike fix vs S222 (`crest 1.0 vs 3.0`): `3b K` **`{kg3['k3_spike_gain_vs_s222_db']:+.2f} dB`**, "
            f"`2b V` **`{kg3['v2_spike_gain_vs_s222_db']:+.2f} dB`**; real parity vs `Sylvester H_128 RHT`: `WT2` delta `{kg3['real_wt2_delta_full128_minus_sylv_rht']:+.3f}`, Passkey delta `{kg3['real_pk_delta_full128_minus_sylv_rht'] * 100.0:+.1f} pp`."
        ),
        f"- **`KG-4` (`{kg4['pass']}`, VRAM / Live NVML / Clean Teardown / Hygiene):**",
        f"  - Overall peak VRAM: **`{kg4['overall_peak_vram_gib']:.3f} GiB`** (`Phase 1 BF16: {kg4['phase1_bf16_peak_vram_gib']:.3f} GiB`, `Phase 2 SiliQwen: {kg4['phase2_slqw_peak_vram_gib']:.3f} GiB`, `backprop_bytes={kg4['backprop_bytes']} B`, `alloc_after_p1={kg4['cuda_alloc_after_phase1_bytes']} B`, `alloc_after={kg4['cuda_alloc_after_bytes']} B`).",
        f"  - Live NVML (`{nvml['provenance_tag']}`): **`{nvml['nvml_avg_power_w']:.2f} W`**, **`{nvml['energy_j_per_tok']:.5f} J/tok`**, **`{nvml['energy_tok_per_j']:.2f} tok/J`**, **`{nvml['energy_wh_run']:.6f} Wh`**, `peak={nvml['gpu_temp_c']:.1f} C` (`{nvml['nvml_samples']}` samples @ `{nvml['nvml_hz']:.1f} Hz`, `{nvml['tokens_processed']}` tokens) -- {nvml['disclaimer']}",
        "",
        "## 5. Passkey Depth Breakdown (`10% / 30% / 50% / 70% / 90%`) & Verification Scope",
        "",
        "| Arm | `10%` | `30%` | `50%` | `70%` | `90%` |",
        "|---|---:|---:|---:|---:|---:|",
    ])
    for an, s in arms.items():
        bd = s["passkey_by_depth"]
        lines.append(
            f"| `{an}` | `{bd['10'] * 100.0:.0f}%` | `{bd['30'] * 100.0:.0f}%` | `{bd['50'] * 100.0:.0f}%` | `{bd['70'] * 100.0:.0f}%` | `{bd['90'] * 100.0:.0f}%` |"
        )
    lines.extend(["", f"- **Verification Scope:** {verdict['gate_verification_scope']}"])
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Hardened CPU & Torch Self-Tests (AUDIT-S220-R1 Day 1 + Full-128D + 3b/3b)
# ---------------------------------------------------------------------------

def _expect_raises(exc_cls: type[Exception], fn: Any, label: str) -> None:
    try:
        fn()
    except exc_cls:
        return
    raise GateFailureError(f"Expected {exc_cls.__name__} for {label}, but no exception was raised")


def _selftest_pos_start_and_hardening(prereg: dict[str, Any] | None = None) -> dict[str, Any]:
    p1 = plan_kv_cache_append(pos_start=10, t_new=6, sink_tokens=4, prev_next_pos=None, prev_body_start=None, prev_body_len=0)
    _require(p1 == (0, 6, 10, 6, 16), f"Unexpected plan p1: {p1}")
    p2 = plan_kv_cache_append(pos_start=16, t_new=2, sink_tokens=4, prev_next_pos=16, prev_body_start=10, prev_body_len=6)
    _require(p2 == (0, 2, 10, 8, 18), f"Unexpected plan p2: {p2}")
    p3 = plan_kv_cache_append(pos_start=2, t_new=5, sink_tokens=4, prev_next_pos=None, prev_body_start=None, prev_body_len=0)
    _require(p3 == (2, 3, 4, 3, 7), f"Unexpected plan p3: {p3}")

    pythag = ((Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13)), (Fraction(8, 17), Fraction(15, 17)), (Fraction(7, 25), Fraction(24, 25)))
    cos_all_q = [[pythag[(t + k) % 4][0] for k in range(64)] for t in range(18)]
    sin_all_q = [[pythag[(t + k) % 4][1] for k in range(64)] for t in range(18)]
    w_q = [Fraction((i % 13) - 6, 4) for i in range(128)]
    b_q = [Fraction((i % 19) - 9, 1) for i in range(128)]
    _, n_b1, b_start, _, next_p1 = p1
    _, n_b2, b_start2, b_len2, next_p2 = p2
    _require(b_start == 10 and b_start2 == 10 and n_b1 == 6 and n_b2 == 2 and b_len2 == 8 and next_p1 == 16 and next_p2 == 18, "Bad chunk span")
    for idx_b in range(b_len2):
        abs_pos = b_start2 + idx_b
        full_r = _apply_rope_exact_q([w + b for w, b in zip(w_q, b_q)], cos_all_q[abs_pos], sin_all_q[abs_pos])
        sig_r = _apply_rope_exact_q(w_q, cos_all_q[abs_pos], sin_all_q[abs_pos])
        bias_r = _apply_rope_exact_q(b_q, cos_all_q[abs_pos], sin_all_q[abs_pos])
        _require(full_r == [s + br for s, br in zip(sig_r, bias_r)], "Non-zero pos_start Linear-RoPE mismatch")
        if idx_b < 4:
            bias_zero = _apply_rope_exact_q(b_q, cos_all_q[idx_b], sin_all_q[idx_b])
            _require(bias_r != bias_zero, "pos_start=10 RoPE unexpectedly matches pos_start=0")

    _expect_raises(GateFailureError, lambda: plan_kv_cache_append(pos_start=-1, t_new=2, sink_tokens=0, prev_next_pos=None, prev_body_start=None, prev_body_len=0), "neg pos_start")
    _expect_raises(GateFailureError, lambda: plan_kv_cache_append(pos_start=True, t_new=2, sink_tokens=0, prev_next_pos=None, prev_body_start=None, prev_body_len=0), "bool pos_start")
    _expect_raises(GateFailureError, lambda: plan_kv_cache_append(pos_start=7, t_new=1, sink_tokens=0, prev_next_pos=4, prev_body_start=None, prev_body_len=0), "non-contiguous pos_start")
    _expect_raises(GateFailureError, lambda: exact_streaming_kv_bytes_per_head(2, mode="kv_quant", k_bits=3, v_bits=2, k_layout="per_token", sink_tokens=4), "sink > seq_len")
    _expect_raises(GateFailureError, lambda: exact_streaming_kv_bytes_per_head(-1, mode="kv_quant", k_bits=3, v_bits=2, k_layout="per_token", sink_tokens=0), "neg seq_len")
    _expect_raises(GateFailureError, lambda: _require_strict_int(True, "b"), "bool as int")
    _expect_raises(GateFailureError, lambda: _require_finite(True, "b"), "bool as float")
    _expect_raises(GateFailureError, lambda: exact_mcnemar_one_sided_gt([True], [0]), "bool in mcnemar")
    _expect_raises(HygieneError, lambda: parse_json_bytes_strict(("1" * 100).encode("ascii"), "big_int"), "oversized json int")

    with tempfile.TemporaryDirectory() as tmp_root:
        tp = Path(tmp_root)
        (tp / "dup_if.py").write_text("if True:\n    def helper():\n        return 1\nelse:\n    def helper():\n        return 2\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "dup_if.py"), "compound dup def")
        (tp / "refl.py").write_text("x = getattr(obj, 'back' + 'ward')\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "refl.py"), "reflection bypass")
        (tp / "alias_refl.py").write_text("g = getattr\nx = g(obj, 'back' + 'ward')\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "alias_refl.py"), "getattr alias")
        (tp / "attr_op.py").write_text("from operator import attrgetter\nx = attrgetter('back' + 'ward')(obj)\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "attr_op.py"), "attrgetter bypass")
        (tp / "dyn_eval.py").write_text("x = eval('1 + 1')\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "dyn_eval.py"), "eval bypass")
        (tp / "imp_alias.py").write_text("import builtins\nfn = builtins.__import__\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "imp_alias.py"), "builtins.__import__ alias")
        (tp / "fstr_bw.py").write_text("s = f\"{'back'}ward\"\n", encoding="utf-8")
        _expect_raises(HygieneError, lambda: scan_python_ast_and_hygiene(tp / "fstr_bw.py"), "JoinedStr bypass")
        (tp / "sub" / "nested").mkdir(parents=True)
        (tp / "sub" / "nested" / "elf.dat").write_bytes(b"\x7fELF\x02\x01\x01\x00")
        _expect_raises(HygieneError, lambda: scan_track_text_hygiene(tp / "sub"), "nested ELF")
        (tp / "sub_pyc").mkdir()
        (tp / "sub_pyc" / "evil.PYC").write_bytes(b"\x00\x00")
        _expect_raises(HygieneError, lambda: scan_track_text_hygiene(tp / "sub_pyc"), "uppercase PYC")
        (tp / "sub_npy").mkdir()
        (tp / "sub_npy" / "weights.npy").write_bytes(b"\x93NUMPY")
        _expect_raises(HygieneError, lambda: scan_track_text_hygiene(tp / "sub_npy"), "npy weights")
        (tp / "sub_cr").mkdir()
        (tp / "sub_cr" / "nul_cr.dat").write_bytes(b"\x00\r\n")
        _expect_raises(HygieneError, lambda: scan_track_text_hygiene(tp / "sub_cr"), "NUL with CR")

    mon = NvmlEnergyMonitor()
    mon.t_start, mon.t_end, mon.samples_mw, mon._exited = 10.0, 12.0, [70000, 72000], True
    _expect_raises(GateFailureError, lambda: mon.summary(0), "nvml zero tokens")
    _expect_raises(GateFailureError, lambda: mon.summary(True), "nvml bool tokens")
    _expect_raises(GateFailureError, lambda: mon.summary(100), "nvml empty temps")
    mon.temps_c = [75, 77]
    s_ok = mon.summary(100)
    _require(abs(s_ok["nvml_avg_power_w"] - 71.0) < 1e-9 and s_ok["gpu_temp_c"] == 77.0, "NVML summary mismatch")
    mon.samples_mw = [0, 0]
    _expect_raises(GateFailureError, lambda: mon.summary(100), "nvml zero power")

    if prereg is not None:
        bad_nvml = dict(s_ok, gpu_temp_c=10.0)
        _expect_raises(GateFailureError, lambda: _validate_nvml_telemetry(bad_nvml, prereg), "nvml peak < mean temp")
        _expect_raises(GateFailureError, lambda: _validate_nvml_telemetry(s_ok, prereg, expected_tokens=200), "nvml expected tokens mismatch")
        _expect_raises(GateFailureError, lambda: _validate_calibrated_centroids(prereg, {"calibrated_centroids": {"corrupt": "junk"}}), "corrupt centroids")
    return {"pos_start_hardening_ok": True, "l1_l6_hardening_ok": True}


def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    alg = verify_exact_algebra_and_bpw(
        int(qcfg["d_seed_base"]),
        int(qcfg["s_seed_base"]),
        ref_len=int(qcfg["ref_context_len"]),
        decode_appends=int(qcfg["ref_decode_appends"]),
    )
    _validate_prereg_and_arm_config(prereg, alg)
    hyg = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    hard = _selftest_pos_start_and_hardening(prereg)

    mc = exact_mcnemar_one_sided_gt([1] * 39 + [0], [0] * 40)
    _require(mc["p_one_sided"] < 1e-9, f"McNemar sanity failed: {mc}")
    pm = paired_sign_flip_p([3.0] * 16, [2.4] * 16, seed=223900, n_perm=1000)
    _require(pm["p_one_sided"] < 0.002, f"Sign-flip sanity failed: {pm}")

    print(json.dumps({
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "exact_algebra": alg,
        "hardening": hard,
        "hygiene": hyg,
    }, sort_keys=True, indent=2))
    return 0


def run_torch_selftest() -> int:
    import torch

    tdir = _track_dir()
    prereg, _ = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    dev = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")

    def _run_body() -> dict[str, Any]:
        torch.manual_seed(223101)
        c3 = torch.tensor(qcfg["lloyd_max_3b_init"], device=dev, dtype=torch.float32)
        c2 = torch.tensor(qcfg["lloyd_max_2b_init"], device=dev, dtype=torch.float32)
        x_test = torch.randn(4, 2, 32, 128, device=dev, dtype=torch.float32)
        x_test[0, 0, 0, :] = 0.0
        x_test[0, 0, 1, :] = 1e-3 * torch.randn(128, device=dev)
        pk3, sc3 = _quant_pack_3bit_last_dim(x_test, c3, opt_scale_iters=2)
        _require(pk3.shape == (4, 2, 32, 48) and sc3.shape == (4, 2, 32, 1), f"Bad 3b pack shapes: {pk3.shape}/{sc3.shape}")
        xh3 = _unpack_3bit_last_dim(pk3, sc3, c3)
        _require(float(xh3[0, 0, 0, :].abs().max().item()) == 0.0, "3-bit zero vector not preserved")
        sqnr3 = 10.0 * math.log10(float(x_test.double().pow(2).sum().item()) / max(float((x_test.double() - xh3.double()).pow(2).sum().item()), 1e-30))
        _require(sqnr3 > 14.3, f"3-bit Gaussian SQNR unexpectedly low: {sqnr3:.2f} dB")

        pk2, sc2 = _quant_pack_2bit_last_dim(x_test, c2, opt_scale_iters=2)
        _require(pk2.shape == (4, 2, 32, 32) and sc2.shape == (4, 2, 32, 1), f"Bad 2b pack shapes: {pk2.shape}/{sc2.shape}")
        xh2 = _unpack_2bit_last_dim(pk2, sc2, c2)
        _require(float(xh2[0, 0, 0, :].abs().max().item()) == 0.0, "2-bit zero vector not preserved")
        sqnr2 = 10.0 * math.log10(float(x_test.double().pow(2).sum().item()) / max(float((x_test.double() - xh2.double()).pow(2).sum().item()), 1e-30))
        _require(sqnr2 > 9.0, f"2-bit Gaussian SQNR unexpectedly low: {sqnr2:.2f} dB")

        spec_p = build_arm_kv_spec(
            "primary_full128_h8had163_k3v2", num_layers=2, dev=dev,
            d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
            lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
        )
        spec_c = build_arm_kv_spec(
            "ceiling_full128_h8had163_k3v3", num_layers=2, dev=dev,
            d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
            lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
        )
        spec_s222 = build_arm_kv_spec(
            "s222_blk16_had163_k3v2", num_layers=2, dev=dev,
            d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
            lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
        )
        _require(abs(spec_p["max_spike_crest_f64"] - 1.0) < 1e-12, "Primary spike crest != 1.0")
        _require(spec_s222["max_spike_crest_f64"] > 2.0, "S222 spike crest unexpectedly flat")

        inv_freq = build_qwen2_rope_inv_freq().to(dev)
        cos_all, sin_all = _rope_cos_sin_range(0, 2060, inv_freq, 1)
        k_bias_v = torch.randn(1, 2, 1, 128, device=dev, dtype=torch.float32) * 20.0

        for label_sp, sp_obj in (("primary_3b2b", spec_p), ("ceiling_3b3b", spec_c)):
            cache = PackedKVCache(2, sp_obj)
            ks_2048 = torch.randn(1, 2, 2048, 128, device=dev, dtype=torch.float32)
            kf_2048 = (ks_2048 + apply_rope_qwen2_f32(k_bias_v, cos_all[:, :2048].unsqueeze(1), sin_all[:, :2048].unsqueeze(1))).to(torch.bfloat16)
            v_2048 = torch.randn(1, 2, 2048, 128, device=dev, dtype=torch.bfloat16)
            for li in range(2):
                cache.append_and_get(li, kf_2048, ks_2048, v_2048, pos_start=0, cos_all=cos_all, sin_all=sin_all, k_bias_view=k_bias_v)
            ek_p, ev_p = exact_streaming_kv_bytes_per_head(
                2048, mode=sp_obj["mode"], k_bits=sp_obj["k_bits"], v_bits=sp_obj["v_bits"],
                k_layout=sp_obj["k_layout"], sink_tokens=sp_obj["sink_tokens"],
            )
            _require(cache.memory_bytes() == 2 * 2 * (ek_p + ev_p), f"Torch selftest prefill bytes mismatch for {label_sp}: {cache.memory_bytes()} != {4*(ek_p+ev_p)}")
            for step in range(11):
                ks1 = torch.randn(1, 2, 1, 128, device=dev, dtype=torch.float32)
                kf1 = ks1.to(torch.bfloat16)
                v1 = torch.randn(1, 2, 1, 128, device=dev, dtype=torch.bfloat16)
                for li in range(2):
                    cache.append_and_get(li, kf1, ks1, v1, pos_start=2048 + step, cos_all=cos_all, sin_all=sin_all, k_bias_view=k_bias_v)
            ek_f, ev_f = exact_streaming_kv_bytes_per_head_after_decode(
                2048, 11, mode=sp_obj["mode"], k_bits=sp_obj["k_bits"], v_bits=sp_obj["v_bits"],
                k_layout=sp_obj["k_layout"], sink_tokens=sp_obj["sink_tokens"],
            )
            _require(cache.memory_bytes() == 2 * 2 * (ek_f + ev_f), f"Torch selftest final bytes mismatch for {label_sp}: {cache.memory_bytes()} != {4*(ek_f+ev_f)}")

        h_sz = 256
        n_ah, n_kh, h_d = 2, 2, 128
        syn_layers = []
        for _ in range(2):
            syn_layers.append({
                "in_nw": torch.ones(h_sz, device=dev, dtype=torch.bfloat16),
                "pa_nw": torch.ones(h_sz, device=dev, dtype=torch.bfloat16),
                "q_proj": (torch.randn(n_ah * h_d, h_sz, device=dev) * 0.02).to(torch.bfloat16),
                "q_bias": torch.zeros(n_ah * h_d, device=dev, dtype=torch.bfloat16),
                "k_proj": (torch.randn(n_kh * h_d, h_sz, device=dev) * 0.02).to(torch.bfloat16),
                "k_bias": (torch.randn(n_kh * h_d, device=dev) * 5.0).to(torch.bfloat16),
                "v_proj": (torch.randn(n_kh * h_d, h_sz, device=dev) * 0.02).to(torch.bfloat16),
                "v_bias": torch.zeros(n_kh * h_d, device=dev, dtype=torch.bfloat16),
                "o_proj": (torch.randn(h_sz, n_ah * h_d, device=dev) * 0.02).to(torch.bfloat16),
                "gate_proj": (torch.randn(512, h_sz, device=dev) * 0.02).to(torch.bfloat16),
                "up_proj": (torch.randn(512, h_sz, device=dev) * 0.02).to(torch.bfloat16),
                "down_proj": (torch.randn(h_sz, 512, device=dev) * 0.02).to(torch.bfloat16),
            })
        syn_w = {
            "w_emb": (torch.randn(64, h_sz, device=dev) * 0.05).to(torch.bfloat16),
            "final_nw": torch.ones(h_sz, device=dev, dtype=torch.bfloat16),
            "layers": syn_layers,
            "inv_freq": inv_freq,
        }
        toks = torch.randint(0, 64, (1, 14), device=dev, dtype=torch.long)
        c_single = PackedKVCache(2, spec_c)
        out_single = forward_qwen2_hidden(toks, syn_w, spec_c, pos_start=10, cache=c_single, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=h_d)
        c_chunk = PackedKVCache(2, spec_c)
        o_a = forward_qwen2_hidden(toks[:, :8], syn_w, spec_c, pos_start=10, cache=c_chunk, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=h_d)
        o_b = forward_qwen2_hidden(toks[:, 8:], syn_w, spec_c, pos_start=18, cache=c_chunk, num_attn_heads=n_ah, num_kv_heads=n_kh, head_dim=h_d)
        out_chunk = torch.cat((o_a, o_b), dim=1)
        max_diff = float((out_single.float() - out_chunk.float()).abs().max().item())
        _require(max_diff < 5e-2, f"pos_start=10 multi-chunk causal parity failed: max_diff={max_diff}")

        spec_r5 = build_arm_kv_spec(
            "r5_wrong_inv_decoy_k3v2", num_layers=2, dev=dev,
            d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
            lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
        )
        _require(spec_r5["max_ortho_err_f64"] > 5.0 and spec_r5["max_inv_err_f64"] > 5.0, "R5 decoy sanity failed")
        return {
            "status": "TORCH_SELFTEST_PASS",
            "device": str(dev),
            "sqnr_3b_gaussian_db": sqnr3,
            "sqnr_2b_gaussian_db": sqnr2,
            "primary_spike_crest_f64": spec_p["max_spike_crest_f64"],
            "s222_spike_crest_f64": spec_s222["max_spike_crest_f64"],
            "pos_start10_3b3b_chunk_max_diff": max_diff,
        }

    res = _run_body()
    gc.collect()
    if dev.type == "cuda":
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        alloc_b = int(torch.cuda.memory_allocated(dev))
        _require(alloc_b == 0, f"Non-zero VRAM after torch selftest: {alloc_b} B")
        res["cuda_alloc_after_bytes"] = alloc_b

    print(json.dumps(res, sort_keys=True, indent=2))
    return 0


# ---------------------------------------------------------------------------
# 1-Pass Live GPU Runner (K-06 Single-Loader + Live NVML + 0 B Teardown)
# ---------------------------------------------------------------------------

def _measure_runtime_backprop_bytes(weights_obj: Any) -> int:
    """Walk loaded weight tensors at runtime and verify zero gradient-requiring allocations."""
    import torch

    total_req_grad_bytes = 0

    def _walk(obj: Any) -> None:
        nonlocal total_req_grad_bytes
        if isinstance(obj, torch.Tensor):
            if obj.requires_grad:
                total_req_grad_bytes += int(obj.numel() * obj.element_size())
        elif isinstance(obj, dict):
            for v in obj.values():
                _walk(v)
        elif isinstance(obj, (list, tuple)):
            for v in obj:
                _walk(v)

    _walk(weights_obj)
    return total_req_grad_bytes


def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(torch.cuda.is_available(), "CUDA GPU required for --run-live-gpu")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    torch.cuda.init()
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    qcfg = prereg["kv_quant_config"]
    alg = verify_exact_algebra_and_bpw(
        int(qcfg["d_seed_base"]),
        int(qcfg["s_seed_base"]),
        ref_len=int(qcfg["ref_context_len"]),
        decode_appends=int(qcfg["ref_decode_appends"]),
    )
    _validate_prereg_and_arm_config(prereg, alg)

    total_tokens = 0

    tok = AutoTokenizer.from_pretrained(str(_model_snapshot_dir()), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)

    wt_cfg = prereg["benchmarks"]["wikitext2"]
    wt_cal_seqs = load_wt2_sequences(
        _wt2_snapshot_dir() / "wikitext-2-raw-v1" / "validation-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["val_parquet_bytes"]),
        expected_sha256=str(wt_cfg["val_parquet_sha256"]),
        tok=tok, num_seqs=int(wt_cfg["cal_seqs"]), seq_len=int(wt_cfg["cal_seq_len"]), seed=int(wt_cfg["cal_seed"]),
    )
    wt_eval_seqs = load_wt2_sequences(
        _wt2_snapshot_dir() / "wikitext-2-raw-v1" / "test-00000-of-00001.parquet",
        expected_bytes=int(wt_cfg["test_parquet_bytes"]),
        expected_sha256=str(wt_cfg["test_parquet_sha256"]),
        tok=tok, num_seqs=int(wt_cfg["eval_seqs"]), seq_len=int(wt_cfg["eval_seq_len"]), seed=int(wt_cfg["eval_seed"]),
    )
    wt_sqnr_seqs = wt_eval_seqs[: int(wt_cfg["sqnr_eval_seqs"])]
    arc_tasks = load_arc_challenge_eval(prereg, tok)
    passkey_items = build_passkey_niah_items(prereg, tok)

    arms_out: dict[str, Any] = {}
    pk_cfg = prereg["benchmarks"]["passkey_niah"]

    def _run_phase_arms(phase_tag: str, w_obj: dict[str, Any], specs: Sequence[dict[str, Any]]) -> None:
        nonlocal total_tokens
        for sp in specs:
            an = str(sp["arm_name"])
            q_start = int(sp["quant_calls"])
            wt_r = eval_wt2_long_context(w_obj, wt_eval_seqs, sp, dev)
            q_wt2 = int(sp["quant_calls"]) - q_start
            pk_r = eval_passkey_niah_live_cache(
                w_obj, passkey_items, sp, tok, dev,
                max_new_tokens=int(pk_cfg["max_new_tokens"]), passkey_digits=int(pk_cfg["passkey_digits"]),
            )
            q_pk = int(sp["quant_calls"]) - (q_start + q_wt2)
            arc_r = eval_arc_challenge_kv(w_obj, arc_tasks, sp, dev)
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
            print(
                f"[{phase_tag} {an}] WT2={wt_r['wt2_ppl']:.3f} | PK={pk_r['passkey_acc']*100:.1f}% | ARC={arc_r['arc_acc_norm']*100:.2f}% | bpw={pk_r['live_cache_bpw_l2048']:.4f}",
                flush=True,
            )

    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as nvml_mon:
        # ---- Phase 1: BF16 Qwen2.5-1.5B (6 arms, loaded once) ----
        torch.cuda.reset_peak_memory_stats(dev)
        bf16_w = load_all_bf16_weights(_model_snapshot_dir() / "model.safetensors", dev, prereg)
        bf16_names = list(prereg["arms"]["bf16_phase"])
        bf16_specs = [
            build_arm_kv_spec(
                an, num_layers=QWEN2_NUM_LAYERS, dev=dev,
                d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
                lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
                opt_scale_iters=int(qcfg["opt_scale_iters"]),
            )
            for an in bf16_names
        ]
        extra_stress_specs = [
            build_arm_kv_spec(
                an, num_layers=QWEN2_NUM_LAYERS, dev=dev,
                d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
                lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
                opt_scale_iters=int(qcfg["opt_scale_iters"]),
            )
            for an in ("unrot_k3v2_ref", "sylvester_h128_plain_ref", "h8_had163_bare_ref")
        ]

        cal_bf16, cal_toks_1 = calibrate_arm_centroids(
            bf16_w, wt_cal_seqs, [*bf16_specs, *extra_stress_specs], dev, lloyd_iters=int(qcfg["lloyd_max_iters"])
        )
        total_tokens += cal_toks_1
        _run_phase_arms("P1", bf16_w, bf16_specs)

        p1_q_pre = {str(s["arm_name"]): int(s["quant_calls"]) for s in bf16_specs if s["mode"] == "kv_quant"}
        sqnr_bf16 = eval_real_kv_sqnr_and_stress(
            bf16_w, wt_sqnr_seqs, bf16_specs, dev,
            run_stress_probes=True,
            stress_n=int(qcfg["stress_n"]),
            stress_seed=int(qcfg["stress_seed"]),
            real_walsh_alpha=float(qcfg["stress_real_walsh_alpha"]),
            real_spike_alpha=float(qcfg["stress_real_spike_alpha"]),
            extra_stress_specs=extra_stress_specs,
        )
        sqnr_bf16["sqnr_quant_calls"] = {
            str(s["arm_name"]): int(s["quant_calls"]) - p1_q_pre[str(s["arm_name"])]
            for s in bf16_specs if s["mode"] == "kv_quant"
        }
        total_tokens += int(sqnr_bf16["tokens_processed"])
        phase1_peak_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        p1_bp_bytes = _measure_runtime_backprop_bytes(bf16_w)
        _require(p1_bp_bytes == 0, f"Non-zero runtime requires_grad bytes in Phase 1: {p1_bp_bytes}")
        del bf16_specs, extra_stress_specs
        alloc_after_p1 = release_model_weights(bf16_w, dev)
        _require(alloc_after_p1 == 0, f"Non-zero VRAM after Phase 1 teardown: {alloc_after_p1} B")

        # ---- Phase 2: SiliQwen 2.0 (4 arms, loaded once after 0 B teardown) ----
        torch.cuda.reset_peak_memory_stats(dev)
        slqw_w = load_all_slqw_weights(_siliqwen2_slqw_path(), dev, prereg)
        slqw_names = list(prereg["arms"]["slqw_phase"])
        slqw_specs = [
            build_arm_kv_spec(
                an, num_layers=QWEN2_NUM_LAYERS, dev=dev,
                d_seed_base=int(qcfg["d_seed_base"]), s_seed_base=int(qcfg["s_seed_base"]), r5_seed=int(qcfg["r5_seed"]),
                lloyd_2b_init=qcfg["lloyd_max_2b_init"], lloyd_3b_init=qcfg["lloyd_max_3b_init"],
                opt_scale_iters=int(qcfg["opt_scale_iters"]),
            )
            for an in slqw_names
        ]
        cal_slqw, cal_toks_2 = calibrate_arm_centroids(
            slqw_w, wt_cal_seqs, slqw_specs, dev, lloyd_iters=int(qcfg["lloyd_max_iters"])
        )
        total_tokens += cal_toks_2
        _run_phase_arms("P2", slqw_w, slqw_specs)

        p2_q_pre = {str(s["arm_name"]): int(s["quant_calls"]) for s in slqw_specs if s["mode"] == "kv_quant"}
        sqnr_slqw = eval_real_kv_sqnr_and_stress(slqw_w, wt_sqnr_seqs, slqw_specs, dev, run_stress_probes=False)
        sqnr_slqw["sqnr_quant_calls"] = {
            str(s["arm_name"]): int(s["quant_calls"]) - p2_q_pre[str(s["arm_name"])]
            for s in slqw_specs if s["mode"] == "kv_quant"
        }
        total_tokens += int(sqnr_slqw["tokens_processed"])
        phase2_peak_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        p2_bp_bytes = _measure_runtime_backprop_bytes(slqw_w)
        _require(p2_bp_bytes == 0, f"Non-zero runtime requires_grad bytes in Phase 2: {p2_bp_bytes}")
        del slqw_specs
        alloc_after_p2 = release_model_weights(slqw_w, dev)
        _require(alloc_after_p2 == 0, f"Non-zero VRAM after Phase 2 teardown: {alloc_after_p2} B")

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

    hygiene = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hygiene)
    report_md = render_stage1_report(verdict, prereg=prereg)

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


# ---------------------------------------------------------------------------
# Pure-Stdlib Offline Verification (--check)
# ---------------------------------------------------------------------------

def run_offline_check() -> int:
    tdir = _track_dir()
    py_path = Path(__file__).resolve()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    outcomes_path = tdir / OUTCOMES_FILENAME
    verdict_path = tdir / VERDICT_FILENAME
    report_path = tdir / REPORT_FILENAME

    outcomes = read_json_strict(outcomes_path)
    outcomes_sha = _file_sha256(outcomes_path)
    stored_verdict = read_json_strict(verdict_path)
    stored_report_raw = _read_regular_bytes_nofollow(report_path)

    hygiene = {**scan_python_ast_and_hygiene(py_path), **scan_track_text_hygiene(tdir)}
    derived_verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hygiene)
    derived_report_md = render_stage1_report(derived_verdict, prereg=prereg)

    _require(_strict_json_eq(stored_verdict, derived_verdict), "STAGE1_VERDICT.json mismatch vs pure-stdlib derivation")
    _require(stored_report_raw == derived_report_md.encode("utf-8"), "STAGE1_REPORT.md byte mismatch vs deterministic render")
    _require(canonical_json_bytes(derived_verdict) == _read_regular_bytes_nofollow(verdict_path), "STAGE1_VERDICT.json non-canonical bytes")

    print(json.dumps({
        "status": "OFFLINE_CHECK_PASS",
        "decision": derived_verdict["decision"],
        "overall_pass": derived_verdict["overall_pass"],
        "kill_gates": {k: derived_verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _file_sha256(verdict_path),
        "report_sha256": _file_sha256(report_path),
        "script_sha256": _file_sha256(py_path),
    }, sort_keys=True, indent=2))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S223: Full-128D H_8_Had16_3 Orthogonal RHT (3bK/2bV & 3bK/3bV)")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true", help="Pure-stdlib algebra, bpw, and hardening self-tests")
    grp.add_argument("--torch-selftest", action="store_true", help="PyTorch 3b/2b/3b3b packing, cache, and causal parity self-tests")
    grp.add_argument("--run-live-gpu", action="store_true", help="1-pass live RTX 3080 GPU execution under NVML")
    grp.add_argument("--check", action="store_true", help="Pure-stdlib offline verification of locked artifacts")
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return run_offline_check()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
