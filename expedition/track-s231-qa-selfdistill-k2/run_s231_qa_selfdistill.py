#!/usr/bin/env python3
"""Track S231 (EXP-Q110c): Unlabeled QA-Prompt 4-Choice head_logprobs Self-Distillation
& Entropy Minimization on SiliQwen 2.0 K=2 via 0 B-Backprop ZO-BOLT (Fixed-QuZO Q-RGE2)
+ S210 LoopQuant.

Zero backprop (torch.inference_mode() throughout, 0 B autograd).
Four CLI modes:
  --cpu-selftest   Pure-stdlib exact-Q proofs + 92 R5/closure probes + AST/label-isolation/hygiene checks.
  --torch-selftest Tiny CPU mock Qwen2 verifying LoopQuant + 4-choice head_logprobs KL/ENT/KL+WT2 + SUP/SHUF/NOISE/K1 + 0 B teardown.
  --run-live-gpu   1-Pass guarded RTX 3080 live run under host_resource_guard.py --exec.
  --check          Offline pure-stdlib deterministic re-derivation of STAGE1_VERDICT.json & STAGE1_REPORT.md + 92 R5 probes.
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

# ---------------------------------------------------------------------------
# Constants & Pinned Contract
# ---------------------------------------------------------------------------

TRACK_NAME = "S231"
EXPERIMENT_ID = "EXP-Q110c"
PREREG_FILENAME = "PREREG.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "24e69a5724112bdd49ec652ea8d6e8bc68a1ca48eee4c8be8e691f16efaaca0a"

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
QWEN2_TOTAL_PARAMS = 1_543_714_304

CHOICE_LETTERS = ("A", "B", "C", "D")

LINEAR_NAMES = (
    "q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj",
)

HAD163_ROW_NEG_MASKS = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

# Exact nvmlClocksEventReasonAll mask from /opt/cuda/include/nvml.h (bits 0..10: 0x001..0x400)
NVML_KNOWN_THROTTLE_MASK = 0x00000000000007FF

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

MAX_JSON_BYTES = 32 * 1024 * 1024
MAX_SAFETENSORS_HDR_BYTES = 64 * 1024 * 1024
MAX_INT_STR_DIGITS = 64

SEEDS_3 = (101, 202, 303)
ANCHOR_ARMS = ("K1_FROZEN", "K2_FROZEN", "K2_LQ_ONLY")
LABEL_FREE_FAMILIES = ("LF_QA_CHOICE_KL", "LF_QA_CHOICE_ENT", "LF_QA_CHOICE_KL_WT2")
POSITIVE_FAMILIES = ("SUP_L_ANS",)
R5_CONTROL_FAMILIES = ("R5_QA_SHUF_LABELS", "R5_NOISE_CHOICE", "R5_K1_QA_ENT")
ADAPTED_FAMILIES = (*LABEL_FREE_FAMILIES, *POSITIVE_FAMILIES, *R5_CONTROL_FAMILIES)

ADAPTED_RUNS = tuple(f"{fam}_s{s}" for fam in ADAPTED_FAMILIES for s in SEEDS_3)
ALL_EVAL_ARMS = (*ANCHOR_ARMS, *ADAPTED_RUNS)

FAMILY_SPECS: dict[str, dict[str, Any]] = {
    "LF_QA_CHOICE_KL": {"h15_src": "lq_k2", "basis_src": "qa_lq_k2", "mode": "lf_qa_kl", "zero_task_labels": True},
    "LF_QA_CHOICE_ENT": {"h15_src": "lq_k2", "basis_src": "qa_lq_k2", "mode": "lf_qa_ent", "zero_task_labels": True},
    "LF_QA_CHOICE_KL_WT2": {"h15_src": "lq_k2", "basis_src": "qa_lq_k2", "mode": "lf_qa_kl_wt2", "zero_task_labels": True},
    "SUP_L_ANS": {"h15_src": "lq_k2", "basis_src": "sup_lq_k2", "mode": "sup_lans", "zero_task_labels": False},
    "R5_QA_SHUF_LABELS": {"h15_src": "lq_k2", "basis_src": "sup_lq_k2", "mode": "r5_shuf_lans", "zero_task_labels": False},
    "R5_NOISE_CHOICE": {"h15_src": "lq_k2", "basis_src": "qa_lq_k2", "mode": "r5_noise_choice", "zero_task_labels": True},
    "R5_K1_QA_ENT": {"h15_src": "base_k1", "basis_src": "qa_base_k1", "mode": "lf_qa_ent", "zero_task_labels": True},
}

LABEL_FREE_GUARDED_FUNCS = frozenset({
    "_load_unlabeled_arc_qa_prompts",
    "prepare_unlabeled_qa_choice_prompts",
    "build_readout_lora_specs_unlabeled_qa",
    "hoist_qa_choice_states",
    "eval_qa_choice_batch",
    "eval_qa_choice_split_chunked",
    "run_step0_diagnostics_s231",
    "train_lf_qa_zo_arm",
})

ALLOWED_TRACK_FILES = frozenset({
    PREREG_FILENAME,
    "run_s231_qa_selfdistill.py",
    OUTCOMES_FILENAME,
    VERDICT_FILENAME,
    REPORT_FILENAME,
})


# ---------------------------------------------------------------------------
# Strict Error Types, Type Guards, & Ancestor-Walking No-Follow File I/O
# ---------------------------------------------------------------------------

class GateFailureError(RuntimeError):
    """Fail-closed contract or kill-gate violation."""


class HygieneError(RuntimeError):
    """AST, path-leak, symlink, or text hygiene violation."""


class BosContractError(ValueError):
    """Explicit BOS token contract violation."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _require_strict_int(val: Any, label: str) -> int:
    _require(type(val) is int, f"Expected strict int for {label}, got {type(val).__name__}")
    return val


def _require_strict_bool(val: Any, label: str) -> bool:
    _require(type(val) is bool, f"Expected strict bool for {label}, got {type(val).__name__}")
    return val


def _require_finite(val: Any, label: str) -> float:
    _require(type(val) in (int, float), f"Expected numeric for {label}, got {type(val).__name__}")
    fval = float(val)
    _require(math.isfinite(fval), f"Non-finite value for {label}: {val!r}")
    return fval


def _require_json_finite(obj: Any, label: str = "json") -> Any:
    """Recursively reject non-finite floats and non-JSON types (S227-M3)."""
    if obj is None or type(obj) in (bool, int, str):
        return obj
    if type(obj) is float:
        _require(math.isfinite(obj), f"Non-finite float in {label}: {obj!r}")
        return obj
    if type(obj) is list:
        for idx, item in enumerate(obj):
            _require_json_finite(item, f"{label}[{idx}]")
        return obj
    if type(obj) is dict:
        for k, v in obj.items():
            _require(type(k) is str, f"Non-string JSON key in {label}: {type(k).__name__}")
            _require_json_finite(v, f"{label}.{k}")
        return obj
    raise GateFailureError(f"Unsupported JSON value type {type(obj).__name__} in {label}")


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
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
    """Walk every ancestor component from '/' with O_RDONLY | O_DIRECTORY | O_NOFOLLOW."""
    _require(dir_path.is_absolute(), f"Directory path must be absolute: {dir_path}", HygieneError)
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    cur_fd = os.open("/", dir_flags)
    try:
        for part in dir_path.parts[1:]:
            _require(part not in ("", ".", ".."), f"Invalid path component {part!r} in {dir_path}", HygieneError)
            nxt_fd = os.open(part, dir_flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        _require(stat.S_ISDIR(st.st_mode), f"Not a directory: {dir_path}", HygieneError)
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def _open_regular_nofollow(path: Path, flags: int) -> int:
    """Open regular file with full ancestor O_DIRECTORY|O_NOFOLLOW walk and leaf O_NOFOLLOW."""
    _require(path.is_absolute(), f"File path must be absolute: {path}", HygieneError)
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(path.name, flags | os.O_NOFOLLOW, 0o600, dir_fd=dir_fd)
        try:
            st = os.fstat(fd)
            _require(stat.S_ISREG(st.st_mode), f"Expected regular file: {path}", HygieneError)
            return fd
        except Exception:
            os.close(fd)
            raise
    finally:
        os.close(dir_fd)


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        st = os.fstat(fd)
        _require(st.st_size <= max_bytes, f"File exceeds max_bytes ({st.st_size} > {max_bytes}): {path}")
        chunks: list[bytes] = []
        tot = 0
        while True:
            b = os.read(fd, 1 << 20)
            if not b:
                break
            tot += len(b)
            _require(tot <= max_bytes, f"Read exceeded max_bytes: {path}")
            chunks.append(b)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _file_sha256(path: Path) -> str:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        h = hashlib.sha256()
        while True:
            b = os.read(fd, 4 << 20)
            if not b:
                break
            h.update(b)
        return h.hexdigest()
    finally:
        os.close(fd)


def _resolve_hf_blob_regular(path: Path) -> Path:
    """Resolve HF snapshot->blobs/<sha256> or blobs/<2hex>/<sha256> safely within _hf_hub_root(), or accept direct regular file."""
    _require(path.is_absolute(), f"Path must be absolute: {path}", HygieneError)
    if path.is_symlink():
        _require("snapshots" in path.parts, f"Unexpected non-snapshot symlink: {path}", HygieneError)
        hub_root = _hf_hub_root()
        _require(hub_root.exists(), f"Missing HF hub root for snapshot symlink: {path}", HygieneError)
        hub_resolved = hub_root.resolve(strict=True)
        resolved = path.resolve(strict=True)
        _require(resolved.is_relative_to(hub_resolved), f"HF symlink escaped hub root: {resolved}", HygieneError)
        parts = resolved.parts
        in_blobs_direct = (len(parts) >= 2 and parts[-2] == "blobs")
        in_blobs_sharded = (
            len(parts) >= 3 and parts[-3] == "blobs"
            and len(parts[-2]) == 2 and all(c in "0123456789abcdef" for c in parts[-2])
        )
        _require(in_blobs_direct or in_blobs_sharded, f"HF symlink escaped blobs/: {resolved}", HygieneError)
    else:
        resolved = path
    fd = _open_regular_nofollow(resolved, os.O_RDONLY)
    os.close(fd)
    return resolved


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"CR byte rejected in {label}", HygieneError)

    def _reject_const(tok: str) -> Any:
        raise GateFailureError(f"Non-finite JSON token {tok!r} in {label}")

    def _bounded_int(s: str) -> int:
        digits = s[1:] if s.startswith("-") else s
        _require(len(digits) <= MAX_INT_STR_DIGITS, f"Integer token exceeds {MAX_INT_STR_DIGITS} digits in {label}")
        return int(s)

    def _finite_float(s: str) -> float:
        _require(len(s) <= 512, f"Float token exceeds length bound in {label}")
        val = float(s)
        _require(math.isfinite(val), f"Non-finite float overflow {s!r} in {label}")
        if val == 0.0:
            mantissa = s.lstrip("+-").split("e", 1)[0].split("E", 1)[0]
            _require(
                bool(mantissa) and all(ch in ("0", ".") for ch in mantissa) and "0" in mantissa,
                f"Float underflow to zero {s!r} in {label}",
            )
        return val

    def _reject_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(type(k) is str, f"Non-string JSON key in {label}")
            _require(k not in out, f"Duplicate JSON key {k!r} in {label}")
            out[k] = v
        return out

    try:
        parsed = json.loads(
            raw.decode("utf-8"),
            parse_constant=_reject_const,
            parse_int=_bounded_int,
            parse_float=_finite_float,
            object_pairs_hook=_reject_dups,
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise GateFailureError(f"Malformed JSON in {label}: {exc}") from exc
    return _require_json_finite(parsed, label)


def read_json_strict(path: Path) -> Any:
    return parse_json_bytes_strict(_read_regular_bytes_nofollow(path), path.name)


def load_prereg_strict(path: Path) -> tuple[dict[str, Any], str]:
    raw = _read_regular_bytes_nofollow(path, max_bytes=2 * 1024 * 1024)
    obj = parse_json_bytes_strict(raw, path.name)
    _require(isinstance(obj, dict), f"{path.name} root must be a JSON object")
    return obj, _sha256_bytes(raw)


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"
    raw = txt.encode("utf-8")
    _require(b"\r" not in raw, "CR byte in canonical JSON", HygieneError)
    return raw


def compact_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    raw = txt.encode("utf-8")
    _require(b"\r" not in raw, "CR byte in compact JSON", HygieneError)
    return raw


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    _require(b"\r" not in payload, f"Refusing CR write to {path.name}", HygieneError)
    dir_fd = _open_dir_nofollow(path.parent)
    tmp_name = f".{path.name}.{os.getpid()}.{time.time_ns()}.tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    fd = -1
    try:
        fd = os.open(tmp_name, flags, 0o644, dir_fd=dir_fd)
        mv = memoryview(payload)
        sent = 0
        while sent < len(payload):
            n = os.write(fd, mv[sent:])
            _require(n > 0, f"Short write to {tmp_name}")
            sent += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        os.fsync(dir_fd)
    except Exception:
        if fd >= 0:
            os.close(fd)
        try:
            os.unlink(tmp_name, dir_fd=dir_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(dir_fd)


def write_json_atomic(path: Path, obj: Any) -> None:
    atomic_write_bytes(path, canonical_json_bytes(obj))


def write_text_atomic(path: Path, text: str) -> None:
    raw = text.encode("utf-8")
    _require(b"\r" not in raw, f"CR byte in text output {path.name}", HygieneError)
    atomic_write_bytes(path, raw)


# ---------------------------------------------------------------------------
# AST & Text Hygiene Scanner (Zero Bare Asserts / Backprop / Home Leaks)
# ---------------------------------------------------------------------------

def _leak_needles() -> tuple[str, ...]:
    return (
        "/" + "ho" + "me/",
        "/" + "Us" + "ers/",
        "C:" + "\\" + "Users\\",
    )


def _backprop_call_tokens() -> tuple[str, str]:
    return ("back" + "ward", "auto" + "grad")


def _lf_forbidden_tokens() -> tuple[str, ...]:
    return (
        "gold" + "_idx",
        "answer" + "Key",
        "eval" + "_tasks",
        "eval" + "_items",
        "test-" + "00000",
        "shuf" + "_labels",
    )


def _assert_unlabeled_qa_item(item: dict[str, Any], *, label: str = "qa_item") -> None:
    """Runtime zero-label / zero-eval guard enforced inside all label-free QA functions."""
    _require(isinstance(item, dict), f"Unlabeled QA item must be dict ({label})")
    forb = _lf_forbidden_tokens()
    for fk in forb:
        _require(fk not in item, f"Forbidden label/eval field {fk!r} leaked into {label}")
    for k, v in item.items():
        ks = str(k)
        for fk in forb:
            _require(fk not in ks, f"Forbidden label/eval key {ks!r} leaked into {label}")
        if k in ("item_id", "suite", "split") and isinstance(v, str):
            for fk in forb:
                _require(fk not in v, f"Forbidden label/eval token {fk!r} leaked in {k}={v!r} ({label})")
    _require(item.get("split") == "cal", f"Non-cal split leaked into {label}: {item.get('split')!r}")
    if "options" in item:
        _require(isinstance(item["options"], list) and len(item["options"]) == 4, f"Expected 4 options in {label}")


def scan_python_ast_source(raw: bytes, label: str = "source") -> dict[str, Any]:
    """Scan Python source bytes for AST defects, backprop calls/evasion, LF label/eval leaks, bare asserts, and home leaks."""
    _require(b"\r" not in raw, f"CR byte found in {label}", HygieneError)
    src = raw.decode("utf-8")
    tree = ast.parse(src, filename=label)

    bw_tok, ag_tok = _backprop_call_tokens()
    bw_paren = bw_tok + "("
    ag_grad = ag_tok + ".grad"
    forbidden_attrs = frozenset({
        bw_tok, ag_tok, "attrgetter", "import_module", "modules",
        "__getattribute__", "__globals__", "__builtins__", "__subclasses__",
        "__dict__", "__class__", "__base__", "__bases__", "__mro__", "__reduce__",
        "vars", "setattr", "delattr", "locals", "globals", "eval", "exec", "compile", "__import__",
    })
    forbidden_names = frozenset({
        "attrgetter", "eval", "exec", "compile", "__import__", "import_module",
        "vars", "setattr", "delattr", "locals", "globals", "dir", "breakpoint",
        "__builtins__", "__dict__",
    })
    forbidden_attr_calls = forbidden_names | forbidden_attrs
    forbidden_imports = frozenset({ag_tok, "attrgetter", "operator", "importlib", "builtins"})
    forbidden_sub_keys = (forbidden_attrs | forbidden_names | {"grad", "getattr"}) - {"eval"}
    lf_forb = _lf_forbidden_tokens()

    bare_asserts = 0
    dup_defs = 0
    backprop_calls = 0
    lf_iso_violations = 0

    def _collect_dup_defs(stmts: Sequence[ast.stmt]) -> None:
        nonlocal dup_defs
        seen_scope: set[str] = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if st.name in seen_scope:
                    dup_defs += 1
                seen_scope.add(st.name)
                _collect_dup_defs(st.body)
            elif isinstance(st, ast.If):
                _collect_dup_defs(st.body)
                _collect_dup_defs(st.orelse)
            elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
                _collect_dup_defs(st.body)
                _collect_dup_defs(st.orelse)
            elif isinstance(st, (ast.With, ast.AsyncWith)):
                _collect_dup_defs(st.body)
            elif isinstance(st, ast.Try):
                _collect_dup_defs(st.body)
                for h in st.handlers:
                    _collect_dup_defs(h.body)
                _collect_dup_defs(st.orelse)
                _collect_dup_defs(st.finalbody)
            elif hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
                _collect_dup_defs(st.body)
                for h in st.handlers:
                    _collect_dup_defs(h.body)
                _collect_dup_defs(st.orelse)
                _collect_dup_defs(st.finalbody)
            elif hasattr(ast, "Match") and isinstance(st, ast.Match):
                for case in st.cases:
                    _collect_dup_defs(case.body)

    _collect_dup_defs(tree.body)

    def _target_names(tgt: ast.AST) -> set[str]:
        out: set[str] = set()
        for sub in ast.walk(tgt):
            if isinstance(sub, ast.Name):
                out.add(sub.id)
        return out

    re_imported = False
    re_shadowed = False
    sys_shadowed = False
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for al in n.names:
                if al.name == "re" and al.asname is None:
                    re_imported = True
                elif al.asname == "re":
                    re_shadowed = True
                if al.asname == "sys":
                    sys_shadowed = True
        elif isinstance(n, ast.ImportFrom):
            for al in n.names:
                bound = al.asname if al.asname is not None else al.name
                if bound == "re":
                    re_shadowed = True
                if bound == "sys":
                    sys_shadowed = True
        elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if n.name == "re":
                re_shadowed = True
            if n.name == "sys":
                sys_shadowed = True
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for a in (*n.args.posonlyargs, *n.args.args, *n.args.kwonlyargs):
                    if a.arg == "re":
                        re_shadowed = True
                    if a.arg == "sys":
                        sys_shadowed = True
                for a in (n.args.vararg, n.args.kwarg):
                    if a is not None and a.arg == "re":
                        re_shadowed = True
                    if a is not None and a.arg == "sys":
                        sys_shadowed = True
        elif isinstance(n, ast.Assign):
            for t in n.targets:
                tn = _target_names(t)
                if "re" in tn:
                    re_shadowed = True
                if "sys" in tn:
                    sys_shadowed = True
        elif isinstance(n, ast.AnnAssign):
            tn = _target_names(n.target)
            if "re" in tn:
                re_shadowed = True
            if "sys" in tn:
                sys_shadowed = True
        elif isinstance(n, ast.NamedExpr):
            if n.target.id == "re":
                re_shadowed = True
            if n.target.id == "sys":
                sys_shadowed = True
        elif isinstance(n, (ast.For, ast.AsyncFor)):
            tn = _target_names(n.target)
            if "re" in tn:
                re_shadowed = True
            if "sys" in tn:
                sys_shadowed = True
        elif isinstance(n, (ast.With, ast.AsyncWith)):
            for it in n.items:
                if it.optional_vars is not None:
                    tn = _target_names(it.optional_vars)
                    if "re" in tn:
                        re_shadowed = True
                    if "sys" in tn:
                        sys_shadowed = True
        elif isinstance(n, ast.ExceptHandler) and n.name in ("re", "sys"):
            if n.name == "re":
                re_shadowed = True
            if n.name == "sys":
                sys_shadowed = True
    re_bound_clean = re_imported and not re_shadowed
    sys_bound_clean = not sys_shadowed

    def _const_dict(
        expr: ast.AST,
        s_env: dict[str, str],
        d_env: dict[str, dict[str, str | None]],
        _depth: int = 0,
    ) -> dict[str, str | None] | None:
        if _depth > 16:
            return None
        if isinstance(expr, ast.Name):
            got = d_env.get(expr.id)
            return dict(got) if got is not None else None
        if isinstance(expr, ast.Dict):
            out: dict[str, str | None] = {}
            found_any = False
            for kn, vn in zip(expr.keys, expr.values):
                if kn is None:
                    sub_d = _const_dict(vn, s_env, d_env, _depth + 1)
                    if sub_d is not None:
                        out.update(sub_d)
                        found_any = True
                else:
                    ks = _const_str(kn, s_env, d_env, _depth + 1)
                    if ks is not None:
                        vs = _const_str(vn, s_env, d_env, _depth + 1)
                        out[ks] = vs
                        found_any = True
            return out if found_any else None
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == "dict":
            out_c: dict[str, str | None] = {}
            found_c = False
            for kw in expr.keywords:
                if kw.arg is None:
                    sub_d = _const_dict(kw.value, s_env, d_env, _depth + 1)
                    if sub_d is not None:
                        out_c.update(sub_d)
                        found_c = True
                else:
                    out_c[kw.arg] = _const_str(kw.value, s_env, d_env, _depth + 1)
                    found_c = True
            return out_c if found_c else None
        return None

    def _const_str(
        expr: ast.AST,
        s_env: dict[str, str],
        d_env: dict[str, dict[str, str | None]],
        _depth: int = 0,
    ) -> str | None:
        if _depth > 16:
            return None
        if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
            return expr.value
        if isinstance(expr, ast.Name):
            return s_env.get(expr.id)
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
            ls = _const_str(expr.left, s_env, d_env, _depth + 1)
            rs = _const_str(expr.right, s_env, d_env, _depth + 1)
            if ls is not None and rs is not None:
                return ls + rs
        if isinstance(expr, ast.JoinedStr):
            parts: list[str] = []
            for v in expr.values:
                if isinstance(v, ast.Constant) and isinstance(v.value, str):
                    parts.append(v.value)
                elif isinstance(v, ast.FormattedValue) and v.format_spec is None and v.conversion == -1:
                    pv = _const_str(v.value, s_env, d_env, _depth + 1)
                    if pv is None:
                        return None
                    parts.append(pv)
                else:
                    return None
            return "".join(parts)
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Attribute) and expr.func.attr == "join":
            sep = _const_str(expr.func.value, s_env, d_env, _depth + 1)
            if sep is not None and len(expr.args) == 1 and not expr.keywords and isinstance(expr.args[0], (ast.List, ast.Tuple)):
                parts_j: list[str] = []
                for el in expr.args[0].elts:
                    pe = _const_str(el, s_env, d_env, _depth + 1)
                    if pe is None:
                        return None
                    parts_j.append(pe)
                return sep.join(parts_j)
        if isinstance(expr, ast.Subscript):
            d_val = _const_dict(expr.value, s_env, d_env, _depth + 1)
            if d_val is not None:
                k_val = _const_str(expr.slice, s_env, d_env, _depth + 1)
                if k_val is not None:
                    return d_val.get(k_val)
            if isinstance(expr.value, (ast.Tuple, ast.List)) and isinstance(expr.slice, ast.Constant) and type(expr.slice.value) is int:
                idx = expr.slice.value
                if -len(expr.value.elts) <= idx < len(expr.value.elts):
                    return _const_str(expr.value.elts[idx], s_env, d_env, _depth + 1)
        return None

    def _walk_scope_nodes(stmts: Sequence[ast.stmt]) -> list[ast.AST]:
        out_nodes: list[ast.AST] = []

        def _visit(node: ast.AST) -> None:
            out_nodes.append(node)
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                return
            for ch in ast.iter_child_nodes(node):
                _visit(ch)

        for st in stmts:
            _visit(st)
        return out_nodes

    def _build_scope_envs(
        stmts: Sequence[ast.stmt],
        base_str: dict[str, str],
        base_dict: dict[str, dict[str, str | None]],
    ) -> tuple[dict[str, str], dict[str, dict[str, str | None]], list[ast.AST]]:
        s_env = dict(base_str)
        d_env = {k: dict(v) for k, v in base_dict.items()}
        scope_nodes = _walk_scope_nodes(stmts)
        for _ in range(6):
            next_s = dict(base_str)
            next_d = {k: dict(v) for k, v in base_dict.items()}
            for node in scope_nodes:
                cur_s = {**s_env, **next_s}
                cur_d = {**d_env, **next_d}
                if isinstance(node, ast.Assign) and len(node.targets) == 1:
                    tgt = node.targets[0]
                    if isinstance(tgt, ast.Name):
                        sv = _const_str(node.value, cur_s, cur_d)
                        if sv is not None:
                            next_s[tgt.id] = sv
                        dv = _const_dict(node.value, cur_s, cur_d)
                        if dv is not None:
                            next_d[tgt.id] = dv
                    elif isinstance(tgt, ast.Subscript) and isinstance(tgt.value, ast.Name):
                        ks = _const_str(tgt.slice, cur_s, cur_d)
                        if ks is not None:
                            vs = _const_str(node.value, cur_s, cur_d)
                            upd_d = dict(cur_d.get(tgt.value.id, {}))
                            upd_d[ks] = vs
                            next_d[tgt.value.id] = upd_d
                elif isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name) and isinstance(node.op, ast.Add):
                    prev_s = cur_s.get(node.target.id)
                    add_s = _const_str(node.value, cur_s, cur_d)
                    if prev_s is not None and add_s is not None:
                        next_s[node.target.id] = prev_s + add_s
                elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
                    sv = _const_str(node.value, cur_s, cur_d)
                    if sv is not None:
                        next_s[node.target.id] = sv
                    dv = _const_dict(node.value, cur_s, cur_d)
                    if dv is not None:
                        next_d[node.target.id] = dv
                elif isinstance(node, ast.NamedExpr):
                    sv = _const_str(node.value, cur_s, cur_d)
                    if sv is not None:
                        next_s[node.target.id] = sv
                    dv = _const_dict(node.value, cur_s, cur_d)
                    if dv is not None:
                        next_d[node.target.id] = dv
            if next_s == s_env and next_d == d_env:
                break
            s_env, d_env = next_s, next_d
        return s_env, d_env, scope_nodes

    def _is_safe_getattr_attr(attr_s: str | None) -> bool:
        return (
            attr_s is not None
            and attr_s not in forbidden_attrs
            and attr_s not in forbidden_names
            and attr_s not in ("grad", "getattr", "modules")
            and bw_tok not in attr_s
            and ag_tok not in attr_s
        )

    def _is_forbidden_sub_key(key_s: str | None) -> bool:
        return (
            key_s is not None
            and (
                key_s in forbidden_sub_keys
                or bw_tok in key_s
                or key_s == ag_tok
                or ag_tok in key_s.split(".")
            )
        )

    def _scan_scope_stmts(
        stmts: Sequence[ast.stmt],
        base_str: dict[str, str],
        base_dict: dict[str, dict[str, str | None]],
        *,
        in_lf_guarded: bool = False,
        fn_args: ast.arguments | None = None,
    ) -> None:
        nonlocal bare_asserts, backprop_calls, lf_iso_violations
        s_env, d_env, scope_nodes = _build_scope_envs(stmts, base_str, base_dict)

        safe_getattr_nodes: set[int] = set()
        safe_sys_name_nodes: set[int] = set()
        safe_re_compile_nodes: set[int] = set()
        for node in scope_nodes:
            if isinstance(node, ast.Call):
                fn = node.func
                if isinstance(fn, ast.Name) and fn.id == "getattr" and len(node.args) >= 2:
                    attr_s = _const_str(node.args[1], s_env, d_env)
                    if _is_safe_getattr_attr(attr_s):
                        safe_getattr_nodes.add(id(fn))
            elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
                if node.value.id == "sys" and sys_bound_clean and node.attr in ("stdout", "stderr"):
                    safe_sys_name_nodes.add(id(node.value))
                elif node.value.id == "re" and re_bound_clean and node.attr == "compile":
                    safe_re_compile_nodes.add(id(node))

        if in_lf_guarded:
            if fn_args is not None:
                for a in (*fn_args.posonlyargs, *fn_args.args, *fn_args.kwonlyargs, fn_args.vararg, fn_args.kwarg):
                    if a is not None and any(ft in a.arg for ft in lf_forb):
                        lf_iso_violations += 1
            for sub in scope_nodes:
                if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
                    if any(ft in sub.value for ft in lf_forb):
                        lf_iso_violations += 1
                elif isinstance(sub, ast.Name):
                    if any(ft in sub.id for ft in lf_forb):
                        lf_iso_violations += 1
                    sv_n = s_env.get(sub.id)
                    if sv_n is not None and any(ft in sv_n for ft in lf_forb):
                        lf_iso_violations += 1
                    dv_n = d_env.get(sub.id)
                    if dv_n is not None and any(
                        any(ft in dk for ft in lf_forb) or (dv is not None and any(ft in dv for ft in lf_forb))
                        for dk, dv in dv_n.items()
                    ):
                        lf_iso_violations += 1
                elif isinstance(sub, ast.Attribute):
                    if any(ft in sub.attr for ft in lf_forb):
                        lf_iso_violations += 1
                elif isinstance(sub, ast.keyword):
                    if sub.arg is not None and any(ft in sub.arg for ft in lf_forb):
                        lf_iso_violations += 1
                elif isinstance(sub, (ast.BinOp, ast.JoinedStr, ast.Call, ast.Subscript)):
                    if isinstance(sub, ast.Subscript):
                        sl_s = _const_str(sub.slice, s_env, d_env)
                        if sl_s is not None and any(ft in sl_s for ft in lf_forb):
                            lf_iso_violations += 1
                    expr_s = _const_str(sub, s_env, d_env)
                    if expr_s is not None and any(ft in expr_s for ft in lf_forb):
                        lf_iso_violations += 1
                if isinstance(sub, (ast.Dict, ast.Call)):
                    d_val = _const_dict(sub, s_env, d_env)
                    if d_val is not None:
                        for dk, dv in d_val.items():
                            if any(ft in dk for ft in lf_forb) or (dv is not None and any(ft in dv for ft in lf_forb)):
                                lf_iso_violations += 1

        for node in scope_nodes:
            if isinstance(node, ast.Assert):
                bare_asserts += 1
            elif isinstance(node, ast.Attribute):
                if id(node) in safe_re_compile_nodes:
                    pass
                elif isinstance(node.value, ast.Name) and node.value.id == "sys":
                    if not (sys_bound_clean and node.attr in ("stdout", "stderr")):
                        backprop_calls += 1
                elif node.attr in forbidden_attrs:
                    backprop_calls += 1
                elif node.attr == "grad":
                    if isinstance(node.value, ast.Attribute) and node.value.attr == ag_tok:
                        backprop_calls += 1
                    elif isinstance(node.value, ast.Name) and node.value.id == ag_tok:
                        backprop_calls += 1
            elif isinstance(node, ast.Import):
                for al in node.names:
                    parts = al.name.split(".")
                    if ag_tok in parts or any(p in forbidden_imports for p in parts):
                        backprop_calls += 1
                    elif al.name == "sys":
                        if al.asname is not None:
                            backprop_calls += 1
                    elif "sys" in parts:
                        backprop_calls += 1
            elif isinstance(node, ast.ImportFrom):
                mod_parts = node.module.split(".") if node.module else []
                if ag_tok in mod_parts or any(p in forbidden_imports for p in mod_parts) or "sys" in mod_parts:
                    backprop_calls += 1
                for al in node.names:
                    if al.name in forbidden_imports or ag_tok in al.name or al.name == "sys":
                        backprop_calls += 1
            elif isinstance(node, ast.Subscript):
                sub_s = _const_str(node.slice, s_env, d_env)
                if _is_forbidden_sub_key(sub_s):
                    backprop_calls += 1
            elif isinstance(node, ast.Dict):
                d_val = _const_dict(node, s_env, d_env)
                if d_val is not None:
                    for dk in d_val:
                        if _is_forbidden_sub_key(dk):
                            backprop_calls += 1
            elif isinstance(node, ast.Call):
                fn = node.func
                if isinstance(fn, ast.Attribute) and id(fn) in safe_re_compile_nodes:
                    pass
                elif isinstance(fn, ast.Name) and fn.id in forbidden_names:
                    backprop_calls += 1
                elif isinstance(fn, ast.Attribute) and fn.attr in forbidden_attr_calls:
                    backprop_calls += 1
                elif isinstance(fn, ast.Subscript):
                    sub_fn_s = _const_str(fn.slice, s_env, d_env)
                    if sub_fn_s == "eval" or _is_forbidden_sub_key(sub_fn_s):
                        backprop_calls += 1
                elif isinstance(fn, ast.Attribute) and fn.attr == "get" and node.args:
                    get_k = _const_str(node.args[0], s_env, d_env)
                    if _is_forbidden_sub_key(get_k):
                        backprop_calls += 1
                elif (isinstance(fn, ast.Name) and fn.id == "getattr") or (isinstance(fn, ast.Attribute) and fn.attr == "getattr"):
                    attr_s = _const_str(node.args[1], s_env, d_env) if len(node.args) >= 2 else None
                    if not _is_safe_getattr_attr(attr_s):
                        backprop_calls += 1
                elif isinstance(fn, ast.Call) and isinstance(fn.func, ast.Name) and fn.func.id == "getattr":
                    attr_s = _const_str(fn.args[1], s_env, d_env) if len(fn.args) >= 2 else None
                    if not _is_safe_getattr_attr(attr_s):
                        backprop_calls += 1
                for kw in node.keywords:
                    if kw.arg is None:
                        kw_d = _const_dict(kw.value, s_env, d_env)
                        if kw_d is not None and any(_is_forbidden_sub_key(dk) for dk in kw_d):
                            backprop_calls += 1
            elif isinstance(node, ast.Name):
                if node.id in forbidden_names:
                    backprop_calls += 1
                elif node.id == "getattr" and id(node) not in safe_getattr_nodes:
                    backprop_calls += 1
                elif node.id == "sys" and id(node) not in safe_sys_name_nodes:
                    backprop_calls += 1

        for node in scope_nodes:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                _scan_scope_stmts(
                    node.body,
                    s_env,
                    d_env,
                    in_lf_guarded=(in_lf_guarded or node.name in LABEL_FREE_GUARDED_FUNCS),
                    fn_args=node.args,
                )
            elif isinstance(node, ast.ClassDef):
                _scan_scope_stmts(node.body, s_env, d_env, in_lf_guarded=in_lf_guarded)

    _scan_scope_stmts(tree.body, {}, {}, in_lf_guarded=False)

    bw_re = re.compile(r"\b" + bw_tok + r"\s*\(")
    raw_backprop_hits = len(bw_re.findall(src)) + src.count(ag_grad) + src.count(bw_paren)
    home_leaks = sum(src.count(nd) for nd in _leak_needles())

    return {
        "bare_assert_count": bare_asserts,
        "ast_dup_def_count": dup_defs,
        "backprop_ast_calls": backprop_calls,
        "backprop_raw_hits": raw_backprop_hits,
        "lf_isolation_ast_violations": lf_iso_violations,
        "python_home_leaks": home_leaks,
        "python_cr_bytes": raw.count(b"\r"),
    }


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    raw = _read_regular_bytes_nofollow(py_path, max_bytes=4 * 1024 * 1024)
    res = scan_python_ast_source(raw, label=py_path.name)
    _require(res["bare_assert_count"] == 0, f"Bare asserts detected: {res['bare_assert_count']}", HygieneError)
    _require(res["lf_isolation_ast_violations"] == 0, f"Label-free AST isolation violations: {res['lf_isolation_ast_violations']}", HygieneError)
    _require(res["ast_dup_def_count"] == 0, f"Duplicate defs detected: {res['ast_dup_def_count']}", HygieneError)
    _require(res["backprop_ast_calls"] == 0, f"Backprop AST calls: {res['backprop_ast_calls']}", HygieneError)
    _require(res["backprop_raw_hits"] == 0, f"Backprop raw hits: {res['backprop_raw_hits']}", HygieneError)
    _require(res["python_home_leaks"] == 0, f"Home path leaks in {py_path.name}", HygieneError)
    return res


def scan_track_text_hygiene(tdir: Path, *, check_unlisted: bool = False) -> dict[str, Any]:
    needles = _leak_needles()
    cr_files = 0
    leak_hits = 0
    pycache_dirs = 0
    weight_files = 0
    unlisted_files: list[str] = []
    banned_exts = (".pt", ".pth", ".bin", ".safetensors", ".slqw", ".slgb", ".gguf", ".npy", ".npz", ".pkl")

    for root_str, dirnames, filenames in os.walk(tdir, topdown=True, followlinks=False):
        root_p = Path(root_str)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            dp = root_p / dname
            _require(not dp.is_symlink(), f"Symlink directory rejected in track: {dp}", HygieneError)
            if dname.lower() == "__pycache__":
                pycache_dirs += 1
                continue
            if check_unlisted:
                unlisted_files.append(str(dp.relative_to(tdir)))
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs

        for fname in sorted(filenames):
            fp = root_p / fname
            _require(not fp.is_symlink(), f"Symlink file rejected in track: {fp}", HygieneError)
            lower = fname.lower()
            if lower.endswith((".pyc", ".pyo")):
                pycache_dirs += 1
                continue
            if lower.endswith(banned_exts):
                weight_files += 1
            rel = str(fp.relative_to(tdir))
            if check_unlisted and (root_p != tdir or fname not in ALLOWED_TRACK_FILES):
                unlisted_files.append(rel)
            if fp.is_file():
                raw = _read_regular_bytes_nofollow(fp, max_bytes=MAX_JSON_BYTES)
                _require(not raw.startswith(b"\x7fELF"), f"ELF binary rejected in track: {rel}", HygieneError)
                if b"\r" in raw:
                    cr_files += 1
                if fp.suffix.lower() in (".py", ".md", ".json", ".txt", ".yaml", ".yml", ".toml"):
                    txt = raw.decode("utf-8")
                    for nd in needles:
                        leak_hits += txt.count(nd)

    res = {
        "track_cr_files": cr_files,
        "track_home_leaks": leak_hits,
        "pycache_count": pycache_dirs,
        "weight_file_count": weight_files,
        "unlisted_file_count": len(unlisted_files),
    }
    _require(cr_files == 0, f"CRLF files detected in track: {cr_files}", HygieneError)
    _require(leak_hits == 0, f"Home path leaks detected in track: {leak_hits}", HygieneError)
    _require(pycache_dirs == 0, f"Pycache detected in track: {pycache_dirs}", HygieneError)
    _require(weight_files == 0, f"Weight files detected in track: {weight_files}", HygieneError)
    if check_unlisted:
        _require(not unlisted_files, f"Unlisted files in track dir: {unlisted_files}", HygieneError)
    return res


# ---------------------------------------------------------------------------
# Pure-Q (Exact Fraction) Mathematical Proofs: Had16_3, Q-RGE2 vs Q-RGE1, ZO-BOLT
# ---------------------------------------------------------------------------

def _logsumexp_list(vals: Sequence[float]) -> float:
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def compute_contrastive_lmargin(norm_scores: Sequence[float], gold_idx: int, tau: float = 1.0) -> float:
    inv_t = 1.0 / max(float(tau), 1e-6)
    g = float(norm_scores[gold_idx])
    others = [float(s) for i, s in enumerate(norm_scores) if i != gold_idx]
    lse_o = _logsumexp_list([o * inv_t for o in others])
    return g * inv_t - lse_o


def compute_choice_margin_all(norm_scores: Sequence[float], gold_idx: int) -> float:
    g = float(norm_scores[gold_idx])
    lse_all = _logsumexp_list([float(s) for s in norm_scores])
    return g - lse_all


def had163_matrix_q() -> list[list[Fraction]]:
    rows: list[list[Fraction]] = []
    for mask in HAD163_ROW_NEG_MASKS:
        rows.append([Fraction(-1 if ((mask >> j) & 1) else 1, 4) for j in range(16)])
    return rows


def prove_had163_ortho_exact_q() -> dict[str, Any]:
    h = had163_matrix_q()
    off_max = Fraction(0)
    diag_ok = True
    for i in range(16):
        for j in range(16):
            dot = sum(h[k][i] * h[k][j] for k in range(16))
            if i == j:
                if dot != Fraction(1, 1):
                    diag_ok = False
            else:
                if abs(dot) > off_max:
                    off_max = abs(dot)
    passed = diag_ok and (off_max == Fraction(0))
    _require(passed, "Exact Q Had16_3 orthogonality failed")
    return {"exact_ortho": passed, "max_off_diag": str(off_max), "dim": 16}


def _sr_outcomes_q(val: Fraction, delta: Fraction, qmax: int) -> list[tuple[Fraction, Fraction]]:
    q_f = val / delta
    fl = math.floor(q_f)
    frac = q_f - fl
    lo = max(-qmax, min(qmax, fl))
    hi = max(-qmax, min(qmax, fl + 1))
    out: list[tuple[Fraction, Fraction]] = []
    if frac < 1:
        out.append((Fraction(lo) * delta, Fraction(1) - frac))
    if frac > 0:
        out.append((Fraction(hi) * delta, frac))
    return out


def prove_quzo_qrge_bias_exact_q() -> dict[str, Any]:
    """Exact Fraction proof: Q-RGE2 (independent seeds u1, u2) is strictly unbiased E[u1*u2]=u^2
    while Q-RGE1 (same seed u1=u2) has strictly positive variance bias E[u1^2] > u^2."""
    qmax = 7  # 4-bit signed symmetric [-7, +7]
    u_vec = [Fraction(3, 5), Fraction(-1, 3), Fraction(7, 10), Fraction(-2, 7)]
    max_abs = max(abs(x) for x in u_vec)
    delta = max_abs / Fraction(qmax)

    qrge1_bias_sum = Fraction(0)
    qrge2_bias_sum = Fraction(0)
    for u in u_vec:
        outs = _sr_outcomes_q(u, delta, qmax)
        e_u1 = sum(v * p for v, p in outs)
        e_u1_sq = sum((v * v) * p for v, p in outs)
        e_u1_u2 = sum((v1 * v2) * (p1 * p2) for v1, p1 in outs for v2, p2 in outs)
        _require(e_u1 == u, f"SR unbiasedness violated: {e_u1} != {u}")
        _require(e_u1_u2 == u * u, f"Q-RGE2 unbiasedness violated: {e_u1_u2} != {u * u}")
        qrge1_bias_sum += (e_u1_sq - u * u)
        qrge2_bias_sum += abs(e_u1_u2 - u * u)

    passed = (qrge2_bias_sum == Fraction(0)) and (qrge1_bias_sum > Fraction(0))
    _require(passed, "Exact Q Q-RGE2 vs Q-RGE1 proof failed")
    return {
        "qrge2_exact_unbiased": qrge2_bias_sum == Fraction(0),
        "qrge2_bias_sum_q": str(qrge2_bias_sum),
        "qrge1_bias_sum_q": str(qrge1_bias_sum),
        "qrge1_strictly_biased": qrge1_bias_sum > Fraction(0),
    }


def prove_zobolt_inv_mu2_cancellation_exact_q() -> dict[str, Any]:
    """Exact Fraction proof: paired-seed +/-mu evaluation cancels 1/mu^2 minibatch noise exactly."""
    mu = Fraction(1, 50)
    true_slope = Fraction(3, 4)
    noise_vals = [Fraction(-1, 2), Fraction(1, 2)]  # mean 0, var 1/4

    matched_ests = [((true_slope * mu + eps) - (-true_slope * mu + eps)) / (2 * mu) for eps in noise_vals]
    mismatched_ests = [
        ((true_slope * mu + e1) - (-true_slope * mu + e2)) / (2 * mu)
        for e1 in noise_vals for e2 in noise_vals
    ]

    m_matched = sum(matched_ests) / Fraction(len(matched_ests))
    var_matched = sum((x - m_matched) ** 2 for x in matched_ests) / Fraction(len(matched_ests))
    m_mis = sum(mismatched_ests) / Fraction(len(mismatched_ests))
    var_mis = sum((x - m_mis) ** 2 for x in mismatched_ests) / Fraction(len(mismatched_ests))

    passed = (var_matched == Fraction(0)) and (var_mis > Fraction(0)) and (m_matched == true_slope)
    _require(passed, "Exact Q ZO-BOLT 1/mu^2 cancellation proof failed")
    return {
        "matched_var_zero": var_matched == Fraction(0),
        "var_matched_q": str(var_matched),
        "var_mismatched_q": str(var_mis),
        "true_slope_q": str(true_slope),
    }


# ---------------------------------------------------------------------------
# Live NVML Energy Telemetry (Thread-Safe, 0x7FF Throttle Audit, Complete Flag)
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler with thread-safe lock, throttle audit, and strict post-__exit__ summary."""

    def __init__(
        self,
        device_index: int = 0,
        sample_hz: float = 100.0,
        *,
        known_throttle_mask: int = NVML_KNOWN_THROTTLE_MASK,
        min_samples: int = 10,
        min_hz: float = 50.0,
        join_timeout_s: float = 2.0,
    ) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        self.known_throttle_mask = int(known_throttle_mask)
        self.min_samples = int(min_samples)
        self.min_hz = float(min_hz)
        self.join_timeout_s = float(join_timeout_s)
        self._lock = threading.Lock()
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
        self.throttle_or_mask: int = 0
        self.power_getter_fails: int = 0
        self.temp_getter_fails: int = 0
        self.throttle_getter_fails: int = 0
        self.t_start: float | None = None
        self.t_end: float | None = None
        self._stop = False
        self._thread: Any = None
        self._lib: Any = None
        self._handle = ctypes.c_void_p()
        self._exited = False
        self._thread_stopped = False
        self._shutdown_ok = False
        self._nvml_inited = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed")
        self._lib = lib
        self._nvml_inited = True
        try:
            rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
            _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed")
            lib.nvmlDeviceGetCurrentClocksThrottleReasons.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(ctypes.c_ulonglong),
            ]
            lib.nvmlDeviceGetCurrentClocksThrottleReasons.restype = ctypes.c_int
            with self._lock:
                self._stop = False
                self.samples_mw.clear()
                self.temps_c.clear()
                self.throttle_or_mask = 0
                self.power_getter_fails = 0
                self.temp_getter_fails = 0
                self.throttle_getter_fails = 0
                self._exited = False
                self._thread_stopped = False
                self._shutdown_ok = False
                self.t_start = time.monotonic()

            def _poll() -> None:
                pw = ctypes.c_uint()
                tp = ctypes.c_uint()
                th = ctypes.c_ulonglong()
                period = 1.0 / self.sample_hz
                while not self._stop:
                    rc_p = lib.nvmlDeviceGetPowerUsage(self._handle, ctypes.byref(pw))
                    rc_t = lib.nvmlDeviceGetTemperature(self._handle, ctypes.c_uint(0), ctypes.byref(tp))
                    rc_th = lib.nvmlDeviceGetCurrentClocksThrottleReasons(self._handle, ctypes.byref(th))
                    with self._lock:
                        if rc_p == 0:
                            self.samples_mw.append(int(pw.value))
                        else:
                            self.power_getter_fails += 1
                        if rc_t == 0:
                            self.temps_c.append(int(tp.value))
                        else:
                            self.temp_getter_fails += 1
                        if rc_th == 0:
                            self.throttle_or_mask |= int(th.value)
                        else:
                            self.throttle_getter_fails += 1
                    time.sleep(period)

            self._thread = threading.Thread(target=_poll, daemon=True)
            self._thread.start()
            return self
        except Exception:
            self._stop = True
            if self._nvml_inited and self._lib is not None:
                try:
                    self._lib.nvmlShutdown()
                except Exception:
                    pass
                self._nvml_inited = False
            raise

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop = True
        if self._thread is not None:
            self._thread.join(timeout=self.join_timeout_s)
            if self._thread.is_alive():
                retry_t = min(3.0, max(0.05, self.join_timeout_s * 1.5))
                self._thread.join(timeout=retry_t)
        stopped = self._thread is None or not self._thread.is_alive()
        shutdown_ok = True
        if self._nvml_inited and self._lib is not None:
            if stopped:
                try:
                    self._lib.nvmlShutdown()
                    self._nvml_inited = False
                except Exception:
                    shutdown_ok = False
            else:
                shutdown_ok = False
        with self._lock:
            self.t_end = time.monotonic()
            self._thread_stopped = stopped
            self._shutdown_ok = shutdown_ok
            self._exited = True

    def summary(self, tokens: int) -> dict[str, Any]:
        with self._lock:
            _require(self._exited, "NvmlEnergyMonitor.summary() must run strictly AFTER __exit__")
            _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps")
            stopped_now = bool(self._thread_stopped and (self._thread is None or not self._thread.is_alive()))
            shutdown_ok = bool(self._shutdown_ok and not self._nvml_inited)
            dur = max(1e-6, float(self.t_end - self.t_start))
            n_samp = len(self.samples_mw)
            _require(n_samp >= 1, "Zero NVML samples captured")
            avg_w = (sum(self.samples_mw) / float(n_samp)) * 1e-3
            peak_t = float(max(self.temps_c) if self.temps_c else 0.0)
            mean_t = float(sum(self.temps_c) / float(len(self.temps_c)) if self.temps_c else 0.0)
            th_mask = int(self.throttle_or_mask)
            p_fails = int(self.power_getter_fails)
            t_fails = int(self.temp_getter_fails)
            th_fails = int(self.throttle_getter_fails)
        energy_j = avg_w * dur
        tok = max(1, int(tokens))
        hz = float(n_samp) / dur
        unknown_th = int(th_mask & (~self.known_throttle_mask))
        telemetry_complete = (
            stopped_now
            and shutdown_ok
            and p_fails == 0
            and t_fails == 0
            and th_fails == 0
            and unknown_th == 0
            and n_samp >= self.min_samples
            and hz >= self.min_hz
            and avg_w > 0.0
            and energy_j > 0.0
        )
        return {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": dur,
            "tokens_processed": tok,
            "nvml_samples": n_samp,
            "nvml_hz": hz,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / max(energy_j, 1e-12),
            "energy_wh_run": energy_j / 3600.0,
            "gpu_temp_c": peak_t,
            "gpu_temp_mean_c": mean_t,
            "throttle_reasons_mask": th_mask,
            "unknown_throttle_bits": unknown_th,
            "power_getter_fails": p_fails,
            "temp_getter_fails": t_fails,
            "throttle_getter_fails": th_fails,
            "telemetry_complete": telemetry_complete,
        }

# ---------------------------------------------------------------------------
# SafeTensors PreReader, Had16_3 Rotation, & SiliQwen 2.0 (.slqw v2) Loader
# ---------------------------------------------------------------------------

class SafeTensorsPreReader:
    """Zero-load pread safetensors reader resolving HF snapshot->blob safely."""

    def __init__(self, sf_path: Path) -> None:
        self.path = _resolve_hf_blob_regular(sf_path)
        self.fd = _open_regular_nofollow(self.path, os.O_RDONLY)
        try:
            st = os.fstat(self.fd)
            _require(stat.S_ISREG(st.st_mode), "Safetensors file must be regular", HygieneError)
            self._dev_ino = (int(st.st_dev), int(st.st_ino))
            self.file_bytes = int(st.st_size)
            hdr_len_b = os.pread(self.fd, 8, 0)
            _require(len(hdr_len_b) == 8, "Truncated safetensors header length", GateFailureError)
            self.hlen = int(struct.unpack("<Q", hdr_len_b)[0])
            _require(0 < self.hlen <= MAX_SAFETENSORS_HDR_BYTES, "Invalid safetensors header size", GateFailureError)
            self.hbytes = os.pread(self.fd, self.hlen, 8)
            _require(len(self.hbytes) == self.hlen, "Truncated safetensors header JSON", GateFailureError)
            self.header = parse_json_bytes_strict(self.hbytes, "safetensors_header")
            _require(isinstance(self.header, dict), "Safetensors header must be dict", GateFailureError)
            self.data_base = 8 + self.hlen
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

        _require(self.fd >= 0, "SafeTensorsPreReader is closed")
        _require(name in self.header and isinstance(self.header[name], dict), f"Missing/invalid tensor metadata: {name}")
        meta = self.header[name]
        _require(meta.get("dtype") == "BF16", f"Expected BF16 tensor for {name}, got {meta.get('dtype')}")
        offsets = meta.get("data_offsets")
        _require(isinstance(offsets, list) and len(offsets) == 2, f"Invalid data_offsets for {name}")
        off0 = _require_strict_int(offsets[0], f"{name}.off0")
        off1 = _require_strict_int(offsets[1], f"{name}.off1")
        _require(0 <= off0 < off1, f"Invalid offset ordering for {name}: [{off0}, {off1})")
        nbytes = off1 - off0
        _require(self.data_base + off1 <= self.file_bytes, f"Offset exceeds file_bytes for {name}")
        shape = meta.get("shape")
        _require(isinstance(shape, list) and len(shape) >= 1, f"Invalid shape for {name}")
        _require(all(type(d) is int and d > 0 for d in shape), f"Non-positive shape dim for {name}: {shape}")
        _require(math.prod(shape) * 2 == nbytes, f"Shape byte mismatch for {name}: prod({shape})*2 != {nbytes}")
        raw = bytearray(nbytes)
        mv = memoryview(raw)
        got = 0
        while got < nbytes:
            chunk = os.pread(self.fd, min(nbytes - got, 16 << 20), self.data_base + off0 + got)
            _require(bool(chunk), f"Short pread on {name}")
            mv[got : got + len(chunk)] = chunk
            got += len(chunk)
        st_post = os.fstat(self.fd)
        _require(
            stat.S_ISREG(st_post.st_mode)
            and int(st_post.st_size) == self.file_bytes
            and (int(st_post.st_dev), int(st_post.st_ino)) == self._dev_ino,
            f"Safetensors file changed during read of {name}",
            HygieneError,
        )
        arr = np.frombuffer(raw, dtype=np.uint16).reshape(tuple(shape))
        return torch.from_numpy(arr.copy()).view(torch.bfloat16)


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


def load_bf16_prefix_weights(sf_path: Path, dev: Any, prereg: dict[str, Any], n_prefix_layers: int) -> dict[str, Any]:
    """Load ONLY BF16 w_emb + L0..L_{n_prefix_layers-1} (~1.8 GiB) for LoopQuant calibration."""
    with SafeTensorsPreReader(sf_path) as sf:
        _require(sf.file_bytes == int(prereg["safetensors_bytes"]), f"Safetensors bytes mismatch: {sf.file_bytes}")
        _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "Safetensors header sha256 mismatch")
        w_emb = sf.get_tensor("model.embed_tokens.weight").to(dev)
        layers = [_load_bf16_layer_from_sf(sf, l_i, dev) for l_i in range(n_prefix_layers)]
        inv_freq = build_qwen2_rope_inv_freq().to(dev)
        return {"w_emb": w_emb, "layers": layers, "inv_freq": inv_freq, "hdr_sha": sf.header_sha256}


def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    f_mat = [[float(x) for x in row] for row in had163_matrix_q()]
    return torch.tensor(f_mat, device=device, dtype=dtype)


def rotate_last_dim(x: Any, rot_mat: Any) -> Any:
    orig_shape = x.shape
    k = int(orig_shape[-1])
    _require(k % 16 == 0, f"Dimension {k} must be multiple of 16")
    return (x.reshape(-1, k // 16, 16) @ rot_mat.T).reshape(orig_shape)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    orig_shape = x_rot.shape
    k = int(orig_shape[-1])
    _require(k % 16 == 0, f"Dimension {k} must be multiple of 16")
    return (x_rot.reshape(-1, k // 16, 16) @ rot_mat).reshape(orig_shape)


def rotate_symmetric_hessian(h_mat: Any, rot_mat: Any) -> Any:
    k = int(h_mat.shape[0])
    _require(h_mat.shape == (k, k) and k % 16 == 0, f"Bad Hessian shape: {tuple(h_mat.shape)}")
    tmp = (h_mat.reshape(k, k // 16, 16) @ rot_mat.T).reshape(k, k)
    out = (tmp.T.reshape(k, k // 16, 16) @ rot_mat.T).reshape(k, k).T.contiguous()
    return 0.5 * (out + out.T)


def _compute_slqw_header_crc32(hdr_bytes: bytes) -> int:
    _require(len(hdr_bytes) == 128, "SLQW header must be 128 bytes")
    return zlib.crc32(hdr_bytes[104:128], zlib.crc32(hdr_bytes[:100], 0)) & 0xFFFFFFFF


def _inspect_slqw_v2_fd(
    fd: int,
    *,
    expected_rot_mode: int = 1,
    verify_payload_crc: bool = False,
) -> dict[str, Any]:
    st_pre = os.fstat(fd)
    _require(stat.S_ISREG(st_pre.st_mode), "SLQW must be a regular file", HygieneError)
    st_size = int(st_pre.st_size)
    dev_ino = (int(st_pre.st_dev), int(st_pre.st_ino))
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
    _require(rot_mode == int(expected_rot_mode) and flags == 1, f"Expected rot_mode={expected_rot_mode}/flags=1, got {rot_mode}/{flags}")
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
        "_dev_ino": dev_ino,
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
    st_post = os.fstat(fd)
    _require(
        stat.S_ISREG(st_post.st_mode)
        and int(st_post.st_size) == st_size
        and (int(st_post.st_dev), int(st_post.st_ino)) == dev_ino,
        "SLQW file changed during inspection",
        HygieneError,
    )
    return info


def inspect_slqw_v2_header(
    slqw_path: Path,
    *,
    expected_rot_mode: int = 1,
    verify_payload_crc: bool = False,
) -> dict[str, Any]:
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        info = _inspect_slqw_v2_fd(fd, expected_rot_mode=expected_rot_mode, verify_payload_crc=verify_payload_crc)
        info.pop("_dev_ino", None)
        return info
    finally:
        os.close(fd)


def _pread_exact(fd: int, size: int, offset: int) -> bytes:
    _require(size >= 0 and offset >= 0, f"Invalid pread range size={size} offset={offset}")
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
    *,
    total_u4: int | None = None,
    total_mx: int | None = None,
) -> Any:
    import numpy as np
    import torch

    _, _, qfmt, out_f, in_f, _, goff = desc
    _require(out_f > 0 and in_f > 0 and in_f % 32 == 0 and goff >= 0, f"Invalid SLQW linear descriptor: {desc}")
    n_grp = (out_f * in_f) // 32
    if qfmt == SLQW_FMT_MXFP8_G32:
        if total_mx is not None:
            _require(goff + n_grp <= total_mx, f"MXFP8 group range overflow: {goff}+{n_grp}>{total_mx}")
        e4m3_np = np.frombuffer(_pread_exact(fd, out_f * in_f, mx_w_base + goff * 32), dtype=np.uint8).copy()
        ue8m0_np = np.frombuffer(_pread_exact(fd, n_grp, mx_s_base + goff), dtype=np.uint8).copy()
        q_t = torch.from_numpy(e4m3_np).to(dev).view(torch.float8_e4m3fn).to(torch.float32).reshape(out_f, in_f // 32, 32)
        s_t = torch.pow(2.0, torch.from_numpy(ue8m0_np).to(dev).to(torch.int32) - 127).reshape(out_f, in_f // 32, 1)
        return (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)

    _require(qfmt == SLQW_FMT_U1_G32, f"Unsupported SLQW quant format: {qfmt}")
    if total_u4 is not None:
        _require(goff + n_grp <= total_u4, f"U1 group range overflow: {goff}+{n_grp}>{total_u4}")
    u4_np = np.frombuffer(_pread_exact(fd, n_grp * 16, u4_base + goff * 16), dtype=np.uint8).reshape(out_f, in_f // 32, 4, 4).copy()
    sc_np = np.frombuffer(_pread_exact(fd, n_grp * 2, sc_base + goff * 2), dtype=np.uint16).copy()
    u_t = torch.from_numpy(u4_np).to(dev)
    lo = ((u_t & 0xF).to(torch.int16) ^ 8) - 8
    hi = (((u_t >> 4) & 0xF).to(torch.int16) ^ 8) - 8
    q_i8 = torch.stack((lo, hi), dim=-1).reshape(out_f, in_f // 32, 32).to(torch.float32)
    sc_t = torch.from_numpy(sc_np.view(np.float16)).to(dev).to(torch.float32).reshape(out_f, in_f // 32, 1)
    return unrotate_last_dim((q_i8 * sc_t).reshape(out_f, in_f), rot_h163).to(torch.bfloat16)


def load_all_slqw_weights(slqw_path: Path, dev: Any, prereg: dict[str, Any]) -> dict[str, Any]:
    import torch

    exp_rot = _require_strict_int(prereg["immutable_anchors"]["slqw_rot_mode"], "anc.slqw_rot_mode")
    fd = _open_regular_nofollow(slqw_path, os.O_RDONLY)
    try:
        slqw_info = _inspect_slqw_v2_fd(fd, expected_rot_mode=exp_rot, verify_payload_crc=True)
        dev_ino = slqw_info.pop("_dev_ino")
        _require(int(slqw_info["bytes"]) == int(prereg["siliqwen2_slqw_bytes"]), "SLQW byte size mismatch")
        _require(str(slqw_info["sha256"]) == str(prereg["siliqwen2_slqw_sha256"]), "SLQW sha256 mismatch")
        rot_h163 = _rot_matrix_torch(dev, torch.float32)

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
        _require(mx_s_base + total_mx == slqw_info["bytes"], "SLQW section layout mismatch")

        def _dq(desc: tuple[Any, ...]) -> Any:
            return _dequant_slqw_linear(
                fd, u4_base, sc_base, mx_w_base, mx_s_base, desc, rot_h163, dev,
                total_u4=total_u4, total_mx=total_mx,
            )

        w_emb = _dq(linears[QWEN2_LAYER_LINEARS])
        layers: list[dict[str, Any]] = []
        for l_idx in range(QWEN2_NUM_LAYERS):
            lay = layers_meta[l_idx]
            for idx_pos in range(2, 9):
                _require(0 <= lay[idx_pos] < num_linears, f"SLQW layer {l_idx} linear index out of range")
            _require(lay[10] + QWEN2_HIDDEN_SIZE <= total_nb and lay[11] + QWEN2_HIDDEN_SIZE <= total_nb, f"SLQW norm offset out of range L{l_idx}")
            _require(lay[12] + QWEN2_Q_DIM <= total_nb and lay[13] + QWEN2_KV_DIM <= total_nb and lay[14] + QWEN2_KV_DIM <= total_nb, f"SLQW bias offset out of range L{l_idx}")
            layers.append(
                {
                    "in_nw": nb_f32[lay[10] : lay[10] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "pa_nw": nb_f32[lay[11] : lay[11] + QWEN2_HIDDEN_SIZE].to(torch.bfloat16),
                    "q_bias": nb_f32[lay[12] : lay[12] + QWEN2_Q_DIM].to(torch.bfloat16),
                    "k_bias": nb_f32[lay[13] : lay[13] + QWEN2_KV_DIM].to(torch.bfloat16),
                    "v_bias": nb_f32[lay[14] : lay[14] + QWEN2_KV_DIM].to(torch.bfloat16),
                    "q_proj": _dq(linears[lay[2]]),
                    "k_proj": _dq(linears[lay[3]]),
                    "v_proj": _dq(linears[lay[4]]),
                    "o_proj": _dq(linears[lay[5]]),
                    "gate_proj": _dq(linears[lay[6]]),
                    "up_proj": _dq(linears[lay[7]]),
                    "down_proj": _dq(linears[lay[8]]),
                }
            )
        final_nw = nb_f32[total_nb - QWEN2_HIDDEN_SIZE :].to(torch.bfloat16)
        st_post = os.fstat(fd)
        _require(
            stat.S_ISREG(st_post.st_mode)
            and int(st_post.st_size) == slqw_info["bytes"]
            and (int(st_post.st_dev), int(st_post.st_ino)) == dev_ino,
            "SLQW file mutated during weight loading",
            HygieneError,
        )
        del rot_h163, nb_f32
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "slqw_info": slqw_info}
    finally:
        os.close(fd)


# ---------------------------------------------------------------------------
# Verified Parquet Readers, BOS Contract, & MCQ Task Preparation
# ---------------------------------------------------------------------------

def _verify_and_read_parquet(parquet_path: Path, expected_bytes: int, expected_sha256: str) -> list[dict[str, Any]]:
    import pyarrow.parquet as pq

    resolved = _resolve_hf_blob_regular(parquet_path)
    actual_bytes = int(resolved.stat().st_size)
    _require(actual_bytes == expected_bytes, f"Parquet byte mismatch for {parquet_path.name}: {actual_bytes} != {expected_bytes}")
    actual_sha = _file_sha256(resolved)
    _require(actual_sha == expected_sha256, f"Parquet sha256 mismatch for {parquet_path.name}")
    return pq.read_table(str(resolved)).to_pylist()


def _load_arc_subset(
    parquet_path: Path,
    *,
    expected_bytes: int,
    expected_sha256: str,
    sample_count: int,
    seed: int,
    suite: str,
    split: str,
) -> list[dict[str, Any]]:
    rows = _verify_and_read_parquet(parquet_path, expected_bytes, expected_sha256)
    _require(sample_count <= len(rows), f"ARC sample_count {sample_count} > {len(rows)}")
    indices = sorted(random.Random(seed).sample(range(len(rows)), sample_count))
    items: list[dict[str, Any]] = []
    for idx in indices:
        r = rows[idx]
        labels = list(r["choices"]["label"])
        texts = list(r["choices"]["text"])
        ak = str(r["answerKey"])
        _require(ak in labels, f"Missing answerKey {ak!r} in ARC labels {labels}")
        g_idx = labels.index(ak)
        items.append(
            {
                "item_id": f"{suite}_{split}_{idx}",
                "source_id": str(r["id"]) if "id" in r else f"{suite}_{split}_{idx}",
                "suite": suite,
                "family": suite,
                "split": split,
                "question": str(r["question"]),
                "options": [str(t) for t in texts],
                "gold_idx": int(g_idx),
            }
        )
    return items


def _load_wt2_sequences(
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
    for txt in non_empty:
        all_ids.extend(int(x) for x in tok.encode(txt + "\n", add_special_tokens=False))
        if len(all_ids) >= (num_seqs * 2) * seq_len:
            break
    chunks = [all_ids[i : i + seq_len - 1] for i in range(0, len(all_ids) - (seq_len - 1), seq_len - 1)]
    _require(len(chunks) >= num_seqs, f"Insufficient WT2 chunks: {len(chunks)} < {num_seqs}")
    picks = sorted(random.Random(seed).sample(range(len(chunks)), num_seqs))
    return [[QWEN2_BOS_TOKEN_ID, *chunks[i]] for i in picks]


def verify_tokenizer_bos_contract(tok: Any, expected_bos_id: int = QWEN2_BOS_TOKEN_ID) -> None:
    cfg_bos = getattr(tok, "bos_token_id", None)
    if cfg_bos is not None:
        _require(int(cfg_bos) == expected_bos_id, f"Tokenizer bos_token_id mismatch: {cfg_bos} != {expected_bos_id}", BosContractError)
    ids = encode_with_explicit_bos(tok, "Test prompt", bos_id=expected_bos_id)
    validate_bos_guard(ids, bos_id=expected_bos_id, label="preflight")


def validate_bos_guard(ids: Sequence[int], *, bos_id: int = QWEN2_BOS_TOKEN_ID, label: str = "seq") -> None:
    if len(ids) < 2 or int(ids[0]) != int(bos_id):
        raise BosContractError(f"BOS contract violated for {label}: head={ids[:2] if ids else []}")


def encode_with_explicit_bos(tok: Any, text: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> list[int]:
    ids = [int(t) for t in tok.encode(text, add_special_tokens=False)]
    if not ids or ids[0] != int(bos_id):
        ids = [int(bos_id), *ids]
    validate_bos_guard(ids, bos_id=bos_id, label="encode_with_explicit_bos")
    return ids


def encode_prompt_and_suffix(tok: Any, prompt: str, answer: str, *, bos_id: int = QWEN2_BOS_TOKEN_ID) -> tuple[list[int], list[int]]:
    p_ids = encode_with_explicit_bos(tok, prompt, bos_id=bos_id)
    full_ids = encode_with_explicit_bos(tok, f"{prompt} {answer}", bos_id=bos_id)
    if len(full_ids) > len(p_ids) and full_ids[: len(p_ids)] == p_ids:
        a_ids = full_ids[len(p_ids) :]
    else:
        a_ids = [int(t) for t in tok.encode(f" {answer}", add_special_tokens=False)]
        _require(len(a_ids) >= 1, "Empty answer tokenization")
    validate_bos_guard(p_ids, bos_id=bos_id, label="prompt")
    return p_ids, a_ids


def prepare_mcq_tasks(items: Sequence[dict[str, Any]], tok: Any) -> list[dict[str, Any]]:
    tasks: list[dict[str, Any]] = []
    for item in items:
        suite = str(item["suite"])
        opts = [str(o) for o in item["options"]]
        if suite == "s200_mcq":
            prompt = f"Question: {item['question']}\nA. {opts[0]}\nB. {opts[1]}\nC. {opts[2]}\nD. {opts[3]}\nAnswer:"
        else:
            prompt = f"Question: {item['question']}\nAnswer:"
        p_ids = encode_with_explicit_bos(tok, prompt)
        opt_a_ids: list[list[int]] = []
        opt_chars: list[int] = []
        for opt in opts:
            _, a_ids = encode_prompt_and_suffix(tok, prompt, opt)
            opt_a_ids.append(a_ids)
            opt_chars.append(max(len(opt), 1))
        tasks.append(
            {
                "item_id": str(item["item_id"]),
                "suite": suite,
                "family": str(item["family"]),
                "gold_idx": int(item["gold_idx"]),
                "p_ids": p_ids,
                "opt_a_ids": opt_a_ids,
                "opt_chars": opt_chars,
            }
        )
    return tasks


# ---------------------------------------------------------------------------
# Qwen2 Forward, S210 LoopQuant (L12-15), Readout Basis, & Prompt-KV Hoist
# ---------------------------------------------------------------------------

def rms_norm_exact(x: Any, weight: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    v = xf.pow(2).mean(-1, keepdim=True)
    y = xf * torch.rsqrt(v + eps)
    return (y * weight.float()).to(x.dtype)


def rms_unit_norm_f32(x_f: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    return x_f * torch.rsqrt(x_f.pow(2).mean(-1, keepdim=True) + eps)


def apply_rope_qwen2(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    half = int(x.shape[-1]) // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    return (x.float() * cos.float() + rot.float() * sin.float()).to(x.dtype)


def build_qwen2_rope_inv_freq(head_dim: int = QWEN2_HEAD_DIM, theta: float = QWEN2_ROPE_THETA) -> Any:
    import torch

    idx = torch.arange(0, head_dim, 2, dtype=torch.float32)
    return 1.0 / (float(theta) ** (idx / float(head_dim)))


def _rope_cos_sin(seq_len: int, inv_freq: Any, batch_sz: int) -> tuple[Any, Any]:
    import torch

    pos = torch.arange(seq_len, device=inv_freq.device, dtype=torch.float32)
    freqs = torch.outer(pos, inv_freq.float())
    emb = torch.cat((freqs, freqs), dim=-1)
    cos = emb.cos().unsqueeze(0).expand(batch_sz, -1, -1)
    sin = emb.sin().unsqueeze(0).expand(batch_sz, -1, -1)
    return cos, sin


def _make_causal_pad_mask(key_valid: Any, q_len: int, past_len: int = 0) -> Any:
    import torch

    total_k = int(key_valid.shape[1])
    dev = key_valid.device
    q_pos = torch.arange(q_len, device=dev, dtype=torch.long).unsqueeze(1) + int(past_len)
    k_pos = torch.arange(total_k, device=dev, dtype=torch.long).unsqueeze(0)
    causal = k_pos <= q_pos
    mask = causal.unsqueeze(0) & key_valid.unsqueeze(1)
    row_empty = ~mask.any(dim=-1, keepdim=True)
    if bool(row_empty.any().item()):
        mask = mask.clone()
        mask[:, :, 0:1] = mask[:, :, 0:1] | row_empty
    return mask.unsqueeze(1)


def apply_lctc_f32(delta_f: Any, h_in_f: Any, entry: dict[str, Any] | None) -> Any:
    """Apply static FP16-stored S210 LCTC gain/bias + optional reduced-rank transport."""
    if entry is None:
        return delta_f
    out = delta_f * entry["g"].float() + entry["b"].float()
    b_mat = entry.get("B")
    a_mat = entry.get("A")
    if b_mat is not None and a_mat is not None:
        h_u = rms_unit_norm_f32(h_in_f)
        out = out + (h_u @ b_mat.float()) @ a_mat.float().T
    return out


def _apply_lora_xs_f32(x: Any, spec: dict[str, Any], r_mat: Any) -> Any:
    """Compute alpha * ((x @ V) @ R^T) @ U^T returning exact FP32 residual delta."""
    import torch

    z = torch.matmul(x, spec["V_bf16"]).float()
    zr = float(spec["alpha"]) * torch.matmul(z, r_mat.t())
    return torch.matmul(zr, spec["U_f32"].t())


def _eval_lm_head_logits(
    h_norm: Any,
    w_emb: Any,
    head_spec: dict[str, Any] | None,
    head_rmat: Any | None,
) -> Any:
    """Evaluate lm_head logits in FP32 with optional factored low-rank readout adapter."""
    import torch
    import torch.nn.functional as f_nn

    lg = f_nn.linear(h_norm, w_emb).float()
    if head_spec is not None and head_rmat is not None:
        z = torch.matmul(h_norm.float(), head_spec["V_f32"])
        zr = float(head_spec["alpha"]) * torch.matmul(z, head_rmat.t())
        lg = lg + torch.matmul(zr, head_spec["W_U_f32"].t())
    return lg


def eval_qwen2_layer_fast(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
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
    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    h_mid = h_in.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    down_in = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"])) * f_nn.linear(h_mlp, lw["up_proj"])
    return (h_mid + f_nn.linear(down_in, lw["down_proj"]).float()).to(h_in.dtype)


def eval_qwen2_layer_with_inputs(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any]]:
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))
    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    h_mid = h_in.float() + f_nn.linear(attn_flat, lw["o_proj"]).float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    g_out = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"]).float())
    u_out = f_nn.linear(h_mlp, lw["up_proj"]).float()
    down_in = (g_out * u_out).to(h_in.dtype)
    out = (h_mid + f_nn.linear(down_in, lw["down_proj"]).float()).to(h_in.dtype)
    return out, {"qkv": h_norm, "o": attn_flat, "gateup": h_mlp, "down": down_in}


def eval_qwen2_layer_lora(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    attn_mask: Any | None = None,
    past_kv: tuple[Any, Any] | None = None,
    return_kv: bool = False,
    lora_specs: dict[str, dict[str, Any]] | None = None,
    lora_rmats: dict[str, Any] | None = None,
) -> tuple[Any, tuple[Any, Any] | None]:
    """Cache-free or KV-extended Qwen2 layer with exact FP32 residual LoRA-XS deltas."""
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))

    kv_out = (k, v) if return_kv else None
    if past_kv is not None:
        k_use = torch.cat((past_kv[0], k), dim=2)
        v_use = torch.cat((past_kv[1], v), dim=2)
    else:
        k_use, v_use = k, v

    if attn_mask is None:
        ctx = f_nn.scaled_dot_product_attention(q, k_use, v_use, attn_mask=None, is_causal=True, enable_gqa=True)
    else:
        if num_attn_heads != num_kv_heads:
            rep = num_attn_heads // num_kv_heads
            k_g = k_use.repeat_interleave(rep, dim=1)
            v_g = v_use.repeat_interleave(rep, dim=1)
        else:
            k_g, v_g = k_use, v_use
        ctx = f_nn.scaled_dot_product_attention(q, k_g, v_g, attn_mask=attn_mask, is_causal=False)

    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    o_out = f_nn.linear(attn_flat, lw["o_proj"]).float()
    if lora_specs is not None and lora_rmats is not None and "o_proj" in lora_rmats:
        o_out = o_out + _apply_lora_xs_f32(attn_flat, lora_specs["o_proj"], lora_rmats["o_proj"])
    h_mid = h_in.float() + o_out
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    down_in = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"])) * f_nn.linear(h_mlp, lw["up_proj"])
    d_out = f_nn.linear(down_in, lw["down_proj"]).float()
    if lora_specs is not None and lora_rmats is not None and "down_proj" in lora_rmats:
        d_out = d_out + _apply_lora_xs_f32(down_in, lora_specs["down_proj"], lora_rmats["down_proj"])
    return (h_mid + d_out).to(h_in.dtype), kv_out


def _eval_qwen2_layer_capture(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any]]:
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"]).view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"]).view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    q = apply_rope_qwen2(q, cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k, cos.unsqueeze(1), sin.unsqueeze(1))
    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    o_out = f_nn.linear(attn_flat, lw["o_proj"])
    h_mid = h_in.float() + o_out.float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    down_in = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"])) * f_nn.linear(h_mlp, lw["up_proj"])
    d_out = f_nn.linear(down_in, lw["down_proj"])
    out = (h_mid + d_out.float()).to(h_in.dtype)
    return out, {
        "o_in": attn_flat,
        "o_out": o_out,
        "down_in": down_in,
        "down_out": d_out,
    }


def eval_layer_range(
    h_in: Any,
    layers: Sequence[dict[str, Any]],
    start_l: int,
    end_l: int,
    cos: Any,
    sin: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    loop_band: set[int] | None = None,
    eta_1: float = 1.0,
    eta_2: float = 0.0,
    lora_specs_by_layer: dict[int, dict[str, dict[str, Any]]] | None = None,
    lora_rmats_by_layer: dict[int, dict[str, Any]] | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    """Run layers [start_l .. end_l) with optional LoopQuant overrides, LCTC, K=2 loop, and LoRA-XS."""
    h = h_in
    lband = loop_band or set()
    for l_idx in range(start_l, end_l):
        lw = mid_overrides[l_idx] if (mid_overrides is not None and l_idx in mid_overrides) else layers[l_idx]
        l_spec = lora_specs_by_layer.get(l_idx) if lora_specs_by_layer is not None else None
        l_rmat = lora_rmats_by_layer.get(l_idx) if lora_rmats_by_layer is not None else None
        lctc_l = lctc.get(l_idx) if lctc is not None else None
        out1, _ = eval_qwen2_layer_lora(
            h, lw, cos, sin,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            lora_specs=l_spec, lora_rmats=l_rmat,
        )
        if l_idx in lband:
            d1 = apply_lctc_f32(out1.float() - h.float(), h.float(), lctc_l.get(1) if lctc_l else None)
            h1 = h.float() + float(eta_1) * d1
            out2, _ = eval_qwen2_layer_lora(
                h1.to(h.dtype), lw, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                lora_specs=l_spec, lora_rmats=l_rmat,
            )
            d2 = apply_lctc_f32(out2.float() - h1, h1, lctc_l.get(2) if lctc_l else None)
            h = (h1 + float(eta_2) * d2).to(h.dtype)
        elif lctc_l is not None and lctc_l.get(1) is not None:
            d1 = apply_lctc_f32(out1.float() - h.float(), h.float(), lctc_l.get(1))
            h = (h.float() + d1).to(h.dtype)
        else:
            h = out1
    return h


# ---------------------------------------------------------------------------
# S210 LoopQuant Calibration (CLDC + Multi-Step Hessian GPTQ U1_G32 + LCTC)
# ---------------------------------------------------------------------------

def compute_sqnr_db_fp64(ref_t: Any, quant_t: Any) -> float:
    import torch

    r = ref_t.detach().to(device="cpu", dtype=torch.float64)
    q = quant_t.detach().to(device="cpu", dtype=torch.float64)
    sig = float(torch.sum(r * r).item())
    err = float(torch.sum((r - q) ** 2).item())
    if err <= 1e-30:
        return 120.0
    return float(10.0 * math.log10(max(sig, 1e-30) / err))


def capture_bf16_cal_trajectories(
    bf16_prefix: dict[str, Any],
    cal_seqs: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    eta_cal: float,
    batch_seqs: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> dict[str, Any]:
    """Capture BF16 layer outputs across middle_band on cal sequences for S210 LoopQuant LCTC."""
    import torch

    mid_band = [int(x) for x in prereg["loop_config"]["middle_band"]]
    first_mid = min(mid_band)
    w_emb = bf16_prefix["w_emb"]
    inv_freq = bf16_prefix["inv_freq"]
    layers = bf16_prefix["layers"]
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    k1_out: dict[int, list[Any]] = {l_idx: [] for l_idx in mid_band}
    k2_out: dict[int, list[Any]] = {l_idx: [] for l_idx in mid_band}
    tot_tokens = 0

    with torch.inference_mode():
        for b0 in range(0, len(cal_seqs), batch_seqs):
            b_seqs = cal_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            max_len = max(len(s) for s in b_seqs)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            for ri, seq in enumerate(b_seqs):
                in_mat[ri, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                tot_tokens += len(seq)
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k1 = h_pre
            h_k2 = h_pre
            for l_idx in mid_band:
                h_k1 = eval_layer_range(
                    h_k1, layers, l_idx, l_idx + 1, cos, sin, loop_band=set(),
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                k1_out[l_idx].append(h_k1.detach().to(torch.float16).cpu())
                h_k2 = eval_layer_range(
                    h_k2, layers, l_idx, l_idx + 1, cos, sin,
                    loop_band={l_idx}, eta_1=eta_cal, eta_2=eta_cal,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                k2_out[l_idx].append(h_k2.detach().to(torch.float16).cpu())
            del in_mat, cos, sin, h_pre, h_k1, h_k2

    return {"k1_out": k1_out, "k2_out": k2_out, "tokens_processed": tot_tokens}


def _prepare_gptq_h_inv(
    h_raw: Any,
    d_cldc: Any,
    rot_h163: Any,
    *,
    damp_frac: float = 0.01,
) -> tuple[Any, Any, float]:
    import torch

    in_f = int(h_raw.shape[0])
    dev = h_raw.device
    d_f = d_cldc.to(device=dev, dtype=torch.float32)
    d_inv = 1.0 / d_f
    h_scaled = h_raw.to(device=dev, dtype=torch.float32) * d_inv.unsqueeze(1) * d_inv.unsqueeze(0)
    rot_w = rot_h163.to(device=dev, dtype=torch.float32)
    h_rot = rotate_symmetric_hessian(h_scaled, rot_w)
    del h_scaled

    diag = torch.diag(h_rot)
    dead = (~torch.isfinite(diag)) | (diag <= 0.0)
    if bool(dead.any().item()):
        h_rot = h_rot.clone()
        h_rot[dead, :] = 0.0
        h_rot[:, dead] = 0.0
        h_rot[dead, dead] = 1.0

    diag_clean = torch.diag(h_rot).clone()
    mean_diag = float(diag_clean.mean().item())
    if not math.isfinite(mean_diag) or mean_diag <= 1e-12:
        mean_diag = 1.0

    eye_idx = torch.arange(in_f, device=dev)
    h_inv_u = None
    used_damp = float(damp_frac)
    for df in (damp_frac, 0.02, 0.05, 0.1, 0.25, 0.5):
        h_try = h_rot.clone()
        h_try[eye_idx, eye_idx] += float(df) * mean_diag
        try:
            l_chol = torch.linalg.cholesky(h_try)
            h_inv = torch.cholesky_inverse(l_chol)
            del l_chol, h_try
            h_inv = 0.5 * (h_inv + h_inv.T)
            h_inv_u = torch.linalg.cholesky(h_inv, upper=True).contiguous()
            del h_inv
            used_damp = float(df)
            break
        except RuntimeError:
            del h_try
            continue
    if h_inv_u is None:
        h_inv_diag = torch.rsqrt(diag_clean.clamp(min=1e-6) + 0.5 * mean_diag)
        h_inv_u = torch.diag(h_inv_diag).contiguous()
        used_damp = 1.0

    h_diag_f32 = diag_clean.clamp(min=1e-8)
    del h_rot, diag_clean
    return h_inv_u, h_diag_f32, used_damp


def _gptq_quantize_single_linear_u1_g32(
    w_bf16: Any,
    h_raw: Any,
    d_cldc: Any,
    rot_h163: Any,
    *,
    group_size: int = 32,
    block_size: int = 128,
    damp_frac: float = 0.01,
    clip_grid: Sequence[float] = (0.8, 0.85, 0.9, 0.95, 1.0),
    precomputed_h: tuple[Any, Any, float] | None = None,
) -> tuple[Any, dict[str, Any]]:
    import torch

    out_f, in_f = int(w_bf16.shape[0]), int(w_bf16.shape[1])
    _require(in_f % group_size == 0 and block_size % group_size == 0, "Bad GPTQ group/block geometry")
    dev = w_bf16.device

    owned_h = precomputed_h is None
    if precomputed_h is None:
        h_inv_u, h_diag_f32, used_damp = _prepare_gptq_h_inv(h_raw, d_cldc, rot_h163, damp_frac=damp_frac)
    else:
        h_inv_u, h_diag_f32, used_damp = precomputed_h

    w_scaled = w_bf16.to(torch.float32) * d_cldc.to(device=dev, dtype=torch.float32).unsqueeze(0)
    w_work = rotate_last_dim(w_scaled, rot_h163.to(device=dev, dtype=torch.float32)).clone()
    del w_scaled

    n_groups = in_f // group_size
    q_int8 = torch.empty((out_f, in_f), device=dev, dtype=torch.int8)
    scales_f16 = torch.empty((out_f, n_groups), device=dev, dtype=torch.float16)

    for b0 in range(0, in_f, block_size):
        b1 = min(in_f, b0 + block_size)
        blk_len = b1 - b0
        w_blk = w_work[:, b0:b1].clone()
        err_blk = torch.zeros_like(w_blk)
        h_blk = h_inv_u[b0:b1, b0:b1]
        inv_diag_blk = 1.0 / torch.diag(h_blk).clamp(min=1e-7)

        for g0 in range(b0, b1, group_size):
            g1 = g0 + group_size
            g_idx = g0 // group_size
            w_grp = w_blk[:, g0 - b0 : g1 - b0]
            h_wg = h_diag_f32[g0:g1].unsqueeze(0)
            amax = w_grp.abs().amax(dim=-1, keepdim=True)

            best_s = (amax / 7.0).clamp(min=1e-7).to(torch.float16)
            best_err = torch.full((out_f,), float("inf"), device=dev, dtype=torch.float32)
            for cr in clip_grid:
                s_cand_f16 = (amax * float(cr) / 7.0).clamp(min=1e-7).to(torch.float16)
                s_cand = s_cand_f16.to(torch.float32).clamp(min=1e-7)
                q_cand = torch.clamp(torch.round(w_grp / s_cand), -8.0, 7.0)
                diff = q_cand * s_cand - w_grp
                err_row = (diff * diff * h_wg).sum(dim=-1)
                better = err_row < best_err
                best_err = torch.where(better, err_row, best_err)
                best_s = torch.where(better.unsqueeze(-1), s_cand_f16, best_s)

            scales_f16[:, g_idx] = best_s.squeeze(-1)
            s_f32 = best_s.to(torch.float32).clamp(min=1e-7).squeeze(-1)
            inv_s_f32 = 1.0 / s_f32

            for j in range(g0, g1):
                jb = j - b0
                wj = w_blk[:, jb]
                qj = torch.clamp(torch.round(wj * inv_s_f32), -8.0, 7.0)
                q_int8[:, j] = qj.to(torch.int8)
                ej = (wj - qj * s_f32) * inv_diag_blk[jb]
                err_blk[:, jb] = ej
                if jb + 1 < blk_len:
                    w_blk[:, jb + 1 :].addr_(ej, h_blk[jb, jb + 1 :], alpha=-1.0)

        if b1 < in_f:
            w_work[:, b1:].addmm_(err_blk, h_inv_u[b0:b1, b1:], beta=1.0, alpha=-1.0)
        del w_blk, err_blk, inv_diag_blk

    del w_work
    if owned_h:
        del h_inv_u, h_diag_f32
    q_min = int(q_int8.min().item())
    q_max = int(q_int8.max().item())
    _require(q_min >= -8 and q_max <= 7, f"U1_G32 range violated: [{q_min}, {q_max}]")
    _require(scales_f16.dtype == torch.float16, "U1_G32 scale must be strict FP16")

    w_deq_rot = (q_int8.to(torch.float32).reshape(out_f, n_groups, group_size) * scales_f16.to(torch.float32).unsqueeze(-1)).reshape(out_f, in_f)
    w_deq = (unrotate_last_dim(w_deq_rot, rot_h163.to(device=dev, dtype=torch.float32)) / d_cldc.to(device=dev, dtype=torch.float32).unsqueeze(0)).to(torch.bfloat16)
    del q_int8, scales_f16, w_deq_rot

    return w_deq, {
        "u4_bits": 4,
        "group_size": group_size,
        "used_damp": used_damp,
        "cldc_fp16_bytes": in_f * 2,
    }


def _functional_mse_from_hessian(w_hat: Any, w_ref: Any, h_raw: Any) -> float:
    import torch

    diff = w_hat.to(torch.float32) - w_ref.to(torch.float32)
    val = float(torch.sum((diff @ h_raw.to(torch.float32)) * diff).item())
    return _require_finite(val, "functional_mse")


def _build_cldc_scale(h_raw: Any, gamma: float, clamp_min: float, clamp_max: float) -> Any:
    import torch

    dev = h_raw.device
    in_f = int(h_raw.shape[0])
    if gamma == 0.0:
        return torch.ones((in_f,), device=dev, dtype=torch.float32)
    a_rms = torch.sqrt(torch.diag(h_raw).to(torch.float32).clamp(min=1e-12))
    gmean = torch.exp(torch.log(a_rms.clamp(min=1e-8)).mean()).clamp(min=1e-8)
    raw_d = torch.pow((a_rms / gmean).clamp(min=1e-6), float(gamma))
    d_clamped = raw_d.clamp(min=float(clamp_min), max=float(clamp_max))
    return d_clamped.to(torch.float16).to(torch.float32)


def _precompute_z_eigh(h_in_tensor: Any, dev: Any) -> tuple[Any, Any, Any, float]:
    import torch

    hf = h_in_tensor.to(device=dev, dtype=torch.float32)
    z = rms_unit_norm_f32(hf)
    n_tok = max(int(z.shape[0]), 1)
    czz = (z.T @ z) / float(n_tok)
    czz = 0.5 * (czz + czz.T)
    z_diag = max(float(torch.diag(czz).mean().item()), 1e-6)
    eig_cpu, q_cpu = torch.linalg.eigh(czz.to(device="cpu", dtype=torch.float64))
    eig_gpu = eig_cpu.clamp(min=0.0).to(device=dev, dtype=torch.float32)
    q_gpu = q_cpu.to(device=dev, dtype=torch.float32)
    del hf, czz, eig_cpu, q_cpu
    return z, eig_gpu, q_gpu, z_diag


def _top_r_svd_f32(w_r: Any, r_max: int) -> tuple[Any, Any, Any]:
    import torch

    r_eff = min(int(r_max), int(w_r.shape[0]), int(w_r.shape[1]))
    gram = w_r.T @ w_r
    gram = 0.5 * (gram + gram.T)
    evals, evecs = torch.linalg.eigh(gram)
    s_top = torch.sqrt(evals[-r_eff:].flip(0).clamp(min=0.0))
    v_top = evecs[:, -r_eff:].flip(1)
    u_top = (w_r @ v_top) / s_top.clamp(min=1e-8).unsqueeze(0)
    del gram, evals, evecs
    return u_top, s_top, v_top


def _fit_lctc_candidate(
    delta_fit: Any,
    h_in_fit: Any,
    target_fit: Any,
    *,
    ridge_lambda: float,
    rank: int,
    gain_min: float,
    gain_max: float,
    dev: Any,
    z_cache: tuple[Any, Any, Any, float] | None = None,
) -> dict[str, Any]:
    import torch

    df = delta_fit.to(device=dev, dtype=torch.float32)
    tf = target_fit.to(device=dev, dtype=torch.float32)
    n_tok = int(df.shape[0])

    e = tf - df
    dc = df - df.mean(dim=0)
    ec = e - e.mean(dim=0)
    d_var = (dc * dc).mean(dim=0)
    d_var_scale = float(d_var.mean().item())
    lam_g = float(ridge_lambda) * max(d_var_scale, 1e-6)
    g = (1.0 + (dc * ec).mean(dim=0) / (d_var + lam_g)).clamp(float(gain_min), float(gain_max))
    b = (e - (g - 1.0) * df).mean(dim=0) / (1.0 + 0.1 * float(ridge_lambda))

    g_f16 = g.to(torch.float16)
    b_f16 = b.to(torch.float16)

    a_f16 = None
    b_mat_f16 = None
    if rank > 0 and n_tok >= 8:
        res = tf - (df * g_f16.float() + b_f16.float())
        if z_cache is None:
            z, eig_z, q_z, z_diag = _precompute_z_eigh(h_in_fit, dev)
            owned_z = True
        else:
            z, eig_z, q_z, z_diag = z_cache
            owned_z = False
        czr = (z.T @ res) / float(n_tok)
        w_r = q_z @ ((q_z.T @ czr) / (eig_z + float(ridge_lambda) * z_diag).unsqueeze(1))
        u_top, s_top, v_top = _top_r_svd_f32(w_r, int(rank))
        sq = torch.sqrt(s_top.clamp(min=0.0))
        b_mat_f16 = (u_top * sq.unsqueeze(0)).to(torch.float16)
        a_f16 = (v_top * sq.unsqueeze(0)).to(torch.float16)
        del res, czr, w_r, u_top, s_top, v_top, sq
        if owned_z:
            del z, eig_z, q_z

    return {"g": g_f16, "b": b_f16, "B": b_mat_f16, "A": a_f16}


def _lctc_entry_bytes(entry: dict[str, Any] | None) -> int:
    if entry is None:
        return 0
    nb = int(entry["g"].numel() * 2 + entry["b"].numel() * 2)
    if entry.get("B") is not None and entry.get("A") is not None:
        nb += int(entry["B"].numel() * 2 + entry["A"].numel() * 2)
    return nb


def _select_and_fit_lctc(
    delta_all: Any,
    h_in_all: Any,
    target_local_all: Any,
    target_traj_all: Any,
    h_bf16_all: Any,
    fit_mask: Any,
    val_mask: Any,
    *,
    step_scale: float,
    lq_cfg: dict[str, Any],
    dev: Any,
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    import torch

    g_min = float(lq_cfg["lctc_gain_min"])
    g_max = float(lq_cfg["lctc_gain_max"])

    df_val = delta_all[val_mask].to(device=dev, dtype=torch.float32)
    hf_val = h_in_all[val_mask].to(device=dev, dtype=torch.float32)
    bf_val = h_bf16_all[val_mask].to(device=dev, dtype=torch.float32)

    base_pred = hf_val + float(step_scale) * df_val
    base_mse = float(torch.mean((base_pred - bf_val) ** 2).item())
    best_val_mse = base_mse
    best_spec: dict[str, Any] | None = None

    df_fit = delta_all[fit_mask].to(device=dev, dtype=torch.float32)
    hf_fit = h_in_all[fit_mask]
    n_fit = int(df_fit.shape[0])
    rank_grid = sorted(int(r) for r in lq_cfg["lctc_rank_grid"])
    r_max = max(rank_grid)

    z_fit, eig_z, q_z, z_diag = _precompute_z_eigh(hf_fit, dev)
    dc_fit = df_fit - df_fit.mean(dim=0)
    d_var = (dc_fit * dc_fit).mean(dim=0)
    d_var_scale = max(float(d_var.mean().item()), 1e-6)
    h_val_u = rms_unit_norm_f32(hf_val)

    for tmode in lq_cfg["lctc_target_modes"]:
        t_all = target_local_all if tmode == "local_bf16" else target_traj_all
        tf_fit = t_all[fit_mask].to(device=dev, dtype=torch.float32)
        e_fit = tf_fit - df_fit
        ec_fit = e_fit - e_fit.mean(dim=0)
        cov_de = (dc_fit * ec_fit).mean(dim=0)

        for lam in lq_cfg["lctc_ridge_grid"]:
            lam_f = float(lam)
            g = (1.0 + cov_de / (d_var + lam_f * d_var_scale)).clamp(g_min, g_max)
            b = (e_fit - (g - 1.0) * df_fit).mean(dim=0) / (1.0 + 0.1 * lam_f)
            g_f16 = g.to(torch.float16)
            b_f16 = b.to(torch.float16)

            u_top = s_top = v_top = None
            if r_max > 0 and n_fit >= 8:
                res = tf_fit - (df_fit * g_f16.float() + b_f16.float())
                czr = (z_fit.T @ res) / float(n_fit)
                w_r = q_z @ ((q_z.T @ czr) / (eig_z + lam_f * z_diag).unsqueeze(1))
                u_top, s_top, v_top = _top_r_svd_f32(w_r, r_max)
                del res, czr, w_r

            base_d_val = df_val * g_f16.float() + b_f16.float()
            for r_lq in rank_grid:
                if r_lq == 0 or u_top is None or s_top is None or v_top is None:
                    pred_d = base_d_val
                else:
                    r_eff = min(r_lq, int(s_top.shape[0]))
                    sq = torch.sqrt(s_top[:r_eff].clamp(min=0.0))
                    bm = (u_top[:, :r_eff] * sq.unsqueeze(0)).to(torch.float16)
                    am = (v_top[:, :r_eff] * sq.unsqueeze(0)).to(torch.float16)
                    pred_d = base_d_val + (h_val_u @ bm.float()) @ am.float().T
                    del sq, bm, am
                pred_h = hf_val + float(step_scale) * pred_d
                val_mse = float(torch.mean((pred_h - bf_val) ** 2).item())
                if math.isfinite(val_mse) and val_mse < best_val_mse * (1.0 - 1e-4):
                    best_val_mse = val_mse
                    best_spec = {"active": True, "target_mode": str(tmode), "rank": int(r_lq), "ridge_lambda": lam_f}
                del pred_h
            del base_d_val, g, b, g_f16, b_f16
            if u_top is not None:
                del u_top, s_top, v_top
        del tf_fit, e_fit, ec_fit, cov_de

    del df_val, hf_val, bf_val, base_pred, df_fit, z_fit, eig_z, q_z, dc_fit, d_var, h_val_u
    if best_spec is None:
        return None, {
            "active": False, "rank": 0, "ridge_lambda": 0.0,
            "target_mode": "identity_worse_mask", "bytes": 0,
            "base_val_mse": base_mse, "best_val_mse": base_mse,
        }

    t_full = target_local_all if best_spec["target_mode"] == "local_bf16" else target_traj_all
    final_entry = _fit_lctc_candidate(
        delta_all, h_in_all, t_full,
        ridge_lambda=float(best_spec["ridge_lambda"]),
        rank=int(best_spec["rank"]),
        gain_min=g_min, gain_max=g_max, dev=dev,
    )
    info = {
        **best_spec,
        "bytes": _lctc_entry_bytes(final_entry),
        "base_val_mse": base_mse,
        "best_val_mse": best_val_mse,
        "val_mse_reduction_frac": (base_mse - best_val_mse) / max(base_mse, 1e-12),
    }
    return final_entry, info


def calibrate_loopquant_l12_15(
    slqw_weights: dict[str, Any],
    bf16_mid_layers_cpu: dict[int, dict[str, Any]],
    cal_seqs: Sequence[list[int]],
    bf16_cal_refs: dict[str, Any],
    prereg: dict[str, Any],
    dev: Any,
    *,
    eta_cal: float = 0.5,
    batch_seqs: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> dict[str, Any]:
    """Calibrate exact S210 LoopQuant (CLDC + joint k=1,2 GPTQ U1_G32 + LCTC) on middle_band strictly on cal."""
    import torch
    import torch.nn.functional as f_nn

    lq_cfg = prereg["loopquant_config"]
    mid_band = [int(x) for x in prereg["loop_config"]["middle_band"]]
    first_mid = min(mid_band)
    last_mid = max(mid_band)
    val_mod = int(lq_cfg["cal_val_mod"])
    rot_h163 = _rot_matrix_torch(dev, torch.float32)

    w_emb = slqw_weights["w_emb"]
    inv_freq = slqw_weights["inv_freq"]
    layers = slqw_weights["layers"]
    hidden_size = int(w_emb.shape[1])
    interm_size = int(layers[first_mid]["down_proj"].shape[1])
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)
    group_sz = min(int(lq_cfg["gptq_group_size"]), hidden_size, interm_size)
    blk_sz = min(int(lq_cfg["gptq_block_size"]), hidden_size, interm_size)
    if blk_sz % group_sz != 0:
        blk_sz = group_sz

    seq_batches: list[dict[str, Any]] = []
    tot_tokens = 0
    with torch.inference_mode():
        for b0 in range(0, len(cal_seqs), batch_seqs):
            b_seqs = cal_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            max_len = max(len(s) for s in b_seqs)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            valid_mask = torch.zeros((bsz, max_len), dtype=torch.bool)
            val_seq_mask = torch.zeros((bsz, max_len), dtype=torch.bool)
            for ri, seq in enumerate(b_seqs):
                in_mat[ri, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                valid_mask[ri, : len(seq)] = True
                tot_tokens += len(seq)
                if ((b0 + ri) % val_mod) == 0:
                    val_seq_mask[ri, : len(seq)] = True
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            seq_batches.append(
                {
                    "h_k1": h.detach().cpu(),
                    "h_k2": h.detach().cpu(),
                    "h_base_k2": h.detach().cpu(),
                    "valid_mask": valid_mask,
                    "val_mask_flat": val_seq_mask[valid_mask],
                    "seq_len": max_len,
                    "bsz": bsz,
                }
            )
            del in_mat, h, cos, sin

    lq_mid_layers: dict[int, dict[str, Any]] = {}
    lq_lctc: dict[int, dict[int, Any]] = {}
    diag_layers: dict[str, Any] = {}
    total_cldc_bytes = 0
    total_lctc_bytes = 0
    mse_cuts_all: list[float] = []
    group_dims = {"qkv": hidden_size, "o": hidden_size, "gateup": hidden_size, "down": interm_size}

    with torch.inference_mode():
        for l_idx in mid_band:
            bf_lw_gpu = {k: v.to(dev) for k, v in bf16_mid_layers_cpu[l_idx].items()}
            sq_lw = layers[l_idx]

            # 1) Joint k=1,2 activation Hessians H_raw on cal trajectories
            h_acc = {g: torch.zeros((d, d), device=dev, dtype=torch.float32) for g, d in group_dims.items()}
            n_tok_k1 = 0
            n_tok_k2 = 0
            w2_weight = float(lq_cfg["gptq_step2_weight"])
            for sb in seq_batches:
                vm = sb["valid_mask"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                h0 = sb["h_k2"].to(dev)
                out1, acts1 = eval_qwen2_layer_with_inputs(
                    h0, bf_lw_gpu, cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                nt1 = int(vm.sum().item())
                n_tok_k1 += nt1
                for g, act in acts1.items():
                    x = act[vm].to(torch.float32)
                    h_acc[g] += x.T @ x
                    del x
                h1 = ((1.0 - float(eta_cal)) * h0.float() + float(eta_cal) * out1.float()).to(h0.dtype)
                _, acts2 = eval_qwen2_layer_with_inputs(
                    h1, bf_lw_gpu, cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                n_tok_k2 += nt1
                for g, act in acts2.items():
                    x = act[vm].to(torch.float32)
                    h_acc[g] += w2_weight * (x.T @ x)
                    del x
                del h0, out1, h1, acts1, acts2, cos, sin, vm

            denom = float(max(n_tok_k1, 1)) + w2_weight * float(max(n_tok_k2, 1))
            for g in h_acc:
                h_acc[g] = 0.5 * (h_acc[g] + h_acc[g].T) / denom

            # 2) Quantize all 7 linears of layer l_idx into exact U1_G32 via CLDC + GPTQ
            lq_lw: dict[str, Any] = {
                k: sq_lw[k].clone() for k in ("in_nw", "pa_nw", "q_bias", "k_bias", "v_bias")
            }
            lin_stats: dict[str, Any] = {}
            grp_order = (
                ("qkv", ("q_proj", "k_proj", "v_proj")),
                ("o", ("o_proj",)),
                ("gateup", ("gate_proj", "up_proj")),
                ("down", ("down_proj",)),
            )
            for grp, grp_linears in grp_order:
                h_raw = h_acc[grp]
                gamma_list = [float(gm) for gm in lq_cfg["cldc_gamma_grid"]]
                best_for_lin: dict[str, dict[str, Any]] = {}
                for lname in grp_linears:
                    w_ref = bf_lw_gpu[lname]
                    w_base = sq_lw[lname]
                    best_for_lin[lname] = {
                        "base_mse": _functional_mse_from_hessian(w_base, w_ref, h_raw),
                        "best_mse": float("inf"),
                        "best_w": None,
                        "best_gamma": 0.0,
                        "best_meta": {},
                    }
                for gamma in gamma_list:
                    d_cand = _build_cldc_scale(
                        h_raw, gamma, float(lq_cfg["cldc_clamp_min"]), float(lq_cfg["cldc_clamp_max"]),
                    )
                    pre_h = _prepare_gptq_h_inv(h_raw, d_cand, rot_h163, damp_frac=float(lq_cfg["gptq_damp_frac"]))
                    for lname in grp_linears:
                        w_ref = bf_lw_gpu[lname]
                        w_cand, meta_c = _gptq_quantize_single_linear_u1_g32(
                            w_ref, h_raw, d_cand, rot_h163,
                            group_size=group_sz, block_size=blk_sz,
                            damp_frac=float(lq_cfg["gptq_damp_frac"]),
                            clip_grid=lq_cfg["gptq_clip_grid"],
                            precomputed_h=pre_h,
                        )
                        cand_mse = _functional_mse_from_hessian(w_cand, w_ref, h_raw)
                        rec_l = best_for_lin[lname]
                        if cand_mse < rec_l["best_mse"]:
                            rec_l["best_mse"] = cand_mse
                            rec_l["best_w"] = w_cand
                            rec_l["best_gamma"] = gamma
                            rec_l["best_meta"] = meta_c
                        else:
                            del w_cand
                    del pre_h, d_cand

                for lname in grp_linears:
                    rec_l = best_for_lin[lname]
                    best_w = rec_l["best_w"]
                    _require(best_w is not None, f"GPTQ failed for L{l_idx}.{lname}")
                    lq_lw[lname] = best_w
                    total_cldc_bytes += int(rec_l["best_meta"]["cldc_fp16_bytes"])
                    base_mse = float(rec_l["base_mse"])
                    best_mse = float(rec_l["best_mse"])
                    cut_pct = round(100.0 * (base_mse - best_mse) / max(base_mse, 1e-12), 2)
                    mse_cuts_all.append(cut_pct)
                    lin_stats[lname] = {
                        "selected_gamma": float(rec_l["best_gamma"]),
                        "base_sqnr_db": round(compute_sqnr_db_fp64(bf_lw_gpu[lname], sq_lw[lname]), 3),
                        "lq_sqnr_db": round(compute_sqnr_db_fp64(bf_lw_gpu[lname], best_w), 3),
                        "func_mse_cut_pct": cut_pct,
                    }
                del best_for_lin

            del h_acc
            gc.collect()
            if dev.type == "cuda":
                torch.cuda.empty_cache()

            # 3) Fit LCTC step k=1 and step k=2 strictly on cal
            d1_list, h1_in_list, loc1_list, trj1_list, bf1_list, val_m_list = [], [], [], [], [], []
            for bi, sb in enumerate(seq_batches):
                vm = sb["valid_mask"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                h0 = sb["h_k1"].to(dev)
                out_lq = eval_qwen2_layer_fast(h0, lq_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                out_bf_loc = eval_qwen2_layer_fast(h0, bf_lw_gpu, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                bf_trj = bf16_cal_refs["k1_out"][l_idx][bi].to(dev)
                d1_list.append((out_lq.float() - h0.float())[vm].cpu().to(torch.float16))
                h1_in_list.append(h0.float()[vm].cpu().to(torch.float16))
                loc1_list.append((out_bf_loc.float() - h0.float())[vm].cpu().to(torch.float16))
                trj1_list.append((bf_trj.float() - h0.float())[vm].cpu().to(torch.float16))
                bf1_list.append(bf_trj.float()[vm].cpu().to(torch.float16))
                val_m_list.append(sb["val_mask_flat"])
                del h0, out_lq, out_bf_loc, bf_trj, cos, sin, vm

            val_mask_all = torch.cat(val_m_list, dim=0)
            fit_mask_all = ~val_mask_all
            lctc1_entry, lctc1_info = _select_and_fit_lctc(
                torch.cat(d1_list, dim=0), torch.cat(h1_in_list, dim=0),
                torch.cat(loc1_list, dim=0), torch.cat(trj1_list, dim=0),
                torch.cat(bf1_list, dim=0), fit_mask_all, val_mask_all,
                step_scale=1.0, lq_cfg=lq_cfg, dev=dev,
            )
            del d1_list, h1_in_list, loc1_list, trj1_list, bf1_list

            d2_list, h2_in_list, loc2_list, trj2_list, bf2_list = [], [], [], [], []
            for bi, sb in enumerate(seq_batches):
                vm = sb["valid_mask"].to(dev)
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                h0 = sb["h_k2"].to(dev)
                out1 = eval_qwen2_layer_fast(h0, lq_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                d1_c = apply_lctc_f32(out1.float() - h0.float(), h0.float(), lctc1_entry)
                h1 = (h0.float() + float(eta_cal) * d1_c).to(h0.dtype)
                out2_lq = eval_qwen2_layer_fast(h1, lq_lw, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                out2_bf_loc = eval_qwen2_layer_fast(h1, bf_lw_gpu, cos, sin, num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim)
                bf_trj2 = bf16_cal_refs["k2_out"][l_idx][bi].to(dev)
                d2_list.append((out2_lq.float() - h1.float())[vm].cpu().to(torch.float16))
                h2_in_list.append(h1.float()[vm].cpu().to(torch.float16))
                loc2_list.append((out2_bf_loc.float() - h1.float())[vm].cpu().to(torch.float16))
                trj2_list.append(((bf_trj2.float() - h1.float()) / float(eta_cal))[vm].cpu().to(torch.float16))
                bf2_list.append(bf_trj2.float()[vm].cpu().to(torch.float16))
                del h0, out1, d1_c, h1, out2_lq, out2_bf_loc, bf_trj2, cos, sin, vm

            lctc2_entry, lctc2_info = _select_and_fit_lctc(
                torch.cat(d2_list, dim=0), torch.cat(h2_in_list, dim=0),
                torch.cat(loc2_list, dim=0), torch.cat(trj2_list, dim=0),
                torch.cat(bf2_list, dim=0), fit_mask_all, val_mask_all,
                step_scale=float(eta_cal), lq_cfg=lq_cfg, dev=dev,
            )
            del d2_list, h2_in_list, loc2_list, trj2_list, bf2_list, val_m_list

            lq_mid_layers[l_idx] = lq_lw
            lq_lctc[l_idx] = {1: lctc1_entry, 2: lctc2_entry}
            total_lctc_bytes += int(lctc1_info["bytes"]) + int(lctc2_info["bytes"])
            diag_layers[f"L{l_idx}"] = {
                "linears": lin_stats,
                "lctc_k1": lctc1_info,
                "lctc_k2": lctc2_info,
            }

            # Advance sequential states for l_idx + 1 (and base K=2 for H15 drift check)
            for sb in seq_batches:
                cos, sin = _rope_cos_sin(sb["seq_len"], inv_freq, sb["bsz"])
                hk1 = sb["h_k1"].to(dev)
                out_k1 = eval_layer_range(
                    hk1, layers, l_idx, l_idx + 1, cos, sin,
                    mid_overrides={l_idx: lq_lw}, loop_band=set(), lctc={l_idx: lq_lctc[l_idx]},
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                sb["h_k1"] = out_k1.detach().cpu()

                hk2 = sb["h_k2"].to(dev)
                out_k2 = eval_layer_range(
                    hk2, layers, l_idx, l_idx + 1, cos, sin,
                    mid_overrides={l_idx: lq_lw}, loop_band={l_idx}, eta_1=eta_cal, eta_2=eta_cal,
                    lctc={l_idx: lq_lctc[l_idx]},
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                sb["h_k2"] = out_k2.detach().cpu()

                hb2 = sb["h_base_k2"].to(dev)
                out_b2 = eval_layer_range(
                    hb2, layers, l_idx, l_idx + 1, cos, sin,
                    loop_band={l_idx}, eta_1=eta_cal, eta_2=eta_cal,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                sb["h_base_k2"] = out_b2.detach().cpu()
                del hk1, out_k1, hk2, out_k2, hb2, out_b2, cos, sin

            del bf_lw_gpu
            gc.collect()
            if dev.type == "cuda":
                torch.cuda.empty_cache()

        # Compute exact cal H15 cosine drift vs BF16 K=2 (Base vs LoopQuant)
        base_drifts: list[float] = []
        lq_drifts: list[float] = []
        for bi, sb in enumerate(seq_batches):
            vm = sb["valid_mask"]
            bf_h = bf16_cal_refs["k2_out"][last_mid][bi].float()[vm]
            b_h = sb["h_base_k2"].float()[vm]
            l_h = sb["h_k2"].float()[vm]
            d_b = (1.0 - f_nn.cosine_similarity(b_h, bf_h, dim=-1)).mean().item()
            d_l = (1.0 - f_nn.cosine_similarity(l_h, bf_h, dim=-1)).mean().item()
            base_drifts.append(float(d_b))
            lq_drifts.append(float(d_l))

    del seq_batches, rot_h163
    base_drift_m = sum(base_drifts) / float(max(len(base_drifts), 1))
    lq_drift_m = sum(lq_drifts) / float(max(len(lq_drifts), 1))
    drift_cut_pct = 100.0 * (base_drift_m - lq_drift_m) / max(base_drift_m, 1e-12)
    total_overhead_bytes = total_cldc_bytes + total_lctc_bytes
    overhead_bpw = (float(total_overhead_bytes) * 8.0) / float(QWEN2_TOTAL_PARAMS)
    _require(overhead_bpw <= float(lq_cfg["max_overhead_bpw"]), f"LoopQuant overhead {overhead_bpw:.6f} > max")

    return {
        "lq_mid_layers": lq_mid_layers,
        "lq_lctc": lq_lctc,
        "tokens_processed": tot_tokens,
        "diagnostics": {
            "layers": diag_layers,
            "cldc_fp16_bytes": int(total_cldc_bytes),
            "lctc_fp16_bytes": int(total_lctc_bytes),
            "total_overhead_bytes": int(total_overhead_bytes),
            "overhead_bpw": _require_finite(overhead_bpw, "lq.overhead_bpw"),
            "min_func_mse_cut_pct": round(min(mse_cuts_all), 2) if mse_cuts_all else 0.0,
            "max_func_mse_cut_pct": round(max(mse_cuts_all), 2) if mse_cuts_all else 0.0,
            "mean_func_mse_cut_pct": round(sum(mse_cuts_all) / float(max(len(mse_cuts_all), 1)), 2),
            "cal_h15_base_cos_drift": _require_finite(base_drift_m, "cal_h15_base_drift"),
            "cal_h15_lq_cos_drift": _require_finite(lq_drift_m, "cal_h15_lq_drift"),
            "cal_h15_drift_cut_pct": round(drift_cut_pct, 2),
        },
    }


# ---------------------------------------------------------------------------
# Unsupervised Readout LoRA-XS (L16-26 + lm_head) & Prompt-KV Hoisting
# ---------------------------------------------------------------------------

def _unit_norm_rows_f32(x: Any) -> Any:
    xf = x.float()
    return xf / xf.norm(dim=-1, keepdim=True).clamp_min(1e-6)


def _top_r_from_cov_f32(cov: Any, rank: int) -> Any:
    import torch

    sym = 0.5 * (cov + cov.t())
    _, evecs = torch.linalg.eigh(sym)
    return evecs[:, -rank:].flip(1).contiguous()


def build_readout_lora_specs_cal(
    weights: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    also_build_k1: bool = False,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_items: int = 8,
) -> tuple[dict[str, Any], list[tuple[Any, str, int]], int, dict[str, Any] | None]:
    """Build strictly unlabeled (U, V) readout bases for L16..L26 (o, down) + lm_head on cal.

    When also_build_k1=True, simultaneously builds a pure K=1 unlabeled basis (zero K=2 leakage)
    inside the exact same forward pass so Arm 2 (K=1 ablation) gets its own native K=1 subspace.
    """
    import torch

    lcfg = prereg["lora_config"]
    lora_layers = [int(x) for x in lcfg["layers"]]
    projs = [str(p) for p in lcfg["projections"]]
    rank = int(lcfg["rank"])
    alpha_rel = float(lcfg["alpha_rel"])
    r_head = int(lcfg["lm_head_rank"])
    alpha_head = float(lcfg["lm_head_alpha"])
    w_delta = float(lcfg["basis_delta_weight"])
    w_ctr = float(lcfg["basis_opt_center_weight"])
    max_down_tok = int(lcfg["basis_max_down_tokens"])

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(lora_layers)
    n_layers = len(weights["layers"])

    layers = weights["layers"]
    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    inv_freq = weights["inv_freq"]
    d_hid = int(w_emb.shape[1])
    d_q = int(layers[lora_layers[0]]["q_proj"].shape[0])
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    cov_in: dict[tuple[int, str], Any] = {}
    cov_out: dict[tuple[int, str], Any] = {}
    down_in_samples: dict[int, list[Any]] = {li: [] for li in lora_layers}
    for li in lora_layers:
        cov_in[(li, "o_proj")] = torch.zeros((d_q, d_q), device=dev, dtype=torch.float32)
        cov_out[(li, "o_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_out[(li, "down_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
    cov_head_in = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
    cov_head_out = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)

    cov_in_k1: dict[tuple[int, str], Any] = {}
    cov_out_k1: dict[tuple[int, str], Any] = {}
    down_in_samples_k1: dict[int, list[Any]] = {li: [] for li in lora_layers}
    cov_head_in_k1: Any = None
    cov_head_out_k1: Any = None
    if also_build_k1:
        for li in lora_layers:
            cov_in_k1[(li, "o_proj")] = torch.zeros((d_q, d_q), device=dev, dtype=torch.float32)
            cov_out_k1[(li, "o_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
            cov_out_k1[(li, "down_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_head_in_k1 = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_head_out_k1 = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)

    tot_tokens = 0
    total_ans_est = sum(len(a) for t in cal_tasks for a in t["opt_a_ids"])
    down_stride = max(1, total_ans_est // max(max_down_tok, 1))
    down_stride_k1 = max(1, total_ans_est // max(2 * max_down_tok, 1))
    seen_ans = 0

    with torch.inference_mode():
        for t in cal_tasks:
            opt_embs: list[Any] = []
            for a_ids in t["opt_a_ids"]:
                idx_t = torch.tensor(a_ids, device=dev, dtype=torch.long)
                opt_embs.append(w_emb.index_select(0, idx_t).float().mean(dim=0))
            mat_e = torch.stack(opt_embs, dim=0)
            ctr_e = mat_e - mat_e.mean(dim=0, keepdim=True)
            u_e = _unit_norm_rows_f32(ctr_e)
            cov_e = u_e.t() @ u_e
            cov_head_out += cov_e
            if also_build_k1:
                cov_head_out_k1 += cov_e
            del mat_e, ctr_e, u_e, cov_e

        for i0 in range(0, len(cal_tasks), batch_items):
            chunk_tasks = cal_tasks[i0 : i0 + batch_items]
            seq_jobs: list[tuple[int, int, list[int]]] = []
            item_spans: list[tuple[int, int]] = []
            cur_r = 0
            for t_local, t in enumerate(chunk_tasks):
                p_ids = t["p_ids"]
                r_start = cur_r
                for a_ids in t["opt_a_ids"]:
                    seq_jobs.append((t_local, len(p_ids), [*p_ids, *a_ids]))
                    cur_r += 1
                item_spans.append((r_start, cur_r))

            bsz = len(seq_jobs)
            max_len = max(len(s) for _, _, s in seq_jobs)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            ans_pos: list[int] = []
            for r_i, (_, lp, seq) in enumerate(seq_jobs):
                in_mat[r_i, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                base = r_i * max_len
                for pos in range(lp - 1, len(seq) - 1):
                    ans_pos.append(base + pos)
                tot_tokens += len(seq)

            pos_t = torch.tensor(ans_pos, device=dev, dtype=torch.long)
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)

            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k1 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=mid_overrides, lctc=lctc,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=mid_overrides, lctc=lctc,
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            del h_pre

            n_p = int(pos_t.numel())
            pick_down = [k for k in range(n_p) if ((seen_ans + k) % down_stride == 0)]
            pick_down_k1 = [k for k in range(n_p) if ((seen_ans + k) % down_stride_k1 == 0)] if also_build_k1 else []
            seen_ans += n_p
            pick_t = torch.tensor(pick_down, device=dev, dtype=torch.long) if pick_down else None
            pick_t_k1 = torch.tensor(pick_down_k1, device=dev, dtype=torch.long) if pick_down_k1 else None

            def _sel(t_btd: Any) -> Any:
                return t_btd.reshape(-1, int(t_btd.shape[-1])).index_select(0, pos_t)

            def _opt_centered_rows(t_btd: Any) -> Any:
                rows_c: list[Any] = []
                for r_start, r_end in item_spans:
                    opt_means = []
                    for r_i in range(r_start, r_end):
                        _, lp, seq = seq_jobs[r_i]
                        opt_means.append(t_btd[r_i, lp : len(seq), :].float().mean(dim=0))
                    m_mat = torch.stack(opt_means, dim=0)
                    rows_c.append(m_mat - m_mat.mean(dim=0, keepdim=True))
                return torch.cat(rows_c, dim=0)

            for li in range(tail_start, n_layers):
                h_k1, c1 = _eval_qwen2_layer_capture(
                    h_k1, layers[li], cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                h_k2, c2 = _eval_qwen2_layer_capture(
                    h_k2, layers[li], cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                if li in down_in_samples:
                    for cov_map, cov_map_k1, key_p, k_act in (
                        (cov_in, cov_in_k1, (li, "o_proj"), "o_in"),
                        (cov_out, cov_out_k1, (li, "o_proj"), "o_out"),
                        (cov_out, cov_out_k1, (li, "down_proj"), "down_out"),
                    ):
                        a1 = _sel(c1[k_act])
                        a2 = _sel(c2[k_act])
                        da = a2 - a1
                        u2 = _unit_norm_rows_f32(a2)
                        ud = _unit_norm_rows_f32(da)
                        uc = _unit_norm_rows_f32(_opt_centered_rows(c2[k_act]))
                        cov_map[key_p] += u2.t() @ u2 + w_delta * (ud.t() @ ud) + w_ctr * (uc.t() @ uc)
                        if also_build_k1:
                            u1 = _unit_norm_rows_f32(a1)
                            uc1 = _unit_norm_rows_f32(_opt_centered_rows(c1[k_act]))
                            cov_map_k1[key_p] += u1.t() @ u1 + w_ctr * (uc1.t() @ uc1)

                    if pick_t is not None and int(pick_t.numel()) > 0:
                        d2 = _sel(c2["down_in"]).index_select(0, pick_t)
                        dd = d2 - _sel(c1["down_in"]).index_select(0, pick_t)
                        down_in_samples[li].append(_unit_norm_rows_f32(d2).cpu())
                        down_in_samples[li].append(_unit_norm_rows_f32(dd).cpu())
                    if also_build_k1 and pick_t_k1 is not None and int(pick_t_k1.numel()) > 0:
                        d1 = _sel(c1["down_in"]).index_select(0, pick_t_k1)
                        down_in_samples_k1[li].append(_unit_norm_rows_f32(d1).cpu())
                del c1, c2

            hn1 = rms_norm_exact(h_k1, final_nw)
            hn2 = rms_norm_exact(h_k2, final_nw)
            a1_h = _sel(hn1)
            a2_h = _sel(hn2)
            da_h = a2_h - a1_h
            u2_h = _unit_norm_rows_f32(a2_h)
            ud_h = _unit_norm_rows_f32(da_h)
            uc_h = _unit_norm_rows_f32(_opt_centered_rows(hn2))
            cov_head_in += u2_h.t() @ u2_h + w_delta * (ud_h.t() @ ud_h) + w_ctr * (uc_h.t() @ uc_h)
            cov_head_out += w_delta * (ud_h.t() @ ud_h) + 0.5 * w_ctr * (uc_h.t() @ uc_h)
            if also_build_k1:
                u1_h = _unit_norm_rows_f32(a1_h)
                uc1_h = _unit_norm_rows_f32(_opt_centered_rows(hn1))
                cov_head_in_k1 += u1_h.t() @ u1_h + w_ctr * (uc1_h.t() @ uc1_h)
                cov_head_out_k1 += 0.5 * w_ctr * (uc1_h.t() @ uc1_h)
            del in_mat, cos, sin, h_k1, h_k2, hn1, hn2, pos_t

        def _finalize_specs(
            c_in: dict[tuple[int, str], Any],
            c_out: dict[tuple[int, str], Any],
            d_samps: dict[int, list[Any]],
            c_hin: Any,
            c_hout: Any,
        ) -> tuple[dict[str, Any], list[tuple[Any, str, int]]]:
            l_specs: dict[int, dict[str, dict[str, Any]]] = {}
            p_ord: list[tuple[Any, str, int]] = []
            for li in lora_layers:
                l_specs[li] = {}
                v_o = _top_r_from_cov_f32(c_in[(li, "o_proj")], rank)
                d_mat = torch.cat(d_samps[li], dim=0).to(dev)
                if int(d_mat.shape[0]) > 2 * max_down_tok:
                    d_mat = d_mat[: 2 * max_down_tok]
                _, _, vh_d = torch.linalg.svd(d_mat, full_matrices=(int(d_mat.shape[0]) < rank))
                v_d = vh_d[:rank].t().contiguous()
                del d_mat, vh_d

                v_by_p = {"o_proj": v_o, "down_proj": v_d}
                for p_name in projs:
                    u_mat = _top_r_from_cov_f32(c_out[(li, p_name)], rank)
                    v_mat = v_by_p[p_name]
                    w_proj = layers[li][p_name].float()
                    sub_scale = float((w_proj @ v_mat).norm().item()) / math.sqrt(float(rank))
                    alpha = alpha_rel * max(sub_scale, 1e-4)
                    l_specs[li][p_name] = {
                        "U_f32": u_mat.to(dev, dtype=torch.float32).contiguous(),
                        "V_bf16": v_mat.to(dev, dtype=torch.bfloat16).contiguous(),
                        "alpha": float(alpha),
                    }
                    p_ord.append((li, p_name, rank))

            v_head = _top_r_from_cov_f32(c_hin, r_head).to(dev, dtype=torch.float32).contiguous()
            u_head = _top_r_from_cov_f32(c_hout, r_head).to(dev, dtype=torch.float32).contiguous()
            w_u_head = torch.nn.functional.linear(u_head.to(w_emb.dtype).t(), w_emb).float().t().contiguous()
            lm_head_spec = {
                "V_f32": v_head,
                "U_f32": u_head,
                "W_U_f32": w_u_head,
                "alpha": float(alpha_head),
            }
            p_ord.append(("lm_head", "lm_head", r_head))
            return {"layers": l_specs, "lm_head": lm_head_spec}, p_ord

        specs_k2, param_order = _finalize_specs(cov_in, cov_out, down_in_samples, cov_head_in, cov_head_out)
        specs_k1: dict[str, Any] | None = None
        if also_build_k1:
            specs_k1, param_order_k1 = _finalize_specs(
                cov_in_k1, cov_out_k1, down_in_samples_k1, cov_head_in_k1, cov_head_out_k1,
            )
            _require(param_order_k1 == param_order, "K1 vs K2 param_order mismatch")

        del cov_in, cov_out, down_in_samples, cov_head_in, cov_head_out
        del cov_in_k1, cov_out_k1, down_in_samples_k1, cov_head_in_k1, cov_head_out_k1

    expected_dim = sum(r * r for _, _, r in param_order)
    _require(expected_dim == int(lcfg["trainable_params"]), f"Trainable params mismatch: {expected_dim} != {lcfg['trainable_params']}")
    return specs_k2, param_order, tot_tokens, specs_k1


def unpack_theta_to_adapters(
    theta: Any,
    param_order: Sequence[tuple[Any, str, int]],
) -> dict[str, Any]:
    layer_rmats: dict[int, dict[str, Any]] = {}
    head_rmat = None
    off = 0
    for key_l, p_name, r in param_order:
        blk = r * r
        mat = theta[off : off + blk].view(r, r)
        off += blk
        if key_l == "lm_head":
            head_rmat = mat
        else:
            li = int(key_l)
            if li not in layer_rmats:
                layer_rmats[li] = {}
            layer_rmats[li][p_name] = mat
    return {"layers": layer_rmats, "lm_head": head_rmat}


def hoist_cal_h15(
    weights: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    wt_cal: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    k_passes: int = 2,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_seqs: int = 48,
) -> tuple[dict[str, Any], int]:
    """Run frozen L0..L15 (K=1 or K=2 Base/LoopQuant) ONCE on cal + wt_cal and cache exact H_15 on CPU."""
    import torch

    _require(k_passes in (1, 2), f"Unsupported k_passes={k_passes}")
    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])

    use_loop_band = mid_band if k_passes == 2 else set()
    e1 = eta_k2 if k_passes == 2 else 1.0
    e2 = eta_k2 if k_passes == 2 else 0.0

    layers = weights["layers"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    d_hid = int(w_emb.shape[1])

    n_items = len(cal_tasks)
    opt_counts = [len(t["opt_a_ids"]) for t in cal_tasks]
    total_opts = sum(opt_counts)
    lp_list = [len(t["p_ids"]) for t in cal_tasks]
    lp_max = max(lp_list)
    la_max = max(len(a) for t in cal_tasks for a in t["opt_a_ids"])

    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)
    h15_prompt = torch.zeros((n_items, lp_max, d_hid), device="cpu", dtype=torch.bfloat16)
    p_valid = torch.zeros((n_items, lp_max), device="cpu", dtype=torch.bool)
    h15_suf = torch.zeros((total_opts, la_max, d_hid), device="cpu", dtype=torch.bfloat16)
    s_valid = torch.zeros((total_opts, la_max), device="cpu", dtype=torch.bool)
    s_ids = torch.full((total_opts, la_max), pad_id, device="cpu", dtype=torch.long)
    pos_suf = torch.zeros((total_opts, la_max), device="cpu", dtype=torch.float32)

    item_opt_offsets: list[tuple[int, int]] = []
    seq_jobs: list[tuple[int, int, int, int, list[int]]] = []
    cur_o = 0
    for i_idx, t in enumerate(cal_tasks):
        p_ids = t["p_ids"]
        lp = len(p_ids)
        p_valid[i_idx, :lp] = True
        o_start = cur_o
        for o_local, a_ids in enumerate(t["opt_a_ids"]):
            la = len(a_ids)
            s_valid[cur_o, :la] = True
            s_ids[cur_o, :la] = torch.tensor(a_ids, dtype=torch.long)
            pos_suf[cur_o, :la] = torch.arange(lp, lp + la, dtype=torch.float32)
            seq_jobs.append((i_idx, o_local, cur_o, lp, [*p_ids, *a_ids]))
            cur_o += 1
        item_opt_offsets.append((o_start, cur_o))

    order = sorted(range(len(seq_jobs)), key=lambda idx: len(seq_jobs[idx][4]))
    tot_tokens = 0

    with torch.inference_mode():
        for start in range(0, len(order), batch_seqs):
            chunk = order[start : start + batch_seqs]
            bsz = len(chunk)
            max_len = max(len(seq_jobs[j][4]) for j in chunk)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            for r_i, j in enumerate(chunk):
                seq = seq_jobs[j][4]
                in_mat[r_i, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                tot_tokens += len(seq)
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_15 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=mid_overrides, lctc=lctc,
                loop_band=use_loop_band, eta_1=e1, eta_2=e2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_15_cpu = h_15.detach().to(device="cpu", dtype=torch.bfloat16)
            for r_i, j in enumerate(chunk):
                i_idx, o_local, o_glob, lp, seq = seq_jobs[j]
                la = len(seq) - lp
                if o_local == 0:
                    h15_prompt[i_idx, :lp] = h_15_cpu[r_i, :lp]
                h15_suf[o_glob, :la] = h_15_cpu[r_i, lp : lp + la]
            del in_mat, cos, sin, h_pre, h_15, h_15_cpu

        n_wt = len(wt_cal)
        wt_len = len(wt_cal[0])
        h15_wt = torch.zeros((n_wt, wt_len, d_hid), device="cpu", dtype=torch.bfloat16)
        wt_ids = torch.tensor(wt_cal, device="cpu", dtype=torch.long)
        for b0 in range(0, n_wt, 16):
            b1 = min(n_wt, b0 + 16)
            in_w = wt_ids[b0:b1].to(dev)
            bsz = b1 - b0
            tot_tokens += bsz * wt_len
            cos, sin = _rope_cos_sin(wt_len, inv_freq, bsz)
            h_pre = eval_layer_range(
                w_emb[in_w], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_15 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=mid_overrides, lctc=lctc,
                loop_band=use_loop_band, eta_1=e1, eta_2=e2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_wt[b0:b1] = h_15.detach().to(device="cpu", dtype=torch.bfloat16)
            del in_w, cos, sin, h_pre, h_15

    return {
        "n_items": n_items,
        "opt_counts": opt_counts,
        "item_opt_offsets": item_opt_offsets,
        "lp_list": lp_list,
        "gold_idx": [int(t["gold_idx"]) for t in cal_tasks],
        "opt_chars": [list(t["opt_chars"]) for t in cal_tasks],
        "opt_tok_lens": [[len(a) for a in t["opt_a_ids"]] for t in cal_tasks],
        "h15_prompt": h15_prompt,
        "p_valid": p_valid,
        "h15_suf": h15_suf,
        "s_valid": s_valid,
        "s_ids": s_ids,
        "pos_suf": pos_suf,
        "h15_wt": h15_wt,
        "wt_ids": wt_ids,
    }, tot_tokens


def _build_hoist_minibatch(hoist: dict[str, Any], item_idxs: Sequence[int], dev: Any) -> dict[str, Any]:
    import torch

    idx_list = [int(i) for i in item_idxs]
    lp_sub = [int(hoist["lp_list"][i]) for i in idx_list]
    lp_max = max(lp_sub)
    opt_counts: list[int] = []
    opt_glob_idxs: list[int] = []
    suf_lens: list[int] = []
    opt_chars_flat: list[float] = []
    opt_toks_flat: list[float] = []
    gold_local: list[int] = []
    item_offsets: list[tuple[int, int]] = []
    cur = 0
    for i in idx_list:
        s0, s1 = hoist["item_opt_offsets"][i]
        cnt = s1 - s0
        opt_counts.append(cnt)
        opt_glob_idxs.extend(range(s0, s1))
        tok_lens = hoist["opt_tok_lens"][i]
        suf_lens.extend(int(x) for x in tok_lens)
        opt_toks_flat.extend(float(x) for x in tok_lens)
        opt_chars_flat.extend(float(x) for x in hoist["opt_chars"][i])
        gold_local.append(int(hoist["gold_idx"][i]))
        item_offsets.append((cur, cur + cnt))
        cur += cnt

    la_max = max(suf_lens)
    it_t = torch.tensor(idx_list, dtype=torch.long)
    og_t = torch.tensor(opt_glob_idxs, dtype=torch.long)
    h_p = hoist["h15_prompt"].index_select(0, it_t)[:, :lp_max, :].to(dev)
    p_val = hoist["p_valid"].index_select(0, it_t)[:, :lp_max].to(dev)
    h_s = hoist["h15_suf"].index_select(0, og_t)[:, :la_max, :].to(dev)
    s_val = hoist["s_valid"].index_select(0, og_t)[:, :la_max].to(dev)
    s_ids = hoist["s_ids"].index_select(0, og_t)[:, :la_max].to(dev)
    pos_s = hoist["pos_suf"].index_select(0, og_t)[:, :la_max].to(dev)

    opt_counts_t = torch.tensor(opt_counts, device=dev, dtype=torch.long)
    last_pos_t = torch.tensor([lp - 1 for lp in lp_sub], device=dev, dtype=torch.long)
    key_val = torch.cat((p_val.repeat_interleave(opt_counts_t, dim=0), s_val), dim=1)
    mask_p = _make_causal_pad_mask(p_val, lp_max, past_len=0)
    mask_s = _make_causal_pad_mask(key_val, la_max, past_len=lp_max)

    return {
        "n_items": len(idx_list),
        "lp_max": lp_max,
        "la_max": la_max,
        "opt_counts_t": opt_counts_t,
        "opt_glob_idxs": opt_glob_idxs,
        "item_offsets": item_offsets,
        "gold_idx": gold_local,
        "opt_chars_flat": opt_chars_flat,
        "opt_toks_flat": opt_toks_flat,
        "h_p": h_p,
        "h_s": h_s,
        "s_val": s_val,
        "s_ids": s_ids,
        "pos_s": pos_s,
        "last_pos_t": last_pos_t,
        "mask_p": mask_p,
        "mask_s": mask_s,
        "tokens_est": int(sum(lp_sub) + sum(suf_lens)),
    }


def eval_tail_hoisted_batch(
    weights: dict[str, Any],
    tail_start: int,
    mb: dict[str, Any],
    lora_specs: dict[str, Any],
    adapters: dict[str, Any] | None,
    *,
    margin_tau: float = 1.0,
    labels_override: Sequence[int] | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> dict[str, Any]:
    """Evaluate L16..L27 + lm_head on a GPU-hoisted prompt-KV minibatch (zero autograd)."""
    import torch
    import torch.nn.functional as f_nn

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    dev = w_emb.device
    layer_specs = lora_specs["layers"]
    head_spec = lora_specs["lm_head"]
    layer_rmats = adapters["layers"] if adapters is not None else None
    head_rmat = adapters["lm_head"] if adapters is not None else None

    n_items = int(mb["n_items"])
    lp_max = int(mb["lp_max"])
    la_max = int(mb["la_max"])
    opt_counts_t = mb["opt_counts_t"]

    cos_p, sin_p = _rope_cos_sin(lp_max, inv_freq, n_items)
    h_p = mb["h_p"]
    kv_list: list[tuple[Any, Any]] = []
    for l_idx in range(tail_start, n_layers):
        l_spec = layer_specs.get(l_idx)
        l_rmat = layer_rmats.get(l_idx) if layer_rmats is not None else None
        h_p, kv_l = eval_qwen2_layer_lora(
            h_p, layers[l_idx], cos_p, sin_p,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            attn_mask=mb["mask_p"], return_kv=True,
            lora_specs=l_spec, lora_rmats=l_rmat,
        )
        _require(kv_l is not None, "Missing prompt KV")
        kv_list.append(kv_l)

    h_last = h_p[torch.arange(n_items, device=dev), mb["last_pos_t"], :]
    lg_last = _eval_lm_head_logits(rms_norm_exact(h_last, final_nw), w_emb, head_spec, head_rmat)
    logp_last = torch.log_softmax(lg_last, dim=-1)
    logp_last_rep = logp_last.repeat_interleave(opt_counts_t, dim=0)
    s_ids = mb["s_ids"]
    tok0_ll = torch.gather(logp_last_rep, 1, s_ids[:, 0:1]).squeeze(1)
    del h_p, h_last, lg_last, logp_last, logp_last_rep

    emb_s = mb["pos_s"].unsqueeze(-1) * inv_freq.float().view(1, 1, -1)
    cos_s = emb_s.cos().repeat(1, 1, 2)
    sin_s = emb_s.sin().repeat(1, 1, 2)
    h_s = mb["h_s"]
    for pos_i, l_idx in enumerate(range(tail_start, n_layers)):
        kp, vp = kv_list[pos_i]
        past_rep = (kp.repeat_interleave(opt_counts_t, dim=0), vp.repeat_interleave(opt_counts_t, dim=0))
        l_spec = layer_specs.get(l_idx)
        l_rmat = layer_rmats.get(l_idx) if layer_rmats is not None else None
        h_s, _ = eval_qwen2_layer_lora(
            h_s, layers[l_idx], cos_s, sin_s,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            attn_mask=mb["mask_s"], past_kv=past_rep,
            lora_specs=l_spec, lora_rmats=l_rmat,
        )
    del kv_list, cos_p, sin_p, cos_s, sin_s, emb_s

    total_opts = int(s_ids.shape[0])
    opt_ll = tok0_ll.clone()
    if la_max > 1:
        next_mask = mb["s_val"][:, 1:]
        h_val = rms_norm_exact(h_s[:, :-1, :][next_mask], final_nw)
        tgt_val = s_ids[:, 1:][next_mask]
        n_v = int(tgt_val.numel())
        if n_v > 0:
            nll_parts: list[Any] = []
            for r0 in range(0, n_v, 512):
                r1 = min(n_v, r0 + 512)
                lg = _eval_lm_head_logits(h_val[r0:r1], w_emb, head_spec, head_rmat)
                nll_parts.append(-f_nn.cross_entropy(lg, tgt_val[r0:r1], reduction="none"))
                del lg
            ll_flat = torch.cat(nll_parts, dim=0)
            nxt_mat = torch.zeros((total_opts, la_max - 1), device=dev, dtype=torch.float32)
            nxt_mat[next_mask] = ll_flat
            opt_ll = opt_ll + nxt_mat.sum(dim=1)
            del h_val, tgt_val, nll_parts, ll_flat, nxt_mat
    del h_s

    opt_ll_cpu = opt_ll.detach().cpu().tolist()
    labels = labels_override if labels_override is not None else mb["gold_idx"]
    l_ans_vec: list[float] = []
    l_margin_vec: list[float] = []
    l_choice_vec: list[float] = []
    acc_01_vec: list[float] = []
    acc_norm_vec: list[float] = []

    for i_idx, (s0, s1) in enumerate(mb["item_offsets"]):
        lls = opt_ll_cpu[s0:s1]
        chars = mb["opt_chars_flat"][s0:s1]
        toks = mb["opt_toks_flat"][s0:s1]
        g_i = int(labels[i_idx])
        norm_char = [ll / ch for ll, ch in zip(lls, chars)]
        norm_tok = [ll / tk for ll, tk in zip(lls, toks)]
        l_ans_vec.append(norm_tok[g_i])
        l_margin_vec.append(compute_contrastive_lmargin(norm_char, g_i, tau=margin_tau))
        l_choice_vec.append(compute_choice_margin_all(norm_char, g_i))
        acc_01_vec.append(1.0 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0.0)
        acc_norm_vec.append(1.0 if max(range(len(norm_char)), key=lambda k: norm_char[k]) == g_i else 0.0)

    return {
        "L_ans": l_ans_vec,
        "L_margin": l_margin_vec,
        "L_choice_margin": l_choice_vec,
        "acc_01": acc_01_vec,
        "acc_norm": acc_norm_vec,
    }


def eval_wt2_hoisted_slice(
    weights: dict[str, Any],
    tail_start: int,
    h15_wt_gpu: Any,
    wt_ids_gpu: Any,
    lora_specs: dict[str, Any],
    adapters: dict[str, Any] | None,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[float, int]:
    import torch.nn.functional as f_nn

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    bsz, seq_len, d_hid = h15_wt_gpu.shape
    cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)
    layer_rmats = adapters["layers"] if adapters is not None else None
    head_rmat = adapters["lm_head"] if adapters is not None else None
    h = eval_layer_range(
        h15_wt_gpu, layers, tail_start, len(layers), cos, sin,
        lora_specs_by_layer=lora_specs["layers"], lora_rmats_by_layer=layer_rmats,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    h_fin = rms_norm_exact(h[:, :-1, :], final_nw).reshape(-1, d_hid)
    tgt = wt_ids_gpu[:, 1:].reshape(-1)
    n_tok = int(tgt.numel())
    nll_sum = 0.0
    for c0 in range(0, n_tok, 512):
        c1 = min(n_tok, c0 + 512)
        lg = _eval_lm_head_logits(h_fin[c0:c1], w_emb, lora_specs["lm_head"], head_rmat)
        nll_sum += float(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="sum").item())
        del lg
    del h, h_fin, cos, sin
    return nll_sum / float(n_tok), int(bsz * seq_len)


def eval_wt2_hoisted_per_seq(
    weights: dict[str, Any],
    tail_start: int,
    h15_wt_gpu: Any,
    wt_ids_gpu: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[list[float], int]:
    """Compute exact per-sequence unadapted WT2 NLL once for static sub-batch baselines."""
    import torch
    import torch.nn.functional as f_nn

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    n_wt, seq_len, d_hid = h15_wt_gpu.shape
    per_seq: list[float] = []
    tot_tok = 0
    for b0 in range(0, n_wt, 16):
        b1 = min(n_wt, b0 + 16)
        bsz = b1 - b0
        cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)
        h = eval_layer_range(
            h15_wt_gpu[b0:b1], layers, tail_start, len(layers), cos, sin,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        h_fin = rms_norm_exact(h[:, :-1, :], final_nw).reshape(-1, d_hid)
        tgt = wt_ids_gpu[b0:b1, 1:].reshape(-1)
        n_tok = int(tgt.numel())
        nll_parts: list[Any] = []
        for c0 in range(0, n_tok, 512):
            c1 = min(n_tok, c0 + 512)
            lg = _eval_lm_head_logits(h_fin[c0:c1], w_emb, None, None)
            nll_parts.append(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="none"))
            del lg
        nll_mat = torch.cat(nll_parts, dim=0).view(bsz, seq_len - 1).mean(dim=1).cpu().tolist()
        per_seq.extend(float(x) for x in nll_mat)
        tot_tok += bsz * seq_len
        del h, h_fin, cos, sin, nll_parts
    return per_seq, tot_tok


# ---------------------------------------------------------------------------
# Fixed-QuZO Q-RGE2 Perturbations & Shared-Prefix Evaluation Engines
# ---------------------------------------------------------------------------

def stochastic_round_quzo_torch(u: Any, bits: int, seed: int) -> Any:
    import torch

    qmax = (1 << (int(bits) - 1)) - 1
    max_abs = float(u.abs().max().item())
    if max_abs <= 1e-12:
        return torch.zeros_like(u)
    delta = max_abs / float(qmax)
    q_f = u / delta
    floored = torch.floor(q_f)
    frac = (q_f - floored).clamp(0.0, 1.0)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed) & 0x7FFFFFFF)
    rand_u = torch.rand(u.shape, generator=gen, dtype=torch.float32).to(u.device)
    rounded = torch.clamp(floored + (rand_u < frac).to(torch.float32), -float(qmax), float(qmax))
    return rounded * delta


def sample_zo_directions(
    dim: int,
    k_dirs: int,
    seed: int,
    dev: Any,
    *,
    orthogonal: bool,
    block_scales: Any | None = None,
    block_sizes: Sequence[int] | None = None,
) -> Any:
    """Sample [dim, k_dirs] orthogonal unit-RMS directions with variable-size block preconditioning."""
    import torch

    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed) & 0x7FFFFFFF)
    if orthogonal:
        raw = torch.randn((dim, k_dirs), generator=gen, dtype=torch.float32).to(dev)
        q_mat, _ = torch.linalg.qr(raw, mode="reduced")
        dirs = q_mat * math.sqrt(float(dim))
    else:
        bits = torch.randint(0, 2, (dim, k_dirs), generator=gen, dtype=torch.int8)
        dirs = (bits.float() * 2.0 - 1.0).to(dev)

    if block_scales is not None and block_sizes is not None:
        bs_t = torch.tensor(list(block_sizes), device=dev, dtype=torch.long)
        sc_vec = torch.repeat_interleave(block_scales, bs_t).unsqueeze(1)
        dirs = dirs * sc_vec
    return dirs.contiguous()


def _split_half_snr(d_a: Sequence[float], d_b: Sequence[float]) -> float:
    dot = sum(a * b for a, b in zip(d_a, d_b))
    noise_pow = 0.25 * sum((a - b) ** 2 for a, b in zip(d_a, d_b))
    if dot <= 0.0 or noise_pow <= 1e-18:
        return 0.0
    return float(dot / (noise_pow + 1e-12))


def _weighted_mean(vals: Sequence[float], weights: Sequence[float]) -> float:
    sw = sum(weights)
    if sw <= 1e-12:
        return sum(vals) / float(max(len(vals), 1))
    return sum(v * w for v, w in zip(vals, weights)) / sw


def _compute_scalar_objective(
    arm_mode: str,
    res: dict[str, Any],
    item_weights: Sequence[float],
    wt_nll: float,
    wt_nll_base: float,
    theta_norm_sq: float,
    dim: int,
    zcfg: dict[str, Any],
    *,
    subset_parity: int | None = None,
) -> float:
    """Compute scalar ZO reward on full minibatch or split-half (even/odd)."""
    idxs = (
        list(range(len(res["L_ans"])))
        if subset_parity is None
        else [i for i in range(len(res["L_ans"])) if (i % 2) == subset_parity]
    )
    la = [res["L_ans"][i] for i in idxs]
    a01 = [res["acc_01"][i] for i in idxs]
    ws = [item_weights[i] for i in idxs]
    l2_pen = float(zcfg["l2_weight"]) * (theta_norm_sq / float(max(dim, 1)))
    wt_excess = max(0.0, (wt_nll - wt_nll_base) - float(zcfg["wt_hinge_tol"]))
    wt_pen = float(zcfg["wt_lambda"]) * wt_excess

    if arm_mode == "1bit":
        return (sum(a01) / float(len(a01))) - l2_pen
    if arm_mode == "lans":
        return _weighted_mean(la, ws) - wt_pen - l2_pen
    raise GateFailureError(f"Unsupported arm_mode: {arm_mode}")


def score_eval_tasks_shared_prefix(
    weights: dict[str, Any],
    tasks: Sequence[dict[str, Any]],
    arm_specs: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    lq_mid_layers: dict[int, dict[str, Any]] | None = None,
    lq_lctc: dict[int, dict[int, Any]] | None = None,
    batch_seqs: int = 64,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, list[dict[str, Any]]], int]:
    """Score held-out MCQ items across all arms sharing L0..L15 and frozen L16..L27 states."""
    import torch
    import torch.nn.functional as f_nn

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])
    tau = float(prereg["zo_config"]["margin_tau"])

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    d_hid = int(w_emb.shape[1])
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    branch_names = [str(sp["name"]) for sp in arm_specs]
    need_k1 = any(sp["h15_src"] == "base_k1" for sp in arm_specs)
    need_b2 = any(sp["h15_src"] == "base_k2" for sp in arm_specs)
    need_l2 = any(sp["h15_src"] == "lq_k2" for sp in arm_specs)

    seq_jobs: list[tuple[int, int, int, list[int]]] = []
    for t_idx, t in enumerate(tasks):
        p_ids = t["p_ids"]
        lp = len(p_ids)
        for o_idx, a_ids in enumerate(t["opt_a_ids"]):
            seq_jobs.append((t_idx, o_idx, lp, [*p_ids, *a_ids]))

    order = sorted(range(len(seq_jobs)), key=lambda idx: len(seq_jobs[idx][3]))
    task_opt_ll: dict[str, list[list[float]]] = {
        bn: [[0.0] * len(t["opt_a_ids"]) for t in tasks] for bn in branch_names
    }
    task_prompt_nll: dict[str, list[tuple[float, int]]] = {
        bn: [(0.0, 0) for _ in tasks] for bn in branch_names
    }
    tot_tokens = 0

    with torch.inference_mode():
        for start in range(0, len(order), batch_seqs):
            chunk_idxs = order[start : start + batch_seqs]
            bsz = len(chunk_idxs)
            max_len = max(len(seq_jobs[j][3]) for j in chunk_idxs)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            chunk_toks = 0
            for row_i, j in enumerate(chunk_idxs):
                full = seq_jobs[j][3]
                in_mat[row_i, : len(full)] = torch.tensor(full, device=dev, dtype=torch.long)
                chunk_toks += len(full)

            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)
            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_map: dict[str, Any] = {}
            if need_k1:
                h15_map["base_k1"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    loop_band=set(), eta_1=1.0, eta_2=0.0,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_b2:
                h15_map["base_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_l2:
                h15_map["lq_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    mid_overrides=lq_mid_layers, lctc=lq_lctc,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            del h_pre

            flat_h_pos: list[int] = []
            flat_tgt_pos: list[int] = []
            seg_meta: list[tuple[str, int, int, int, int]] = []
            cur_off = 0
            for row_i, j in enumerate(chunk_idxs):
                t_idx, o_idx, lp, full = seq_jobs[j]
                la = len(full) - lp
                base_r = row_i * max_len
                for k_pos in range(lp - 1, lp + la - 1):
                    flat_h_pos.append(base_r + k_pos)
                    flat_tgt_pos.append(base_r + k_pos + 1)
                seg_meta.append(("ans", t_idx, o_idx, cur_off, la))
                cur_off += la
                if o_idx == 0:
                    p_len = lp - 1
                    for k_pos in range(0, p_len):
                        flat_h_pos.append(base_r + k_pos)
                        flat_tgt_pos.append(base_r + k_pos + 1)
                    seg_meta.append(("prm", t_idx, 0, cur_off, p_len))
                    cur_off += p_len

            h_idx_t = torch.tensor(flat_h_pos, device=dev, dtype=torch.long)
            tgt_t = in_mat.reshape(-1)[torch.tensor(flat_tgt_pos, device=dev, dtype=torch.long)]
            n_flat_tok = int(h_idx_t.shape[0])
            frozen_packed_cache: dict[str, Any] = {}

            for sp in arm_specs:
                bn = str(sp["name"])
                src_key = str(sp["h15_src"])
                h15_src = h15_map[src_key]
                lspecs = sp.get("lora_specs")
                ad = sp.get("adapters")
                layer_specs = lspecs["layers"] if (lspecs is not None and ad is not None and ad.get("layers")) else None
                layer_rmats = ad["layers"] if (ad is not None and ad.get("layers")) else None
                head_spec = lspecs["lm_head"] if (lspecs is not None and ad is not None) else None
                head_rmat = ad["lm_head"] if ad is not None else None

                if layer_rmats is None:
                    if src_key not in frozen_packed_cache:
                        h_out = eval_layer_range(
                            h15_src, layers, tail_start, n_layers, cos, sin,
                            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                        )
                        frozen_packed_cache[src_key] = rms_norm_exact(h_out, final_nw).reshape(-1, d_hid).index_select(0, h_idx_t)
                        del h_out
                        tot_tokens += chunk_toks
                    else:
                        tot_tokens += n_flat_tok
                    packed_h = frozen_packed_cache[src_key]
                    free_packed = False
                else:
                    h_out = eval_layer_range(
                        h15_src, layers, tail_start, n_layers, cos, sin,
                        lora_specs_by_layer=layer_specs, lora_rmats_by_layer=layer_rmats,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    )
                    packed_h = rms_norm_exact(h_out, final_nw).reshape(-1, d_hid).index_select(0, h_idx_t)
                    del h_out
                    tot_tokens += chunk_toks
                    free_packed = True

                nll_parts: list[Any] = []
                for c0 in range(0, n_flat_tok, 512):
                    c1 = min(n_flat_tok, c0 + 512)
                    lg = _eval_lm_head_logits(packed_h[c0:c1], w_emb, head_spec, head_rmat)
                    nll_parts.append(f_nn.cross_entropy(lg, tgt_t[c0:c1], reduction="none"))
                    del lg
                nll_cpu = torch.cat(nll_parts, dim=0).cpu().tolist()
                del nll_parts
                if free_packed:
                    del packed_h
                for kind, t_idx, o_idx, s0, slen in seg_meta:
                    seg_sum = float(sum(nll_cpu[s0 : s0 + slen]))
                    if kind == "ans":
                        task_opt_ll[bn][t_idx][o_idx] = -seg_sum
                    else:
                        task_prompt_nll[bn][t_idx] = (seg_sum, slen)

            del frozen_packed_cache, h15_map, in_mat, cos, sin, h_idx_t, tgt_t

    records_by_branch: dict[str, list[dict[str, Any]]] = {}
    for bn in branch_names:
        recs: list[dict[str, Any]] = []
        for t_idx, t in enumerate(tasks):
            lls = task_opt_ll[bn][t_idx]
            chars = t["opt_chars"]
            a_lens = [len(a) for a in t["opt_a_ids"]]
            _require(len(lls) == len(chars) == len(a_lens) and len(lls) >= 2, "Eval option length mismatch")
            g_i = int(t["gold_idx"])

            norm_char = [ll / float(ch) for ll, ch in zip(lls, chars)]
            norm_tok = [ll / float(al) for ll, al in zip(lls, a_lens)]
            acc_01 = 1 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0
            acc_norm = 1 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0
            ans_acc_tok = 1 if max(range(len(lls)), key=lambda k: norm_tok[k]) == g_i else 0
            l_ans = norm_tok[g_i]
            l_margin = compute_contrastive_lmargin(norm_char, g_i, tau=tau)
            l_choice = compute_choice_margin_all(norm_char, g_i)
            hard_m = norm_char[g_i] - max(norm_char[j] for j in range(len(norm_char)) if j != g_i)
            p_nll_sum, p_tok_cnt = task_prompt_nll[bn][t_idx]
            nll_unif = (p_nll_sum + (-lls[g_i])) / float(p_tok_cnt + a_lens[g_i])

            recs.append(
                {
                    "item_id": t["item_id"],
                    "suite": t["suite"],
                    "acc_01": acc_01,
                    "acc_norm": acc_norm,
                    "ans_acc_tok": ans_acc_tok,
                    "L_ans": _require_finite(l_ans, "L_ans"),
                    "L_margin": _require_finite(l_margin, "L_margin"),
                    "L_choice_margin": _require_finite(l_choice, "L_choice_margin"),
                    "hard_margin": _require_finite(hard_m, "hard_margin"),
                    "NLL_unif": _require_finite(nll_unif, "NLL_unif"),
                }
            )
        records_by_branch[bn] = recs
    return records_by_branch, tot_tokens


def score_wt2_eval_all_arms(
    weights: dict[str, Any],
    wt_seqs: Sequence[list[int]],
    arm_specs: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    lq_mid_layers: dict[int, dict[str, Any]] | None = None,
    lq_lctc: dict[int, dict[int, Any]] | None = None,
    batch_seqs: int = 16,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, dict[str, float]], int]:
    """Compute exact held-out WikiText-2 NLL and PPL across all eval arms."""
    import torch
    import torch.nn.functional as f_nn

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    d_hid = int(w_emb.shape[1])

    branch_names = [str(sp["name"]) for sp in arm_specs]
    need_k1 = any(sp["h15_src"] == "base_k1" for sp in arm_specs)
    need_b2 = any(sp["h15_src"] == "base_k2" for sp in arm_specs)
    need_l2 = any(sp["h15_src"] == "lq_k2" for sp in arm_specs)

    nll_sums = {bn: 0.0 for bn in branch_names}
    tok_cnts = {bn: 0 for bn in branch_names}
    tot_tokens = 0

    with torch.inference_mode():
        for b0 in range(0, len(wt_seqs), batch_seqs):
            b_seqs = wt_seqs[b0 : b0 + batch_seqs]
            bsz = len(b_seqs)
            seq_len = len(b_seqs[0])
            in_mat = torch.tensor(b_seqs, device=dev, dtype=torch.long)
            cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)

            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_map: dict[str, Any] = {}
            if need_k1:
                h15_map["base_k1"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    loop_band=set(), eta_1=1.0, eta_2=0.0,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_b2:
                h15_map["base_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_l2:
                h15_map["lq_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    mid_overrides=lq_mid_layers, lctc=lq_lctc,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            del h_pre
            tgt = in_mat[:, 1:].reshape(-1)
            n_t = int(tgt.numel())
            frozen_fin_cache: dict[str, Any] = {}

            for sp in arm_specs:
                bn = str(sp["name"])
                src_key = str(sp["h15_src"])
                h15_src = h15_map[src_key]
                lspecs = sp.get("lora_specs")
                ad = sp.get("adapters")
                layer_specs = lspecs["layers"] if (lspecs is not None and ad is not None and ad.get("layers")) else None
                layer_rmats = ad["layers"] if (ad is not None and ad.get("layers")) else None
                head_spec = lspecs["lm_head"] if (lspecs is not None and ad is not None) else None
                head_rmat = ad["lm_head"] if ad is not None else None

                if layer_rmats is None:
                    if src_key not in frozen_fin_cache:
                        h_out = eval_layer_range(
                            h15_src, layers, tail_start, n_layers, cos, sin,
                            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                        )
                        frozen_fin_cache[src_key] = rms_norm_exact(h_out[:, :-1, :], final_nw).reshape(-1, d_hid)
                        del h_out
                        tot_tokens += bsz * seq_len
                    else:
                        tot_tokens += n_t
                    h_fin = frozen_fin_cache[src_key]
                    free_fin = False
                else:
                    h_out = eval_layer_range(
                        h15_src, layers, tail_start, n_layers, cos, sin,
                        lora_specs_by_layer=layer_specs, lora_rmats_by_layer=layer_rmats,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    )
                    h_fin = rms_norm_exact(h_out[:, :-1, :], final_nw).reshape(-1, d_hid)
                    del h_out
                    tot_tokens += bsz * seq_len
                    free_fin = True

                s_nll = 0.0
                for c0 in range(0, n_t, 512):
                    c1 = min(n_t, c0 + 512)
                    lg = _eval_lm_head_logits(h_fin[c0:c1], w_emb, head_spec, head_rmat)
                    s_nll += float(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="sum").item())
                    del lg
                if free_fin:
                    del h_fin
                nll_sums[bn] += s_nll
                tok_cnts[bn] += n_t

            del frozen_fin_cache, h15_map, in_mat, cos, sin, tgt

    out: dict[str, dict[str, float]] = {}
    for bn in branch_names:
        mean_nll = nll_sums[bn] / float(max(tok_cnts[bn], 1))
        out[bn] = {
            "wt2_nll": _require_finite(mean_nll, f"wt2_nll.{bn}"),
            "wt2_ppl": _require_finite(math.exp(mean_nll), f"wt2_ppl.{bn}"),
            "wt2_tokens": float(tok_cnts[bn]),
        }
    return out, tot_tokens


# ---------------------------------------------------------------------------
# Pure-Stdlib Paired Statistics, Verdict Derivation, & Report Rendering
# ---------------------------------------------------------------------------

def paired_sign_flip_p(
    vals_better: Sequence[float],
    vals_worse: Sequence[float],
    *,
    seed: int,
    n_perm: int = 10000,
) -> dict[str, Any]:
    """One-sided exact paired sign-flip permutation test on diffs (better - worse)."""
    _require(len(vals_better) == len(vals_worse) and len(vals_better) >= 4, "Need >=4 paired values")
    diffs = [float(a) - float(b) for a, b in zip(vals_better, vals_worse)]
    return paired_sign_flip_diffs_p(diffs, seed=seed, n_perm=n_perm)


def paired_sign_flip_diffs_p(
    diffs: Sequence[float],
    *,
    seed: int,
    n_perm: int = 10000,
) -> dict[str, Any]:
    n = len(diffs)
    _require(n >= 4, "Need >=4 paired diffs")
    d_list = [float(x) for x in diffs]
    obs = sum(d_list) / float(n)
    nonzero = [d for d in d_list if d != 0.0]
    gains = sum(1 for d in d_list if d > 0.0)
    losses = sum(1 for d in d_list if d < 0.0)
    if not nonzero:
        return {"n": n, "mean_delta": obs, "gains": gains, "losses": losses, "p_one_sided": 1.0}
    rng = random.Random(int(seed))
    ge_cnt = 0
    obs_thresh = obs * float(n) - 1e-12
    for _ in range(int(n_perm)):
        s = 0.0
        for d in nonzero:
            s += d if (rng.getrandbits(1) == 1) else -d
        if s >= obs_thresh:
            ge_cnt += 1
    p_val = float(ge_cnt + 1) / float(int(n_perm) + 1)
    return {
        "n": n,
        "mean_delta": _require_finite(obs, "mean_delta"),
        "gains": gains,
        "losses": losses,
        "p_one_sided": _require_finite(p_val, "p_one_sided"),
    }


def _mean_std(vals: Sequence[float]) -> dict[str, float]:
    n = len(vals)
    _require(n >= 1, "Empty mean_std input")
    m = sum(vals) / float(n)
    if n >= 2:
        var = sum((x - m) ** 2 for x in vals) / float(n - 1)
        sd = math.sqrt(max(var, 0.0))
    else:
        sd = 0.0
    return {
        "mean": _require_finite(m, "mean"),
        "std": _require_finite(sd, "std"),
        "min": _require_finite(min(vals), "min"),
        "max": _require_finite(max(vals), "max"),
    }


# ---------------------------------------------------------------------------
# Benchmarks Loader (ARC-Easy + ARC-Challenge + WT2, Strict cal/eval Split)
# ---------------------------------------------------------------------------

def eval_wt2_lf_batch(
    weights: dict[str, Any],
    tail_start: int,
    h15_sub_gpu: Any,
    ids_sub_gpu: Any,
    lora_specs: dict[str, Any],
    adapters: dict[str, Any] | None,
    *,
    need_kl: bool,
    p_k1: Any | None = None,
    neg_h_k1: Any | None = None,
    tgt_override_gpu: Any | None = None,
    chunk_tok: int = 256,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[list[float], list[float], int]:
    """Evaluate per-sequence NLL and exact full-vocab dense FP32 KL(p_{K=1} || p_{K=2,theta})."""
    import torch
    import torch.nn.functional as f_nn

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    bsz, seq_len, d_hid = h15_sub_gpu.shape
    t_pred = seq_len - 1

    cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)
    layer_rmats = adapters["layers"] if adapters is not None else None
    head_rmat = adapters["lm_head"] if adapters is not None else None

    h = eval_layer_range(
        h15_sub_gpu, layers, tail_start, len(layers), cos, sin,
        lora_specs_by_layer=lora_specs["layers"], lora_rmats_by_layer=layer_rmats,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    h_fin = rms_norm_exact(h[:, :-1, :], final_nw).reshape(-1, d_hid)
    tgt = (tgt_override_gpu if tgt_override_gpu is not None else ids_sub_gpu[:, 1:]).reshape(-1)
    n_tok = int(tgt.numel())

    nll_parts: list[Any] = []
    kl_parts: list[Any] = []
    for c0 in range(0, n_tok, chunk_tok):
        c1 = min(n_tok, c0 + chunk_tok)
        lg = _eval_lm_head_logits(h_fin[c0:c1], w_emb, lora_specs["lm_head"], head_rmat)
        if need_kl:
            _require(p_k1 is not None and neg_h_k1 is not None, "Missing teacher p_k1 for KL")
            log_p = f_nn.log_softmax(lg, dim=-1)
            nll_c = -log_p.gather(1, tgt[c0:c1].unsqueeze(1)).squeeze(1)
            ce_kl = -(p_k1[c0:c1] * log_p).sum(dim=-1)
            kl_c = ce_kl + neg_h_k1[c0:c1]
            _require(float(kl_c.min().item()) >= -1e-3, f"Negative KL anomaly: {float(kl_c.min().item())}")
            nll_parts.append(nll_c)
            kl_parts.append(kl_c.clamp_min(0.0))
            del log_p, nll_c, ce_kl, kl_c
        else:
            nll_parts.append(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="none"))
        del lg

    nll_seq = torch.cat(nll_parts, dim=0).view(bsz, t_pred).mean(dim=1).detach().cpu().tolist()
    if need_kl:
        kl_seq = torch.cat(kl_parts, dim=0).view(bsz, t_pred).mean(dim=1).detach().cpu().tolist()
    else:
        kl_seq = [0.0 for _ in range(bsz)]

    del h, h_fin, cos, sin, nll_parts, kl_parts
    return [float(x) for x in nll_seq], [float(x) for x in kl_seq], int(bsz * seq_len)



# ---------------------------------------------------------------------------
# Track S231: Benchmarks, Unlabeled 4-Choice QA Prompts & Choice-Logit Engine
# ---------------------------------------------------------------------------

def _resolve_choice_token_ids(tok: Any, expected_ids: Sequence[int] | None = None) -> list[int]:
    """Verify single-token ' A', ' B', ' C', ' D' suffixes after 'Answer:' on the active tokenizer."""
    sample_p = "Question: Sample?\nA. One\nB. Two\nC. Three\nD. Four\nAnswer:"
    out: list[int] = []
    for ch in CHOICE_LETTERS:
        _, suf = encode_prompt_and_suffix(tok, sample_p, ch)
        _require(len(suf) == 1, f"Choice token {ch!r} is not single-token: {suf}")
        out.append(int(suf[0]))
    _require(len(set(out)) == 4, f"Duplicate choice token IDs: {out}")
    if expected_ids is not None:
        _require([int(x) for x in expected_ids] == out, f"Choice token ID mismatch: {out} != {list(expected_ids)}")
    return out


def _load_unlabeled_arc_qa_prompts(
    parquet_path: Path,
    *,
    expected_bytes: int,
    expected_sha256: str,
    sample_count: int,
    seed: int,
) -> list[dict[str, Any]]:
    """Load strictly unlabeled 4-choice ARC-Easy cal prompts; never accesses any label field."""
    rows = _verify_and_read_parquet(parquet_path, expected_bytes, expected_sha256)
    four_rows = [(idx, r) for idx, r in enumerate(rows) if len(r["choices"]["text"]) == 4]
    _require(sample_count <= len(four_rows), f"4-choice ARC count {len(four_rows)} < {sample_count}")
    picks = sorted(random.Random(seed).sample(range(len(four_rows)), sample_count))
    items: list[dict[str, Any]] = []
    for p_i in picks:
        orig_idx, r = four_rows[p_i]
        texts = [str(t) for t in r["choices"]["text"]]
        item = {
            "item_id": f"arc_easy_qa_unlab_{orig_idx}",
            "source_id": str(r["id"]) if "id" in r else f"arc_easy_qa_unlab_{orig_idx}",
            "suite": "arc_easy_qa_unlabeled",
            "split": "cal",
            "question": str(r["question"]),
            "options": texts,
        }
        _assert_unlabeled_qa_item(item, label=f"load_qa[{orig_idx}]")
        items.append(item)
    return items


def prepare_unlabeled_qa_choice_prompts(
    items: Sequence[dict[str, Any]],
    tok: Any,
    choice_token_ids: Sequence[int],
) -> list[dict[str, Any]]:
    """Tokenize strictly unlabeled 4-choice QA prompts ('Question: ... A..D Answer:') with explicit BOS."""
    _require(len(choice_token_ids) == 4 and len(set(int(x) for x in choice_token_ids)) == 4, "Need 4 distinct choice token IDs")
    prepared: list[dict[str, Any]] = []
    for item in items:
        _assert_unlabeled_qa_item(item, label=str(item.get("item_id", "qa")))
        opts = [str(o) for o in item["options"]]
        prompt = (
            f"Question: {item['question']}\n"
            f"A. {opts[0]}\nB. {opts[1]}\nC. {opts[2]}\nD. {opts[3]}\n"
            f"Answer:"
        )
        p_ids = encode_with_explicit_bos(tok, prompt)
        opt_tok_lists: list[list[int]] = []
        for opt in opts:
            o_ids = [int(t) for t in tok.encode(f" {opt}", add_special_tokens=False)]
            if not o_ids:
                o_ids = [int(choice_token_ids[0])]
            opt_tok_lists.append(o_ids)
        rec = {
            "item_id": str(item["item_id"]),
            "source_id": str(item["source_id"]),
            "suite": str(item["suite"]),
            "split": "cal",
            "prompt_ids": p_ids,
            "opt_tok_lists": opt_tok_lists,
            "choice_token_ids": [int(x) for x in choice_token_ids],
        }
        _assert_unlabeled_qa_item(rec, label=rec["item_id"])
        prepared.append(rec)
    return prepared


def load_all_benchmarks_s231(prereg: dict[str, Any], tok: Any) -> dict[str, Any]:
    bm = prereg["benchmarks"]
    arc_root = _arc_snapshot_dir()
    ae, ac, w_cfg = bm["arc_easy"], bm["arc_challenge"], bm["wikitext2"]
    for bname, bsec in (("arc_easy", ae), ("arc_challenge", ac), ("wikitext2", w_cfg)):
        _require(
            str(bsec["val_parquet_sha256"]) != str(bsec["test_parquet_sha256"]),
            f"cal/eval parquet sha256 collision on {bname}",
        )
    ae_val_p = arc_root / "ARC-Easy" / "validation-00000-of-00001.parquet"
    ae_tst_p = arc_root / "ARC-Easy" / "test-00000-of-00001.parquet"
    ac_val_p = arc_root / "ARC-Challenge" / "validation-00000-of-00001.parquet"
    ac_tst_p = arc_root / "ARC-Challenge" / "test-00000-of-00001.parquet"
    _require(_resolve_hf_blob_regular(ae_val_p) != _resolve_hf_blob_regular(ae_tst_p), "ARC-Easy val/test resolved to same blob")
    _require(_resolve_hf_blob_regular(ac_val_p) != _resolve_hf_blob_regular(ac_tst_p), "ARC-Challenge val/test resolved to same blob")

    # 1. Strictly unlabeled 4-choice ARC-Easy prompts from validation parquet (zero labels!)
    qa_unlab_all = _load_unlabeled_arc_qa_prompts(
        ae_val_p,
        expected_bytes=int(ae["val_parquet_bytes"]),
        expected_sha256=str(ae["val_parquet_sha256"]),
        sample_count=int(ae["qa_unlabeled_items"]),
        seed=int(ae["qa_unlabeled_seed"]),
    )
    val_mod = int(prereg["zo_config"]["cal_val_mod"])
    qa_unlab_fit = [x for i, x in enumerate(qa_unlab_all) if (i % val_mod) != 0]
    qa_unlab_val = [x for i, x in enumerate(qa_unlab_all) if (i % val_mod) == 0]
    _require(len(qa_unlab_fit) == int(ae["qa_unlabeled_fit_items"]), f"qa_unlab_fit mismatch: {len(qa_unlab_fit)}")
    _require(len(qa_unlab_val) == int(ae["qa_unlabeled_val_items"]), f"qa_unlab_val mismatch: {len(qa_unlab_val)}")

    # 2. Exact S227 cal & held-out eval splits (identical 800 ARC-Easy + 300 ARC-Challenge test splits)
    arc_e_cal = _load_arc_subset(
        ae_val_p,
        expected_bytes=int(ae["val_parquet_bytes"]), expected_sha256=str(ae["val_parquet_sha256"]),
        sample_count=int(ae["cal_items"]), seed=int(ae["cal_seed"]), suite="arc_easy", split="cal",
    )
    arc_e_eval = _load_arc_subset(
        ae_tst_p,
        expected_bytes=int(ae["test_parquet_bytes"]), expected_sha256=str(ae["test_parquet_sha256"]),
        sample_count=int(ae["eval_items"]), seed=int(ae["eval_seed"]), suite="arc_easy", split="eval",
    )
    arc_c_cal = _load_arc_subset(
        ac_val_p,
        expected_bytes=int(ac["val_parquet_bytes"]), expected_sha256=str(ac["val_parquet_sha256"]),
        sample_count=int(ac["cal_items"]), seed=int(ac["cal_seed"]), suite="arc_challenge", split="cal",
    )
    arc_c_eval = _load_arc_subset(
        ac_tst_p,
        expected_bytes=int(ac["test_parquet_bytes"]), expected_sha256=str(ac["test_parquet_sha256"]),
        sample_count=int(ac["eval_items"]), seed=int(ac["eval_seed"]), suite="arc_challenge", split="eval",
    )

    wt_root = _wt2_snapshot_dir() / "wikitext-2-raw-v1"
    wt_val_p = wt_root / "validation-00000-of-00001.parquet"
    wt_tst_p = wt_root / "test-00000-of-00001.parquet"
    _require(_resolve_hf_blob_regular(wt_val_p) != _resolve_hf_blob_regular(wt_tst_p), "WT2 val/test resolved to same blob")
    wt_cal_all = _load_wt2_sequences(
        wt_val_p,
        expected_bytes=int(w_cfg["val_parquet_bytes"]), expected_sha256=str(w_cfg["val_parquet_sha256"]),
        tok=tok, num_seqs=int(w_cfg["cal_seqs"]), seq_len=int(w_cfg["seq_len"]), seed=int(w_cfg["cal_seed"]),
    )
    wt_eval = _load_wt2_sequences(
        wt_tst_p,
        expected_bytes=int(w_cfg["test_parquet_bytes"]), expected_sha256=str(w_cfg["test_parquet_sha256"]),
        tok=tok, num_seqs=int(w_cfg["eval_seqs"]), seq_len=int(w_cfg["seq_len"]), seed=int(w_cfg["eval_seed"]),
    )
    wt_cal_fit = [seq for i, seq in enumerate(wt_cal_all) if (i % 5) != 0]
    wt_cal_val = [seq for i, seq in enumerate(wt_cal_all) if (i % 5) == 0]
    _require(len(wt_cal_fit) == int(w_cfg["cal_fit_seqs"]), f"wt_cal_fit mismatch: {len(wt_cal_fit)}")
    _require(len(wt_cal_val) == int(w_cfg["cal_val_seqs"]), f"wt_cal_val mismatch: {len(wt_cal_val)}")

    # 3. Strict 3-way disjointness across ALL cal pools (qa_unlab + sup_cal) vs eval
    cal_items = [*arc_e_cal, *arc_c_cal]
    eval_items = [*arc_e_eval, *arc_c_eval]
    all_cal_pool = [*cal_items, *qa_unlab_all]
    _require(not ({str(x["item_id"]) for x in all_cal_pool} & {str(x["item_id"]) for x in eval_items}), "cal/eval item_id leak")
    _require(not ({str(x["source_id"]) for x in all_cal_pool} & {str(x["source_id"]) for x in eval_items}), "cal/eval source_id leak")
    cal_sigs = {(str(x["question"]).strip().lower(), tuple(x["options"])) for x in all_cal_pool}
    eval_sigs = {(str(x["question"]).strip().lower(), tuple(x["options"])) for x in eval_items}
    _require(not (cal_sigs & eval_sigs), "cal/eval question+options leak")
    qa_unlab_q = {str(x["question"]).strip().lower() for x in qa_unlab_all}
    eval_q = {str(x["question"]).strip().lower() for x in eval_items}
    _require(not (qa_unlab_q & eval_q), "qa_unlab/eval question text leak")

    for seq in (*wt_cal_all, *wt_eval):
        validate_bos_guard(seq, bos_id=QWEN2_BOS_TOKEN_ID, label="wt2_seq")

    return {
        "qa_unlab_fit": qa_unlab_fit,
        "qa_unlab_val": qa_unlab_val,
        "cal": cal_items,
        "eval": eval_items,
        "wt_cal_all": wt_cal_all,
        "wt_cal_fit": wt_cal_fit,
        "wt_cal_val": wt_cal_val,
        "wt_eval": wt_eval,
    }


def _eval_lm_head_choice_logits(
    h_norm: Any,
    w_emb: Any,
    choice_ids_t: Any,
    head_spec: dict[str, Any] | None,
    head_rmat: Any | None,
) -> Any:
    """Exact 4-way choice-token head_logprobs logits matching _eval_lm_head_logits(...)[:, choice_ids_t]."""
    import torch
    import torch.nn.functional as f_nn

    w_c = w_emb.index_select(0, choice_ids_t)
    lg = f_nn.linear(h_norm, w_c).float()
    if head_spec is not None and head_rmat is not None:
        z = torch.matmul(h_norm.float(), head_spec["V_f32"])
        zr = float(head_spec["alpha"]) * torch.matmul(z, head_rmat.t())
        w_u_c = head_spec["W_U_f32"].index_select(0, choice_ids_t)
        lg = lg + torch.matmul(zr, w_u_c.t())
    return lg


def build_readout_lora_specs_unlabeled_qa(
    weights: dict[str, Any],
    qa_fit_prompts: Sequence[dict[str, Any]],
    choice_token_ids: Sequence[int],
    prereg: dict[str, Any],
    dev: Any,
    *,
    mid_overrides: dict[int, dict[str, Any]] | None = None,
    lctc: dict[int, dict[int, Any]] | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_items: int = 16,
) -> tuple[dict[str, Any], dict[str, Any], list[tuple[Any, str, int]], int]:
    """Build strictly zero-label (U, V) readout bases (d=856) from unlabeled 4-choice QA cal_fit prompts ONLY.

    Simultaneously builds:
      - specs_qa_lq_k2: K=2+LoopQuant activations + K=2 vs K=1 hidden shift + centered choice/option embeddings
      - specs_qa_base_k1: pure native K=1 unlabeled QA subspace (zero K=2 leakage) for R5_K1_QA_ENT.
    """
    import torch

    for rec in qa_fit_prompts:
        _assert_unlabeled_qa_item(rec, label=str(rec.get("item_id", "basis")))

    lcfg = prereg["lora_config"]
    lora_layers = [int(x) for x in lcfg["layers"]]
    projs = [str(p) for p in lcfg["projections"]]
    rank = int(lcfg["rank"])
    alpha_rel = float(lcfg["alpha_rel"])
    r_head = int(lcfg["lm_head_rank"])
    alpha_head = float(lcfg["lm_head_alpha"])
    w_delta = float(lcfg["basis_delta_weight"])
    w_choice_emb = float(lcfg["basis_choice_emb_weight"])
    w_last = float(lcfg["basis_last_pos_weight"])
    max_down_tok = int(lcfg["basis_max_down_tokens"])

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(lora_layers)
    n_layers = len(weights["layers"])

    layers = weights["layers"]
    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    inv_freq = weights["inv_freq"]
    d_hid = int(w_emb.shape[1])
    d_q = int(layers[lora_layers[0]]["q_proj"].shape[0])
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    cov_in_k2: dict[tuple[int, str], Any] = {}
    cov_out_k2: dict[tuple[int, str], Any] = {}
    down_samps_k2: dict[int, list[Any]] = {li: [] for li in lora_layers}
    cov_in_k1: dict[tuple[int, str], Any] = {}
    cov_out_k1: dict[tuple[int, str], Any] = {}
    down_samps_k1: dict[int, list[Any]] = {li: [] for li in lora_layers}
    for li in lora_layers:
        cov_in_k2[(li, "o_proj")] = torch.zeros((d_q, d_q), device=dev, dtype=torch.float32)
        cov_out_k2[(li, "o_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_out_k2[(li, "down_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_in_k1[(li, "o_proj")] = torch.zeros((d_q, d_q), device=dev, dtype=torch.float32)
        cov_out_k1[(li, "o_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_out_k1[(li, "down_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
    cov_head_in_k2 = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
    cov_head_out_k2 = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
    cov_head_in_k1 = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
    cov_head_out_k1 = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)

    total_valid_tok = sum(len(p["prompt_ids"]) for p in qa_fit_prompts)
    down_stride = max(1, total_valid_tok // max(max_down_tok, 1))
    down_stride_k1 = max(1, total_valid_tok // max(2 * max_down_tok, 1))
    seen_tok = 0
    tot_tokens = 0

    with torch.inference_mode():
        # Centered 4-choice letter token embeddings (' A', ' B', ' C', ' D') + centered unlabeled option embeddings
        c_idx = torch.tensor([int(x) for x in choice_token_ids], device=dev, dtype=torch.long)
        c_emb = w_emb.index_select(0, c_idx).float()
        c_ctr = _unit_norm_rows_f32(c_emb - c_emb.mean(dim=0, keepdim=True))
        cov_c = w_choice_emb * (c_ctr.t() @ c_ctr)
        cov_head_out_k2 += cov_c
        cov_head_out_k1 += cov_c
        del c_idx, c_emb, c_ctr, cov_c

        for rec in qa_fit_prompts:
            opt_embs: list[Any] = []
            for o_ids in rec["opt_tok_lists"]:
                idx_t = torch.tensor(o_ids, device=dev, dtype=torch.long)
                opt_embs.append(w_emb.index_select(0, idx_t).float().mean(dim=0))
            mat_e = torch.stack(opt_embs, dim=0)
            u_e = _unit_norm_rows_f32(mat_e - mat_e.mean(dim=0, keepdim=True))
            cov_e = u_e.t() @ u_e
            cov_head_out_k2 += cov_e
            cov_head_out_k1 += cov_e
            del mat_e, u_e, cov_e

        for i0 in range(0, len(qa_fit_prompts), batch_items):
            chunk = qa_fit_prompts[i0 : i0 + batch_items]
            bsz = len(chunk)
            lens = [len(p["prompt_ids"]) for p in chunk]
            max_len = max(lens)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            key_valid = torch.zeros((bsz, max_len), device=dev, dtype=torch.bool)
            valid_flat: list[int] = []
            last_flat: list[int] = []
            for r_i, p in enumerate(chunk):
                seq = p["prompt_ids"]
                sl = len(seq)
                in_mat[r_i, :sl] = torch.tensor(seq, device=dev, dtype=torch.long)
                key_valid[r_i, :sl] = True
                base = r_i * max_len
                for pos in range(sl):
                    valid_flat.append(base + pos)
                last_flat.append(base + sl - 1)
                tot_tokens += sl

            val_t = torch.tensor(valid_flat, device=dev, dtype=torch.long)
            last_t = torch.tensor(last_flat, device=dev, dtype=torch.long)
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)

            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k1 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=mid_overrides, lctc=lctc,
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            del h_pre

            n_v = int(val_t.numel())
            pick_down = [k for k in range(n_v) if ((seen_tok + k) % down_stride == 0)]
            pick_down_k1 = [k for k in range(n_v) if ((seen_tok + k) % down_stride_k1 == 0)]
            seen_tok += n_v
            pick_t = torch.tensor(pick_down, device=dev, dtype=torch.long) if pick_down else None
            pick_t_k1 = torch.tensor(pick_down_k1, device=dev, dtype=torch.long) if pick_down_k1 else None

            def _sel(t_btd: Any, idx_flat: Any) -> Any:
                return t_btd.reshape(-1, int(t_btd.shape[-1])).index_select(0, idx_flat)

            for li in range(tail_start, n_layers):
                h_k1, c1 = _eval_qwen2_layer_capture(
                    h_k1, layers[li], cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                h_k2, c2 = _eval_qwen2_layer_capture(
                    h_k2, layers[li], cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                if li in down_samps_k2:
                    for cmap2, cmap1, key_p, k_act in (
                        (cov_in_k2, cov_in_k1, (li, "o_proj"), "o_in"),
                        (cov_out_k2, cov_out_k1, (li, "o_proj"), "o_out"),
                        (cov_out_k2, cov_out_k1, (li, "down_proj"), "down_out"),
                    ):
                        a1 = _sel(c1[k_act], val_t)
                        a2 = _sel(c2[k_act], val_t)
                        u1 = _unit_norm_rows_f32(a1)
                        u2 = _unit_norm_rows_f32(a2)
                        ud = _unit_norm_rows_f32(a2 - a1)
                        a1_l = _sel(c1[k_act], last_t)
                        a2_l = _sel(c2[k_act], last_t)
                        u1_l = _unit_norm_rows_f32(a1_l)
                        u2_l = _unit_norm_rows_f32(a2_l)
                        ud_l = _unit_norm_rows_f32(a2_l - a1_l)
                        cmap2[key_p] += (
                            u2.t() @ u2 + w_delta * (ud.t() @ ud)
                            + w_last * (u2_l.t() @ u2_l + w_delta * (ud_l.t() @ ud_l))
                        )
                        cmap1[key_p] += u1.t() @ u1 + w_last * (u1_l.t() @ u1_l)

                    if pick_t is not None and int(pick_t.numel()) > 0:
                        d2 = _sel(c2["down_in"], val_t).index_select(0, pick_t)
                        dd = d2 - _sel(c1["down_in"], val_t).index_select(0, pick_t)
                        down_samps_k2[li].append(_unit_norm_rows_f32(d2).cpu())
                        down_samps_k2[li].append(_unit_norm_rows_f32(dd).cpu())
                    d2_l = _sel(c2["down_in"], last_t)
                    dd_l = d2_l - _sel(c1["down_in"], last_t)
                    down_samps_k2[li].append(_unit_norm_rows_f32(dd_l).cpu())
                    if pick_t_k1 is not None and int(pick_t_k1.numel()) > 0:
                        d1 = _sel(c1["down_in"], val_t).index_select(0, pick_t_k1)
                        down_samps_k1[li].append(_unit_norm_rows_f32(d1).cpu())
                    down_samps_k1[li].append(_unit_norm_rows_f32(_sel(c1["down_in"], last_t)).cpu())
                del c1, c2

            hn1 = rms_norm_exact(h_k1, final_nw)
            hn2 = rms_norm_exact(h_k2, final_nw)
            a1_h = _sel(hn1, val_t)
            a2_h = _sel(hn2, val_t)
            u1_h = _unit_norm_rows_f32(a1_h)
            u2_h = _unit_norm_rows_f32(a2_h)
            ud_h = _unit_norm_rows_f32(a2_h - a1_h)
            a1_hl = _sel(hn1, last_t)
            a2_hl = _sel(hn2, last_t)
            u1_hl = _unit_norm_rows_f32(a1_hl)
            u2_hl = _unit_norm_rows_f32(a2_hl)
            ud_hl = _unit_norm_rows_f32(a2_hl - a1_hl)
            cov_head_in_k2 += (
                u2_h.t() @ u2_h + w_delta * (ud_h.t() @ ud_h)
                + w_last * (u2_hl.t() @ u2_hl + w_delta * (ud_hl.t() @ ud_hl))
            )
            cov_head_out_k2 += w_delta * (ud_h.t() @ ud_h) + w_last * (ud_hl.t() @ ud_hl)
            cov_head_in_k1 += u1_h.t() @ u1_h + w_last * (u1_hl.t() @ u1_hl)
            del in_mat, key_valid, val_t, last_t, cos, sin, h_k1, h_k2, hn1, hn2

        def _finalize(
            c_in: dict[tuple[int, str], Any],
            c_out: dict[tuple[int, str], Any],
            d_samps: dict[int, list[Any]],
            c_hin: Any,
            c_hout: Any,
        ) -> tuple[dict[str, Any], list[tuple[Any, str, int]]]:
            l_specs: dict[int, dict[str, dict[str, Any]]] = {}
            p_ord: list[tuple[Any, str, int]] = []
            for li in lora_layers:
                l_specs[li] = {}
                v_o = _top_r_from_cov_f32(c_in[(li, "o_proj")], rank)
                d_mat = torch.cat(d_samps[li], dim=0).to(dev)
                if int(d_mat.shape[0]) > 2 * max_down_tok:
                    d_mat = d_mat[: 2 * max_down_tok]
                _, _, vh_d = torch.linalg.svd(d_mat, full_matrices=(int(d_mat.shape[0]) < rank))
                v_d = vh_d[:rank].t().contiguous()
                del d_mat, vh_d

                v_by_p = {"o_proj": v_o, "down_proj": v_d}
                for p_name in projs:
                    u_mat = _top_r_from_cov_f32(c_out[(li, p_name)], rank)
                    v_mat = v_by_p[p_name]
                    w_proj = layers[li][p_name].float()
                    sub_scale = float((w_proj @ v_mat).norm().item()) / math.sqrt(float(rank))
                    alpha = alpha_rel * max(sub_scale, 1e-4)
                    l_specs[li][p_name] = {
                        "U_f32": u_mat.to(dev, dtype=torch.float32).contiguous(),
                        "V_bf16": v_mat.to(dev, dtype=torch.bfloat16).contiguous(),
                        "alpha": float(alpha),
                    }
                    p_ord.append((li, p_name, rank))

            v_head = _top_r_from_cov_f32(c_hin, r_head).to(dev, dtype=torch.float32).contiguous()
            u_head = _top_r_from_cov_f32(c_hout, r_head).to(dev, dtype=torch.float32).contiguous()
            w_u_head = torch.nn.functional.linear(u_head.to(w_emb.dtype).t(), w_emb).float().t().contiguous()
            lm_head_spec = {
                "V_f32": v_head,
                "U_f32": u_head,
                "W_U_f32": w_u_head,
                "alpha": float(alpha_head),
            }
            p_ord.append(("lm_head", "lm_head", r_head))
            return {"layers": l_specs, "lm_head": lm_head_spec}, p_ord

        specs_k2, param_order = _finalize(cov_in_k2, cov_out_k2, down_samps_k2, cov_head_in_k2, cov_head_out_k2)
        specs_k1, param_order_k1 = _finalize(cov_in_k1, cov_out_k1, down_samps_k1, cov_head_in_k1, cov_head_out_k1)
        _require(param_order == param_order_k1, "QA LF K2 vs K1 param_order mismatch")
        del cov_in_k2, cov_out_k2, down_samps_k2, cov_head_in_k2, cov_head_out_k2
        del cov_in_k1, cov_out_k1, down_samps_k1, cov_head_in_k1, cov_head_out_k1

    expected_dim = sum(r * r for _, _, r in param_order)
    _require(expected_dim == int(lcfg["trainable_params"]), f"Trainable params mismatch: {expected_dim} != {lcfg['trainable_params']}")
    return specs_k2, specs_k1, param_order, tot_tokens


def hoist_wt2_states_s231(
    weights: dict[str, Any],
    wt_seqs: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    lq_mid_layers: dict[int, dict[str, Any]],
    lq_lctc: dict[int, dict[int, Any]],
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_seqs: int = 16,
) -> tuple[dict[str, Any], int]:
    """Hoist H15 (LQ K=2 & Base K=1) on unlabeled WT2 sequences for joint KL+WT2 and WT2 val-cap checks."""
    import torch

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])

    layers = weights["layers"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    h15_lq_k2_list: list[Any] = []
    h15_base_k1_list: list[Any] = []
    tot_tokens = 0

    with torch.inference_mode():
        for b0 in range(0, len(wt_seqs), batch_seqs):
            chunk = wt_seqs[b0 : b0 + batch_seqs]
            bsz = len(chunk)
            seq_len = len(chunk[0])
            in_mat = torch.tensor(chunk, device=dev, dtype=torch.long)
            cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)

            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_k1 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=lq_mid_layers, lctc=lq_lctc,
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_lq_k2_list.append(h15_k2.detach().cpu())
            h15_base_k1_list.append(h15_k1.detach().cpu())
            tot_tokens += int(bsz * seq_len)
            del in_mat, cos, sin, h_pre, h15_k1, h15_k2

    return {
        "wt_ids": torch.tensor(wt_seqs, dtype=torch.long),
        "h15_lq_k2": torch.cat(h15_lq_k2_list, dim=0),
        "h15_base_k1": torch.cat(h15_base_k1_list, dim=0),
    }, tot_tokens


def hoist_qa_choice_states(
    weights: dict[str, Any],
    qa_prompts: Sequence[dict[str, Any]],
    choice_token_ids: Sequence[int],
    prereg: dict[str, Any],
    dev: Any,
    *,
    lq_mid_layers: dict[int, dict[str, Any]],
    lq_lctc: dict[int, dict[int, Any]],
    noise_seed: int,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_items: int = 32,
) -> tuple[dict[str, Any], int]:
    """Hoist H15 (LQ K=2 & Base K=1) + frozen teacher p_{K=1}(A..D|q) + deranged R5 noise targets on unlabeled QA prompts."""
    import torch
    import torch.nn.functional as f_nn

    for rec in qa_prompts:
        _assert_unlabeled_qa_item(rec, label=str(rec.get("item_id", "hoist")))

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])

    layers = weights["layers"]
    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    d_hid = int(w_emb.shape[1])
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)
    choice_ids_t = torch.tensor([int(x) for x in choice_token_ids], device=dev, dtype=torch.long)

    n_items = len(qa_prompts)
    seq_lens = [len(p["prompt_ids"]) for p in qa_prompts]
    t_max = max(seq_lens)

    h15_lq_k2_cpu = torch.zeros((n_items, t_max, d_hid), dtype=torch.bfloat16)
    h15_base_k1_cpu = torch.zeros((n_items, t_max, d_hid), dtype=torch.bfloat16)
    t_logits_cpu = torch.zeros((n_items, 4), dtype=torch.float32)
    t_p_cpu = torch.zeros((n_items, 4), dtype=torch.float32)
    t_logp_cpu = torch.zeros((n_items, 4), dtype=torch.float32)
    noise_p_cpu = torch.zeros((n_items, 4), dtype=torch.float32)
    noise_logp_cpu = torch.zeros((n_items, 4), dtype=torch.float32)

    rng_noise = random.Random(int(noise_seed))
    tot_tokens = 0

    with torch.inference_mode():
        for i0 in range(0, n_items, batch_items):
            i1 = min(n_items, i0 + batch_items)
            chunk = qa_prompts[i0:i1]
            bsz = len(chunk)
            t_ch = max(len(p["prompt_ids"]) for p in chunk)
            in_mat = torch.full((bsz, t_ch), pad_id, device=dev, dtype=torch.long)
            key_valid = torch.zeros((bsz, t_ch), device=dev, dtype=torch.bool)
            last_pos = torch.zeros((bsz,), device=dev, dtype=torch.long)
            for r_i, p in enumerate(chunk):
                seq = p["prompt_ids"]
                sl = len(seq)
                in_mat[r_i, :sl] = torch.tensor(seq, device=dev, dtype=torch.long)
                key_valid[r_i, :sl] = True
                last_pos[r_i] = sl - 1
                tot_tokens += sl

            cos, sin = _rope_cos_sin(t_ch, inv_freq, bsz)

            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_k1 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                mid_overrides=lq_mid_layers, lctc=lq_lctc,
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_out_k1 = eval_layer_range(
                h15_k1, layers, tail_start, n_layers, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_last_k1 = h_out_k1[torch.arange(bsz, device=dev), last_pos, :]
            hn_last_k1 = rms_norm_exact(h_last_k1, final_nw)
            lg_k1 = _eval_lm_head_choice_logits(hn_last_k1, w_emb, choice_ids_t, None, None)
            logp_k1 = f_nn.log_softmax(lg_k1, dim=-1)
            p_k1 = torch.exp(logp_k1)

            h15_lq_k2_cpu[i0:i1, :t_ch, :] = h15_k2.detach().cpu()
            h15_base_k1_cpu[i0:i1, :t_ch, :] = h15_k1.detach().cpu()
            t_logits_cpu[i0:i1] = lg_k1.detach().cpu()
            t_p_cpu[i0:i1] = p_k1.detach().cpu()
            t_logp_cpu[i0:i1] = logp_k1.detach().cpu()

            for r_i in range(bsz):
                shift = rng_noise.randint(1, 3)
                noise_p_cpu[i0 + r_i] = torch.roll(t_p_cpu[i0 + r_i], shifts=shift, dims=0)
                noise_logp_cpu[i0 + r_i] = torch.roll(t_logp_cpu[i0 + r_i], shifts=shift, dims=0)

            del in_mat, key_valid, last_pos, cos, sin, h_pre, h15_k1, h15_k2, h_out_k1, h_last_k1, hn_last_k1, lg_k1, logp_k1, p_k1

    return {
        "n_items": n_items,
        "seq_lens": seq_lens,
        "choice_token_ids": [int(x) for x in choice_token_ids],
        "h15_lq_k2": h15_lq_k2_cpu,
        "h15_base_k1": h15_base_k1_cpu,
        "teacher_logits_k1": t_logits_cpu,
        "teacher_p_k1": t_p_cpu,
        "teacher_logp_k1": t_logp_cpu,
        "noise_p_target": noise_p_cpu,
        "noise_logp_target": noise_logp_cpu,
        "runtime_label_guard_checked": True,
    }, tot_tokens


def eval_qa_choice_batch(
    weights: dict[str, Any],
    tail_start: int,
    h15_sub_gpu: Any,
    attn_mask_gpu: Any,
    last_pos_gpu: Any,
    choice_ids_t: Any,
    t_p_gpu: Any,
    t_logp_gpu: Any,
    noise_p_gpu: Any,
    noise_logp_gpu: Any,
    lora_specs: dict[str, Any] | None,
    adapters: dict[str, Any] | None,
    tokens_unpadded: int,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[list[float], list[float], list[float], int]:
    """Evaluate exact 4-way choice-logit head_logprobs KL, entropy H, and R5 noise-KL (0 B autograd)."""
    import torch
    import torch.nn.functional as f_nn

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    bsz, seq_len, _ = h15_sub_gpu.shape

    cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)
    l_specs = lora_specs["layers"] if lora_specs is not None else None
    h_spec = lora_specs["lm_head"] if lora_specs is not None else None
    l_rmats = adapters["layers"] if adapters is not None else None
    h_rmat = adapters["lm_head"] if adapters is not None else None

    h = eval_layer_range(
        h15_sub_gpu, layers, tail_start, len(layers), cos, sin,
        lora_specs_by_layer=l_specs, lora_rmats_by_layer=l_rmats,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    h_last = h[torch.arange(bsz, device=h.device), last_pos_gpu, :]
    h_norm = rms_norm_exact(h_last, final_nw)
    lg = _eval_lm_head_choice_logits(h_norm, w_emb, choice_ids_t, h_spec, h_rmat)
    log_p = f_nn.log_softmax(lg, dim=-1)
    p = torch.exp(log_p)

    kl_t = (t_p_gpu * (t_logp_gpu - log_p)).sum(dim=-1)
    _require(float(kl_t.min().item()) >= -1e-4, f"Negative 4-choice KL anomaly: {float(kl_t.min().item())}")
    kl_t = kl_t.clamp_min(0.0)

    ent_t = (-(p * log_p).sum(dim=-1)).clamp_min(0.0)
    noise_kl_t = (noise_p_gpu * (noise_logp_gpu - log_p)).sum(dim=-1).clamp_min(0.0)

    kl_list = [float(x) for x in kl_t.detach().cpu().tolist()]
    ent_list = [float(x) for x in ent_t.detach().cpu().tolist()]
    nkl_list = [float(x) for x in noise_kl_t.detach().cpu().tolist()]
    del cos, sin, h, h_last, h_norm, lg, log_p, p, kl_t, ent_t, noise_kl_t
    return kl_list, ent_list, nkl_list, int(tokens_unpadded)


def _slice_qa_hoist_to_gpu(
    qa_hoist: dict[str, Any],
    h15_key: str,
    idxs: Sequence[int],
    dev: Any,
) -> dict[str, Any]:
    import torch

    idx_t = torch.tensor(list(idxs), dtype=torch.long)
    seq_lens = [int(qa_hoist["seq_lens"][i]) for i in idxs]
    t_mb = max(seq_lens)
    bsz = len(idxs)
    h15_sub = qa_hoist[h15_key].index_select(0, idx_t)[:, :t_mb, :].to(dev)
    key_valid = torch.zeros((bsz, t_mb), device=dev, dtype=torch.bool)
    last_pos = torch.zeros((bsz,), device=dev, dtype=torch.long)
    for r_i, sl in enumerate(seq_lens):
        key_valid[r_i, :sl] = True
        last_pos[r_i] = sl - 1
    attn_mask = _make_causal_pad_mask(key_valid, t_mb)
    choice_ids_t = torch.tensor(qa_hoist["choice_token_ids"], device=dev, dtype=torch.long)
    return {
        "h15": h15_sub,
        "attn_mask": attn_mask,
        "last_pos": last_pos,
        "choice_ids_t": choice_ids_t,
        "t_p": qa_hoist["teacher_p_k1"].index_select(0, idx_t).to(dev),
        "t_logp": qa_hoist["teacher_logp_k1"].index_select(0, idx_t).to(dev),
        "noise_p": qa_hoist["noise_p_target"].index_select(0, idx_t).to(dev),
        "noise_logp": qa_hoist["noise_logp_target"].index_select(0, idx_t).to(dev),
        "tokens_unpadded": int(sum(seq_lens)),
    }


def eval_qa_choice_split_chunked(
    weights: dict[str, Any],
    tail_start: int,
    qa_hoist: dict[str, Any],
    h15_key: str,
    lora_specs: dict[str, Any] | None,
    adapters: dict[str, Any] | None,
    dev: Any,
    *,
    sub_batch: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[list[float], list[float], list[float], int]:
    _require(qa_hoist.get("runtime_label_guard_checked") is True, "QA hoist failed runtime zero-label guard")
    n_tot = int(qa_hoist["n_items"])
    kl_all: list[float] = []
    ent_all: list[float] = []
    nkl_all: list[float] = []
    tot_tok = 0
    for i0 in range(0, n_tot, sub_batch):
        i1 = min(n_tot, i0 + sub_batch)
        mb = _slice_qa_hoist_to_gpu(qa_hoist, h15_key, list(range(i0, i1)), dev)
        kl_c, ent_c, nkl_c, tk = eval_qa_choice_batch(
            weights, tail_start, mb["h15"], mb["attn_mask"], mb["last_pos"], mb["choice_ids_t"],
            mb["t_p"], mb["t_logp"], mb["noise_p"], mb["noise_logp"],
            lora_specs, adapters, mb["tokens_unpadded"],
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        kl_all.extend(kl_c)
        ent_all.extend(ent_c)
        nkl_all.extend(nkl_c)
        tot_tok += tk
        del mb
    return kl_all, ent_all, nkl_all, tot_tok


# ---------------------------------------------------------------------------
# Step-0 ZO-BOLT Variance-Cut, Q-RGE2 Bias, & 4-Choice head_logprobs SNR
# ---------------------------------------------------------------------------

def run_step0_diagnostics_s231(
    weights: dict[str, Any],
    tail_start: int,
    qa_fit_hoist: dict[str, Any],
    wt_fit_hoist: dict[str, Any],
    lora_specs: dict[str, Any],
    param_order: Sequence[tuple[Any, str, int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, float], int]:
    """Measure Step-0 ZO-BOLT 1/mu^2 var cut, Q-RGE2 vs Q-RGE1 bias, & explicit 4-choice QA SNRs."""
    import torch

    _require(qa_fit_hoist.get("runtime_label_guard_checked") is True, "Step-0 QA hoist failed label guard")
    zcfg = prereg["zo_config"]
    dim = sum(r * r for _, _, r in param_order)
    k_diag = int(zcfg["diag_k_dirs"])
    mu = float(zcfg["fd_mu"])
    q_bits = int(zcfg["quzo_bits"])
    q_off = int(zcfg["quzo_seed_offset"])
    b_qa = min(int(zcfg["qa_zo_batch_items"]), max(4, int(qa_fit_hoist["n_items"]) // 2))
    b_wt = min(int(zcfg["wt_joint_batch_seqs"]), max(2, int(wt_fit_hoist["wt_ids"].shape[0]) // 2))
    wt_w = float(zcfg["qa_kl_wt2_weight"])
    seed0 = int(zcfg["seed_base_offset"]) + 777

    n_qa = int(qa_fit_hoist["n_items"])
    n_mb_qa = max(2, n_qa // b_qa)
    qa_slices = [list(range(i * b_qa, (i + 1) * b_qa)) for i in range(n_mb_qa)]
    n_wt = int(wt_fit_hoist["wt_ids"].shape[0])
    n_mb_wt = max(2, n_wt // b_wt)
    wt_slices = [(i * b_wt, (i + 1) * b_wt) for i in range(n_mb_wt)]

    tot_tokens = 0
    with torch.inference_mode():
        # Step-0 unperturbed baseline mean 4-choice KL & entropy across qa_fit
        kl0_all, ent0_all, _, tk0 = eval_qa_choice_split_chunked(
            weights, tail_start, qa_fit_hoist, "h15_lq_k2", lora_specs, None, dev, sub_batch=max(b_qa, 16),
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        tot_tokens += tk0
        mean_kl0 = sum(kl0_all) / float(len(kl0_all))
        mean_ent0 = sum(ent0_all) / float(len(ent0_all))

        dirs = sample_zo_directions(dim, k_diag, seed0, dev, orthogonal=True)
        matched_kl: list[float] = []
        mismatched_kl: list[float] = []
        da_kl: list[float] = []
        db_kl: list[float] = []
        da_ent: list[float] = []
        db_ent: list[float] = []
        da_klwt: list[float] = []
        db_klwt: list[float] = []
        u1u1_list: list[float] = []
        u1u2_list: list[float] = []

        for k_i in range(k_diag):
            u = dirs[:, k_i]
            s1 = seed0 + k_i * 73 + 11
            u1 = stochastic_round_quzo_torch(u, q_bits, s1)
            u2 = stochastic_round_quzo_torch(u, q_bits, s1 + q_off)
            u1u1_list.append(float((u1 * u1).sum().item()) / float(dim))
            u1u2_list.append(float((u1 * u2).sum().item()) / float(dim))

            mb_a = _slice_qa_hoist_to_gpu(qa_fit_hoist, "h15_lq_k2", qa_slices[k_i % n_mb_qa], dev)
            mb_b = _slice_qa_hoist_to_gpu(qa_fit_hoist, "h15_lq_k2", qa_slices[(k_i + 1) % n_mb_qa], dev)
            w0, w1 = wt_slices[k_i % n_mb_wt]
            wt_h_a = wt_fit_hoist["h15_lq_k2"][w0:w1].to(dev)
            wt_ids_a = wt_fit_hoist["wt_ids"][w0:w1].to(dev)

            ad_p = unpack_theta_to_adapters(mu * u1, param_order)
            ad_m = unpack_theta_to_adapters(-mu * u1, param_order)

            kl_p, ent_p, _, tk1 = eval_qa_choice_batch(
                weights, tail_start, mb_a["h15"], mb_a["attn_mask"], mb_a["last_pos"], mb_a["choice_ids_t"],
                mb_a["t_p"], mb_a["t_logp"], mb_a["noise_p"], mb_a["noise_logp"],
                lora_specs, ad_p, mb_a["tokens_unpadded"],
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            kl_m, ent_m, _, tk2 = eval_qa_choice_batch(
                weights, tail_start, mb_a["h15"], mb_a["attn_mask"], mb_a["last_pos"], mb_a["choice_ids_t"],
                mb_a["t_p"], mb_a["t_logp"], mb_a["noise_p"], mb_a["noise_logp"],
                lora_specs, ad_m, mb_a["tokens_unpadded"],
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            kl_mb, _, _, tk3 = eval_qa_choice_batch(
                weights, tail_start, mb_b["h15"], mb_b["attn_mask"], mb_b["last_pos"], mb_b["choice_ids_t"],
                mb_b["t_p"], mb_b["t_logp"], mb_b["noise_p"], mb_b["noise_logp"],
                lora_specs, ad_m, mb_b["tokens_unpadded"],
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            wt_p, _, tkw1 = eval_wt2_lf_batch(
                weights, tail_start, wt_h_a, wt_ids_a, lora_specs, ad_p, need_kl=False,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            wt_m, _, tkw2 = eval_wt2_lf_batch(
                weights, tail_start, wt_h_a, wt_ids_a, lora_specs, ad_m, need_kl=False,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += tk1 + tk2 + tk3 + tkw1 + tkw2
            del mb_a, mb_b, wt_h_a, wt_ids_a

            def _mp(vals: list[float], par: int | None) -> float:
                sub = vals if par is None else [v for i, v in enumerate(vals) if (i % 2) == par]
                return sum(sub) / float(len(sub))

            matched_kl.append((-_mp(kl_p, None) + _mp(kl_m, None)) / (2.0 * mu))
            mismatched_kl.append((-_mp(kl_p, None) + _mp(kl_mb, None)) / (2.0 * mu))

            da_kl.append((-_mp(kl_p, 0) + _mp(kl_m, 0)) / (2.0 * mu))
            db_kl.append((-_mp(kl_p, 1) + _mp(kl_m, 1)) / (2.0 * mu))
            da_ent.append((-_mp(ent_p, 0) + _mp(ent_m, 0)) / (2.0 * mu))
            db_ent.append((-_mp(ent_p, 1) + _mp(ent_m, 1)) / (2.0 * mu))
            da_klwt.append((-(_mp(kl_p, 0) + wt_w * _mp(wt_p, 0)) + (_mp(kl_m, 0) + wt_w * _mp(wt_m, 0))) / (2.0 * mu))
            db_klwt.append((-(_mp(kl_p, 1) + wt_w * _mp(wt_p, 1)) + (_mp(kl_m, 1) + wt_w * _mp(wt_m, 1))) / (2.0 * mu))

        del dirs

    def _var(xs: list[float]) -> float:
        m = sum(xs) / float(len(xs))
        return sum((x - m) ** 2 for x in xs) / float(len(xs))

    v_match = _var(matched_kl)
    v_mis = _var(mismatched_kl)
    mean_u1u1 = sum(u1u1_list) / float(len(u1u1_list))
    mean_u1u2 = sum(u1u2_list) / float(len(u1u2_list))
    return {
        "k_diag": float(k_diag),
        "step0_mean_qa_kl_nats": _require_finite(mean_kl0, "mean_kl0"),
        "step0_mean_qa_ent_nats": _require_finite(mean_ent0, "mean_ent0"),
        "zobolt_qa_kl_matched_fd_var": _require_finite(v_match, "v_match"),
        "zobolt_qa_kl_mismatched_fd_var": _require_finite(v_mis, "v_mis"),
        "zobolt_var_cut_ratio": _require_finite(v_mis / max(v_match, 1e-12), "var_cut"),
        "qrge1_mean_u1u1_over_d": _require_finite(mean_u1u1, "u1u1"),
        "qrge2_mean_u1u2_over_d": _require_finite(mean_u1u2, "u1u2"),
        "qrge1_abs_diag_bias": _require_finite(abs(mean_u1u1 - 1.0), "qrge1_bias"),
        "qrge2_abs_diag_bias": _require_finite(abs(mean_u1u2 - 1.0), "qrge2_bias"),
        "step0_snr_qa_choice_kl": _require_finite(_split_half_snr(da_kl, db_kl), "snr_qa_kl"),
        "step0_snr_qa_choice_ent": _require_finite(_split_half_snr(da_ent, db_ent), "snr_qa_ent"),
        "step0_snr_qa_choice_kl_wt2": _require_finite(_split_half_snr(da_klwt, db_klwt), "snr_qa_kl_wt2"),
    }, tot_tokens


# ---------------------------------------------------------------------------
# Zero-Backprop Label-Free 4-Choice QA Trainer (KL, ENT, KL+WT2, NOISE, K1_ENT)
# ---------------------------------------------------------------------------

def train_lf_qa_zo_arm(
    arm_name: str,
    weights: dict[str, Any],
    tail_start: int,
    qa_fit_hoist: dict[str, Any],
    qa_val_hoist: dict[str, Any],
    wt_fit_hoist: dict[str, Any],
    wt_val_hoist: dict[str, Any],
    lora_specs: dict[str, Any],
    param_order: Sequence[tuple[Any, str, int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    seed_id: int,
    arm_mode: str,
    h15_key: str,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any], int]:
    """Train one 0 B-backprop strictly zero-label 4-choice QA head_logprobs ZO-BOLT arm."""
    import torch

    _require(qa_fit_hoist.get("runtime_label_guard_checked") is True, f"{arm_name}: qa_fit missing label guard")
    _require(qa_val_hoist.get("runtime_label_guard_checked") is True, f"{arm_name}: qa_val missing label guard")

    zcfg = prereg["zo_config"]
    dim = sum(r * r for _, _, r in param_order)
    block_sizes = [r * r for _, _, r in param_order]
    block_slices: list[tuple[int, int]] = []
    cur_off = 0
    for bs in block_sizes:
        block_slices.append((cur_off, cur_off + bs))
        cur_off += bs
    n_blocks = len(block_sizes)

    n_steps = int(zcfg["n_steps"])
    k_pairs = int(zcfg["k_pairs"])
    mu = float(zcfg["fd_mu"])
    b_qa = min(int(zcfg["qa_zo_batch_items"]), int(qa_fit_hoist["n_items"]))
    b_wt = min(int(zcfg["wt_joint_batch_seqs"]), int(wt_fit_hoist["wt_ids"].shape[0]))
    wt_w = float(zcfg["qa_kl_wt2_weight"])
    noise_perm_w = float(zcfg["noise_choice_perm_weight"])
    ddc_clip = float(zcfg["ddc_clip"])
    q_bits = int(zcfg["quzo_bits"])
    q_off = int(zcfg["quzo_seed_offset"])
    beta_mom = float(zcfg["beta_mom"])
    beta_pre = float(zcfg["beta_precond"])
    pre_min = float(zcfg["precond_min"])
    pre_max = float(zcfg["precond_max"])
    max_theta_norm = float(zcfg["max_theta_norm"])
    val_every = int(zcfg["cal_val_every"])
    val_wt_cap_delta = float(zcfg["lf_cal_val_wt_cap_delta"])
    l2_weight = float(zcfg["l2_weight"])
    r5_req_nz = bool(zcfg["r5_require_nonzero_step"])
    run_seed_base = int(zcfg["seed_base_offset"]) + int(seed_id) * int(zcfg["seed_base_stride"])

    need_wt_fit = (arm_mode == "lf_qa_kl_wt2")
    is_noise = (arm_mode == "r5_noise_choice")

    wt_fit_h15_cpu = wt_fit_hoist[h15_key]
    wt_fit_ids_cpu = wt_fit_hoist["wt_ids"]
    wt_val_h15_gpu = wt_val_hoist[h15_key].to(dev)
    wt_val_ids_gpu = wt_val_hoist["wt_ids"].to(dev)
    n_qa_fit = int(qa_fit_hoist["n_items"])
    n_wt_fit = int(wt_fit_ids_cpu.shape[0])

    tot_tokens = 0
    theta = torch.zeros((dim,), device=dev, dtype=torch.float32)
    mom = torch.zeros((dim,), device=dev, dtype=torch.float32)
    block_v = torch.ones((n_blocks,), device=dev, dtype=torch.float32)

    def _scalar_obj(
        kl_v: list[float],
        ent_v: list[float],
        nkl_v: list[float],
        wt_v: list[float] | None,
        ws: list[float],
        tn2: float,
        parity: int | None,
    ) -> float:
        idxs = list(range(len(kl_v))) if parity is None else [i for i in range(len(kl_v)) if (i % 2) == parity]
        w_sub = [ws[i] for i in idxs]
        l2_pen = l2_weight * (tn2 / float(max(dim, 1)))
        if arm_mode == "lf_qa_kl":
            return -_weighted_mean([kl_v[i] for i in idxs], w_sub) - l2_pen
        if arm_mode == "lf_qa_ent":
            return -_weighted_mean([ent_v[i] for i in idxs], w_sub) - l2_pen
        if arm_mode == "lf_qa_kl_wt2":
            _require(wt_v is not None, "Missing WT2 vector in lf_qa_kl_wt2")
            w_idxs = list(range(len(wt_v))) if parity is None else [i for i in range(len(wt_v)) if (i % 2) == parity]
            wt_m = sum(wt_v[i] for i in w_idxs) / float(len(w_idxs))
            return -(_weighted_mean([kl_v[i] for i in idxs], w_sub) + wt_w * wt_m) - l2_pen
        if arm_mode == "r5_noise_choice":
            # Maximize KL from teacher K=1 AND match permuted wrong choice distribution (zero labels!)
            vals = [kl_v[i] - noise_perm_w * nkl_v[i] for i in idxs]
            return _weighted_mean(vals, w_sub) - l2_pen
        raise GateFailureError(f"Unknown label-free QA mode: {arm_mode}")

    with torch.inference_mode():
        # Unsupervised BOLT per-prompt difficulty weights at theta=0
        base_kl, base_ent, _, tk_bf = eval_qa_choice_split_chunked(
            weights, tail_start, qa_fit_hoist, h15_key, lora_specs, None, dev, sub_batch=max(b_qa, 16),
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        tot_tokens += tk_bf

        if is_noise:
            bolt_w = [1.0 for _ in range(n_qa_fit)]
        else:
            gamma = float(zcfg["bolt_gamma"])
            w_min = float(zcfg["bolt_w_min"])
            w_max = float(zcfg["bolt_w_max"])
            sig = base_ent if arm_mode == "lf_qa_ent" else base_kl
            m_sig = max(sum(sig) / float(len(sig)), 1e-6)
            raw_w = [max(w_min, min(w_max, (max(x, 1e-6) / m_sig) ** gamma)) for x in sig]
            mw = max(sum(raw_w) / float(len(raw_w)), 1e-8)
            bolt_w = [x / mw for x in raw_w]

        def _eval_val(th_vec: Any) -> dict[str, float]:
            nonlocal tot_tokens
            ad = unpack_theta_to_adapters(th_vec, param_order)
            v_kl, v_ent, v_nkl, tk_vq = eval_qa_choice_split_chunked(
                weights, tail_start, qa_val_hoist, h15_key, lora_specs, ad, dev, sub_batch=32,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += tk_vq
            wnll, tk_vw = eval_wt2_hoisted_slice(
                weights, tail_start, wt_val_h15_gpu, wt_val_ids_gpu, lora_specs, ad,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += tk_vw
            m_kl = sum(v_kl) / float(len(v_kl))
            m_ent = sum(v_ent) / float(len(v_ent))
            m_nkl = sum(v_nkl) / float(len(v_nkl))
            m_ppl = math.exp(min(wnll, 30.0))
            if arm_mode == "lf_qa_kl":
                sel = -m_kl
            elif arm_mode == "lf_qa_ent":
                sel = -m_ent
            elif arm_mode == "lf_qa_kl_wt2":
                sel = -(m_kl + wt_w * wnll)
            else:
                sel = m_kl - noise_perm_w * m_nkl
            return {
                "qa_val_kl": _require_finite(m_kl, "val_kl"),
                "qa_val_ent": _require_finite(m_ent, "val_ent"),
                "qa_val_noise_kl": _require_finite(m_nkl, "val_nkl"),
                "wt_val_nll": _require_finite(wnll, "val_wt_nll"),
                "wt_val_ppl": _require_finite(m_ppl, "val_wt_ppl"),
                "sel_score": _require_finite(sel, "val_sel"),
            }

        val0 = _eval_val(theta)
        wt_cap = val0["wt_val_ppl"] + val_wt_cap_delta
        best_theta = theta.clone()
        best_val = dict(val0)
        best_step = 0
        best_nz_theta: Any | None = None
        best_nz_val: dict[str, float] | None = None
        best_nz_step = 0

        qa_sorted = sorted(range(n_qa_fit), key=lambda i: int(qa_fit_hoist["seq_lens"][i]))
        n_batches_ep = max(1, n_qa_fit // b_qa)
        n_strata = min(3, n_batches_ep)
        strata_size = max(b_qa, (n_qa_fit + n_strata - 1) // n_strata)
        alpha_step = float(zcfg["alpha_init"])
        accepted = 0
        zero_grad_steps = 0
        pooled_da: list[float] = []
        pooled_db: list[float] = []
        step_obj_series: list[float] = []
        step_snr_series: list[float] = []
        qrge_dots: list[float] = []

        for step_i in range(n_steps):
            ep = step_i // n_batches_ep
            b_in_ep = step_i % n_batches_ep
            rng_ep = random.Random(run_seed_base + ep * 131 + 7)
            ep_batches: list[list[int]] = []
            for st_i in range(0, n_qa_fit, strata_size):
                chunk_s = list(qa_sorted[st_i : st_i + strata_size])
                rng_ep.shuffle(chunk_s)
                for b0 in range(0, len(chunk_s), b_qa):
                    b_sub = chunk_s[b0 : b0 + b_qa]
                    if len(b_sub) >= 4:
                        ep_batches.append(b_sub)
            rng_ep.shuffle(ep_batches)
            b_idxs = ep_batches[b_in_ep % len(ep_batches)]
            mb_qa = _slice_qa_hoist_to_gpu(qa_fit_hoist, h15_key, b_idxs, dev)
            b_ws = [bolt_w[i] for i in b_idxs]

            wt_h_sub = None
            wt_ids_sub = None
            if need_wt_fit:
                w0 = (step_i * b_wt) % n_wt_fit
                w_list = [(w0 + j) % n_wt_fit for j in range(b_wt)]
                w_idx_t = torch.tensor(w_list, dtype=torch.long)
                wt_h_sub = wt_fit_h15_cpu.index_select(0, w_idx_t).to(dev)
                wt_ids_sub = wt_fit_ids_cpu.index_select(0, w_idx_t).to(dev)

            def _eval_obj(th_vec: Any) -> tuple[float, float, float]:
                nonlocal tot_tokens
                ad = unpack_theta_to_adapters(th_vec, param_order)
                kl_v, ent_v, nkl_v, tk_q = eval_qa_choice_batch(
                    weights, tail_start, mb_qa["h15"], mb_qa["attn_mask"], mb_qa["last_pos"], mb_qa["choice_ids_t"],
                    mb_qa["t_p"], mb_qa["t_logp"], mb_qa["noise_p"], mb_qa["noise_logp"],
                    lora_specs, ad, mb_qa["tokens_unpadded"],
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                tot_tokens += tk_q
                wt_v: list[float] | None = None
                if need_wt_fit and wt_h_sub is not None and wt_ids_sub is not None:
                    wt_v, _, tk_w = eval_wt2_lf_batch(
                        weights, tail_start, wt_h_sub, wt_ids_sub, lora_specs, ad, need_kl=False,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    )
                    tot_tokens += tk_w
                tn2 = float(th_vec.pow(2).sum().item())
                j_all = _scalar_obj(kl_v, ent_v, nkl_v, wt_v, b_ws, tn2, None)
                j_a = _scalar_obj(kl_v, ent_v, nkl_v, wt_v, b_ws, tn2, 0)
                j_b = _scalar_obj(kl_v, ent_v, nkl_v, wt_v, b_ws, tn2, 1)
                return j_all, j_a, j_b

            j_cur, _, _ = _eval_obj(theta)
            step_obj_series.append(j_cur)

            v_mean = float(block_v.mean().item())
            b_sc = torch.clamp(block_v / max(v_mean, 1e-8), pre_min, pre_max).pow(-0.25)
            b_sc = b_sc / torch.sqrt((b_sc ** 2).mean()).clamp_min(1e-6)

            dirs = sample_zo_directions(
                dim, k_pairs, run_seed_base + step_i * 997 + 17, dev,
                orthogonal=True, block_scales=b_sc, block_sizes=block_sizes,
            )

            g_hat = torch.zeros((dim,), device=dev, dtype=torch.float32)
            step_da: list[float] = []
            step_db: list[float] = []
            for k_i in range(k_pairs):
                u = dirs[:, k_i]
                s1 = run_seed_base + step_i * 4099 + k_i * 73 + 11
                u1 = stochastic_round_quzo_torch(u, q_bits, s1)
                u2 = stochastic_round_quzo_torch(u, q_bits, s1 + q_off)
                qrge_dots.append(float((u1 * u2).sum().item()) / float(dim))

                jp_all, jp_a, jp_b = _eval_obj(theta + mu * u1)
                jm_all, jm_a, jm_b = _eval_obj(theta - mu * u1)
                d_all = (jp_all - jm_all) / (2.0 * mu)
                d_a = (jp_a - jm_a) / (2.0 * mu)
                d_b = (jp_b - jm_b) / (2.0 * mu)
                step_da.append(d_a)
                step_db.append(d_b)
                pooled_da.append(d_a)
                pooled_db.append(d_b)
                d_use = max(-ddc_clip, min(ddc_clip, d_all))
                g_hat.add_(u2, alpha=d_use / float(k_pairs))

            step_snr_series.append(_split_half_snr(step_da, step_db))
            g_norm = float(g_hat.norm().item())
            if g_norm <= 1e-12:
                zero_grad_steps += 1
                alpha_step = max(float(zcfg["alpha_min"]), alpha_step * float(zcfg["alpha_shrink"]))
            else:
                g_blks = torch.tensor(
                    [float(g_hat[s0:s1].pow(2).mean().item()) for s0, s1 in block_slices],
                    device=dev, dtype=torch.float32,
                )
                block_v.mul_(beta_pre).add_(g_blks, alpha=1.0 - beta_pre)
                mom.mul_(beta_mom).add_(g_hat, alpha=1.0 - beta_mom)
                m_corr = mom / (1.0 - (beta_mom ** (step_i + 1)))
                upd_dir = m_corr / m_corr.norm().clamp_min(1e-8)

                th_try = theta + alpha_step * upd_dir
                th_n = float(th_try.norm().item())
                if th_n > max_theta_norm:
                    th_try = th_try * (max_theta_norm / th_n)
                    if float(th_try.norm().item()) > max_theta_norm:
                        th_try = th_try * (math.nextafter(max_theta_norm, 0.0) / float(th_try.norm().item()))
                j_try, _, _ = _eval_obj(th_try)
                if j_try > j_cur + 1e-9:
                    theta = th_try
                    accepted += 1
                    alpha_step = min(float(zcfg["alpha_max"]), alpha_step * float(zcfg["alpha_grow"]))
                else:
                    alpha_step = max(float(zcfg["alpha_min"]), alpha_step * float(zcfg["alpha_shrink"]))

            del mb_qa, wt_h_sub, wt_ids_sub, dirs

            if ((step_i + 1) % val_every == 0) or (step_i + 1 == n_steps):
                v_now = _eval_val(theta)
                th_cur_norm = float(theta.norm().item())
                wt_ok = True if is_noise else (v_now["wt_val_ppl"] <= wt_cap)
                if wt_ok:
                    if v_now["sel_score"] > best_val["sel_score"] + 1e-7:
                        best_theta = theta.clone()
                        best_val = dict(v_now)
                        best_step = step_i + 1
                    if th_cur_norm > 1e-6 and (best_nz_val is None or v_now["sel_score"] > best_nz_val["sel_score"] + 1e-7):
                        best_nz_theta = theta.clone()
                        best_nz_val = dict(v_now)
                        best_nz_step = step_i + 1

        if is_noise and r5_req_nz and best_step == 0:
            if best_nz_theta is not None and best_nz_val is not None:
                best_theta = best_nz_theta
                best_val = best_nz_val
                best_step = best_nz_step
            elif float(theta.norm().item()) > 1e-6:
                best_theta = theta.clone()
                best_val = _eval_val(theta)
                best_step = n_steps

    pooled_snr = _split_half_snr(pooled_da, pooled_db)
    mean_step_snr = sum(step_snr_series) / float(max(len(step_snr_series), 1))
    best_norm = float(best_theta.norm().item())
    final_norm = float(theta.norm().item())
    head_s0, head_s1 = block_slices[-1]
    best_head_norm = float(best_theta[head_s0:head_s1].norm().item())
    best_tail_norm = float(best_theta[:head_s0].norm().item()) if head_s0 > 0 else 0.0
    qrge_mean_dot = sum(qrge_dots) / float(max(len(qrge_dots), 1))
    qrge_bias = abs(qrge_mean_dot - 1.0)

    del wt_val_h15_gpu, wt_val_ids_gpu, mom, block_v, theta
    stats = {
        "arm_name": arm_name,
        "seed_id": int(seed_id),
        "run_seed_base": int(run_seed_base),
        "arm_mode": arm_mode,
        "zero_task_labels": True,
        "runtime_label_guard_checked": True,
        "trainable_params": int(dim),
        "n_steps": n_steps,
        "k_pairs": k_pairs,
        "accepted_steps": accepted,
        "zero_grad_steps": zero_grad_steps,
        "pooled_split_half_snr": _require_finite(pooled_snr, f"{arm_name}.snr"),
        "mean_step_snr": _require_finite(mean_step_snr, f"{arm_name}.msnr"),
        "qrge_mean_u1u2_over_d": _require_finite(qrge_mean_dot, f"{arm_name}.qrge_dot"),
        "qrge_abs_diag_bias": _require_finite(qrge_bias, f"{arm_name}.qrge_bias"),
        "best_val_step": int(best_step),
        "best_theta_norm": _require_finite(best_norm, f"{arm_name}.best_norm"),
        "best_lm_head_norm": _require_finite(best_head_norm, f"{arm_name}.head_norm"),
        "best_tail_norm": _require_finite(best_tail_norm, f"{arm_name}.tail_norm"),
        "final_theta_norm": _require_finite(final_norm, f"{arm_name}.final_norm"),
        "cal_val_step0": val0,
        "cal_val_best": best_val,
        "cal_obj_start": _require_finite(step_obj_series[0], f"{arm_name}.obj0"),
        "cal_obj_end": _require_finite(step_obj_series[-1], f"{arm_name}.obj1"),
    }
    return best_theta.detach().cpu(), stats, tot_tokens


# ---------------------------------------------------------------------------
# Supervised L_ans & S217 Shuffled-L_ans Trainer (cal_tasks only, 0 B backprop)
# ---------------------------------------------------------------------------

def train_sup_or_shuf_lans_arm(
    arm_name: str,
    weights: dict[str, Any],
    tail_start: int,
    hoist: dict[str, Any],
    fit_idxs: Sequence[int],
    val_idxs: Sequence[int],
    lora_specs: dict[str, Any],
    param_order: Sequence[tuple[Any, str, int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    seed_id: int,
    labels_override_all: Sequence[int] | None = None,
    arm_mode: str = "sup_lans",
    r5_require_nonzero_step: bool = False,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any], int]:
    """Train SUP_L_ANS (gold cal labels) or R5_QA_SHUF_LABELS (S217 deranged cal labels) strictly on cal."""
    import torch

    zcfg = prereg["zo_config"]
    dim = sum(r * r for _, _, r in param_order)
    block_sizes = [r * r for _, _, r in param_order]
    block_slices: list[tuple[int, int]] = []
    cur_off = 0
    for bs in block_sizes:
        block_slices.append((cur_off, cur_off + bs))
        cur_off += bs
    n_blocks = len(block_sizes)

    n_steps = int(zcfg["n_steps"])
    k_pairs = int(zcfg["k_pairs"])
    mu = float(zcfg["fd_mu"])
    tau = float(zcfg["margin_tau"])
    batch_items = int(zcfg["sup_batch_items"])
    wt_batch_seqs = int(zcfg["sup_wt_batch_seqs"])
    ddc_clip = float(zcfg["ddc_clip"])
    q_bits = int(zcfg["quzo_bits"])
    q_off = int(zcfg["quzo_seed_offset"])
    beta_mom = float(zcfg["beta_mom"])
    beta_pre = float(zcfg["beta_precond"])
    pre_min = float(zcfg["precond_min"])
    pre_max = float(zcfg["precond_max"])
    max_theta_norm = float(zcfg["max_theta_norm"])
    val_every = int(zcfg["cal_val_every"])
    val_wt_cap_delta = float(zcfg["cal_val_wt_cap_delta"])
    run_seed_base = int(zcfg["seed_base_offset"]) + int(seed_id) * int(zcfg["seed_base_stride"])

    val_mb = _build_hoist_minibatch(hoist, val_idxs, dev)
    val_labels = [int(labels_override_all[i]) for i in val_idxs] if labels_override_all is not None else None
    wt_all_h = hoist["h15_wt"].to(dev)
    wt_all_ids = hoist["wt_ids"].to(dev)
    n_wt = int(wt_all_ids.shape[0])

    tot_tokens = 0
    theta = torch.zeros((dim,), device=dev, dtype=torch.float32)
    mom = torch.zeros((dim,), device=dev, dtype=torch.float32)
    block_v = torch.ones((n_blocks,), device=dev, dtype=torch.float32)

    with torch.inference_mode():
        wt_base_per_seq, tk_wb = eval_wt2_hoisted_per_seq(
            weights, tail_start, wt_all_h, wt_all_ids,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        tot_tokens += tk_wb
        wt_nll_base_full = sum(wt_base_per_seq) / float(len(wt_base_per_seq))
        wt_ppl_base_cal = math.exp(wt_nll_base_full)

        fit_mb_all = _build_hoist_minibatch(hoist, fit_idxs, dev)
        fit_labels_all = [int(labels_override_all[i]) for i in fit_idxs] if labels_override_all is not None else None
        base_fit_res = eval_tail_hoisted_batch(
            weights, tail_start, fit_mb_all, lora_specs, None,
            margin_tau=tau, labels_override=fit_labels_all,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        tot_tokens += int(fit_mb_all["tokens_est"])
        del fit_mb_all

        bolt_w_by_item: dict[int, float] = {}
        raw_ws: list[float] = []
        gamma = float(zcfg["bolt_gamma"])
        w_min = float(zcfg["bolt_w_min"])
        w_max = float(zcfg["bolt_w_max"])
        for lc in base_fit_res["L_choice_margin"]:
            p0 = max(1e-6, min(1.0 - 1e-6, math.exp(lc)))
            raw_ws.append(max(w_min, min(w_max, (1.0 - p0) ** gamma)))
        m_w = sum(raw_ws) / float(len(raw_ws))
        for idx_item, w_val in zip(fit_idxs, raw_ws):
            bolt_w_by_item[int(idx_item)] = w_val / max(m_w, 1e-8)

        def _eval_cal_val(th_vec: Any) -> dict[str, float]:
            nonlocal tot_tokens
            ad = unpack_theta_to_adapters(th_vec, param_order)
            vres = eval_tail_hoisted_batch(
                weights, tail_start, val_mb, lora_specs, ad,
                margin_tau=tau, labels_override=val_labels,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += int(val_mb["tokens_est"])
            wnll, tk_w = eval_wt2_hoisted_slice(
                weights, tail_start, wt_all_h, wt_all_ids, lora_specs, ad,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += tk_w
            wppl = math.exp(wnll)
            m_la = sum(vres["L_ans"]) / float(len(vres["L_ans"]))
            m_an = sum(vres["acc_norm"]) / float(len(vres["acc_norm"]))
            return {
                "L_ans": _require_finite(m_la, "sup_val_la"),
                "acc_norm": _require_finite(m_an, "sup_val_acc"),
                "wt_cal_ppl": _require_finite(wppl, "sup_val_ppl"),
                "sel_score": _require_finite(m_la, "sup_val_sel"),
            }

        val0 = _eval_cal_val(theta)
        best_theta = theta.clone()
        best_val = dict(val0)
        best_step = 0
        best_nz_theta: Any | None = None
        best_nz_val: dict[str, float] | None = None
        best_nz_step = 0
        wt_cap = wt_ppl_base_cal + val_wt_cap_delta

        fit_sorted = sorted(fit_idxs, key=lambda i: (int(hoist["lp_list"][i]), max(int(x) for x in hoist["opt_tok_lens"][i])))
        n_fit = len(fit_sorted)
        n_batches_ep = max(1, (n_fit + batch_items - 1) // batch_items)
        n_strata = min(3, n_batches_ep)
        strata_size = max(batch_items, (n_fit + n_strata - 1) // n_strata)
        alpha_step = float(zcfg["alpha_init"])
        accepted = 0
        zero_grad_steps = 0
        pooled_da: list[float] = []
        pooled_db: list[float] = []
        step_obj_series: list[float] = []
        step_snr_series: list[float] = []
        qrge_dots: list[float] = []

        for step_i in range(n_steps):
            ep = step_i // n_batches_ep
            b_in_ep = step_i % n_batches_ep
            rng_ep = random.Random(run_seed_base + ep * 131)
            ep_batches: list[list[int]] = []
            for st_i in range(0, n_fit, strata_size):
                chunk_s = list(fit_sorted[st_i : st_i + strata_size])
                rng_ep.shuffle(chunk_s)
                for b0 in range(0, len(chunk_s), batch_items):
                    b_sub = chunk_s[b0 : b0 + batch_items]
                    if len(b_sub) >= 4:
                        ep_batches.append(b_sub)
            rng_ep.shuffle(ep_batches)
            b_idxs = ep_batches[b_in_ep % len(ep_batches)]

            mb = _build_hoist_minibatch(hoist, b_idxs, dev)
            b_labels = [int(labels_override_all[i]) for i in b_idxs] if labels_override_all is not None else None
            b_weights = [bolt_w_by_item[int(i)] for i in b_idxs]
            w0 = (step_i * wt_batch_seqs) % n_wt
            w_list = [(w0 + j) % n_wt for j in range(wt_batch_seqs)]
            w_idx_t = torch.tensor(w_list, device=dev, dtype=torch.long)
            wt_sub_h = wt_all_h.index_select(0, w_idx_t)
            wt_sub_ids = wt_all_ids.index_select(0, w_idx_t)
            wt_base_sub = sum(wt_base_per_seq[j] for j in w_list) / float(len(w_list))

            def _eval_obj(th_vec: Any) -> tuple[float, float, float]:
                nonlocal tot_tokens
                ad = unpack_theta_to_adapters(th_vec, param_order)
                res_m = eval_tail_hoisted_batch(
                    weights, tail_start, mb, lora_specs, ad,
                    margin_tau=tau, labels_override=b_labels,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                tot_tokens += int(mb["tokens_est"])
                wnll, tk_ws = eval_wt2_hoisted_slice(
                    weights, tail_start, wt_sub_h, wt_sub_ids, lora_specs, ad,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                tot_tokens += tk_ws
                tn2 = float(th_vec.pow(2).sum().item())
                j_all = _compute_scalar_objective("lans", res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=None)
                j_a = _compute_scalar_objective("lans", res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=0)
                j_b = _compute_scalar_objective("lans", res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=1)
                return j_all, j_a, j_b

            j_cur, _, _ = _eval_obj(theta)
            step_obj_series.append(j_cur)

            v_mean = float(block_v.mean().item())
            b_sc = torch.clamp(block_v / max(v_mean, 1e-8), pre_min, pre_max).pow(-0.25)
            b_sc = b_sc / torch.sqrt((b_sc ** 2).mean()).clamp_min(1e-6)
            dirs = sample_zo_directions(
                dim, k_pairs, run_seed_base + step_i * 997 + 17, dev,
                orthogonal=True, block_scales=b_sc, block_sizes=block_sizes,
            )

            g_hat = torch.zeros((dim,), device=dev, dtype=torch.float32)
            step_da: list[float] = []
            step_db: list[float] = []
            for k_i in range(k_pairs):
                u = dirs[:, k_i]
                s1 = run_seed_base + step_i * 4099 + k_i * 73 + 11
                u1 = stochastic_round_quzo_torch(u, q_bits, s1)
                u2 = stochastic_round_quzo_torch(u, q_bits, s1 + q_off)
                qrge_dots.append(float((u1 * u2).sum().item()) / float(dim))

                jp_all, jp_a, jp_b = _eval_obj(theta + mu * u1)
                jm_all, jm_a, jm_b = _eval_obj(theta - mu * u1)
                d_all = (jp_all - jm_all) / (2.0 * mu)
                d_a = (jp_a - jm_a) / (2.0 * mu)
                d_b = (jp_b - jm_b) / (2.0 * mu)
                step_da.append(d_a)
                step_db.append(d_b)
                pooled_da.append(d_a)
                pooled_db.append(d_b)
                d_use = max(-ddc_clip, min(ddc_clip, d_all))
                g_hat.add_(u2, alpha=d_use / float(k_pairs))

            step_snr_series.append(_split_half_snr(step_da, step_db))
            g_norm = float(g_hat.norm().item())
            if g_norm <= 1e-12:
                zero_grad_steps += 1
                alpha_step = max(float(zcfg["alpha_min"]), alpha_step * float(zcfg["alpha_shrink"]))
            else:
                g_blks = torch.tensor(
                    [float(g_hat[s0:s1].pow(2).mean().item()) for s0, s1 in block_slices],
                    device=dev, dtype=torch.float32,
                )
                block_v.mul_(beta_pre).add_(g_blks, alpha=1.0 - beta_pre)
                mom.mul_(beta_mom).add_(g_hat, alpha=1.0 - beta_mom)
                m_corr = mom / (1.0 - (beta_mom ** (step_i + 1)))
                upd_dir = m_corr / m_corr.norm().clamp_min(1e-8)

                th_try = theta + alpha_step * upd_dir
                th_n = float(th_try.norm().item())
                if th_n > max_theta_norm:
                    th_try = th_try * (max_theta_norm / th_n)
                    if float(th_try.norm().item()) > max_theta_norm:
                        th_try = th_try * (math.nextafter(max_theta_norm, 0.0) / float(th_try.norm().item()))
                j_try, _, _ = _eval_obj(th_try)
                if j_try > j_cur + 1e-9:
                    theta = th_try
                    accepted += 1
                    alpha_step = min(float(zcfg["alpha_max"]), alpha_step * float(zcfg["alpha_grow"]))
                else:
                    alpha_step = max(float(zcfg["alpha_min"]), alpha_step * float(zcfg["alpha_shrink"]))

            del mb, dirs, wt_sub_h, wt_sub_ids, w_idx_t

            if ((step_i + 1) % val_every == 0) or (step_i + 1 == n_steps):
                v_now = _eval_cal_val(theta)
                th_cur_norm = float(theta.norm().item())
                if v_now["wt_cal_ppl"] <= wt_cap:
                    if v_now["sel_score"] > best_val["sel_score"] + 1e-7:
                        best_theta = theta.clone()
                        best_val = dict(v_now)
                        best_step = step_i + 1
                    if th_cur_norm > 1e-6 and (best_nz_val is None or v_now["sel_score"] > best_nz_val["sel_score"] + 1e-7):
                        best_nz_theta = theta.clone()
                        best_nz_val = dict(v_now)
                        best_nz_step = step_i + 1

        if r5_require_nonzero_step and best_step == 0:
            if best_nz_theta is not None and best_nz_val is not None:
                best_theta = best_nz_theta
                best_val = best_nz_val
                best_step = best_nz_step
            elif float(theta.norm().item()) > 1e-6:
                best_theta = theta.clone()
                best_val = _eval_cal_val(theta)
                best_step = n_steps

    pooled_snr = _split_half_snr(pooled_da, pooled_db)
    mean_step_snr = sum(step_snr_series) / float(max(len(step_snr_series), 1))
    best_norm = float(best_theta.norm().item())
    final_norm = float(theta.norm().item())
    head_s0, head_s1 = block_slices[-1]
    best_head_norm = float(best_theta[head_s0:head_s1].norm().item())
    best_tail_norm = float(best_theta[:head_s0].norm().item()) if head_s0 > 0 else 0.0
    qrge_mean_dot = sum(qrge_dots) / float(max(len(qrge_dots), 1))

    del val_mb, wt_all_h, wt_all_ids, mom, block_v, theta
    stats = {
        "arm_name": arm_name,
        "seed_id": int(seed_id),
        "run_seed_base": int(run_seed_base),
        "arm_mode": arm_mode,
        "zero_task_labels": False,
        "runtime_label_guard_checked": False,
        "trainable_params": int(dim),
        "n_steps": n_steps,
        "k_pairs": k_pairs,
        "accepted_steps": accepted,
        "zero_grad_steps": zero_grad_steps,
        "pooled_split_half_snr": _require_finite(pooled_snr, f"{arm_name}.snr"),
        "mean_step_snr": _require_finite(mean_step_snr, f"{arm_name}.msnr"),
        "qrge_mean_u1u2_over_d": _require_finite(qrge_mean_dot, f"{arm_name}.qrge_dot"),
        "qrge_abs_diag_bias": _require_finite(abs(qrge_mean_dot - 1.0), f"{arm_name}.qrge_bias"),
        "best_val_step": int(best_step),
        "best_theta_norm": _require_finite(best_norm, f"{arm_name}.best_norm"),
        "best_lm_head_norm": _require_finite(best_head_norm, f"{arm_name}.head_norm"),
        "best_tail_norm": _require_finite(best_tail_norm, f"{arm_name}.tail_norm"),
        "final_theta_norm": _require_finite(final_norm, f"{arm_name}.final_norm"),
        "cal_val_step0": val0,
        "cal_val_best": best_val,
        "cal_obj_start": _require_finite(step_obj_series[0], f"{arm_name}.obj0"),
        "cal_obj_end": _require_finite(step_obj_series[-1], f"{arm_name}.obj1"),
    }
    return best_theta.detach().cpu(), stats, tot_tokens


# ---------------------------------------------------------------------------
# Secondary Diagnostic: Held-Out 4-Choice head_logprobs Evaluation (All Arms)
# ---------------------------------------------------------------------------

def score_eval_qa_choice_all_arms(
    weights: dict[str, Any],
    eval_items: Sequence[dict[str, Any]],
    tok: Any,
    choice_token_ids: Sequence[int],
    arm_specs: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    lq_mid_layers: dict[int, dict[str, Any]] | None = None,
    lq_lctc: dict[int, dict[int, Any]] | None = None,
    chunk_items: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, dict[str, Any]], int]:
    """Score held-out 4-choice QA prompts ('A..D' head_logprobs) sharing L0..L15 across all 24 arms."""
    import torch
    import torch.nn.functional as f_nn

    four_items: list[dict[str, Any]] = []
    for item in eval_items:
        opts = [str(o) for o in item["options"]]
        if len(opts) != 4:
            continue
        prompt = (
            f"Question: {item['question']}\n"
            f"A. {opts[0]}\nB. {opts[1]}\nC. {opts[2]}\nD. {opts[3]}\n"
            f"Answer:"
        )
        p_ids = encode_with_explicit_bos(tok, prompt) if tok is not None else list(item["p_ids"])
        four_items.append({
            "suite": str(item["suite"]),
            "gold_idx": int(item["gold_idx"]),
            "p_ids": p_ids,
        })

    four_items.sort(key=lambda x: len(x["p_ids"]))
    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)
    choice_ids_t = torch.tensor([int(x) for x in choice_token_ids], device=dev, dtype=torch.long)

    branch_names = [str(sp["name"]) for sp in arm_specs]
    need_b2 = any(sp["h15_src"] == "base_k2" for sp in arm_specs)
    need_l2 = any(sp["h15_src"] == "lq_k2" for sp in arm_specs)

    ae_hits: dict[str, int] = {bn: 0 for bn in branch_names}
    ac_hits: dict[str, int] = {bn: 0 for bn in branch_names}
    ae_kl_sum: dict[str, float] = {bn: 0.0 for bn in branch_names}
    ae_ent_sum: dict[str, float] = {bn: 0.0 for bn in branch_names}
    n_ae = sum(1 for x in four_items if x["suite"] == "arc_easy")
    n_ac = sum(1 for x in four_items if x["suite"] == "arc_challenge")
    tot_tokens = 0

    with torch.inference_mode():
        for start in range(0, len(four_items), chunk_items):
            ch = four_items[start : start + chunk_items]
            bsz = len(ch)
            t_ch = max(len(x["p_ids"]) for x in ch)
            in_mat = torch.full((bsz, t_ch), pad_id, device=dev, dtype=torch.long)
            key_valid = torch.zeros((bsz, t_ch), device=dev, dtype=torch.bool)
            last_pos = torch.zeros((bsz,), device=dev, dtype=torch.long)
            ch_tok = 0
            for r_i, x in enumerate(ch):
                sl = len(x["p_ids"])
                in_mat[r_i, :sl] = torch.tensor(x["p_ids"], device=dev, dtype=torch.long)
                key_valid[r_i, :sl] = True
                last_pos[r_i] = sl - 1
                ch_tok += sl

            cos, sin = _rope_cos_sin(t_ch, inv_freq, bsz)

            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_map: dict[str, Any] = {}
            h15_map["base_k1"] = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            if need_b2:
                h15_map["base_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_l2:
                h15_map["lq_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos, sin,
                    mid_overrides=lq_mid_layers, lctc=lq_lctc,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            del h_pre, in_mat

            # Teacher K=1 distribution on this chunk
            h_k1_out = eval_layer_range(
                h15_map["base_k1"], layers, tail_start, n_layers, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            hl_k1 = rms_norm_exact(h_k1_out[torch.arange(bsz, device=dev), last_pos, :], final_nw)
            lg_k1 = _eval_lm_head_choice_logits(hl_k1, w_emb, choice_ids_t, None, None)
            logp_k1 = f_nn.log_softmax(lg_k1, dim=-1)
            p_k1 = torch.exp(logp_k1)
            del h_k1_out, hl_k1, lg_k1

            frozen_ce_cache: dict[str, tuple[list[int], list[float], list[float]]] = {}
            for sp in arm_specs:
                bn = str(sp["name"])
                src_k = str(sp["h15_src"])
                l_specs = sp["lora_specs"]["layers"] if (sp["lora_specs"] is not None and sp["adapters"] is not None) else None
                h_spec = sp["lora_specs"]["lm_head"] if (sp["lora_specs"] is not None and sp["adapters"] is not None) else None
                l_rmats = sp["adapters"]["layers"] if sp["adapters"] is not None else None
                h_rmat = sp["adapters"]["lm_head"] if sp["adapters"] is not None else None

                if l_rmats is None and h_rmat is None and src_k in frozen_ce_cache:
                    preds, kls, ents = frozen_ce_cache[src_k]
                else:
                    h_out = eval_layer_range(
                        h15_map[src_k], layers, tail_start, n_layers, cos, sin,
                        lora_specs_by_layer=l_specs, lora_rmats_by_layer=l_rmats,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    )
                    hl = rms_norm_exact(h_out[torch.arange(bsz, device=dev), last_pos, :], final_nw)
                    lg = _eval_lm_head_choice_logits(hl, w_emb, choice_ids_t, h_spec, h_rmat)
                    logp = f_nn.log_softmax(lg, dim=-1)
                    p = torch.exp(logp)
                    preds = [int(v) for v in torch.argmax(lg, dim=-1).detach().cpu().tolist()]
                    kls = [float(v) for v in (p_k1 * (logp_k1 - logp)).sum(dim=-1).clamp_min(0.0).detach().cpu().tolist()]
                    ents = [float(v) for v in (-(p * logp).sum(dim=-1)).clamp_min(0.0).detach().cpu().tolist()]
                    tot_tokens += ch_tok
                    del h_out, hl, lg, logp, p
                    if l_rmats is None and h_rmat is None:
                        frozen_ce_cache[src_k] = (preds, kls, ents)
                for r_i, x in enumerate(ch):
                    ok = 1 if int(preds[r_i]) == int(x["gold_idx"]) else 0
                    if x["suite"] == "arc_easy":
                        ae_hits[bn] += ok
                        ae_kl_sum[bn] += float(kls[r_i])
                        ae_ent_sum[bn] += float(ents[r_i])
                    else:
                        ac_hits[bn] += ok

            del h15_map, key_valid, last_pos, cos, sin, p_k1, logp_k1

    out: dict[str, dict[str, Any]] = {}
    for bn in branch_names:
        out[bn] = {
            "arc_easy_choice_acc": _require_finite(float(ae_hits[bn]) / float(max(n_ae, 1)), f"{bn}.ae_cacc"),
            "arc_easy_choice_kl_to_k1": _require_finite(ae_kl_sum[bn] / float(max(n_ae, 1)), f"{bn}.ae_ckl"),
            "arc_easy_choice_ent": _require_finite(ae_ent_sum[bn] / float(max(n_ae, 1)), f"{bn}.ae_cent"),
            "arc_chal_choice_acc": _require_finite(float(ac_hits[bn]) / float(max(n_ac, 1)), f"{bn}.ac_cacc") if n_ac > 0 else 0.0,
            "n_arc_easy_4c": int(n_ae),
            "n_arc_chal_4c": int(n_ac),
        }
    return out, tot_tokens

def score_eval_tasks_shared_prefix_kv(
    weights: dict[str, Any],
    tasks: Sequence[dict[str, Any]],
    arm_specs: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    lq_mid_layers: dict[int, dict[str, Any]] | None = None,
    lq_lctc: dict[int, dict[int, Any]] | None = None,
    chunk_items: int = 32,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    compute_prompt_nll: bool = True,
) -> tuple[dict[str, list[dict[str, Any]]], int]:
    """Score held-out MCQ tasks sharing BOTH L0..L15 across arms AND L16..L27 prompt KV across options."""
    import torch
    import torch.nn.functional as f_nn

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])
    tau = float(prereg["zo_config"]["margin_tau"])

    w_emb = weights["w_emb"]
    final_nw = weights["final_nw"]
    layers = weights["layers"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    d_hid = int(w_emb.shape[1])
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    branch_names = [str(sp["name"]) for sp in arm_specs]
    need_k1 = any(sp["h15_src"] == "base_k1" for sp in arm_specs)
    need_b2 = any(sp["h15_src"] == "base_k2" for sp in arm_specs)
    need_l2 = any(sp["h15_src"] == "lq_k2" for sp in arm_specs)

    item_order = sorted(
        range(len(tasks)),
        key=lambda i: (len(tasks[i]["p_ids"]), max(len(a) for a in tasks[i]["opt_a_ids"])),
    )
    task_opt_ll: dict[str, list[list[float]]] = {
        bn: [[0.0] * len(t["opt_a_ids"]) for t in tasks] for bn in branch_names
    }
    task_prompt_nll: dict[str, list[tuple[float, int]]] = {
        bn: [(0.0, 0) for _ in tasks] for bn in branch_names
    }
    tot_tokens = 0

    with torch.inference_mode():
        for start in range(0, len(item_order), chunk_items):
            ch_idxs = item_order[start : start + chunk_items]
            n_items = len(ch_idxs)
            seq_jobs: list[tuple[int, int, int, list[int]]] = []
            first_opt_row: list[int] = []
            opt_counts: list[int] = []
            lp_list: list[int] = []
            la_list: list[int] = []

            for local_i, t_idx in enumerate(ch_idxs):
                t = tasks[t_idx]
                p_ids = t["p_ids"]
                lp = len(p_ids)
                lp_list.append(lp)
                first_opt_row.append(len(seq_jobs))
                opt_counts.append(len(t["opt_a_ids"]))
                for o_idx, a_ids in enumerate(t["opt_a_ids"]):
                    la_list.append(len(a_ids))
                    seq_jobs.append((local_i, o_idx, lp, [*p_ids, *a_ids]))

            total_opts = len(seq_jobs)
            max_len = max(len(s[3]) for s in seq_jobs)
            lp_max = max(lp_list)
            la_max = max(la_list)

            in_mat = torch.full((total_opts, max_len), pad_id, device=dev, dtype=torch.long)
            for row_i, (_, _, _, full) in enumerate(seq_jobs):
                in_mat[row_i, : len(full)] = torch.tensor(full, device=dev, dtype=torch.long)

            cos_full, sin_full = _rope_cos_sin(max_len, inv_freq, total_opts)
            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos_full, sin_full,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_full: dict[str, Any] = {}
            if need_k1:
                h15_full["base_k1"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos_full, sin_full,
                    loop_band=set(), eta_1=1.0, eta_2=0.0,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_b2:
                h15_full["base_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos_full, sin_full,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            if need_l2:
                h15_full["lq_k2"] = eval_layer_range(
                    h_pre, layers, first_mid, tail_start, cos_full, sin_full,
                    mid_overrides=lq_mid_layers, lctc=lq_lctc,
                    loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
            del h_pre, in_mat, cos_full, sin_full

            # Shared metadata tensors across all 24 arms for this chunk
            p_val = torch.zeros((n_items, lp_max), device=dev, dtype=torch.bool)
            p_ids_mat = torch.full((n_items, lp_max), pad_id, device=dev, dtype=torch.long)
            for local_i, (r0, lp) in enumerate(zip(first_opt_row, lp_list)):
                p_val[local_i, :lp] = True
                p_ids_mat[local_i, :lp] = torch.tensor(seq_jobs[r0][3][:lp], device=dev, dtype=torch.long)
            s_val = torch.zeros((total_opts, la_max), device=dev, dtype=torch.bool)
            s_ids = torch.zeros((total_opts, la_max), device=dev, dtype=torch.long)
            pos_s = torch.zeros((total_opts, la_max), device=dev, dtype=torch.float32)
            for row_i, (_, _, lp, full) in enumerate(seq_jobs):
                la = len(full) - lp
                s_val[row_i, :la] = True
                s_ids[row_i, :la] = torch.tensor(full[lp:], device=dev, dtype=torch.long)
                pos_s[row_i, :la] = torch.arange(lp, lp + la, device=dev, dtype=torch.float32)

            opt_counts_t = torch.tensor(opt_counts, device=dev, dtype=torch.long)
            last_pos_t = torch.tensor([lp - 1 for lp in lp_list], device=dev, dtype=torch.long)
            key_val = torch.cat((p_val.repeat_interleave(opt_counts_t, dim=0), s_val), dim=1)
            mask_p = _make_causal_pad_mask(p_val, lp_max, past_len=0)
            mask_s = _make_causal_pad_mask(key_val, la_max, past_len=lp_max)
            cos_p, sin_p = _rope_cos_sin(lp_max, inv_freq, n_items)
            emb_s = pos_s.unsqueeze(-1) * inv_freq.float().view(1, 1, -1)
            cos_s = emb_s.cos().repeat(1, 1, 2)
            sin_s = emb_s.sin().repeat(1, 1, 2)
            del emb_s, key_val

            h15_kv_map: dict[str, tuple[Any, Any]] = {}
            for src_k, h_f in h15_full.items():
                hp = torch.zeros((n_items, lp_max, d_hid), device=dev, dtype=w_emb.dtype)
                hs = torch.zeros((total_opts, la_max, d_hid), device=dev, dtype=w_emb.dtype)
                for local_i, (r0, lp) in enumerate(zip(first_opt_row, lp_list)):
                    hp[local_i, :lp, :] = h_f[r0, :lp, :]
                for row_i, (_, _, lp, full) in enumerate(seq_jobs):
                    la = len(full) - lp
                    hs[row_i, :la, :] = h_f[row_i, lp : lp + la, :]
                h15_kv_map[src_k] = (hp, hs)
            del h15_full

            chunk_kv_toks = int(sum(lp_list) + sum(la_list))
            frozen_ll_cache: dict[str, tuple[list[float], list[tuple[float, int]]]] = {}

            for sp in arm_specs:
                bn = str(sp["name"])
                src_k = str(sp["h15_src"])
                lspecs = sp.get("lora_specs")
                ad = sp.get("adapters")
                layer_specs = lspecs["layers"] if (lspecs is not None and ad is not None and ad.get("layers")) else {}
                layer_rmats = ad["layers"] if (ad is not None and ad.get("layers")) else None
                head_spec = lspecs["lm_head"] if (lspecs is not None and ad is not None) else None
                head_rmat = ad["lm_head"] if ad is not None else None

                if layer_rmats is None and head_rmat is None and src_k in frozen_ll_cache:
                    opt_ll_cpu, prm_nll_cpu = frozen_ll_cache[src_k]
                else:
                    hp_cur, hs_cur = h15_kv_map[src_k]
                    h_p = hp_cur
                    kv_list: list[tuple[Any, Any]] = []
                    for l_idx in range(tail_start, n_layers):
                        l_spec = layer_specs.get(l_idx)
                        l_rmat = layer_rmats.get(l_idx) if layer_rmats is not None else None
                        h_p, kv_l = eval_qwen2_layer_lora(
                            h_p, layers[l_idx], cos_p, sin_p,
                            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                            attn_mask=None, return_kv=True,
                            lora_specs=l_spec, lora_rmats=l_rmat,
                        )
                        _require(kv_l is not None, "Missing eval prompt KV")
                        kv_list.append(kv_l)

                    h_last = h_p[torch.arange(n_items, device=dev), last_pos_t, :]
                    lg_last = _eval_lm_head_logits(rms_norm_exact(h_last, final_nw), w_emb, head_spec, head_rmat)
                    logp_last = torch.log_softmax(lg_last, dim=-1)
                    tok0_ll = torch.gather(logp_last.repeat_interleave(opt_counts_t, dim=0), 1, s_ids[:, 0:1]).squeeze(1)

                    if compute_prompt_nll and lp_max > 1:
                        p_next_mask = p_val[:, 1:]
                        hp_val = rms_norm_exact(h_p[:, :-1, :][p_next_mask], final_nw)
                        ptgt_val = p_ids_mat[:, 1:][p_next_mask]
                        np_v = int(ptgt_val.numel())
                        if np_v > 0:
                            pnll_parts: list[Any] = []
                            for r0 in range(0, np_v, 512):
                                r1 = min(np_v, r0 + 512)
                                lg = _eval_lm_head_logits(hp_val[r0:r1], w_emb, head_spec, head_rmat)
                                pnll_parts.append(f_nn.cross_entropy(lg, ptgt_val[r0:r1], reduction="none"))
                                del lg
                            pnll_flat = torch.cat(pnll_parts, dim=0)
                            p_mat = torch.zeros((n_items, lp_max - 1), device=dev, dtype=torch.float32)
                            p_mat[p_next_mask] = pnll_flat
                            p_sums = p_mat.sum(dim=1).detach().cpu().tolist()
                            prm_nll_cpu = [(float(p_sums[i]), max(lp_list[i] - 1, 0)) for i in range(n_items)]
                            del pnll_parts, pnll_flat, p_mat
                        else:
                            prm_nll_cpu = [(0.0, 0) for _ in range(n_items)]
                        del hp_val, ptgt_val
                    else:
                        prm_nll_cpu = [(0.0, 0) for _ in range(n_items)]

                    del h_p, h_last, lg_last, logp_last

                    h_s = hs_cur
                    for pos_i, l_idx in enumerate(range(tail_start, n_layers)):
                        kp, vp = kv_list[pos_i]
                        past_rep = (kp.repeat_interleave(opt_counts_t, dim=0), vp.repeat_interleave(opt_counts_t, dim=0))
                        l_spec = layer_specs.get(l_idx)
                        l_rmat = layer_rmats.get(l_idx) if layer_rmats is not None else None
                        h_s, _ = eval_qwen2_layer_lora(
                            h_s, layers[l_idx], cos_s, sin_s,
                            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                            attn_mask=mask_s, past_kv=past_rep,
                            lora_specs=l_spec, lora_rmats=l_rmat,
                        )
                    del kv_list

                    opt_ll = tok0_ll.clone()
                    if la_max > 1:
                        next_mask = s_val[:, 1:]
                        h_val = rms_norm_exact(h_s[:, :-1, :][next_mask], final_nw)
                        tgt_val = s_ids[:, 1:][next_mask]
                        n_v = int(tgt_val.numel())
                        if n_v > 0:
                            nll_parts: list[Any] = []
                            for r0 in range(0, n_v, 512):
                                r1 = min(n_v, r0 + 512)
                                lg = _eval_lm_head_logits(h_val[r0:r1], w_emb, head_spec, head_rmat)
                                nll_parts.append(-f_nn.cross_entropy(lg, tgt_val[r0:r1], reduction="none"))
                                del lg
                            ll_flat = torch.cat(nll_parts, dim=0)
                            nxt_mat = torch.zeros((total_opts, la_max - 1), device=dev, dtype=torch.float32)
                            nxt_mat[next_mask] = ll_flat
                            opt_ll = opt_ll + nxt_mat.sum(dim=1)
                            del h_val, tgt_val, nll_parts, ll_flat, nxt_mat
                    del h_s
                    opt_ll_cpu = opt_ll.detach().cpu().tolist()
                    tot_tokens += chunk_kv_toks
                    if layer_rmats is None and head_rmat is None:
                        frozen_ll_cache[src_k] = (opt_ll_cpu, prm_nll_cpu)

                for local_i, t_idx in enumerate(ch_idxs):
                    task_prompt_nll[bn][t_idx] = prm_nll_cpu[local_i]
                for row_i, (local_i, o_idx, _, _) in enumerate(seq_jobs):
                    t_idx = ch_idxs[local_i]
                    task_opt_ll[bn][t_idx][o_idx] = float(opt_ll_cpu[row_i])

            del h15_kv_map, p_val, p_ids_mat, s_val, s_ids, pos_s, opt_counts_t, last_pos_t, mask_p, mask_s, cos_p, sin_p, cos_s, sin_s

    records_by_branch: dict[str, list[dict[str, Any]]] = {}
    for bn in branch_names:
        recs: list[dict[str, Any]] = []
        for t_idx, t in enumerate(tasks):
            lls = task_opt_ll[bn][t_idx]
            chars = t["opt_chars"]
            a_lens = [len(a) for a in t["opt_a_ids"]]
            _require(len(lls) == len(chars) == len(a_lens) and len(lls) >= 2, "Eval option length mismatch")
            g_i = int(t["gold_idx"])

            norm_char = [ll / float(ch) for ll, ch in zip(lls, chars)]
            norm_tok = [ll / float(al) for ll, al in zip(lls, a_lens)]
            acc_01 = 1 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0
            acc_norm = 1 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0
            ans_acc_tok = 1 if max(range(len(lls)), key=lambda k: norm_tok[k]) == g_i else 0
            l_ans = norm_tok[g_i]
            l_margin = compute_contrastive_lmargin(norm_char, g_i, tau=tau)
            l_choice = compute_choice_margin_all(norm_char, g_i)
            hard_m = norm_char[g_i] - max(norm_char[j] for j in range(len(norm_char)) if j != g_i)
            p_nll_sum, p_tok_cnt = task_prompt_nll[bn][t_idx]
            nll_unif = (p_nll_sum + (-lls[g_i])) / float(max(p_tok_cnt + a_lens[g_i], 1))

            recs.append({
                "item_id": t["item_id"],
                "suite": t["suite"],
                "acc_01": acc_01,
                "acc_norm": acc_norm,
                "ans_acc_tok": ans_acc_tok,
                "L_ans": _require_finite(l_ans, "L_ans"),
                "L_margin": _require_finite(l_margin, "L_margin"),
                "L_choice_margin": _require_finite(l_choice, "L_choice_margin"),
                "hard_margin": _require_finite(hard_m, "hard_margin"),
                "NLL_unif": _require_finite(nll_unif, "NLL_unif"),
            })
        records_by_branch[bn] = recs
    return records_by_branch, tot_tokens

# ---------------------------------------------------------------------------
# Strict NVML Telemetry Validation, Verdict Derivation, & Report Rendering
# ---------------------------------------------------------------------------

def validate_nvml_telemetry(
    nvml: dict[str, Any],
    prereg: dict[str, Any],
    expected_tokens: int,
    *,
    min_tokens: int = 1,
) -> dict[str, Any]:
    """Fail-closed validation of live NVML telemetry fields, physical bounds, throttle bits, and energy consistency."""
    req_keys = (
        "provenance_tag", "disclaimer", "duration_s", "tokens_processed",
        "nvml_samples", "nvml_hz", "nvml_avg_power_w", "energy_j_total",
        "energy_j_per_tok", "energy_tok_per_j", "energy_wh_run",
        "gpu_temp_c", "gpu_temp_mean_c", "throttle_reasons_mask",
        "unknown_throttle_bits", "power_getter_fails", "temp_getter_fails",
        "throttle_getter_fails", "telemetry_complete",
    )
    missing = [k for k in req_keys if k not in nvml]
    if missing:
        return {"pass": False, "reason": f"missing_keys:{','.join(missing)}"}

    anc = prereg["immutable_anchors"]
    try:
        dur = _require_finite(nvml["duration_s"], "nvml.duration_s")
        tok = _require_strict_int(nvml["tokens_processed"], "nvml.tokens_processed")
        n_samp = _require_strict_int(nvml["nvml_samples"], "nvml.nvml_samples")
        hz = _require_finite(nvml["nvml_hz"], "nvml.nvml_hz")
        avg_w = _require_finite(nvml["nvml_avg_power_w"], "nvml.nvml_avg_power_w")
        ej = _require_finite(nvml["energy_j_total"], "nvml.energy_j_total")
        j_per_tok = _require_finite(nvml["energy_j_per_tok"], "nvml.energy_j_per_tok")
        tok_per_j = _require_finite(nvml["energy_tok_per_j"], "nvml.energy_tok_per_j")
        wh = _require_finite(nvml["energy_wh_run"], "nvml.energy_wh_run")
        temp_peak = _require_finite(nvml["gpu_temp_c"], "nvml.gpu_temp_c")
        temp_mean = _require_finite(nvml["gpu_temp_mean_c"], "nvml.gpu_temp_mean_c")
        th_mask = _require_strict_int(nvml["throttle_reasons_mask"], "nvml.throttle_reasons_mask")
        unk_th = _require_strict_int(nvml["unknown_throttle_bits"], "nvml.unknown_throttle_bits")
        p_fails = _require_strict_int(nvml["power_getter_fails"], "nvml.power_getter_fails")
        t_fails = _require_strict_int(nvml["temp_getter_fails"], "nvml.temp_getter_fails")
        th_fails = _require_strict_int(nvml["throttle_getter_fails"], "nvml.throttle_getter_fails")
        t_comp = _require_strict_bool(nvml["telemetry_complete"], "nvml.telemetry_complete")
    except GateFailureError as exc:
        return {"pass": False, "reason": str(exc)}

    known_mask = _require_strict_int(anc["nvml_known_throttle_mask"], "anc.nvml_known_throttle_mask")
    min_hz = _require_finite(anc["nvml_min_hz"], "anc.nvml_min_hz")
    recomputed_unk = int(th_mask & (~known_mask))
    checks = {
        "provenance_tag_ok": nvml["provenance_tag"] == str(anc["energy_power_status"]),
        "disclaimer_exact": nvml["disclaimer"] == NVML_DISCLAIMER,
        "duration_pos": 0.0 < dur <= 86400.0,
        "tokens_match_runtime": tok == expected_tokens and tok >= max(1, int(min_tokens)),
        "samples_ge_min": n_samp >= int(anc["nvml_min_samples"]),
        "hz_ge_min": min_hz <= hz <= 500.0 and abs(hz - float(n_samp) / max(dur, 1e-9)) <= 1e-4 * max(hz, 1.0),
        "power_pos": 1.0 <= avg_w <= 600.0,
        "temp_in_bounds": 0.0 < temp_mean <= temp_peak <= 115.0,
        "energy_j_consistent": ej > 0.0 and abs(ej - avg_w * dur) <= 1e-4 * max(ej, 1.0),
        "j_per_tok_consistent": j_per_tok > 0.0 and abs(j_per_tok - ej / float(max(tok, 1))) <= 1e-5 * max(j_per_tok, 1e-9),
        "tok_per_j_consistent": tok_per_j > 0.0 and abs(tok_per_j - float(tok) / max(ej, 1e-12)) <= 1e-4 * max(tok_per_j, 1.0),
        "wh_consistent": wh > 0.0 and abs(wh - ej / 3600.0) <= 1e-5 * max(wh, 1e-9),
        "getters_zero_fails": p_fails == 0 and t_fails == 0 and th_fails == 0,
        "throttle_bits_known": unk_th == 0 and recomputed_unk == 0,
        "telemetry_complete_flag": t_comp is True,
    }
    return {"pass": all(checks.values()), "checks": checks}


def _extract_suite_vec(arm_d: dict[str, Any], suites: Sequence[str], target_suite: str | None, field: str) -> list[float]:
    _require(isinstance(arm_d, dict) and field in arm_d, f"Missing eval field {field!r}")
    vec = arm_d[field]
    _require(isinstance(vec, list), f"Eval field {field!r} must be a list")
    _require(len(vec) == len(suites), f"Eval vector length mismatch for {field!r}: {len(vec)} != {len(suites)}")
    is_binary_acc = field in ("acc_01", "acc_norm", "ans_acc_tok")
    out: list[float] = []
    for idx, (raw_val, s) in enumerate(zip(vec, suites)):
        if is_binary_acc:
            _require(type(raw_val) is int and raw_val in (0, 1), f"Non-binary {field}[{idx}]={raw_val!r}")
            val = float(raw_val)
        else:
            val = _require_finite(raw_val, f"{field}[{idx}]")
        if target_suite is None or s == target_suite:
            out.append(val)
    return out


def _mean_vecs(vecs: Sequence[Sequence[float]]) -> list[float]:
    _require(len(vecs) >= 1, "Empty vecs for _mean_vecs")
    n = len(vecs[0])
    _require(all(len(v) == n for v in vecs), "Unequal vector lengths in _mean_vecs")
    m = float(len(vecs))
    return [sum(float(v[i]) for v in vecs) / m for i in range(n)]


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
    r5_probes: dict[str, Any],
    *,
    enforce_full_eval_count: bool = True,
) -> dict[str, Any]:
    """Pure-stdlib deterministic re-derivation of Track S231 STAGE1_VERDICT.json."""
    _require(isinstance(prereg, dict) and isinstance(outcomes, dict), "PREREG and outcomes must be JSON objects")
    _require_json_finite(prereg, "PREREG")
    _require_json_finite(outcomes, "outcomes")
    _require(prereg.get("schema") == "aletheia.prereg.w27.s231_qa_selfdistill_k2.v1", "Unexpected PREREG schema")
    _require(outcomes.get("schema") == "aletheia.outcomes.w27.s231_qa_selfdistill_k2.v1", "Unexpected outcomes schema")
    _require(outcomes.get("prereg_sha256") == prereg_sha, "outcomes prereg_sha256 mismatch")
    _require(outcomes.get("track") == prereg.get("track") == TRACK_NAME, "Track identifier mismatch")
    _require(outcomes.get("experiment") == prereg.get("experiment") == EXPERIMENT_ID, "Experiment identifier mismatch")

    raw_arms = prereg["arms"]["all_eval_arms"]
    _require(isinstance(raw_arms, list) and len(raw_arms) == len(set(raw_arms)), "Duplicate arms in PREREG")
    _require(set(raw_arms) == set(ALL_EVAL_ARMS), "PREREG all_eval_arms mismatch")
    expected_arms = list(ALL_EVAL_ARMS)
    req_r5 = prereg["required_r5_controls"]
    _require(isinstance(req_r5, list) and len(req_r5) == len(set(req_r5)) and set(req_r5) == set(R5_CONTROL_FAMILIES), "PREREG required_r5_controls mismatch")
    seeds = [_require_strict_int(s, "prereg.seed") for s in prereg["zo_config"]["seeds"]]
    _require(len(seeds) == len(set(seeds)) and set(seeds) == set(SEEDS_3), "PREREG seeds mismatch")

    bm_cfg = prereg["benchmarks"]
    for bname in ("arc_easy", "arc_challenge", "wikitext2"):
        _require(
            str(bm_cfg[bname]["val_parquet_sha256"]) != str(bm_cfg[bname]["test_parquet_sha256"]),
            f"PREREG val/test parquet sha256 collision on {bname}",
        )

    eval_arms = outcomes.get("eval_arms")
    choice_eval = outcomes.get("choice_eval")
    wt2_eval = outcomes.get("wt2_eval")
    train_stats = outcomes.get("train_stats")
    _require(
        isinstance(eval_arms, dict) and isinstance(choice_eval, dict)
        and isinstance(wt2_eval, dict) and isinstance(train_stats, dict),
        "outcomes sections must be dicts",
    )

    raw_suites = outcomes.get("eval_suites")
    raw_item_ids = outcomes.get("eval_item_ids")
    _require(isinstance(raw_suites, list) and isinstance(raw_item_ids, list), "eval_suites and eval_item_ids must be lists")
    _require(all(type(s) is str and s in ("arc_easy", "arc_challenge") for s in raw_suites), "Invalid suite entry in eval_suites")
    _require(all(type(x) is str and len(x) > 0 for x in raw_item_ids), "Invalid item_id entry in eval_item_ids")
    suites = list(raw_suites)
    n_eval = len(suites)
    _require(len(raw_item_ids) == n_eval, f"eval_item_ids length {len(raw_item_ids)} != {n_eval}")
    _require(len(set(raw_item_ids)) == n_eval, f"Duplicate eval_item_ids detected: {len(set(raw_item_ids))} != {n_eval}")
    n_arc_easy = sum(1 for s in suites if s == "arc_easy")
    n_arc_chal = sum(1 for s in suites if s == "arc_challenge")

    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    anc = prereg["immutable_anchors"]
    zcfg = prereg["zo_config"]
    lq_cfg = prereg["loopquant_config"]
    wt2_cfg = bm_cfg["wikitext2"]

    exp_bos_id = _require_strict_int(anc.get("explicit_bos_token_id"), "anc.explicit_bos_token_id")
    _require(exp_bos_id == QWEN2_BOS_TOKEN_ID, f"PREREG explicit_bos_token_id {exp_bos_id} != {QWEN2_BOS_TOKEN_ID}")
    c_tok_anc = anc.get("choice_token_ids_qwen2")
    _require(
        isinstance(c_tok_anc, list)
        and len(c_tok_anc) == 4
        and all(type(x) is int and 0 <= x < QWEN2_VOCAB_SIZE for x in c_tok_anc)
        and len(set(c_tok_anc)) == 4,
        "Invalid PREREG choice_token_ids_qwen2",
    )
    _require(
        _require_strict_int(anc.get("min_r5_closure_probes"), "anc.min_r5_closure_probes")
        == _require_strict_int(kg4_cfg["min_r5_closure_probes"], "kg4.min_r5_closure_probes"),
        "PREREG min_r5_closure_probes anchor/KG-4 mismatch",
    )
    post_smi_max = _require_finite(anc.get("post_run_smi_max_mib"), "anc.post_run_smi_max_mib")
    _require(0.0 < post_smi_max <= 100.0, f"Invalid post_run_smi_max_mib: {post_smi_max}")
    req_cache_free = _require_strict_bool(anc.get("require_cache_free_looping"), "anc.require_cache_free_looping")
    req_slqw_exact = _require_strict_bool(anc.get("require_slqw_exact_dequant"), "anc.require_slqw_exact_dequant")
    req_zero_bp = _require_strict_bool(anc.get("require_zero_backprop"), "anc.require_zero_backprop")
    _require(req_cache_free is True, "PREREG require_cache_free_looping must be True")
    _require(req_slqw_exact is True, "PREREG require_slqw_exact_dequant must be True")
    _require(req_zero_bp is True, "PREREG require_zero_backprop must be True")
    for s227_acc_k in (
        "s227_k1_frozen_arc_easy",
        "s227_k2_frozen_arc_easy",
        "s227_k2_lq_only_arc_easy",
        "s227_lf_wt2_nll_arc_easy",
        "s227_sup_l_ans_arc_easy",
    ):
        s227_v = _require_finite(anc.get(s227_acc_k), f"anc.{s227_acc_k}")
        _require(0.0 <= s227_v <= 1.0, f"Invalid {s227_acc_k}: {s227_v}")
    for s227_ppl_k in (
        "s227_k1_frozen_wt2_ppl",
        "s227_k2_frozen_wt2_ppl",
        "s227_k2_lq_only_wt2_ppl",
    ):
        s227_p = _require_finite(anc.get(s227_ppl_k), f"anc.{s227_ppl_k}")
        _require(s227_p > 1.0, f"Invalid {s227_ppl_k}: {s227_p}")
    s227_snr = _require_finite(anc.get("s227_lf_self_kl_step0_snr"), "anc.s227_lf_self_kl_step0_snr")
    _require(s227_snr >= 0.0, f"Invalid s227_lf_self_kl_step0_snr: {s227_snr}")

    if enforce_full_eval_count:
        _require(n_arc_easy == int(kg1_cfg["min_arc_easy_eval_items"]), f"ARC-Easy eval count {n_arc_easy} != {kg1_cfg['min_arc_easy_eval_items']}")
        _require(n_arc_chal == int(bm_cfg["arc_challenge"]["eval_items"]), f"ARC-Challenge eval count mismatch: {n_arc_chal}")
    else:
        _require(n_arc_easy >= 4, "Need >=4 ARC-Easy items")

    wt2_seq_len = _require_strict_int(wt2_cfg["seq_len"], "wt2.seq_len")
    wt2_eval_seqs = _require_strict_int(wt2_cfg["eval_seqs"], "wt2.eval_seqs")
    expected_wt2_tokens = wt2_eval_seqs * (wt2_seq_len - 1)

    for arm in expected_arms:
        _require(arm in eval_arms and isinstance(eval_arms[arm], dict), f"Missing/invalid eval_arms[{arm}]")
        _require(arm in choice_eval and isinstance(choice_eval[arm], dict), f"Missing/invalid choice_eval[{arm}]")
        _require(arm in wt2_eval and isinstance(wt2_eval[arm], dict), f"Missing/invalid wt2_eval[{arm}]")
        for fld in ("acc_01", "acc_norm", "ans_acc_tok"):
            vec = eval_arms[arm].get(fld)
            _require(isinstance(vec, list) and len(vec) == n_eval, f"Vector length mismatch for {arm}.{fld}")
            _require(all(type(x) is int and x in (0, 1) for x in vec), f"Non-binary value in {arm}.{fld}")
        la_vec = eval_arms[arm].get("L_ans")
        _require(isinstance(la_vec, list) and len(la_vec) == n_eval, f"Vector length mismatch for {arm}.L_ans")
        for idx_la, la_val in enumerate(la_vec):
            _require_finite(la_val, f"eval_arms.{arm}.L_ans[{idx_la}]")
        ce = choice_eval[arm]
        c_ae = _require_finite(ce.get("arc_easy_choice_acc"), f"ce.{arm}.ae_acc")
        c_ac = _require_finite(ce.get("arc_chal_choice_acc"), f"ce.{arm}.ac_acc")
        c_kl = _require_finite(ce.get("arc_easy_choice_kl_to_k1"), f"ce.{arm}.kl")
        c_ent = _require_finite(ce.get("arc_easy_choice_ent"), f"ce.{arm}.ent")
        n_ae_4c = _require_strict_int(ce.get("n_arc_easy_4c"), f"ce.{arm}.n_ae_4c")
        n_ac_4c = _require_strict_int(ce.get("n_arc_chal_4c"), f"ce.{arm}.n_ac_4c")
        _require(0.0 <= c_ae <= 1.0 and 0.0 <= c_ac <= 1.0, f"Choice acc out of [0,1] for {arm}")
        _require(c_kl >= 0.0 and 0.0 <= c_ent <= math.log(4.0) + 1e-3, f"Choice KL/ent out of bounds for {arm}")
        if arm == "K1_FROZEN":
            _require(c_kl <= 1e-4, f"K1_FROZEN choice KL to K1 must be ~0, got {c_kl}")
        if enforce_full_eval_count:
            _require(780 <= n_ae_4c <= n_arc_easy and 290 <= n_ac_4c <= n_arc_chal, f"4-choice eval counts out of range: {n_ae_4c}/{n_ac_4c}")
        else:
            _require(n_ae_4c >= 4 and n_ac_4c >= 0, "Invalid mock 4-choice eval counts")

    # Validate train_stats bounds & strict zero_task_labels / runtime_label_guard_checked flags
    max_th = _require_finite(zcfg["max_theta_norm"], "zo.max_theta_norm")
    th_tol = max_th + 1e-5
    n_steps_cfg = _require_strict_int(zcfg["n_steps"], "zo.n_steps")
    train_diag_by_run: dict[str, dict[str, Any]] = {}
    all_lf_runtime_guarded = True
    for fam in ADAPTED_FAMILIES:
        expected_zlbl = bool(FAMILY_SPECS[fam]["zero_task_labels"])
        for s in SEEDS_3:
            rn = f"{fam}_s{s}"
            _require(rn in train_stats and isinstance(train_stats[rn], dict), f"Missing/invalid train_stats[{rn}]")
            ts = train_stats[rn]
            n_steps_run = _require_strict_int(ts.get("n_steps"), f"{rn}.n_steps")
            if enforce_full_eval_count:
                _require(n_steps_run == n_steps_cfg, f"{rn}.n_steps {n_steps_run} != {n_steps_cfg}")
            else:
                _require(n_steps_run >= 1, f"{rn}.n_steps must be >= 1")
            acc_steps = _require_strict_int(ts.get("accepted_steps"), f"{rn}.accepted_steps")
            _require(0 <= acc_steps <= n_steps_run, f"{rn}.accepted_steps {acc_steps} out of [0, {n_steps_run}]")
            best_step = _require_strict_int(ts.get("best_val_step"), f"{rn}.best_val_step")
            _require(0 <= best_step <= n_steps_run, f"{rn}.best_val_step {best_step} out of [0, {n_steps_run}]")
            best_norm = _require_finite(ts.get("best_theta_norm"), f"{rn}.best_theta_norm")
            final_norm = _require_finite(ts.get("final_theta_norm"), f"{rn}.final_theta_norm")
            head_norm = _require_finite(ts.get("best_lm_head_norm"), f"{rn}.best_lm_head_norm")
            _require(0.0 <= best_norm <= th_tol, f"{rn}.best_theta_norm {best_norm} > {th_tol}")
            _require(0.0 <= final_norm <= th_tol, f"{rn}.final_theta_norm {final_norm} > {th_tol}")
            _require(0.0 <= head_norm <= best_norm + 1e-5, f"{rn}.best_lm_head_norm {head_norm} > {best_norm}")
            if best_step == 0:
                _require(best_norm <= 1e-12 and head_norm <= 1e-12, f"{rn}: best_val_step==0 requires zero best_theta_norm")
            snr_val = _require_finite(ts.get("pooled_split_half_snr"), f"{rn}.pooled_split_half_snr")
            q_bias = _require_finite(ts.get("qrge_abs_diag_bias"), f"{rn}.qrge_abs_diag_bias")
            _require(q_bias >= 0.0, f"{rn}.qrge_abs_diag_bias negative")
            z_lbl = _require_strict_bool(ts.get("zero_task_labels"), f"{rn}.zero_task_labels")
            _require(z_lbl is expected_zlbl, f"{rn}.zero_task_labels {z_lbl} != expected {expected_zlbl}")
            rt_guard = _require_strict_bool(ts.get("runtime_label_guard_checked"), f"{rn}.runtime_label_guard_checked")
            if expected_zlbl and not rt_guard:
                all_lf_runtime_guarded = False
            cv0 = ts.get("cal_val_step0")
            cvb = ts.get("cal_val_best")
            _require(isinstance(cv0, dict) and isinstance(cvb, dict) and "sel_score" in cv0 and "sel_score" in cvb, f"{rn} missing cal_val diagnostics")
            _require_finite(cv0["sel_score"], f"{rn}.cal_val_step0.sel_score")
            _require_finite(cvb["sel_score"], f"{rn}.cal_val_best.sel_score")
            train_diag_by_run[rn] = {
                "n_steps": n_steps_run,
                "accepted_steps": acc_steps,
                "best_val_step": best_step,
                "best_theta_norm": best_norm,
                "final_theta_norm": final_norm,
                "best_lm_head_norm": head_norm,
                "pooled_split_half_snr": snr_val,
                "cal_val_step0": cv0,
                "cal_val_best": cvb,
            }

    # Validate sanity_checks & runtime_stats.rot_mode
    sanity = outcomes.get("sanity_checks")
    _require(isinstance(sanity, dict) and "sanity_nll" in sanity, "Missing sanity_checks.sanity_nll")
    sanity_nll = _require_finite(sanity["sanity_nll"], "sanity_checks.sanity_nll")
    _require(0.2 < sanity_nll < 8.0, f"sanity_nll out of range (0.2, 8.0): {sanity_nll}")

    rt = outcomes.get("runtime_stats")
    _require(isinstance(rt, dict), "runtime_stats must be dict")
    rot_mode = _require_strict_int(rt.get("rot_mode"), "rt.rot_mode")
    expected_rot_mode = _require_strict_int(anc["slqw_rot_mode"], "anc.slqw_rot_mode")
    _require(rot_mode == expected_rot_mode, f"runtime_stats.rot_mode {rot_mode} != {expected_rot_mode}")

    # Validate loopquant_diagnostics consistency & PREREG budget
    lq = outcomes.get("loopquant_diagnostics")
    _require(isinstance(lq, dict), "loopquant_diagnostics must be dict")
    cldc_b = _require_strict_int(lq.get("cldc_fp16_bytes"), "lq.cldc_fp16_bytes")
    lctc_b = _require_strict_int(lq.get("lctc_fp16_bytes"), "lq.lctc_fp16_bytes")
    tot_lq_b = _require_strict_int(lq.get("total_overhead_bytes"), "lq.total_overhead_bytes")
    _require(cldc_b >= 0 and lctc_b >= 0 and tot_lq_b == cldc_b + lctc_b, "LoopQuant overhead bytes mismatch")
    ov_bpw = _require_finite(lq.get("overhead_bpw"), "lq.overhead_bpw")
    exp_bpw = (float(tot_lq_b) * 8.0) / float(QWEN2_TOTAL_PARAMS)
    _require(abs(ov_bpw - exp_bpw) <= 1e-12, f"LoopQuant overhead_bpw {ov_bpw} != {exp_bpw}")
    max_ov_bpw = _require_finite(lq_cfg["max_overhead_bpw"], "lq_cfg.max_overhead_bpw")
    _require(0.0 <= ov_bpw <= max_ov_bpw, f"LoopQuant overhead_bpw {ov_bpw} > {max_ov_bpw}")
    min_cut = _require_finite(lq.get("min_func_mse_cut_pct"), "lq.min_func_mse_cut_pct")
    max_cut = _require_finite(lq.get("max_func_mse_cut_pct"), "lq.max_func_mse_cut_pct")
    mean_cut = _require_finite(lq.get("mean_func_mse_cut_pct"), "lq.mean_func_mse_cut_pct")
    _require(min_cut <= mean_cut <= max_cut, "LoopQuant func_mse_cut_pct ordering invalid")
    b_drift = _require_finite(lq.get("cal_h15_base_cos_drift"), "lq.cal_h15_base_cos_drift")
    l_drift = _require_finite(lq.get("cal_h15_lq_cos_drift"), "lq.cal_h15_lq_cos_drift")
    d_cut = _require_finite(lq.get("cal_h15_drift_cut_pct"), "lq.cal_h15_drift_cut_pct")
    _require(b_drift > 0.0 and l_drift >= 0.0, "LoopQuant H15 drift bounds invalid")
    exp_d_cut = round(100.0 * (b_drift - l_drift) / max(b_drift, 1e-12), 2)
    _require(abs(d_cut - exp_d_cut) <= 0.02, f"LoopQuant cal_h15_drift_cut_pct {d_cut} != {exp_d_cut}")
    lq_layers = lq.get("layers")
    if enforce_full_eval_count or lq_layers is not None:
        _require(isinstance(lq_layers, dict), "lq.layers must be dict")
        exp_layer_keys = sorted(f"L{int(li)}" for li in prereg["loop_config"]["middle_band"])
        _require(sorted(lq_layers.keys()) == exp_layer_keys, f"lq.layers keys {sorted(lq_layers.keys())} != {exp_layer_keys}")
        lctc_layer_bytes = 0
        layer_cuts: list[float] = []
        for lk in exp_layer_keys:
            ld = lq_layers[lk]
            _require(isinstance(ld, dict), f"lq.layers.{lk} must be dict")
            for kname in ("lctc_k1", "lctc_k2"):
                _require(isinstance(ld.get(kname), dict), f"Missing {lk}.{kname}")
                lctc_layer_bytes += _require_strict_int(ld[kname].get("bytes"), f"{lk}.{kname}.bytes")
            lins = ld.get("linears")
            _require(isinstance(lins, dict) and len(lins) >= 1, f"Missing {lk}.linears")
            for ln, linfo in lins.items():
                layer_cuts.append(_require_finite(linfo.get("func_mse_cut_pct"), f"{lk}.{ln}.func_mse_cut_pct"))
        _require(lctc_layer_bytes == lctc_b, f"LoopQuant layer LCTC bytes {lctc_layer_bytes} != {lctc_b}")
        _require(abs(min_cut - round(min(layer_cuts), 2)) <= 0.02, "LoopQuant min_func_mse_cut_pct mismatch")
        _require(abs(max_cut - round(max(layer_cuts), 2)) <= 0.02, "LoopQuant max_func_mse_cut_pct mismatch")
        _require(abs(mean_cut - round(sum(layer_cuts) / float(len(layer_cuts)), 2)) <= 0.02, "LoopQuant mean_func_mse_cut_pct mismatch")

    # Per-arm summaries
    arm_summaries: dict[str, Any] = {}
    wt2_tokens_total = 0
    for arm in expected_arms:
        ae_acc = _extract_suite_vec(eval_arms[arm], suites, "arc_easy", "acc_norm")
        ae_a01 = _extract_suite_vec(eval_arms[arm], suites, "arc_easy", "acc_01")
        ae_la = _extract_suite_vec(eval_arms[arm], suites, "arc_easy", "L_ans")
        ac_acc = _extract_suite_vec(eval_arms[arm], suites, "arc_challenge", "acc_norm") if n_arc_chal > 0 else []
        all_acc = _extract_suite_vec(eval_arms[arm], suites, None, "acc_norm")
        wt_ppl = _require_finite(wt2_eval[arm].get("wt2_ppl"), f"wt2_ppl.{arm}")
        wt_nll = _require_finite(wt2_eval[arm].get("wt2_nll"), f"wt2_nll.{arm}")
        wt_tok = _require_finite(wt2_eval[arm].get("wt2_tokens"), f"wt2_tokens.{arm}")
        _require(wt_ppl > 0.0 and wt_nll <= 80.0, f"Invalid wt2_ppl/nll bounds for {arm}")
        _require(abs(wt_ppl - math.exp(wt_nll)) <= 1e-6 * max(wt_ppl, 1.0), f"wt2_ppl != exp(wt2_nll) for {arm}")
        _require(wt_tok > 0.0 and wt_tok.is_integer(), f"Invalid wt2_tokens for {arm}: {wt_tok}")
        if enforce_full_eval_count:
            _require(int(wt_tok) == expected_wt2_tokens, f"wt2_tokens {int(wt_tok)} != {expected_wt2_tokens} for {arm}")
        wt2_tokens_total += int(wt_tok)
        ce = choice_eval[arm]
        arm_entry: dict[str, Any] = {
            "arc_easy_acc_norm": _require_finite(sum(ae_acc) / float(len(ae_acc)), f"{arm}.ae_acc"),
            "arc_easy_acc_01": _require_finite(sum(ae_a01) / float(len(ae_a01)), f"{arm}.ae_a01"),
            "arc_easy_l_ans": _require_finite(sum(ae_la) / float(len(ae_la)), f"{arm}.ae_la"),
            "arc_chal_acc_norm": _require_finite(sum(ac_acc) / float(len(ac_acc)), f"{arm}.ac_acc") if ac_acc else 0.0,
            "all_acc_norm": _require_finite(sum(all_acc) / float(len(all_acc)), f"{arm}.all_acc"),
            "arc_easy_choice_acc": float(ce["arc_easy_choice_acc"]),
            "arc_easy_choice_kl_to_k1": float(ce["arc_easy_choice_kl_to_k1"]),
            "arc_easy_choice_ent": float(ce["arc_easy_choice_ent"]),
            "arc_chal_choice_acc": float(ce["arc_chal_choice_acc"]),
            "wt2_ppl": wt_ppl,
            "wt2_nll": wt_nll,
            "wt2_tokens": int(wt_tok),
        }
        if arm in train_diag_by_run:
            arm_entry["train_diagnostics"] = train_diag_by_run[arm]
        arm_summaries[arm] = arm_entry

    k1_ae = _extract_suite_vec(eval_arms["K1_FROZEN"], suites, "arc_easy", "acc_norm")
    k2_ae = _extract_suite_vec(eval_arms["K2_FROZEN"], suites, "arc_easy", "acc_norm")
    k2_lq_ae = _extract_suite_vec(eval_arms["K2_LQ_ONLY"], suites, "arc_easy", "acc_norm")
    k1_ac = _extract_suite_vec(eval_arms["K1_FROZEN"], suites, "arc_challenge", "acc_norm") if n_arc_chal > 0 else []
    k2_ac = _extract_suite_vec(eval_arms["K2_FROZEN"], suites, "arc_challenge", "acc_norm") if n_arc_chal > 0 else []
    k1_ae_mean = arm_summaries["K1_FROZEN"]["arc_easy_acc_norm"]
    k2_ae_mean = arm_summaries["K2_FROZEN"]["arc_easy_acc_norm"]
    k2_ac_mean = arm_summaries["K2_FROZEN"]["arc_chal_acc_norm"]
    k1_wt2 = arm_summaries["K1_FROZEN"]["wt2_ppl"]
    k2_wt2 = arm_summaries["K2_FROZEN"]["wt2_ppl"]
    k2_lq_wt2 = arm_summaries["K2_LQ_ONLY"]["wt2_ppl"]

    # Validate Step-0 diagnostics
    step0 = outcomes.get("step0_diagnostics")
    _require(isinstance(step0, dict), "step0_diagnostics must be dict")
    k_diag = _require_finite(step0.get("k_diag"), "step0.k_diag")
    _require(k_diag >= 1.0, f"Invalid step0.k_diag: {k_diag}")
    if enforce_full_eval_count:
        _require(k_diag == float(_require_strict_int(zcfg["diag_k_dirs"], "zo.diag_k_dirs")), "step0.k_diag mismatch")
    _require_finite(step0.get("step0_mean_qa_kl_nats"), "step0.mean_qa_kl_nats")
    _require_finite(step0.get("step0_mean_qa_ent_nats"), "step0.mean_qa_ent_nats")
    matched_var = _require_finite(step0.get("zobolt_qa_kl_matched_fd_var"), "step0.matched_var")
    mismatched_var = _require_finite(step0.get("zobolt_qa_kl_mismatched_fd_var"), "step0.mismatched_var")
    live_var_cut = _require_finite(step0.get("zobolt_var_cut_ratio"), "step0.var_cut")
    _require(matched_var > 0.0 and mismatched_var > 0.0, "step0 FD variances must be positive")
    exp_var_cut = mismatched_var / max(matched_var, 1e-12)
    _require(abs(live_var_cut - exp_var_cut) <= 1e-6 * max(exp_var_cut, 1.0), "step0 zobolt_var_cut_ratio mismatch")
    q1_mean = _require_finite(step0.get("qrge1_mean_u1u1_over_d"), "step0.qrge1_mean")
    q2_mean = _require_finite(step0.get("qrge2_mean_u1u2_over_d"), "step0.qrge2_mean")
    live_qrge1_bias = _require_finite(step0.get("qrge1_abs_diag_bias"), "step0.qrge1_bias")
    live_qrge2_bias = _require_finite(step0.get("qrge2_abs_diag_bias"), "step0.qrge2_bias")
    _require(abs(live_qrge1_bias - abs(q1_mean - 1.0)) <= 1e-9, "step0 qrge1_abs_diag_bias mismatch")
    _require(abs(live_qrge2_bias - abs(q2_mean - 1.0)) <= 1e-9, "step0 qrge2_abs_diag_bias mismatch")
    step0_snr_map = {
        "LF_QA_CHOICE_KL": _require_finite(step0.get("step0_snr_qa_choice_kl"), "step0.snr_kl"),
        "LF_QA_CHOICE_ENT": _require_finite(step0.get("step0_snr_qa_choice_ent"), "step0.snr_ent"),
        "LF_QA_CHOICE_KL_WT2": _require_finite(step0.get("step0_snr_qa_choice_kl_wt2"), "step0.snr_kl_wt2"),
    }

    # Per-family 3-seed aggregation & paired permutation tests
    n_perm_1 = _require_strict_int(kg1_cfg["n_perm"], "kg1.n_perm")
    seed_b1 = _require_strict_int(kg1_cfg["perm_seed_base"], "kg1.perm_seed_base")
    family_summaries: dict[str, Any] = {}
    family_mean_ae_vecs: dict[str, list[float]] = {}
    family_mean_ac_vecs: dict[str, list[float]] = {}

    for f_idx, fam in enumerate(ADAPTED_FAMILIES):
        runs = [f"{fam}_s{s}" for s in SEEDS_3]
        ae_vecs = [_extract_suite_vec(eval_arms[r], suites, "arc_easy", "acc_norm") for r in runs]
        mean_ae_vec = _mean_vecs(ae_vecs)
        family_mean_ae_vecs[fam] = mean_ae_vec
        if n_arc_chal > 0:
            ac_vecs = [_extract_suite_vec(eval_arms[r], suites, "arc_challenge", "acc_norm") for r in runs]
            family_mean_ac_vecs[fam] = _mean_vecs(ac_vecs)
        else:
            family_mean_ac_vecs[fam] = []

        ae_vals = [arm_summaries[r]["arc_easy_acc_norm"] for r in runs]
        ac_vals = [arm_summaries[r]["arc_chal_acc_norm"] for r in runs]
        all_vals = [arm_summaries[r]["all_acc_norm"] for r in runs]
        c_ae_vals = [arm_summaries[r]["arc_easy_choice_acc"] for r in runs]
        c_kl_vals = [arm_summaries[r]["arc_easy_choice_kl_to_k1"] for r in runs]
        c_ac_vals = [arm_summaries[r]["arc_chal_choice_acc"] for r in runs]
        wt_vals = [arm_summaries[r]["wt2_ppl"] for r in runs]
        norm_vals = [train_diag_by_run[r]["best_theta_norm"] for r in runs]
        final_norm_vals = [train_diag_by_run[r]["final_theta_norm"] for r in runs]
        head_vals = [train_diag_by_run[r]["best_lm_head_norm"] for r in runs]
        snr_vals = [train_diag_by_run[r]["pooled_split_half_snr"] for r in runs]
        acc_vals = [train_diag_by_run[r]["accepted_steps"] for r in runs]
        best_step_vals = [train_diag_by_run[r]["best_val_step"] for r in runs]
        bias_vals = [_require_finite(train_stats[r]["qrge_abs_diag_bias"], f"{r}.qbias") for r in runs]
        z_lbls = all(train_stats[r]["zero_task_labels"] is True for r in runs)

        p_vs_k2 = paired_sign_flip_p(mean_ae_vec, k2_ae, seed=seed_b1 + f_idx * 10 + 1, n_perm=n_perm_1)
        p_vs_k1 = paired_sign_flip_p(mean_ae_vec, k1_ae, seed=seed_b1 + f_idx * 10 + 2, n_perm=n_perm_1)
        p_vs_lq = paired_sign_flip_p(mean_ae_vec, k2_lq_ae, seed=seed_b1 + f_idx * 10 + 3, n_perm=n_perm_1)
        per_seed_vs_k2 = [
            paired_sign_flip_p(ae_vecs[si], k2_ae, seed=seed_b1 + f_idx * 10 + 4 + si, n_perm=n_perm_1)
            for si in range(len(SEEDS_3))
        ]
        p_ac_vs_k2 = (
            paired_sign_flip_p(family_mean_ac_vecs[fam], k2_ac, seed=seed_b1 + f_idx * 10 + 8, n_perm=n_perm_1)
            if len(k2_ac) >= 4 else {"n": 0, "mean_delta": 0.0, "gains": 0, "losses": 0, "p_one_sided": 1.0}
        )

        wt_mean = sum(wt_vals) / float(len(wt_vals))
        family_summaries[fam] = {
            "runs": runs,
            "zero_task_labels": z_lbls,
            "arc_easy_acc_norm": _mean_std(ae_vals),
            "arc_chal_acc_norm": _mean_std(ac_vals),
            "all_acc_norm": _mean_std(all_vals),
            "arc_easy_choice_acc": _mean_std(c_ae_vals),
            "arc_easy_choice_kl_to_k1": _mean_std(c_kl_vals),
            "arc_chal_choice_acc": _mean_std(c_ac_vals),
            "wt2_ppl": _mean_std(wt_vals),
            "wt2_delta_vs_k2_frozen": _require_finite(wt_mean - k2_wt2, f"{fam}.dwt_k2"),
            "wt2_delta_vs_k2_lq_only": _require_finite(wt_mean - k2_lq_wt2, f"{fam}.dwt_lq"),
            "wt2_delta_vs_k1_frozen": _require_finite(wt_mean - k1_wt2, f"{fam}.dwt_k1"),
            "best_theta_norm": _mean_std(norm_vals),
            "final_theta_norm": _mean_std(final_norm_vals),
            "best_lm_head_norm": _mean_std(head_vals),
            "pooled_snr": _mean_std(snr_vals),
            "accepted_steps_per_seed": {str(s): acc_vals[i] for i, s in enumerate(SEEDS_3)},
            "best_val_step_per_seed": {str(s): best_step_vals[i] for i, s in enumerate(SEEDS_3)},
            "rollback_to_step0_seeds": sum(1 for bs in best_step_vals if bs == 0),
            "all_3_seeds_moved_and_selected": all(n > 0.0 and bs > 0 for n, bs in zip(norm_vals, best_step_vals)),
            "qrge_abs_diag_bias": _mean_std(bias_vals),
            "vs_k2_frozen": p_vs_k2,
            "vs_k1_frozen": p_vs_k1,
            "vs_k2_lq_only": p_vs_lq,
            "arc_chal_vs_k2_frozen": p_ac_vs_k2,
            "per_seed_vs_k2_frozen": {str(s): per_seed_vs_k2[i] for i, s in enumerate(SEEDS_3)},
            "all_3_seeds_beat_k2_frozen": all(v > k2_ae_mean for v in ae_vals),
        }

    # Deterministically select best label-free arm (highest 3-seed ARC-Easy mean; tie-break: lowest WT2 PPL)
    best_lf_arm = sorted(
        LABEL_FREE_FAMILIES,
        key=lambda f: (
            -family_summaries[f]["arc_easy_acc_norm"]["mean"],
            family_summaries[f]["wt2_ppl"]["mean"],
            LABEL_FREE_FAMILIES.index(f),
        ),
    )[0]

    # --- KG-1: Unlabeled QA-Format head_logprobs Cure ---
    min_gain_k2 = float(kg1_cfg["min_gain_vs_k2_frozen_pp"]) / 100.0
    min_step0_snr = float(kg1_cfg["min_step0_snr"])
    p_th_1 = _require_finite(kg1_cfg["p_threshold"], "kg1.p_threshold")
    max_wt2_d = float(kg1_cfg["max_wt2_delta_vs_k2_frozen"])
    lf_iso_ast = _require_strict_int(hygiene["lf_isolation_ast_violations"], "hyg.lf_iso")

    kg1_per_arm: dict[str, Any] = {}
    for fam in LABEL_FREE_FAMILIES:
        fs = family_summaries[fam]
        c_zero = (fs["zero_task_labels"] is True and lf_iso_ast == 0 and all_lf_runtime_guarded) if bool(kg1_cfg["require_zero_task_labels"]) else True
        c_snr = step0_snr_map[fam] >= min_step0_snr - 1e-12
        c_moved = (fs["all_3_seeds_moved_and_selected"] is True) if bool(kg1_cfg["require_all_3_seeds_moved_and_selected"]) else True
        c_gain = fs["vs_k2_frozen"]["mean_delta"] >= min_gain_k2 - 1e-12
        c_pval = fs["vs_k2_frozen"]["p_one_sided"] < p_th_1
        c_wt2 = fs["wt2_delta_vs_k2_frozen"] <= max_wt2_d + 1e-12
        kg1_per_arm[fam] = {
            "pass": bool(c_zero and c_snr and c_moved and c_gain and c_pval and c_wt2),
            "step0_snr": step0_snr_map[fam],
            "checks": {
                "zero_task_labels_and_isolation": c_zero,
                "step0_snr_ge_1p5": c_snr,
                "all_3_seeds_moved_and_selected": c_moved,
                "mean_gain_ge_0p75pp": c_gain,
                "paired_p_lt_0p05": c_pval,
                "wt2_delta_le_0p15": c_wt2,
            },
        }
    kg1_pass = any(v["pass"] for v in kg1_per_arm.values())

    # --- KG-2: Mechanistic Resolution of S217 vs S227 (Capture Fractions & Beats R5_NOISE_CHOICE) ---
    n_perm_2 = _require_strict_int(kg2_cfg["n_perm"], "kg2.n_perm")
    seed_b2 = _require_strict_int(kg2_cfg["perm_seed_base"], "kg2.perm_seed_base")
    sup_gain = family_summaries["SUP_L_ANS"]["arc_easy_acc_norm"]["mean"] - k2_ae_mean
    best_lf_gain = family_summaries[best_lf_arm]["arc_easy_acc_norm"]["mean"] - k2_ae_mean
    shuf_gain = family_summaries["R5_QA_SHUF_LABELS"]["arc_easy_acc_norm"]["mean"] - k2_ae_mean
    capture_frac = (best_lf_gain / sup_gain) if sup_gain > 1e-12 else 0.0
    shuf_capture_frac = (shuf_gain / sup_gain) if sup_gain > 1e-12 else 0.0
    lf_capture_by_arm = {
        fam: _require_finite(((family_summaries[fam]["arc_easy_acc_norm"]["mean"] - k2_ae_mean) / sup_gain) if sup_gain > 1e-12 else 0.0, f"cap.{fam}")
        for fam in LABEL_FREE_FAMILIES
    }
    sup_ac_gain = family_summaries["SUP_L_ANS"]["arc_chal_acc_norm"]["mean"] - k2_ac_mean
    best_lf_ac_gain = family_summaries[best_lf_arm]["arc_chal_acc_norm"]["mean"] - k2_ac_mean
    shuf_ac_gain = family_summaries["R5_QA_SHUF_LABELS"]["arc_chal_acc_norm"]["mean"] - k2_ac_mean
    capture_frac_ac = (best_lf_ac_gain / sup_ac_gain) if sup_ac_gain > 1e-12 else 0.0
    shuf_capture_frac_ac = (shuf_ac_gain / sup_ac_gain) if sup_ac_gain > 1e-12 else 0.0

    best_vs_noise = paired_sign_flip_p(
        family_mean_ae_vecs[best_lf_arm],
        family_mean_ae_vecs["R5_NOISE_CHOICE"],
        seed=seed_b2 + 1,
        n_perm=n_perm_2,
    )
    lf_vs_noise_all = {
        fam: paired_sign_flip_p(
            family_mean_ae_vecs[fam],
            family_mean_ae_vecs["R5_NOISE_CHOICE"],
            seed=seed_b2 + 10 + i,
            n_perm=n_perm_2,
        )
        for i, fam in enumerate(LABEL_FREE_FAMILIES)
    }
    best_vs_shuf = paired_sign_flip_p(
        family_mean_ae_vecs[best_lf_arm],
        family_mean_ae_vecs["R5_QA_SHUF_LABELS"],
        seed=seed_b2 + 20,
        n_perm=n_perm_2,
    )
    sup_vs_shuf = paired_sign_flip_p(
        family_mean_ae_vecs["SUP_L_ANS"],
        family_mean_ae_vecs["R5_QA_SHUF_LABELS"],
        seed=seed_b2 + 21,
        n_perm=n_perm_2,
    )
    r5_noise_norm_mean = family_summaries["R5_NOISE_CHOICE"]["best_theta_norm"]["mean"]
    r5_shuf_norm_mean = family_summaries["R5_QA_SHUF_LABELS"]["best_theta_norm"]["mean"]
    r5_noise_degrades = family_summaries["R5_NOISE_CHOICE"]["vs_k2_frozen"]["mean_delta"] < 0.0
    p_vs_noise_th = _require_finite(kg2_cfg["p_vs_noise_threshold"], "kg2.p_vs_noise_threshold")

    kg2_checks = {
        "sup_gain_positive": (sup_gain > 0.0) if bool(kg2_cfg["require_positive_sup_gain"]) else True,
        "r5_shuf_genuinely_perturbed": r5_shuf_norm_mean >= float(kg2_cfg["min_r5_shuf_mean_theta_norm"]),
        "r5_noise_genuinely_perturbed": r5_noise_norm_mean >= float(kg2_cfg["min_r5_noise_mean_theta_norm"]),
        "r5_noise_degrades_vs_k2_frozen": r5_noise_degrades if bool(kg2_cfg["require_r5_noise_degrades_vs_k2"]) else True,
        "best_lf_beats_r5_noise_p_lt_0p01": (
            best_vs_noise["mean_delta"] > 0.0
            and best_vs_noise["p_one_sided"] < p_vs_noise_th
        ),
    }
    kg2_pass = all(kg2_checks.values())

    # --- KG-3: 0 B Backprop, ZO-BOLT Var Cut >= 10x, Q-RGE2 Unbiasedness, & Zero Label/Eval Leaks ---
    n_perm_3 = _require_strict_int(kg3_cfg["n_perm"], "kg3.n_perm")
    seed_b3 = _require_strict_int(kg3_cfg["perm_seed_base"], "kg3.perm_seed_base")
    best_lf_vec = family_mean_ae_vecs[best_lf_arm]
    ent_lf_vec = family_mean_ae_vecs["LF_QA_CHOICE_ENT"]
    k1_ent_vec = family_mean_ae_vecs["R5_K1_QA_ENT"]
    _require(len(best_lf_vec) == len(k2_ae) == len(k1_ent_vec) == len(k1_ae) == len(ent_lf_vec), "2x2 vector length mismatch")

    inter_best_diffs = [(a - b) - (c - d) for a, b, c, d in zip(best_lf_vec, k2_ae, k1_ent_vec, k1_ae)]
    inter_best_stat = paired_sign_flip_diffs_p(inter_best_diffs, seed=seed_b3 + 1, n_perm=n_perm_3)
    inter_ent_diffs = [(a - b) - (c - d) for a, b, c, d in zip(ent_lf_vec, k2_ae, k1_ent_vec, k1_ae)]
    inter_ent_stat = paired_sign_flip_diffs_p(inter_ent_diffs, seed=seed_b3 + 2, n_perm=n_perm_3)

    exact_had = prove_had163_ortho_exact_q()
    exact_qrge = prove_quzo_qrge_bias_exact_q()
    exact_bolt = prove_zobolt_inv_mu2_cancellation_exact_q()
    exact_q_ok = bool(
        exact_had["exact_ortho"]
        and exact_qrge["qrge2_exact_unbiased"]
        and exact_qrge["qrge1_strictly_biased"]
        and exact_bolt["matched_var_zero"]
    )
    k1_ent_norm_mean = family_summaries["R5_K1_QA_ENT"]["best_theta_norm"]["mean"]
    bp_bytes = _require_strict_int(rt.get("backprop_bytes"), "rt.backprop_bytes")
    bp_ast = _require_strict_int(hygiene["backprop_ast_calls"], "hyg.backprop_ast_calls")
    bp_raw = _require_strict_int(hygiene["backprop_raw_hits"], "hyg.backprop_raw_hits")

    kg3_checks = {
        "backprop_bytes_0": bp_bytes == 0,
        "zero_backprop_calls_ast_raw": (bp_ast == 0 and bp_raw == 0) if bool(kg3_cfg["require_zero_backprop_calls"]) else True,
        "zero_lf_label_or_eval_access": (lf_iso_ast == 0 and all_lf_runtime_guarded) if bool(kg3_cfg["require_zero_lf_isolation_violations"]) else True,
        "exact_q_qrge2_and_zobolt_proved": exact_q_ok if bool(kg3_cfg["require_exact_q_proofs"]) else True,
        "live_step0_qrge2_lower_bias": (live_qrge2_bias < live_qrge1_bias) if bool(kg3_cfg["require_live_qrge2_lower_bias_than_qrge1"]) else True,
        "live_zobolt_var_cut_ge_10x": live_var_cut >= float(kg3_cfg["min_zobolt_var_cut_ratio"]),
        "r5_k1_qa_ent_non_vacuous": k1_ent_norm_mean >= float(kg3_cfg["min_k1_qa_ent_mean_theta_norm"]),
    }
    kg3_pass = all(kg3_checks.values())

    # --- KG-4: Hardware, Live NVML, >=40 R5 Closure Probes, & Zero Hygiene Defects ---
    peak_vram = _require_finite(rt.get("peak_vram_gib"), "rt.peak_vram_gib")
    alloc_after = _require_strict_int(rt.get("cuda_alloc_after_bytes"), "rt.cuda_alloc_after_bytes")
    tot_toks = _require_strict_int(rt.get("total_tokens_processed"), "rt.total_tokens_processed")
    if enforce_full_eval_count:
        seq_tok = wt2_seq_len - 1
        k_pairs_cfg = _require_strict_int(zcfg["k_pairs"], "zo.k_pairs")
        qa_b_items = _require_strict_int(zcfg["qa_zo_batch_items"], "zo.qa_zo_batch_items")
        sup_b_items = _require_strict_int(zcfg["sup_batch_items"], "zo.sup_batch_items")
        sup_wt_seqs = _require_strict_int(zcfg["sup_wt_batch_seqs"], "zo.sup_wt_batch_seqs")
        n_qa_runs = 5 * len(SEEDS_3)
        n_sup_runs = 2 * len(SEEDS_3)
        min_train_tok = (
            n_qa_runs * n_steps_cfg * (1 + 2 * k_pairs_cfg) * qa_b_items * 25
            + n_sup_runs * n_steps_cfg * (1 + 2 * k_pairs_cfg) * (sup_b_items + sup_wt_seqs * seq_tok)
        )
        min_tokens_floor = wt2_tokens_total + len(expected_arms) * n_eval + min_train_tok
    else:
        min_tokens_floor = wt2_tokens_total + len(expected_arms) * n_eval

    nvml_check = validate_nvml_telemetry(outcomes["nvml_telemetry"], prereg, tot_toks, min_tokens=min_tokens_floor)
    hyg_zero = all(
        _require_strict_int(hygiene[k], f"hyg.{k}") == 0
        for k in (
            "bare_assert_count", "ast_dup_def_count", "backprop_ast_calls",
            "backprop_raw_hits", "lf_isolation_ast_violations", "python_home_leaks",
            "python_cr_bytes", "track_cr_files", "track_home_leaks", "pycache_count",
            "weight_file_count", "unlisted_file_count",
        )
    )
    r5_count = _require_strict_int(r5_probes["passed_count"], "r5.passed_count")
    r5_all_ok = _require_strict_bool(r5_probes["all_passed"], "r5.all_passed")

    kg4_checks = {
        "peak_vram_within_bounds": float(kg4_cfg["min_vram_gib"]) <= peak_vram <= float(kg4_cfg["max_vram_gib"]),
        "teardown_cuda_alloc_zero": (alloc_after == 0) if bool(kg4_cfg["require_zero_post_teardown_alloc"]) else True,
        "backprop_bytes_0": bp_bytes == 0,
        "nvml_telemetry_complete": nvml_check["pass"] if bool(kg4_cfg["require_nvml_telemetry_complete"]) else True,
        "r5_closure_probes_ge_40": r5_all_ok and r5_count >= int(kg4_cfg["min_r5_closure_probes"]),
        "hygiene_all_zero_defects": hyg_zero if bool(kg4_cfg["require_zero_hygiene_defects"]) else True,
    }
    kg4_pass = all(kg4_checks.values())

    # Decision Rule
    any_lf_partial = any(
        step0_snr_map[fam] >= min_step0_snr - 1e-12
        and family_summaries[fam]["all_3_seeds_moved_and_selected"] is True
        and family_summaries[fam]["vs_k2_frozen"]["mean_delta"] > 0.0
        and family_summaries[fam]["vs_k2_frozen"]["p_one_sided"] < p_th_1
        and lf_vs_noise_all[fam]["mean_delta"] > 0.0
        and lf_vs_noise_all[fam]["p_one_sided"] < p_vs_noise_th
        for fam in LABEL_FREE_FAMILIES
    )
    if kg1_pass and kg2_pass and kg3_pass and kg4_pass:
        decision = "PROMOTE_TO_STAGE2"
        overall_pass = True
    elif kg4_pass and kg3_pass and any_lf_partial:
        decision = "PARTIAL_UNLOCK"
        overall_pass = False
    else:
        decision = "FALSIFIED"
        overall_pass = False

    prereg_summary = {
        "slqw_rot_mode": expected_rot_mode,
        "slqw_base_bpw": _require_finite(anc["slqw_base_bpw"], "anc.slqw_base_bpw"),
        "trainable_params": _require_strict_int(prereg["lora_config"]["trainable_params"], "lora.trainable_params"),
        "wt2_eval_seqs": wt2_eval_seqs,
        "wt2_seq_len": wt2_seq_len,
        "middle_band": [int(x) for x in prereg["loop_config"]["middle_band"]],
        "n_steps": n_steps_cfg,
        "qa_unlabeled_fit_items": _require_strict_int(bm_cfg["arc_easy"]["qa_unlabeled_fit_items"], "ae.qa_fit"),
        "qa_unlabeled_val_items": _require_strict_int(bm_cfg["arc_easy"]["qa_unlabeled_val_items"], "ae.qa_val"),
    }

    return {
        "schema": "aletheia.verdict.w27.s231_qa_selfdistill_k2.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "model": prereg["model"],
        "model_snapshot": prereg["model_snapshot"],
        "siliqwen2_slqw_filename": prereg["siliqwen2_slqw_filename"],
        "siliqwen2_slqw_sha256": prereg["siliqwen2_slqw_sha256"],
        "prereg_sha256": prereg_sha,
        "paired_outcomes_sha256": outcomes_sha,
        "prereg_summary": prereg_summary,
        "decision": decision,
        "overall_pass": overall_pass,
        "best_lf_arm": best_lf_arm,
        "capture_fraction": _require_finite(capture_frac, "capture_fraction"),
        "shuf_capture_fraction": _require_finite(shuf_capture_frac, "shuf_capture_fraction"),
        "lf_capture_by_arm": lf_capture_by_arm,
        "capture_fraction_arc_chal": _require_finite(capture_frac_ac, "capture_fraction_ac"),
        "shuf_capture_fraction_arc_chal": _require_finite(shuf_capture_frac_ac, "shuf_capture_fraction_ac"),
        "sup_gain_vs_k2_frozen": _require_finite(sup_gain, "sup_gain"),
        "best_lf_gain_vs_k2_frozen": _require_finite(best_lf_gain, "best_lf_gain"),
        "shuf_gain_vs_k2_frozen": _require_finite(shuf_gain, "shuf_gain"),
        "eval_counts": {
            "arc_easy": n_arc_easy,
            "arc_challenge": n_arc_chal,
            "total": n_eval,
            "arc_easy_4c": int(choice_eval["K1_FROZEN"]["n_arc_easy_4c"]),
            "arc_chal_4c": int(choice_eval["K1_FROZEN"]["n_arc_chal_4c"]),
        },
        "anchors": {a: arm_summaries[a] for a in ANCHOR_ARMS},
        "family_summaries": family_summaries,
        "arm_summaries": arm_summaries,
        "comparisons": {
            "best_lf_vs_r5_noise": best_vs_noise,
            "lf_vs_r5_noise_all": lf_vs_noise_all,
            "best_lf_vs_r5_shuf": best_vs_shuf,
            "sup_vs_r5_shuf": sup_vs_shuf,
            "interaction_2x2_best_lf": inter_best_stat,
            "interaction_2x2_qa_ent_matched": inter_ent_stat,
        },
        "exact_q_proofs": {
            "had163_ortho": exact_had,
            "quzo_qrge2_vs_qrge1": exact_qrge,
            "zobolt_inv_mu2": exact_bolt,
        },
        "step0_diagnostics": step0,
        "loopquant_diagnostics": outcomes["loopquant_diagnostics"],
        "runtime_stats": rt,
        "nvml_telemetry": outcomes["nvml_telemetry"],
        "nvml_validation": nvml_check,
        "hygiene": hygiene,
        "r5_closure_probes": r5_probes,
        "kill_gates": {
            "KG-1": {"pass": kg1_pass, "per_arm": kg1_per_arm},
            "KG-2": {"pass": kg2_pass, "checks": kg2_checks},
            "KG-3": {"pass": kg3_pass, "checks": kg3_checks},
            "KG-4": {"pass": kg4_pass, "checks": kg4_checks},
        },
        "gate_verification_scope": {
            "in_script_offline_verified": [
                "PREREG.json SHA-256 & schema/bounds binding",
                "paired_outcomes.json SHA-256 & 10,000-perm paired sign-flip re-derivation",
                "Pure-Q Fraction proofs (Had16_3 ortho, Q-RGE2 vs Q-RGE1, ZO-BOLT 1/mu^2)",
                f"{r5_count} R5/closure negative-control probes",
                "AST backprop/label-isolation/text/unlisted-file hygiene & NVML validation",
                "STAGE1_VERDICT.json _strict_json_eq & STAGE1_REPORT.md exact parity",
            ],
            "live_gpu_immutable_measurements": [
                "SiliQwen 2.0 .slqw payload CRC32 & WT2-only LoopQuant L12..L15 calibration",
                "0 B-backprop ZO-BOLT trajectories across 21 adapted runs (3 seeds x 7 families)",
                "Held-out ARC-Easy (N=800), ARC-Challenge (N=300), 4-choice letter head_logprobs, & WT2_eval (32x128)",
                "Peak VRAM, torch.cuda.memory_allocated()==0 teardown, 100 Hz live NVML telemetry",
            ],
            "external_cli_gates_required": [
                "6x -I --check bit-identical parity (track/ & repo/ x -I -B, -I -O -B, -I -B -W error)",
                "aletheia 2.1.0 audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS",
                f"Post-process nvidia-smi memory.used < {post_smi_max:g} MiB check after GPU worker exit",
            ],
        },
    }


def render_stage1_report(v: dict[str, Any]) -> str:
    """Deterministic byte-reproducible Markdown Stage-1 Report."""
    nv = v["nvml_telemetry"]
    rt = v["runtime_stats"]
    lq = v["loopquant_diagnostics"]
    s0 = v["step0_diagnostics"]
    cmp = v["comparisons"]
    kgs = v["kill_gates"]
    best = v["best_lf_arm"]
    fs = v["family_summaries"]
    anc = v["anchors"]
    ps = v["prereg_summary"]
    mid_band = ps["middle_band"]
    mid_lbl = f"L{mid_band[0]}..L{mid_band[-1]}" if mid_band else "L?"
    r5_n = v["r5_closure_probes"]["passed_count"]
    step0_snr_by_fam = {
        "LF_QA_CHOICE_KL": f"`{s0['step0_snr_qa_choice_kl']:.3f}`",
        "LF_QA_CHOICE_ENT": f"`{s0['step0_snr_qa_choice_ent']:.3f}`",
        "LF_QA_CHOICE_KL_WT2": f"`{s0['step0_snr_qa_choice_kl_wt2']:.3f}`",
    }

    lines: list[str] = [
        f"# Track {v['track']} Stage-1 Report (`{v['experiment']}`: Unlabeled QA-Prompt 4-Choice `head_logprobs` Self-Distillation on `SiliQwen 2.0 K=2`, `0 B` Backprop `ZO-BOLT`)",
        "",
        f"- **Model:** `SiliQwen 2.0` (`{v['siliqwen2_slqw_filename']}`, `rot_mode={rt['rot_mode']}`, `{ps['slqw_base_bpw']:.4f} bpw`, SHA-256 `{v['siliqwen2_slqw_sha256'][:16]}...`) | Base: `{v['model']}` (`{v['model_snapshot'][:12]}...`)",
        f"- **PREREG.json SHA-256:** `{v['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{v['paired_outcomes_sha256']}`",
        f"- **Decision:** `{v['decision']}` (`overall_pass={v['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kgs['KG-1']['pass']}`, `KG-2={kgs['KG-2']['pass']}`, `KG-3={kgs['KG-3']['pass']}`, `KG-4={kgs['KG-4']['pass']}`",
        f"- **Best Zero-Label QA Arm:** `{best}` (`ARC-Easy={fs[best]['arc_easy_acc_norm']['mean']*100:.2f}% +/- {fs[best]['arc_easy_acc_norm']['std']*100:.2f}%`, `dK2={v['best_lf_gain_vs_k2_frozen']*100:+.2f} pp`, `p={fs[best]['vs_k2_frozen']['p_one_sided']:.5f}`, `WT2={fs[best]['wt2_ppl']['mean']:.3f}`, capture=`{v['capture_fraction']*100:.1f}%` of `SUP_L_ANS` gain `{v['sup_gain_vs_k2_frozen']*100:+.2f} pp`; `R5_QA_SHUF_LABELS` capture=`{v['shuf_capture_fraction']*100:.1f}%` [`{v['shuf_gain_vs_k2_frozen']*100:+.2f} pp`]).",
        f"- **Data Isolation:** `S210 LoopQuant ({mid_lbl})` (`+{lq['overhead_bpw']:.5f} bpw`, MSE cut `{lq['min_func_mse_cut_pct']:.1f}-{lq['max_func_mse_cut_pct']:.1f}%`, cal `H15` drift cut `{lq['cal_h15_drift_cut_pct']:+.2f}%`) calibrated on `WT2_cal` only; `d={ps['trainable_params']}` readout bases & ALL `LF_QA_*` arms used strictly **{ps['qa_unlabeled_fit_items']}+{ps['qa_unlabeled_val_items']} unlabeled 4-choice `ARC-Easy` cal prompts (`ZERO` ground-truth labels, `ZERO` test access, `lf_isolation_ast_violations={v['hygiene']['lf_isolation_ast_violations']}`)**.",
        "",
        f"## 1. Held-Out Evaluation Summary (Primary `ARC-Easy N={v['eval_counts']['arc_easy']}`, Secondary `ARC-Chal N={v['eval_counts']['arc_challenge']}`, `4-Choice Letter N={v['eval_counts']['arc_easy_4c']}`, `WT2_eval {ps['wt2_eval_seqs']}x{ps['wt2_seq_len']}`)",
        "",
        "| Arm / 3-Seed Family | Labels | `ARC-Easy` | `d vs K2_FRZ` | `p(vs K2)` | `ARC-Chal` | `4c-Letter` | `4c-KL(K1)` | `WT2 PPL` | `dWT2(K2)` | `Best ||theta||` | `Step-0 SNR` | `Best Step` | `QRGE Bias` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]

    k2_ae = anc["K2_FROZEN"]["arc_easy_acc_norm"]
    k2_wt = anc["K2_FROZEN"]["wt2_ppl"]
    for a_name in ANCHOR_ARMS:
        a = anc[a_name]
        lines.append(
            f"| `{a_name}` | `0` | `{a['arc_easy_acc_norm']*100:.2f}%` | `{(a['arc_easy_acc_norm']-k2_ae)*100:+.2f} pp` | `—` | "
            f"`{a['arc_chal_acc_norm']*100:.2f}%` | `{a['arc_easy_choice_acc']*100:.2f}%` | `{a['arc_easy_choice_kl_to_k1']:.4f}` | "
            f"`{a['wt2_ppl']:.3f}` | `{a['wt2_ppl']-k2_wt:+.3f}` | `0.000` | `—` | `—` | `—` |"
        )
    for fam in ADAPTED_FAMILIES:
        f = fs[fam]
        lbl = "`0`" if f["zero_task_labels"] else ("`shuf`" if fam == "R5_QA_SHUF_LABELS" else "`cal`")
        bold = "**" if fam == best else ""
        s0_snr = step0_snr_by_fam.get(fam, "`—`")
        b_steps = "/".join(str(f["best_val_step_per_seed"][str(s)]) for s in SEEDS_3)
        lines.append(
            f"| {bold}`{fam}`{bold} | {lbl} | `{f['arc_easy_acc_norm']['mean']*100:.2f}% +/- {f['arc_easy_acc_norm']['std']*100:.2f}%` | "
            f"`{f['vs_k2_frozen']['mean_delta']*100:+.2f} pp` | `{f['vs_k2_frozen']['p_one_sided']:.5f}` | "
            f"`{f['arc_chal_acc_norm']['mean']*100:.2f}%` | `{f['arc_easy_choice_acc']['mean']*100:.2f}%` | `{f['arc_easy_choice_kl_to_k1']['mean']:.4f}` | "
            f"`{f['wt2_ppl']['mean']:.3f}` | `{f['wt2_delta_vs_k2_frozen']:+.3f}` | "
            f"`{f['best_theta_norm']['mean']:.3f}` | {s0_snr} | `{b_steps}` | `{f['qrge_abs_diag_bias']['mean']:.4f}` |"
        )

    lines.extend([
        "",
        "## 2. Per-Seed Breakdown (`101 / 202 / 303` on Held-Out `ARC-Easy`, `4c-Letter`, & `WT2_eval`)",
        "",
        "| Run | `ARC-Easy` | `d vs K2_FRZ` | `ARC-Chal` | `4c-Letter` | `WT2 PPL` | `dWT2(K2)` | `Accepted` | `Best Step` | `Best ||theta||` | `Train SNR` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for fam in ADAPTED_FAMILIES:
        for s in SEEDS_3:
            rn = f"{fam}_s{s}"
            a = v["arm_summaries"][rn]
            td = a["train_diagnostics"]
            lines.append(
                f"| `{rn}` | `{a['arc_easy_acc_norm']*100:.2f}%` | `{(a['arc_easy_acc_norm']-k2_ae)*100:+.2f} pp` | "
                f"`{a['arc_chal_acc_norm']*100:.2f}%` | `{a['arc_easy_choice_acc']*100:.2f}%` | `{a['wt2_ppl']:.3f}` | `{a['wt2_ppl']-k2_wt:+.3f}` | "
                f"`{td['accepted_steps']}/{td['n_steps']}` | `{td['best_val_step']}` | `{td['best_theta_norm']:.3f}` | `{td['pooled_split_half_snr']:.2f}` |"
            )

    lines.extend([
        "",
        "## 3. Preregistered Kill Gates (`KG-1..KG-4`) & Mechanistic `S217` vs `S227` Resolution",
        "",
        f"- **`KG-1` (`{kgs['KG-1']['pass']}`):** `LF_QA_CHOICE_KL={kgs['KG-1']['per_arm']['LF_QA_CHOICE_KL']['pass']}` (Step-0 SNR=`{s0['step0_snr_qa_choice_kl']:.3f}`, Step-0 KL=`{s0['step0_mean_qa_kl_nats']:.4f}` nat), "
        f"`LF_QA_CHOICE_ENT={kgs['KG-1']['per_arm']['LF_QA_CHOICE_ENT']['pass']}` (Step-0 SNR=`{s0['step0_snr_qa_choice_ent']:.3f}`, Step-0 H=`{s0['step0_mean_qa_ent_nats']:.4f}` nat), "
        f"`LF_QA_CHOICE_KL_WT2={kgs['KG-1']['per_arm']['LF_QA_CHOICE_KL_WT2']['pass']}` (Step-0 SNR=`{s0['step0_snr_qa_choice_kl_wt2']:.3f}`).",
        f"- **`KG-2` (`{kgs['KG-2']['pass']}`):** `ARC-Easy` capture of `SUP_L_ANS` (`{v['sup_gain_vs_k2_frozen']*100:+.2f} pp`): `{best}`=`{v['capture_fraction']*100:.2f}%` (`{v['best_lf_gain_vs_k2_frozen']*100:+.2f} pp`), `R5_QA_SHUF_LABELS`=`{v['shuf_capture_fraction']*100:.2f}%` (`{v['shuf_gain_vs_k2_frozen']*100:+.2f} pp`); "
        f"`{best}` vs `R5_NOISE_CHOICE`: `{cmp['best_lf_vs_r5_noise']['mean_delta']*100:+.2f} pp` (`p={cmp['best_lf_vs_r5_noise']['p_one_sided']:.5f}`), `R5_NOISE` `dK2={fs['R5_NOISE_CHOICE']['vs_k2_frozen']['mean_delta']*100:+.2f} pp` (`||theta||={fs['R5_NOISE_CHOICE']['best_theta_norm']['mean']:.3f}`); "
        f"`{best}` vs `R5_QA_SHUF_LABELS`: `{cmp['best_lf_vs_r5_shuf']['mean_delta']*100:+.2f} pp` (`p={cmp['best_lf_vs_r5_shuf']['p_one_sided']:.5f}`).",
        f"- **`KG-3` (`{kgs['KG-3']['pass']}`):** `backprop_bytes={rt['backprop_bytes']} B`, Step-0 `ZO-BOLT` var cut=`{s0['zobolt_var_cut_ratio']:.1f}x`, `Q-RGE2` bias=`{s0['qrge2_abs_diag_bias']:.4f}` vs `Q-RGE1` `{s0['qrge1_abs_diag_bias']:.4f}`, `lf_isolation_ast_violations={v['hygiene']['lf_isolation_ast_violations']}`; "
        f"`2x2` loop interaction (`LF_QA_CHOICE_ENT` vs `R5_K1_QA_ENT`): `{cmp['interaction_2x2_qa_ent_matched']['mean_delta']*100:+.2f} pp` (`p={cmp['interaction_2x2_qa_ent_matched']['p_one_sided']:.5f}`); `{best}` vs `R5_K1_QA_ENT`: `{cmp['interaction_2x2_best_lf']['mean_delta']*100:+.2f} pp` (`p={cmp['interaction_2x2_best_lf']['p_one_sided']:.5f}`).",
        f"- **`KG-4` (`{kgs['KG-4']['pass']}`):** `peak_vram_gib={rt['peak_vram_gib']:.3f}`, `cuda_alloc_after_bytes={rt['cuda_alloc_after_bytes']} B`, "
        f"`r5_closure_probes={r5_n}` (`all_passed={v['r5_closure_probes']['all_passed']}`), `nvml_complete={v['nvml_validation']['pass']}`.",
        "",
        "## 4. Live NVML Energy Telemetry & Verification Scope",
        "",
        f"- **Live NVML (`{nv['provenance_tag']}`):** `nvml_avg_power_w={nv['nvml_avg_power_w']:.2f} W`, `energy_j_per_tok={nv['energy_j_per_tok']:.6f} J/tok`, "
        f"`energy_tok_per_j={nv['energy_tok_per_j']:.2f} tok/J`, `energy_wh_run={nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']:.1f} C`, "
        f"`samples={nv['nvml_samples']}` @ `{nv['nvml_hz']:.1f} Hz`, `throttle_mask=0x{nv['throttle_reasons_mask']:x}`, `unknown_bits=0x{nv['unknown_throttle_bits']:x}`.",
        f"- **Disclaimer:** {nv['disclaimer']}",
        f"- **Verification Scope:** `--check` verifies `PREREG.json` SHA-256, `paired_outcomes.json` SHA-256, exact-`Q` proofs, `{r5_n}` R5 closure probes, AST backprop & label-isolation hygiene, `_strict_json_eq` verdict parity, and exact `STAGE1_REPORT.md` parity offline in pure stdlib; external CLI checks (`6x -I`, `audit-check`, post-run `nvidia-smi < 50 MiB`) run separately.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 92 R5 / Closure Negative-Control Probes (Run in --cpu-selftest & --check)
# ---------------------------------------------------------------------------

def _make_synthetic_passing_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    *,
    n_ae: int = 40,
    n_ac: int = 12,
    wt2_tokens: float = 512.0,
    n_ae_4c: int | None = None,
    n_ac_4c: int | None = None,
    total_tokens: int = 1_000_000,
) -> tuple[dict[str, Any], dict[str, Any]]:
    ae_4c = n_ae if n_ae_4c is None else int(n_ae_4c)
    ac_4c = n_ac if n_ac_4c is None else int(n_ac_4c)
    suites = ["arc_easy"] * n_ae + ["arc_challenge"] * n_ac
    item_ids = [f"ae_{i}" for i in range(n_ae)] + [f"ac_{i}" for i in range(n_ac)]

    def _mk_vec(n_ones_ae: int, n_ones_ac: int) -> dict[str, list[Any]]:
        s_ae = round(n_ones_ae * n_ae / 40)
        s_ac = round(n_ones_ac * n_ac / 12)
        an = [1 if i < s_ae else 0 for i in range(n_ae)] + [1 if i < s_ac else 0 for i in range(n_ac)]
        return {
            "acc_norm": an,
            "acc_01": list(an),
            "ans_acc_tok": list(an),
            "L_ans": [-2.5 if x else -3.0 for x in an],
        }

    eval_arms: dict[str, Any] = {
        "K1_FROZEN": _mk_vec(28, 5),
        "K2_FROZEN": _mk_vec(28, 5),
        "K2_LQ_ONLY": _mk_vec(29, 5),
    }
    choice_eval: dict[str, Any] = {
        "K1_FROZEN": {"arc_easy_choice_acc": 0.72, "arc_easy_choice_kl_to_k1": 0.0, "arc_easy_choice_ent": 0.45, "arc_chal_choice_acc": 0.45, "n_arc_easy_4c": ae_4c, "n_arc_chal_4c": ac_4c},
        "K2_FROZEN": {"arc_easy_choice_acc": 0.69, "arc_easy_choice_kl_to_k1": 0.14, "arc_easy_choice_ent": 0.58, "arc_chal_choice_acc": 0.42, "n_arc_easy_4c": ae_4c, "n_arc_chal_4c": ac_4c},
        "K2_LQ_ONLY": {"arc_easy_choice_acc": 0.70, "arc_easy_choice_kl_to_k1": 0.11, "arc_easy_choice_ent": 0.54, "arc_chal_choice_acc": 0.43, "n_arc_easy_4c": ae_4c, "n_arc_chal_4c": ac_4c},
    }
    wt2_eval: dict[str, Any] = {
        "K1_FROZEN": {"wt2_nll": math.log(25.2), "wt2_ppl": 25.2, "wt2_tokens": float(wt2_tokens)},
        "K2_FROZEN": {"wt2_nll": math.log(25.7), "wt2_ppl": 25.7, "wt2_tokens": float(wt2_tokens)},
        "K2_LQ_ONLY": {"wt2_nll": math.log(25.8), "wt2_ppl": 25.8, "wt2_tokens": float(wt2_tokens)},
    }
    train_stats: dict[str, Any] = {}
    fam_ones = {
        "LF_QA_CHOICE_KL": (34, 6, 25.55, 0.011, True, 0.74, 0.04),
        "LF_QA_CHOICE_ENT": (33, 6, 25.60, 0.012, True, 0.73, 0.07),
        "LF_QA_CHOICE_KL_WT2": (35, 7, 25.35, 0.010, True, 0.75, 0.03),
        "SUP_L_ANS": (36, 7, 25.75, 0.012, False, 0.76, 0.09),
        "R5_QA_SHUF_LABELS": (31, 6, 25.65, 0.012, False, 0.70, 0.12),
        "R5_NOISE_CHOICE": (18, 3, 35.0, 0.013, True, 0.25, 2.40),
        "R5_K1_QA_ENT": (28, 5, 25.25, 0.011, True, 0.72, 0.02),
    }
    for fam, (o_ae, o_ac, ppl, qbias, zlbl, c_acc, c_kl) in fam_ones.items():
        for s in SEEDS_3:
            rn = f"{fam}_s{s}"
            eval_arms[rn] = _mk_vec(o_ae, o_ac)
            choice_eval[rn] = {
                "arc_easy_choice_acc": c_acc,
                "arc_easy_choice_kl_to_k1": c_kl,
                "arc_easy_choice_ent": 0.42,
                "arc_chal_choice_acc": 0.44,
                "n_arc_easy_4c": ae_4c,
                "n_arc_chal_4c": ac_4c,
            }
            wt2_eval[rn] = {"wt2_nll": math.log(ppl), "wt2_ppl": ppl, "wt2_tokens": float(wt2_tokens)}
            train_stats[rn] = {
                "arm_name": rn,
                "seed_id": s,
                "zero_task_labels": zlbl,
                "runtime_label_guard_checked": zlbl,
                "n_steps": 16,
                "accepted_steps": 12,
                "best_val_step": 12,
                "best_theta_norm": 3.5,
                "final_theta_norm": 3.5,
                "best_lm_head_norm": 1.1,
                "pooled_split_half_snr": 2.4,
                "qrge_abs_diag_bias": qbias,
                "cal_val_step0": {"sel_score": -0.15},
                "cal_val_best": {"sel_score": -0.08},
            }

    lq_layers = {
        f"L{int(li)}": {
            "lctc_k1": {"bytes": 100000},
            "lctc_k2": {"bytes": 72032},
            "linears": {
                "q_proj": {"func_mse_cut_pct": 50.0},
                "o_proj": {"func_mse_cut_pct": 75.0},
            },
        }
        for li in prereg["loop_config"]["middle_band"]
    }
    cldc_b = 145408
    lctc_b = sum(v["lctc_k1"]["bytes"] + v["lctc_k2"]["bytes"] for v in lq_layers.values())
    tot_lq_b = cldc_b + lctc_b
    dur = 100.0
    avg_w = 70.0
    ej = avg_w * dur
    toks = int(total_tokens)
    outcomes = {
        "schema": "aletheia.outcomes.w27.s231_qa_selfdistill_k2.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "eval_item_ids": item_ids,
        "eval_suites": suites,
        "eval_arms": eval_arms,
        "choice_eval": choice_eval,
        "wt2_eval": wt2_eval,
        "train_stats": train_stats,
        "step0_diagnostics": {
            "k_diag": 12.0,
            "step0_mean_qa_kl_nats": 0.145,
            "step0_mean_qa_ent_nats": 0.580,
            "zobolt_qa_kl_matched_fd_var": 0.05,
            "zobolt_qa_kl_mismatched_fd_var": 25.0,
            "zobolt_var_cut_ratio": 500.0,
            "qrge1_mean_u1u1_over_d": 1.071,
            "qrge2_mean_u1u2_over_d": 1.012,
            "qrge1_abs_diag_bias": 0.071,
            "qrge2_abs_diag_bias": 0.012,
            "step0_snr_qa_choice_kl": 2.8,
            "step0_snr_qa_choice_ent": 2.4,
            "step0_snr_qa_choice_kl_wt2": 3.1,
        },
        "loopquant_diagnostics": {
            "layers": lq_layers,
            "cldc_fp16_bytes": cldc_b,
            "lctc_fp16_bytes": lctc_b,
            "total_overhead_bytes": tot_lq_b,
            "min_func_mse_cut_pct": 50.0,
            "max_func_mse_cut_pct": 75.0,
            "mean_func_mse_cut_pct": 62.5,
            "cal_h15_base_cos_drift": 0.01,
            "cal_h15_lq_cos_drift": 0.0075,
            "cal_h15_drift_cut_pct": 25.0,
            "overhead_bpw": (float(tot_lq_b) * 8.0) / float(QWEN2_TOTAL_PARAMS),
        },
        "sanity_checks": {"sanity_nll": 2.5},
        "nvml_telemetry": {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": dur,
            "tokens_processed": toks,
            "nvml_samples": 9800,
            "nvml_hz": 98.0,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": ej,
            "energy_j_per_tok": ej / float(toks),
            "energy_tok_per_j": float(toks) / ej,
            "energy_wh_run": ej / 3600.0,
            "gpu_temp_c": 75.0,
            "gpu_temp_mean_c": 71.0,
            "throttle_reasons_mask": 0x404,
            "unknown_throttle_bits": 0,
            "power_getter_fails": 0,
            "temp_getter_fails": 0,
            "throttle_getter_fails": 0,
            "telemetry_complete": True,
        },
        "runtime_stats": {
            "peak_vram_gib": 4.8,
            "backprop_bytes": 0,
            "cuda_alloc_after_bytes": 0,
            "total_tokens_processed": toks,
            "rot_mode": int(prereg["immutable_anchors"]["slqw_rot_mode"]),
        },
    }
    hyg = {
        "bare_assert_count": 0,
        "ast_dup_def_count": 0,
        "backprop_ast_calls": 0,
        "backprop_raw_hits": 0,
        "lf_isolation_ast_violations": 0,
        "python_home_leaks": 0,
        "python_cr_bytes": 0,
        "track_cr_files": 0,
        "track_home_leaks": 0,
        "pycache_count": 0,
        "weight_file_count": 0,
        "unlisted_file_count": 0,
    }
    return outcomes, hyg


def run_r5_closure_probes(prereg: dict[str, Any], prereg_sha: str) -> dict[str, Any]:
    """Execute 92 adversarial R5 / closure probes proving fail-closed behavior on every contract boundary."""
    blocked: list[str] = []

    def _expect_raises(fn: Any, exc_types: tuple[type[Exception], ...], tag: str) -> None:
        try:
            fn()
        except exc_types:
            blocked.append(tag)
            return
        raise GateFailureError(f"R5 probe failed to reject hostile input: {tag}")

    # 1-7: Strict JSON, type, and BOS contract probes
    _expect_raises(lambda: parse_json_bytes_strict(b'{"a":1,"a":2}', "p1"), (GateFailureError,), "r5_01_dup_json_key")
    _expect_raises(lambda: parse_json_bytes_strict(b'{"a":1}\r\n', "p2"), (HygieneError,), "r5_02_cr_byte")
    _expect_raises(lambda: parse_json_bytes_strict(b'{"a":NaN}', "p3"), (GateFailureError,), "r5_03_nan_json")
    _expect_raises(lambda: parse_json_bytes_strict(b'{"a":' + b"9" * 80 + b"}", "p4"), (GateFailureError,), "r5_04_int_digit_overflow")
    _expect_raises(lambda: _require_strict_int(True, "bool_as_int"), (GateFailureError,), "r5_05_bool_as_int")
    _require(not _strict_json_eq(True, 1) and not _strict_json_eq(False, 0), "strict_json_eq bool/int failed")
    blocked.append("r5_06_strict_json_eq_bool_vs_int")
    _expect_raises(lambda: validate_bos_guard([1, 2, 3], bos_id=QWEN2_BOS_TOKEN_ID, label="p7"), (BosContractError,), "r5_07_bos_missing")

    # 8-11: AST backprop & duplicate-def detection probes
    bw_tok, ag_tok = _backprop_call_tokens()
    bad_bw = f"def f(x):\n    x.{bw_tok}()\n".encode("utf-8")
    _require(scan_python_ast_source(bad_bw, "bad_bw")["backprop_ast_calls"] >= 1, "Failed to detect direct backprop call")
    blocked.append("r5_08_ast_direct_backprop_detected")

    bad_getattr = f"def f(x):\n    getattr(x, '{bw_tok[:4]}' + '{bw_tok[4:]}')()\n".encode("utf-8")
    _require(scan_python_ast_source(bad_getattr, "bad_ga")["backprop_ast_calls"] >= 1, "Failed to detect folded getattr backprop")
    blocked.append("r5_09_ast_folded_getattr_backprop_detected")

    bad_ag = f"def f(x):\n    torch.{ag_tok}.grad(x, x)\n".encode("utf-8")
    _require(scan_python_ast_source(bad_ag, "bad_ag")["backprop_ast_calls"] >= 1, "Failed to detect ag-grad call")
    blocked.append("r5_10_ast_ag_grad_detected")

    bad_dup = b"def dup():\n    return 1\ndef dup():\n    return 2\n"
    _require(scan_python_ast_source(bad_dup, "bad_dup")["ast_dup_def_count"] == 1, "Failed to detect AST_DUP_DEF")
    blocked.append("r5_11_ast_dup_def_detected")

    # 12: Symlink traversal rejection probe
    with tempfile.TemporaryDirectory() as td:
        real_f = Path(td) / "real.txt"
        real_f.write_bytes(b"ok\n")
        link_f = Path(td) / "link.txt"
        os.symlink(str(real_f), str(link_f))
        _expect_raises(lambda: _read_regular_bytes_nofollow(link_f), (OSError, HygieneError), "r5_12_symlink_leaf_rejected")

    # 13-14: Pure-Q exact math probes
    eq_qrge = prove_quzo_qrge_bias_exact_q()
    _require(eq_qrge["qrge2_exact_unbiased"] and eq_qrge["qrge1_strictly_biased"], "Q-RGE2 exact Q failed")
    blocked.append("r5_13_exact_q_qrge2_unbiased_vs_qrge1")
    eq_bolt = prove_zobolt_inv_mu2_cancellation_exact_q()
    _require(eq_bolt["matched_var_zero"], "ZO-BOLT exact Q failed")
    blocked.append("r5_14_exact_q_zobolt_inv_mu2_cancel")

    # 15-92: Kill-gate, R2 hardening, S231 AST/JSON/anchor/NVML/bounds, & label-isolation probes
    dummy_r5 = {"passed_count": 92, "all_passed": True, "probes": []}
    base_out, base_hyg = _make_synthetic_passing_outcomes(prereg, prereg_sha)

    def _clone() -> tuple[dict[str, Any], dict[str, Any]]:
        return json.loads(json.dumps(base_out)), dict(base_hyg)

    v_ok = derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, dummy_r5, enforce_full_eval_count=False)
    _require(v_ok["overall_pass"] is True and v_ok["decision"] == "PROMOTE_TO_STAGE2", "Synthetic passing baseline did not pass")

    o15, h15 = _clone()
    o15["prereg_sha256"] = "f" * 64
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o15, "0" * 64, h15, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_15_prereg_sha_tamper")

    o16, h16 = _clone()
    o16["runtime_stats"]["peak_vram_gib"] = 0.0
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o16, "0" * 64, h16, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-4"]["pass"], "0.0 GiB VRAM must fail KG-4")
    blocked.append("r5_16_zero_vram_rejected")

    o17, h17 = _clone()
    o17["runtime_stats"]["peak_vram_gib"] = 6.6
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o17, "0" * 64, h17, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-4"]["pass"], ">6.5 GiB VRAM must fail KG-4")
    blocked.append("r5_17_excess_vram_rejected")

    o18, h18 = _clone()
    o18["runtime_stats"]["cuda_alloc_after_bytes"] = 512
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o18, "0" * 64, h18, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-4"]["pass"], "Non-zero teardown must fail KG-4")
    blocked.append("r5_18_nonzero_teardown_alloc")

    o19, h19 = _clone()
    o19["runtime_stats"]["backprop_bytes"] = 1
    v19 = derive_verdict_from_outcomes(prereg, prereg_sha, o19, "0" * 64, h19, dummy_r5, enforce_full_eval_count=False)
    _require(not v19["kill_gates"]["KG-3"]["pass"] and not v19["kill_gates"]["KG-4"]["pass"], "backprop_bytes>0 must fail KG-3 & KG-4")
    blocked.append("r5_19_nonzero_backprop_bytes")

    o20, h20 = _clone()
    o20["nvml_telemetry"]["disclaimer"] = "tampered"
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o20, "0" * 64, h20, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-4"]["pass"], "Tampered disclaimer must fail KG-4")
    blocked.append("r5_20_nvml_disclaimer_tamper")

    o21, h21 = _clone()
    o21["nvml_telemetry"]["throttle_reasons_mask"] = (1 << 20)
    o21["nvml_telemetry"]["unknown_throttle_bits"] = (1 << 20)
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o21, "0" * 64, h21, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-4"]["pass"], "Unknown throttle bits must fail KG-4")
    blocked.append("r5_21_nvml_unknown_throttle_bits")

    o22, h22 = _clone()
    o22["nvml_telemetry"]["nvml_hz"] = 12.0
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o22, "0" * 64, h22, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-4"]["pass"], "Low NVML Hz must fail KG-4")
    blocked.append("r5_22_nvml_low_hz")

    o23, h23 = _clone()
    for fam in LABEL_FREE_FAMILIES:
        for s in SEEDS_3:
            o23["wt2_eval"][f"{fam}_s{s}"]["wt2_ppl"] = 26.2
            o23["wt2_eval"][f"{fam}_s{s}"]["wt2_nll"] = math.log(26.2)
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o23, "0" * 64, h23, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-1"]["pass"], "WT2 degradation > +0.15 must fail KG-1")
    blocked.append("r5_23_kg1_wt2_degradation")

    o24, h24 = _clone()
    for s in SEEDS_3:
        o24["train_stats"][f"R5_NOISE_CHOICE_s{s}"]["best_theta_norm"] = 0.0
        o24["train_stats"][f"R5_NOISE_CHOICE_s{s}"]["best_lm_head_norm"] = 0.0
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o24, "0" * 64, h24, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-2"]["pass"], "Zero-norm R5_NOISE_CHOICE must fail KG-2")
    blocked.append("r5_24_kg2_zero_norm_r5_noise")

    o25, h25 = _clone()
    for s in SEEDS_3:
        o25["train_stats"][f"R5_QA_SHUF_LABELS_s{s}"]["best_theta_norm"] = 0.0
        o25["train_stats"][f"R5_QA_SHUF_LABELS_s{s}"]["best_lm_head_norm"] = 0.0
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o25, "0" * 64, h25, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-2"]["pass"], "Zero-norm R5_QA_SHUF_LABELS must fail KG-2")
    blocked.append("r5_25_kg2_zero_norm_r5_shuf")

    o26, h26 = _clone()
    for s in SEEDS_3:
        o26["train_stats"][f"R5_K1_QA_ENT_s{s}"]["best_theta_norm"] = 0.0
        o26["train_stats"][f"R5_K1_QA_ENT_s{s}"]["best_lm_head_norm"] = 0.0
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o26, "0" * 64, h26, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-3"]["pass"], "Zero-norm R5_K1_QA_ENT must fail KG-3")
    blocked.append("r5_26_kg3_zero_norm_r5_k1_ent")

    _expect_raises(lambda: parse_json_bytes_strict(b'{"x":1e999}', "p27"), (GateFailureError,), "r5_27_json_1e999_inf_rejected")
    _require(not _strict_json_eq({"x": float("inf")}, {"x": float("inf")}), "strict_json_eq accepted inf")
    o28, h28 = _clone()
    o28["step0_diagnostics"]["step0_snr_qa_choice_kl"] = float("inf")
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o28, "0" * 64, h28, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_28_in_memory_inf_rejected")

    o29, h29 = _clone()
    o29["step0_diagnostics"]["zobolt_var_cut_ratio"] = 999.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o29, "0" * 64, h29, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_29_step0_ratio_tamper")

    o30, h30 = _clone()
    o30["loopquant_diagnostics"]["overhead_bpw"] = 99.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o30, "0" * 64, h30, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_30_lq_overhead_bpw_tamper")

    o31, h31 = _clone()
    o31["sanity_checks"]["sanity_nll"] = 999.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o31, "0" * 64, h31, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_31_sanity_nll_oob_tamper")

    o32, h32 = _clone()
    o32["runtime_stats"]["rot_mode"] = 99
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o32, "0" * 64, h32, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_32_rot_mode_mismatch")

    o33, h33 = _clone()
    o33["eval_item_ids"] = ["dup"] * len(o33["eval_item_ids"])
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o33, "0" * 64, h33, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_33_dup_eval_item_ids")

    o34, h34 = _clone()
    o34["runtime_stats"]["total_tokens_processed"] = 100
    o34["nvml_telemetry"]["tokens_processed"] = 100
    ej_34 = o34["nvml_telemetry"]["energy_j_total"]
    o34["nvml_telemetry"]["energy_j_per_tok"] = ej_34 / 100.0
    o34["nvml_telemetry"]["energy_tok_per_j"] = 100.0 / ej_34
    v34 = derive_verdict_from_outcomes(prereg, prereg_sha, o34, "0" * 64, h34, dummy_r5, enforce_full_eval_count=False)
    _require(not v34["nvml_validation"]["pass"] and not v34["kill_gates"]["KG-4"]["pass"], "tokens=100 must fail NVML & KG-4")
    blocked.append("r5_34_nvml_tokens_below_floor")

    o35, h35 = _clone()
    o35["eval_arms"]["K1_FROZEN"]["acc_01"] = [1]
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o35, "0" * 64, h35, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_35_trunc_eval_vec_and_nonbinary")

    o35b, h35b = _clone()
    o35b["eval_arms"]["K1_FROZEN"]["acc_01"] = [True] * len(o35b["eval_suites"])
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o35b, "0" * 64, h35b, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_35b_bool_as_binary_acc")

    o36, h36 = _clone()
    o36["wt2_eval"]["K1_FROZEN"]["wt2_ppl"] = 1.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o36, "0" * 64, h36, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_36_wt2_ppl_exp_nll_mismatch")

    o36b, h36b = _clone()
    o36b["wt2_eval"]["K1_FROZEN"]["wt2_tokens"] = -5
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o36b, "0" * 64, h36b, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_36b_neg_wt2_tokens")

    fstr_ga = f"def f(x):\n    getattr(x, f\"{{'{bw_tok[:4]}'}}{{'{bw_tok[4:]}'}}\")()\n".encode("utf-8")
    var_ga = f"def f(x):\n    nm = '{bw_tok[:4]}' + '{bw_tok[4:]}'\n    getattr(x, nm)()\n".encode("utf-8")
    join_ga = f"def f(x):\n    getattr(x, ''.join(['{bw_tok[:4]}', '{bw_tok[4:]}']))()\n".encode("utf-8")
    _require(
        scan_python_ast_source(fstr_ga, "fstr_ga")["backprop_ast_calls"] >= 1
        and scan_python_ast_source(var_ga, "var_ga")["backprop_ast_calls"] >= 1
        and scan_python_ast_source(join_ga, "join_ga")["backprop_ast_calls"] >= 1,
        "AST failed to detect f-string/var/join getattr evasion",
    )
    blocked.append("r5_37_ast_fstring_var_join_getattr")

    alias_bw = f"def f(x):\n    fn = x.{bw_tok}\n    fn()\n".encode("utf-8")
    ag_call = f"import operator\ndef f(x):\n    operator.attrgetter('{bw_tok}')(x)()\n".encode("utf-8")
    imp_ag = f"import importlib\ndef f():\n    return importlib.import_module('torch.{ag_tok}')\n".encode("utf-8")
    nested_dup = b"def f():\n    if True:\n        def g(): return 1\n        def g(): return 2\n"
    _require(
        scan_python_ast_source(alias_bw, "alias_bw")["backprop_ast_calls"] >= 1
        and scan_python_ast_source(ag_call, "ag_call")["backprop_ast_calls"] >= 1
        and scan_python_ast_source(imp_ag, "imp_ag")["backprop_ast_calls"] >= 1
        and scan_python_ast_source(nested_dup, "nested_dup")["ast_dup_def_count"] == 1,
        "AST failed to detect alias/attrgetter/importlib/nested dup-def",
    )
    blocked.append("r5_38_ast_alias_attrgetter_importlib_nested_dup")

    o39, h39 = _clone()
    o39["train_stats"]["SUP_L_ANS_s101"]["zero_task_labels"] = True
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o39, "0" * 64, h39, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_39_train_stats_sup_zlbl_and_bounds")

    o39b, h39b = _clone()
    o39b["train_stats"]["LF_QA_CHOICE_KL_s101"]["final_theta_norm"] = 999.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o39b, "0" * 64, h39b, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_39b_train_stats_final_norm_oob")

    o39c, h39c = _clone()
    o39c["train_stats"]["LF_QA_CHOICE_KL_s101"]["best_val_step"] = 0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o39c, "0" * 64, h39c, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_39c_step0_rollback_nonzero_norm")

    o40, h40 = _clone()
    o40["nvml_telemetry"]["gpu_temp_c"] = -50.0
    o40["nvml_telemetry"]["gpu_temp_mean_c"] = 100.0
    v40 = derive_verdict_from_outcomes(prereg, prereg_sha, o40, "0" * 64, h40, dummy_r5, enforce_full_eval_count=False)
    _require(not v40["nvml_validation"]["pass"] and not v40["kill_gates"]["KG-4"]["pass"], "Inverted NVML temp must fail KG-4")
    o40b, h40b = _clone()
    o40b["nvml_telemetry"]["nvml_avg_power_w"] = 900.0
    o40b["nvml_telemetry"]["energy_j_total"] = 900.0 * o40b["nvml_telemetry"]["duration_s"]
    o40b["nvml_telemetry"]["energy_j_per_tok"] = o40b["nvml_telemetry"]["energy_j_total"] / float(o40b["nvml_telemetry"]["tokens_processed"])
    o40b["nvml_telemetry"]["energy_tok_per_j"] = float(o40b["nvml_telemetry"]["tokens_processed"]) / o40b["nvml_telemetry"]["energy_j_total"]
    o40b["nvml_telemetry"]["energy_wh_run"] = o40b["nvml_telemetry"]["energy_j_total"] / 3600.0
    v40b = derive_verdict_from_outcomes(prereg, prereg_sha, o40b, "0" * 64, h40b, dummy_r5, enforce_full_eval_count=False)
    _require(not v40b["nvml_validation"]["pass"] and not v40b["kill_gates"]["KG-4"]["pass"], "Power > 600W must fail KG-4")
    blocked.append("r5_40_nvml_temp_power_bounds")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        snap_d = td_p / "snapshots" / "rev0"
        blob_d = td_p / "blobs"
        snap_d.mkdir(parents=True)
        blob_d.mkdir(parents=True)
        b_file = blob_d / "deadbeef"
        b_file.write_bytes(b"x")
        s_link = snap_d / "model.safetensors"
        os.symlink(str(b_file), str(s_link))
        _expect_raises(lambda: _resolve_hf_blob_regular(s_link), (HygieneError,), "r5_41_hf_symlink_outside_hub_rejected")

    p_reord = json.loads(json.dumps(prereg))
    p_reord["arms"]["all_eval_arms"] = list(reversed(p_reord["arms"]["all_eval_arms"]))
    v_reord = derive_verdict_from_outcomes(p_reord, prereg_sha, base_out, "0" * 64, base_hyg, dummy_r5, enforce_full_eval_count=False)
    _require(v_reord["overall_pass"] is True, "Reordered PREREG arms should pass set equality")
    p_dup = json.loads(json.dumps(prereg))
    p_dup["arms"]["all_eval_arms"][-1] = p_dup["arms"]["all_eval_arms"][0]
    _expect_raises(lambda: derive_verdict_from_outcomes(p_dup, prereg_sha, base_out, "0" * 64, base_hyg, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_42_prereg_arm_set_enforced")

    # 43-47: New Track S231 AST label-isolation, runtime guard, Step-0 SNR, rollback, & R5_NOISE_CHOICE degradation probes
    lf_tok = _lf_forbidden_tokens()[0]
    ev_tok = _lf_forbidden_tokens()[2]
    bad_lf_ast = f"def train_lf_qa_zo_arm(x):\n    return x['{lf_tok}']\n".encode("utf-8")
    bad_ev_ast = f"def hoist_qa_choice_states({ev_tok}):\n    return {ev_tok}\n".encode("utf-8")
    _require(
        scan_python_ast_source(bad_lf_ast, "bad_lf")["lf_isolation_ast_violations"] >= 1
        and scan_python_ast_source(bad_ev_ast, "bad_ev")["lf_isolation_ast_violations"] >= 1,
        "AST label/eval isolation scanner failed to catch leak in LF function",
    )
    blocked.append("r5_43_ast_lf_label_and_eval_leak_detected")

    _expect_raises(
        lambda: _assert_unlabeled_qa_item({"split": "cal", "options": ["a", "b", "c", "d"], lf_tok: 0}),
        (GateFailureError,),
        "r5_44_runtime_lf_gold_label_rejected",
    )

    o45, h45 = _clone()
    o45["step0_diagnostics"]["step0_snr_qa_choice_kl"] = 0.8
    o45["step0_diagnostics"]["step0_snr_qa_choice_ent"] = 0.7
    o45["step0_diagnostics"]["step0_snr_qa_choice_kl_wt2"] = 0.9
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o45, "0" * 64, h45, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-1"]["pass"], "Step-0 SNR < 1.5 must fail KG-1")
    blocked.append("r5_45_kg1_step0_snr_below_1p5_rejected")

    o46, h46 = _clone()
    for fam in LABEL_FREE_FAMILIES:
        o46["train_stats"][f"{fam}_s101"]["best_val_step"] = 0
        o46["train_stats"][f"{fam}_s101"]["best_theta_norm"] = 0.0
        o46["train_stats"][f"{fam}_s101"]["best_lm_head_norm"] = 0.0
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o46, "0" * 64, h46, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-1"]["pass"], "Rollback best_val_step==0 must fail KG-1")
    blocked.append("r5_46_kg1_rollback_step0_rejected")

    o47, h47 = _clone()
    for s in SEEDS_3:
        o47["eval_arms"][f"R5_NOISE_CHOICE_s{s}"]["acc_norm"] = [1 if i < 29 else 0 for i in range(40)] + [1 if i < 5 else 0 for i in range(12)]
    _require(not derive_verdict_from_outcomes(prereg, prereg_sha, o47, "0" * 64, h47, dummy_r5, enforce_full_eval_count=False)["kill_gates"]["KG-2"]["pass"], "Non-degrading R5_NOISE_CHOICE must fail KG-2")
    blocked.append("r5_47_kg2_non_degrading_r5_noise_rejected")

    # 48-57: R1-remediation probes (S231-M1 AST evasions/LF folding + S231-L1..L7 bounds/anchors/PARTIAL_UNLOCK/NVML)
    bad_evasions = (
        ("vars", f"def f(t):\n    vars(t)['{bw_tok[:4]}' + '{bw_tok[4:]}']()\n"),
        ("dunder_dict", f"def f(t):\n    t.__dict__['{bw_tok[:4]}' + '{bw_tok[4:]}']()\n"),
        ("builtins_sub", f"def f(t):\n    __builtins__['get' + 'attr'](t, '{bw_tok[:4]}' + '{bw_tok[4:]}')()\n"),
        ("setattr", "def f(t):\n    setattr(t, 'x', 1)\n"),
        ("delattr", "def f(t):\n    delattr(t, 'x')\n"),
        ("locals", "def f(t):\n    return locals()['t']\n"),
        ("globals", "def f(t):\n    return globals()['t']\n"),
        ("sys_modules", f"import sys\ndef f():\n    return sys.modules['torch.{ag_tok}']\n"),
        ("from_sys", "from sys import modules\n"),
        ("sys_sub", "import sys\ndef f():\n    return sys['modules']\n"),
        ("sys_alias", "import sys as s\ndef f():\n    return s.stdout\n"),
        ("dict_unpack_ga", f"def f(t):\n    d = {{**{{'k': '{bw_tok[:4]}' + '{bw_tok[4:]}'}}}}\n    return getattr(t, d['k'])()\n"),
        ("sub_bw", f"def f(d):\n    return d['{bw_tok[:4]}' + '{bw_tok[4:]}']()\n"),
        ("sub_eval_call", "def f(d):\n    return d['eval']('1')\n"),
        ("getattr_dict", "def f(t):\n    return getattr(t, '__dict__')\n"),
        ("scoped_shadow", f"def f1(x):\n    nm = '{bw_tok[:4]}' + '{bw_tok[4:]}'\n    return getattr(x, nm)()\ndef f2(x):\n    nm = 'ok'\n    return getattr(x, nm)\n"),
    )
    for ev_name, ev_src in bad_evasions:
        ev_res = scan_python_ast_source(ev_src.encode("utf-8"), f"ev_{ev_name}")
        _require(ev_res["backprop_ast_calls"] >= 1, f"AST evasion {ev_name} bypassed scan_python_ast_source")
    blocked.append("r5_48_ast_vars_dict_builtins_setattr_sys_evasion")

    lf_evasions = (
        ("concat_sub", "def train_lf_qa_zo_arm(x):\n    return x['gold' + '_idx']\n"),
        ("fstr_sub", "def train_lf_qa_zo_arm(x):\n    return x[f\"{'gold'}{'_idx'}\"]\n"),
        ("join_sub", "def train_lf_qa_zo_arm(x):\n    return x[''.join(['answer', 'Key'])]\n"),
        ("dict_unpack_sub", "def train_lf_qa_zo_arm(x):\n    d = {**{'k': 'eval' + '_items'}}\n    return x[d['k']]\n"),
        ("dict_unpack_merge", "def train_lf_qa_zo_arm(x):\n    return {**x, 'shuf' + '_labels': [0]}\n"),
        ("kwargs_unpack", "def hoist_qa_choice_states(fn):\n    return fn(**{f\"{'eval'}{'_tasks'}\": []})\n"),
        ("mod_dict_unpack", "_EXT = {'test-' + '00000': 1}\ndef eval_qa_choice_batch(fn):\n    return fn(**_EXT)\n"),
        ("sub_mut_fstr", "def eval_qa_choice_batch(x):\n    d = {'a': 'gold'}\n    d['b'] = '_idx'\n    return x[f\"{d['a']}{d['b']}\"]\n"),
        ("aug_assign", "def train_lf_qa_zo_arm(x):\n    k = 'gold'\n    k += '_idx'\n    return x[k]\n"),
    )
    for lf_name, lf_src in lf_evasions:
        lf_res = scan_python_ast_source(lf_src.encode("utf-8"), f"lf_{lf_name}")
        _require(lf_res["lf_isolation_ast_violations"] >= 1, f"LF evasion {lf_name} bypassed LABEL_FREE_GUARDED_FUNCS scan")
    blocked.append("r5_49_ast_lf_folded_keys_fstr_join_dict_unpack")

    _expect_raises(lambda: parse_json_bytes_strict(b'{"x":1e-999}', "p50a"), (GateFailureError,), "r5_50a_json_underflow_1e_999")
    _expect_raises(lambda: parse_json_bytes_strict(b'{"x":-5e-325}', "p50b"), (GateFailureError,), "r5_50b_json_underflow_neg")
    z_parsed = parse_json_bytes_strict(b'{"x":0.0,"y":-0.0,"z":0e-999}', "p50c")
    _require(z_parsed["x"] == 0.0 and z_parsed["z"] == 0.0, "Genuine JSON zeros must still parse")
    _require(not _strict_json_eq(0.0, -0.0), "strict_json_eq must distinguish 0.0 and -0.0")
    _require(_strict_json_eq(0.0, 0.0) and _strict_json_eq(-0.0, -0.0), "strict_json_eq identical signed zeros failed")
    blocked.append("r5_50c_signed_zero_distinguished")

    for idx_ft, ftok in enumerate(_lf_forbidden_tokens()):
        _expect_raises(
            lambda ft=ftok: _assert_unlabeled_qa_item({"split": "cal", "options": ["a", "b", "c", "d"], ft: 0}, label=f"ft_{idx_ft}"),
            (GateFailureError,),
            f"r5_51_tok_{idx_ft}",
        )
        _expect_raises(
            lambda ft=ftok: _assert_unlabeled_qa_item({"split": "cal", "options": ["a", "b", "c", "d"], f"wrap_{ft}": 1}, label=f"sub_{idx_ft}"),
            (GateFailureError,),
            f"r5_51_sub_{idx_ft}",
        )

    anchor_tampers = (
        ("explicit_bos_token_id", 999),
        ("require_zero_backprop", False),
        ("require_cache_free_looping", False),
        ("require_slqw_exact_dequant", False),
        ("post_run_smi_max_mib", -1.0),
        ("min_r5_closure_probes", 999),
        ("s227_k2_frozen_wt2_ppl", 0.5),
        ("s227_k1_frozen_arc_easy", 1.5),
    )
    for ak, av in anchor_tampers:
        p_anc = json.loads(json.dumps(prereg))
        p_anc["immutable_anchors"][ak] = av
        _expect_raises(
            lambda pa=p_anc: derive_verdict_from_outcomes(pa, prereg_sha, base_out, "0" * 64, base_hyg, dummy_r5, enforce_full_eval_count=False),
            (GateFailureError,),
            f"r5_52_anc_{ak}",
        )

    o53, h53 = _clone()
    for fam in LABEL_FREE_FAMILIES:
        for s in SEEDS_3:
            o53["wt2_eval"][f"{fam}_s{s}"]["wt2_ppl"] = 25.90
            o53["wt2_eval"][f"{fam}_s{s}"]["wt2_nll"] = math.log(25.90)
    v53 = derive_verdict_from_outcomes(prereg, prereg_sha, o53, "0" * 64, h53, dummy_r5, enforce_full_eval_count=False)
    _require(v53["decision"] == "PARTIAL_UNLOCK" and v53["overall_pass"] is False, f"Expected PARTIAL_UNLOCK, got {v53['decision']}")
    p53_tight_p1 = json.loads(json.dumps(prereg))
    p53_tight_p1["kill_gates"]["KG-1"]["p_threshold"] = 1e-9
    v53_f1 = derive_verdict_from_outcomes(p53_tight_p1, prereg_sha, o53, "0" * 64, h53, dummy_r5, enforce_full_eval_count=False)
    _require(v53_f1["decision"] == "FALSIFIED", "PARTIAL_UNLOCK did not bind kg1_cfg p_threshold dynamically")
    p53_tight_p2 = json.loads(json.dumps(prereg))
    p53_tight_p2["kill_gates"]["KG-2"]["p_vs_noise_threshold"] = 1e-9
    v53_f2 = derive_verdict_from_outcomes(p53_tight_p2, prereg_sha, o53, "0" * 64, h53, dummy_r5, enforce_full_eval_count=False)
    _require(v53_f2["decision"] == "FALSIFIED", "PARTIAL_UNLOCK did not bind kg2_cfg p_vs_noise_threshold dynamically")
    blocked.append("r5_53_partial_unlock_and_dynamic_thresholds")

    _expect_raises(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, dummy_r5, enforce_full_eval_count=True),
        (GateFailureError,),
        "r5_54a_full_eval_trunc_rejected",
    )
    o54_full, h54_full = _make_synthetic_passing_outcomes(
        prereg, prereg_sha, n_ae=800, n_ac=300, wt2_tokens=4064.0, n_ae_4c=796, n_ac_4c=296, total_tokens=15_000_000,
    )
    v54_full = derive_verdict_from_outcomes(prereg, prereg_sha, o54_full, "0" * 64, h54_full, dummy_r5, enforce_full_eval_count=True)
    _require(v54_full["overall_pass"] is True and v54_full["decision"] == "PROMOTE_TO_STAGE2", "Full-count synthetic passing outcomes failed enforce_full_eval_count=True")

    def _clone_full() -> tuple[dict[str, Any], dict[str, Any]]:
        return json.loads(json.dumps(o54_full)), dict(h54_full)

    o54b, h54b = _clone_full()
    o54b["wt2_eval"]["K1_FROZEN"]["wt2_tokens"] = 512.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o54b, "0" * 64, h54b, dummy_r5, enforce_full_eval_count=True), (GateFailureError,), "r5_54b_full_wt2_tokens_mismatch")
    o54c, h54c = _clone_full()
    o54c["train_stats"]["LF_QA_CHOICE_KL_s101"]["n_steps"] = 15
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o54c, "0" * 64, h54c, dummy_r5, enforce_full_eval_count=True), (GateFailureError,), "r5_54c_full_n_steps_mismatch")
    o54d, h54d = _clone_full()
    o54d["choice_eval"]["K1_FROZEN"]["n_arc_easy_4c"] = 100
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o54d, "0" * 64, h54d, dummy_r5, enforce_full_eval_count=True), (GateFailureError,), "r5_54d_full_4c_count_oob")
    o54e, h54e = _clone_full()
    o54e["step0_diagnostics"]["k_diag"] = 4.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o54e, "0" * 64, h54e, dummy_r5, enforce_full_eval_count=True), (GateFailureError,), "r5_54e_full_k_diag_mismatch")
    o54f, h54f = _clone_full()
    o54f["runtime_stats"]["total_tokens_processed"] = 500_000
    o54f["nvml_telemetry"]["tokens_processed"] = 500_000
    ej_54f = o54f["nvml_telemetry"]["energy_j_total"]
    o54f["nvml_telemetry"]["energy_j_per_tok"] = ej_54f / 500_000.0
    o54f["nvml_telemetry"]["energy_tok_per_j"] = 500_000.0 / ej_54f
    v54f = derive_verdict_from_outcomes(prereg, prereg_sha, o54f, "0" * 64, h54f, dummy_r5, enforce_full_eval_count=True)
    _require(not v54f["nvml_validation"]["pass"] and not v54f["kill_gates"]["KG-4"]["pass"], "Full min_tokens_floor must reject 500k tokens")
    blocked.append("r5_54f_full_min_tokens_floor")

    o55a, h55a = _clone()
    o55a["nvml_telemetry"]["nvml_samples"] = 60000
    o55a["nvml_telemetry"]["nvml_hz"] = 600.0
    v55a = derive_verdict_from_outcomes(prereg, prereg_sha, o55a, "0" * 64, h55a, dummy_r5, enforce_full_eval_count=False)
    _require(not v55a["nvml_validation"]["pass"] and not v55a["kill_gates"]["KG-4"]["pass"], "nvml_hz > 500 must fail KG-4")
    blocked.append("r5_55a_nvml_hz_gt_500")

    o55b, h55b = _clone()
    dur_b = 90000.0
    ej_b = 70.0 * dur_b
    o55b["nvml_telemetry"]["duration_s"] = dur_b
    o55b["nvml_telemetry"]["nvml_samples"] = 9_000_000
    o55b["nvml_telemetry"]["nvml_hz"] = 100.0
    o55b["nvml_telemetry"]["energy_j_total"] = ej_b
    o55b["nvml_telemetry"]["energy_j_per_tok"] = ej_b / float(o55b["nvml_telemetry"]["tokens_processed"])
    o55b["nvml_telemetry"]["energy_tok_per_j"] = float(o55b["nvml_telemetry"]["tokens_processed"]) / ej_b
    o55b["nvml_telemetry"]["energy_wh_run"] = ej_b / 3600.0
    v55b = derive_verdict_from_outcomes(prereg, prereg_sha, o55b, "0" * 64, h55b, dummy_r5, enforce_full_eval_count=False)
    _require(not v55b["nvml_validation"]["pass"] and not v55b["kill_gates"]["KG-4"]["pass"], "duration_s > 86400 must fail KG-4")
    blocked.append("r5_55b_nvml_dur_gt_86400")

    o55c, h55c = _clone()
    o55c["nvml_telemetry"]["gpu_temp_c"] = 120.0
    v55c = derive_verdict_from_outcomes(prereg, prereg_sha, o55c, "0" * 64, h55c, dummy_r5, enforce_full_eval_count=False)
    _require(not v55c["nvml_validation"]["pass"] and not v55c["kill_gates"]["KG-4"]["pass"], "gpu_temp_c > 115 must fail KG-4")
    blocked.append("r5_55c_nvml_temp_gt_115")

    o55d, h55d = _clone()
    o55d["sanity_checks"]["sanity_nll"] = 0.1
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o55d, "0" * 64, h55d, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_55d_sanity_nll_le_0p2")

    o55e, h55e = _clone()
    o55e["train_stats"]["LF_QA_CHOICE_KL_s101"]["best_lm_head_norm"] = 5.0
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o55e, "0" * 64, h55e, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_55e_head_norm_gt_best_norm")

    o55f, h55f = _clone()
    o55f["train_stats"]["LF_QA_CHOICE_KL_s101"]["accepted_steps"] = 17
    _expect_raises(lambda: derive_verdict_from_outcomes(prereg, prereg_sha, o55f, "0" * 64, h55f, dummy_r5, enforce_full_eval_count=False), (GateFailureError,), "r5_55f_accepted_steps_gt_n_steps")

    o56, h56 = _clone()
    for s in SEEDS_3:
        o56["eval_arms"][f"SUP_L_ANS_s{s}"]["acc_norm"] = [1 if i < 36 else 0 for i in range(40)] + [1 if i < 2 else 0 for i in range(12)]
    v56 = derive_verdict_from_outcomes(prereg, prereg_sha, o56, "0" * 64, h56, dummy_r5, enforce_full_eval_count=False)
    _require(v56["capture_fraction_arc_chal"] == 0.0 and v56["shuf_capture_fraction_arc_chal"] == 0.0, "Non-positive sup_ac_gain must clamp capture_fraction_arc_chal to 0.0")
    blocked.append("r5_56_capture_denom_nonpositive_ac_guard")

    class _MockNvmlLib:
        def __init__(self) -> None:
            self.shutdown_calls = 0

        def nvmlShutdown(self) -> int:
            self.shutdown_calls += 1
            return 0

    mon_pre = NvmlEnergyMonitor()
    _expect_raises(lambda: mon_pre.summary(100), (GateFailureError,), "r5_57a_nvml_summary_pre_exit")

    hung_gate = threading.Event()
    mon_hung = NvmlEnergyMonitor(join_timeout_s=0.03)
    mon_hung._lib = _MockNvmlLib()
    mon_hung._nvml_inited = True
    mon_hung.t_start = time.monotonic() - 1.0
    mon_hung.samples_mw = [70_000] * 100
    mon_hung.temps_c = [65] * 100
    mon_hung._thread = threading.Thread(target=lambda: hung_gate.wait(timeout=2.0), daemon=True)
    mon_hung._thread.start()
    try:
        mon_hung.__exit__(None, None, None)
        _require(mon_hung._lib.shutdown_calls == 0, "Must NOT call nvmlShutdown while poll thread is alive")
        sum_hung = mon_hung.summary(100)
        _require(sum_hung["telemetry_complete"] is False, "Hung poll thread must force telemetry_complete=False")
        _require(not validate_nvml_telemetry(sum_hung, prereg, 100, min_tokens=1)["pass"], "validate_nvml_telemetry must reject hung NVML monitor")
    finally:
        hung_gate.set()
        mon_hung._thread.join(timeout=1.0)

    mon_retry = NvmlEnergyMonitor(join_timeout_s=0.03)
    mon_retry._lib = _MockNvmlLib()
    mon_retry._nvml_inited = True
    mon_retry.t_start = time.monotonic() - 1.0
    mon_retry.samples_mw = [70_000] * 100
    mon_retry.temps_c = [65] * 100
    mon_retry._thread = threading.Thread(target=lambda: time.sleep(0.045), daemon=True)
    mon_retry._thread.start()
    mon_retry.__exit__(None, None, None)
    _require(mon_retry._lib.shutdown_calls == 1, "Retry join must complete nvmlShutdown once thread exits")
    _require(mon_retry.summary(100)["telemetry_complete"] is True, "Completed retry join must restore telemetry_complete=True")
    blocked.append("r5_57b_nvml_exit_hung_thread_and_retry")

    _require(len(blocked) == 92, f"Expected 92 R5 probe checkpoints, got {len(blocked)}")
    return {"passed_count": len(blocked), "all_passed": True, "probes": blocked}


# ---------------------------------------------------------------------------
# CLI Mode 1: --cpu-selftest (Pure Stdlib, Zero Torch/GPU)
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG.json SHA mismatch: {prereg_sha} != {PINNED_PREREG_SHA256}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir, check_unlisted=False)
    hyg_all = {**hyg_py, **hyg_dir}

    had_q = prove_had163_ortho_exact_q()
    qrge_q = prove_quzo_qrge_bias_exact_q()
    bolt_q = prove_zobolt_inv_mu2_cancellation_exact_q()
    r5 = run_r5_closure_probes(prereg, prereg_sha)

    syn_out, syn_hyg = _make_synthetic_passing_outcomes(prereg, prereg_sha)
    syn_sha = _sha256_bytes(compact_json_bytes(syn_out))
    v1 = derive_verdict_from_outcomes(prereg, prereg_sha, syn_out, syn_sha, syn_hyg, r5, enforce_full_eval_count=False)
    v2 = derive_verdict_from_outcomes(prereg, prereg_sha, syn_out, syn_sha, syn_hyg, r5, enforce_full_eval_count=False)
    _require(_strict_json_eq(v1, v2), "Dry-run verdict non-deterministic")
    rep1 = render_stage1_report(v1)
    rep2 = render_stage1_report(v2)
    _require(rep1 == rep2 and len(rep1) > 500, "Dry-run report parity failed")

    sys.stdout.write(json.dumps({
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "exact_q": {"had163": had_q["exact_ortho"], "qrge2": qrge_q["qrge2_exact_unbiased"], "zobolt": bolt_q["matched_var_zero"]},
        "r5_closure_probes": r5["passed_count"],
        "hygiene": hyg_all,
    }, sort_keys=True, indent=2) + "\n")
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 2: --torch-selftest (Tiny CPU Mock Qwen2, Full End-to-End Parity)
# ---------------------------------------------------------------------------

def run_torch_selftest() -> int:
    import numpy as np
    import torch

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, "PREREG SHA mismatch in torch-selftest")

    dev = torch.device("cpu")
    torch.manual_seed(231001)
    mock_vocab = 128
    mock_hid = 64
    mock_interm = 128
    mock_heads = 4
    mock_kv = 2
    mock_hd = 16
    mock_layers = 6
    mock_mid = [2, 3]
    mock_lora = [4, 5]
    mock_choice_ids = [10, 11, 12, 13]

    mock_prereg = json.loads(json.dumps(prereg))
    mock_prereg["loop_config"]["middle_band"] = mock_mid
    mock_prereg["lora_config"]["layers"] = mock_lora
    mock_prereg["lora_config"]["rank"] = 4
    mock_prereg["lora_config"]["lm_head_rank"] = 4
    mock_prereg["lora_config"]["trainable_params"] = len(mock_lora) * 2 * 16 + 16
    mock_prereg["zo_config"]["n_steps"] = 2
    mock_prereg["zo_config"]["k_pairs"] = 2
    mock_prereg["zo_config"]["diag_k_dirs"] = 4
    mock_prereg["zo_config"]["qa_zo_batch_items"] = 4
    mock_prereg["zo_config"]["wt_joint_batch_seqs"] = 2
    mock_prereg["zo_config"]["sup_batch_items"] = 4
    mock_prereg["zo_config"]["sup_wt_batch_seqs"] = 2
    mock_prereg["zo_config"]["cal_val_every"] = 1
    mock_prereg["loopquant_config"]["lctc_rank_grid"] = [0, 4]
    mock_prereg["loopquant_config"]["cldc_gamma_grid"] = [0.0, 0.25]
    mock_prereg["loopquant_config"]["gptq_clip_grid"] = [0.9, 1.0]

    def _mk_weights(scale: float = 0.08) -> dict[str, Any]:
        w_emb = (torch.randn(mock_vocab, mock_hid) * scale).to(torch.bfloat16)
        final_nw = torch.ones(mock_hid, dtype=torch.bfloat16)
        layers_l: list[dict[str, Any]] = []
        for _ in range(mock_layers):
            layers_l.append({
                "in_nw": torch.ones(mock_hid, dtype=torch.bfloat16),
                "pa_nw": torch.ones(mock_hid, dtype=torch.bfloat16),
                "q_proj": (torch.randn(mock_heads * mock_hd, mock_hid) * scale).to(torch.bfloat16),
                "k_proj": (torch.randn(mock_kv * mock_hd, mock_hid) * scale).to(torch.bfloat16),
                "v_proj": (torch.randn(mock_kv * mock_hd, mock_hid) * scale).to(torch.bfloat16),
                "o_proj": (torch.randn(mock_hid, mock_heads * mock_hd) * scale).to(torch.bfloat16),
                "q_bias": torch.zeros(mock_heads * mock_hd, dtype=torch.bfloat16),
                "k_bias": torch.zeros(mock_kv * mock_hd, dtype=torch.bfloat16),
                "v_bias": torch.zeros(mock_kv * mock_hd, dtype=torch.bfloat16),
                "gate_proj": (torch.randn(mock_interm, mock_hid) * scale).to(torch.bfloat16),
                "up_proj": (torch.randn(mock_interm, mock_hid) * scale).to(torch.bfloat16),
                "down_proj": (torch.randn(mock_hid, mock_interm) * scale).to(torch.bfloat16),
            })
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers_l, "inv_freq": build_qwen2_rope_inv_freq(mock_hd)}

    # 1. Verify SafeTensorsPreReader + FP64 sqnr_db
    with tempfile.TemporaryDirectory() as td:
        sf_path = Path(td) / "mock.safetensors"
        t_ref = (torch.randn(16, 16) * 0.2).to(torch.bfloat16)
        raw_u16 = t_ref.view(torch.uint16).numpy().tobytes()
        hdr_b = json.dumps({"w": {"dtype": "BF16", "shape": [16, 16], "data_offsets": [0, len(raw_u16)]}}).encode("utf-8")
        sf_path.write_bytes(struct.pack("<Q", len(hdr_b)) + hdr_b + raw_u16)
        with SafeTensorsPreReader(sf_path) as sf:
            t_got = sf.get_tensor("w")
        _require(torch.equal(t_ref, t_got), "SafeTensorsPreReader roundtrip mismatch")
        _require(compute_sqnr_db_fp64(t_ref, t_got + 1e-4) > 30.0, "FP64 SQNR too low")

    # 2. Build mock weights, unlabeled QA prompts, WT2, and MCQ tasks
    w_bf = _mk_weights(0.08)
    w_sq = {
        "w_emb": w_bf["w_emb"].clone(),
        "final_nw": w_bf["final_nw"].clone(),
        "inv_freq": w_bf["inv_freq"].clone(),
        "layers": [{k: (v + 0.005 * torch.randn_like(v)).to(torch.bfloat16) for k, v in lyr.items()} for lyr in w_bf["layers"]],
    }
    rng = random.Random(231)
    wt_cal_fit = [[1, *[rng.randint(2, mock_vocab - 1) for _ in range(15)]] for _ in range(8)]
    wt_cal_val = [[1, *[rng.randint(2, mock_vocab - 1) for _ in range(15)]] for _ in range(4)]
    wt_eval = [[1, *[rng.randint(2, mock_vocab - 1) for _ in range(15)]] for _ in range(4)]

    def _mk_qa_unlab(n_items: int) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for i in range(n_items):
            p_len = 7 + (i % 5)
            out.append({
                "item_id": f"qa_unlab_{i}",
                "source_id": f"src_qa_{i}",
                "suite": "arc_easy_qa_unlabeled",
                "split": "cal",
                "prompt_ids": [1, *[rng.randint(2, mock_vocab - 1) for _ in range(p_len)]],
                "opt_tok_lists": [[rng.randint(2, mock_vocab - 1) for _ in range(2)] for _ in range(4)],
                "choice_token_ids": list(mock_choice_ids),
            })
        return out

    def _mk_tasks(n_items: int, suite: str) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for i in range(n_items):
            p_ids = [1, *[rng.randint(2, mock_vocab - 1) for _ in range(7)]]
            opt_a = [[rng.randint(2, mock_vocab - 1) for _ in range(3)] for _ in range(4)]
            out.append({
                "item_id": f"{suite}_{i}",
                "suite": suite,
                "family": "mock",
                "question": f"Q{i}",
                "options": ["o0", "o1", "o2", "o3"],
                "gold_idx": i % 4,
                "p_ids": p_ids,
                "opt_a_ids": opt_a,
                "opt_chars": [8, 9, 10, 11],
            })
        return out

    qa_fit = _mk_qa_unlab(8)
    qa_val = _mk_qa_unlab(4)
    cal_tasks = _mk_tasks(8, "arc_easy")
    eval_tasks = _mk_tasks(8, "arc_easy") + _mk_tasks(4, "arc_challenge")
    shuf_labels = [((int(t["gold_idx"]) + 1) % 4) for t in cal_tasks]

    # 3. Verify WT2-only LoopQuant + unlabeled QA basis + 4-choice logit slice exactness + KL identity
    bf_refs = capture_bf16_cal_trajectories(
        w_bf, wt_cal_fit + wt_cal_val, mock_prereg, dev, eta_cal=0.5, batch_seqs=4,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    bf_mid = {li: w_bf["layers"][li] for li in mock_mid}
    lq = calibrate_loopquant_l12_15(
        w_sq, bf_mid, wt_cal_fit + wt_cal_val, bf_refs, mock_prereg, dev, eta_cal=0.5, batch_seqs=4,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    specs_qa_k2, specs_qa_k1, p_ord, _ = build_readout_lora_specs_unlabeled_qa(
        w_sq, qa_fit, mock_choice_ids, mock_prereg, dev, mid_overrides=lq["lq_mid_layers"], lctc=lq["lq_lctc"],
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd, batch_items=4,
    )
    specs_sup, p_ord_sup, _, _ = build_readout_lora_specs_cal(
        w_sq, cal_tasks, mock_prereg, dev, mid_overrides=lq["lq_mid_layers"], lctc=lq["lq_lctc"],
        also_build_k1=False, num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd, batch_items=4,
    )
    _require(p_ord == p_ord_sup, "Mock QA LF vs SUP param_order mismatch")

    # Verify _eval_lm_head_choice_logits == _eval_lm_head_logits[:, choice_ids] bit-for-bit within fp32 eps
    with torch.inference_mode():
        h_test = torch.randn(4, mock_hid, dtype=torch.bfloat16)
        r_test = torch.randn(4, 4, dtype=torch.float32) * 0.2
        c_ids_t = torch.tensor(mock_choice_ids, dtype=torch.long)
        lg_full = _eval_lm_head_logits(h_test, w_sq["w_emb"], specs_qa_k2["lm_head"], r_test)[:, c_ids_t]
        lg_4c = _eval_lm_head_choice_logits(h_test, w_sq["w_emb"], c_ids_t, specs_qa_k2["lm_head"], r_test)
        max_4c_slice_diff = float((lg_full - lg_4c).abs().max().item())
        _require(max_4c_slice_diff < 1e-4, f"4-choice lm_head slice mismatch: {max_4c_slice_diff}")

    qa_fit_h, _ = hoist_qa_choice_states(
        w_sq, qa_fit, mock_choice_ids, mock_prereg, dev,
        lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"], noise_seed=231999,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd, batch_items=4,
    )
    qa_val_h, _ = hoist_qa_choice_states(
        w_sq, qa_val, mock_choice_ids, mock_prereg, dev,
        lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"], noise_seed=232000,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd, batch_items=4,
    )
    wt_fit_h, _ = hoist_wt2_states_s231(
        w_sq, wt_cal_fit, mock_prereg, dev, lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"],
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd, batch_seqs=4,
    )
    wt_val_h, _ = hoist_wt2_states_s231(
        w_sq, wt_cal_val, mock_prereg, dev, lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"],
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd, batch_seqs=4,
    )

    # Verify KL(p_{K=1}(A..D) || p_{K=1}(A..D)) == 0 and KL(p_{K=1} || p_{K=2}) > 0 and H in [0, log 4]
    with torch.inference_mode():
        kl_self_k1, ent_k1, _, _ = eval_qa_choice_split_chunked(
            w_sq, min(mock_lora), qa_val_h, "h15_base_k1", specs_qa_k1, None, dev, sub_batch=2,
            num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
        )
        kl_k1_k2, ent_k2, _, _ = eval_qa_choice_split_chunked(
            w_sq, min(mock_lora), qa_val_h, "h15_lq_k2", specs_qa_k2, None, dev, sub_batch=2,
            num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
        )
    max_self_kl = max(abs(x) for x in kl_self_k1)
    mean_k1_k2_kl = sum(kl_k1_k2) / float(len(kl_k1_k2))
    _require(max_self_kl < 1e-5, f"4-choice KL(p_K1 || p_K1) != 0: {max_self_kl}")
    _require(mean_k1_k2_kl > 1e-7, f"4-choice KL(p_K1 || p_K2) collapsed to 0: {mean_k1_k2_kl}")
    _require(all(0.1 <= h <= math.log(4.0) + 1e-4 for h in (*ent_k1, *ent_k2)), f"Entropy out of [0.1, log 4]: {ent_k1}, {ent_k2}")

    # 4. Run Step-0 diagnostics + all 7 families + shared-prefix KV eval + 4-choice eval (zero autograd!)
    s0, _ = run_step0_diagnostics_s231(
        w_sq, min(mock_lora), qa_fit_h, wt_fit_h, specs_qa_k2, p_ord, mock_prereg, dev,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    _require(math.isfinite(s0["zobolt_var_cut_ratio"]) and s0["step0_mean_qa_ent_nats"] > 0.1, "Non-finite var_cut or zero mock entropy")

    sup_hoist, _ = hoist_cal_h15(
        w_sq, cal_tasks, wt_cal_val, mock_prereg, dev, k_passes=2,
        mid_overrides=lq["lq_mid_layers"], lctc=lq["lq_lctc"], batch_seqs=8,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    eval_specs: list[dict[str, Any]] = [
        {"name": "K1_FROZEN", "h15_src": "base_k1", "lora_specs": None, "adapters": None},
        {"name": "K2_FROZEN", "h15_src": "base_k2", "lora_specs": None, "adapters": None},
        {"name": "K2_LQ_ONLY", "h15_src": "lq_k2", "lora_specs": None, "adapters": None},
    ]
    for fam in ADAPTED_FAMILIES:
        fc = FAMILY_SPECS[fam]
        if fc["mode"] in ("sup_lans", "r5_shuf_lans"):
            is_shuf = (fc["mode"] == "r5_shuf_lans")
            th, st, _ = train_sup_or_shuf_lans_arm(
                f"{fam}_s101", w_sq, min(mock_lora), sup_hoist,
                [0, 1, 2, 3, 4, 5], [6, 7], specs_sup, p_ord, mock_prereg, dev, seed_id=101,
                labels_override_all=shuf_labels if is_shuf else None,
                arm_mode=str(fc["mode"]), r5_require_nonzero_step=is_shuf,
                num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
            )
            sp_use = specs_sup
        else:
            hkey = "h15_base_k1" if fc["h15_src"] == "base_k1" else "h15_lq_k2"
            sp_use = specs_qa_k1 if fc["basis_src"] == "qa_base_k1" else specs_qa_k2
            th, st, _ = train_lf_qa_zo_arm(
                f"{fam}_s101", w_sq, min(mock_lora), qa_fit_h, qa_val_h, wt_fit_h, wt_val_h,
                sp_use, p_ord, mock_prereg, dev, seed_id=101, arm_mode=str(fc["mode"]), h15_key=hkey,
                num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
            )
        _require(not th.requires_grad, f"{fam} theta unexpectedly requires_grad")
        eval_specs.append({
            "name": f"{fam}_s101",
            "h15_src": str(fc["h15_src"]),
            "lora_specs": sp_use,
            "adapters": unpack_theta_to_adapters(th, p_ord),
        })

    ev_recs, _ = score_eval_tasks_shared_prefix(
        w_sq, eval_tasks, eval_specs, mock_prereg, dev,
        lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"], batch_seqs=8,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    ev_recs_kv, _ = score_eval_tasks_shared_prefix_kv(
        w_sq, eval_tasks, eval_specs, mock_prereg, dev,
        lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"], chunk_items=4,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
        compute_prompt_nll=False,
    )
    max_kv_diff = 0.0
    for sp in eval_specs:
        bn = str(sp["name"])
        for r1, r2 in zip(ev_recs[bn], ev_recs_kv[bn]):
            _require(r1["acc_norm"] == r2["acc_norm"] and r1["acc_01"] == r2["acc_01"], f"KV parity acc mismatch on {bn}")
            max_kv_diff = max(max_kv_diff, abs(float(r1["L_ans"]) - float(r2["L_ans"])))
    _require(max_kv_diff < 5e-3, f"KV eval L_ans drift too large: {max_kv_diff}")

    ce_out, _ = score_eval_qa_choice_all_arms(
        w_sq, eval_tasks, None, mock_choice_ids, eval_specs, mock_prereg, dev,
        lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"], chunk_items=4,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    _require(ce_out["K1_FROZEN"]["arc_easy_choice_kl_to_k1"] < 1e-5, "Mock K1 choice KL to K1 != 0")

    wt_out, _ = score_wt2_eval_all_arms(
        w_sq, wt_eval, eval_specs, mock_prereg, dev,
        lq_mid_layers=lq["lq_mid_layers"], lq_lctc=lq["lq_lctc"], batch_seqs=4,
        num_attn_heads=mock_heads, num_kv_heads=mock_kv, head_dim=mock_hd,
    )
    _require(abs(wt_out["K1_FROZEN"]["wt2_ppl"] - wt_out["K2_FROZEN"]["wt2_ppl"]) > 1e-6, "K=2 vs K=1 WT2 delta == 0")

    # 5. Verify mock U1_G32 & MXFP8_G32 dequant + real cached .slqw & safetensors headers + tokenizer choice IDs
    rot_m = _rot_matrix_torch(dev, torch.float32)
    with tempfile.TemporaryDirectory() as td:
        mock_slqw = Path(td) / "mock.slqw.bin"
        u4_raw = bytes([0x94] * (16 * 16))
        sc_raw = np.full((16,), 2.0, dtype=np.float16).tobytes()
        mx_w_raw = bytes([0x38] * (16 * 32))
        mx_s_raw = bytes([127] * 16)
        u4_off = 0
        sc_off = len(u4_raw)
        mx_w_off = sc_off + len(sc_raw)
        mx_s_off = mx_w_off + len(mx_w_raw)
        mock_slqw.write_bytes(u4_raw + sc_raw + mx_w_raw + mx_s_raw)
        mfd = _open_regular_nofollow(mock_slqw, os.O_RDONLY)
        try:
            w_u1 = _dequant_slqw_linear(mfd, u4_off, sc_off, mx_w_off, mx_s_off, (0, 0, SLQW_FMT_U1_G32, 16, 32, 0, 0), rot_m, dev, total_u4=16, total_mx=16)
            w_mx = _dequant_slqw_linear(mfd, u4_off, sc_off, mx_w_off, mx_s_off, (0, 0, SLQW_FMT_MXFP8_G32, 16, 32, 0, 0), rot_m, dev, total_u4=16, total_mx=16)
        finally:
            os.close(mfd)
        ref_u1 = unrotate_last_dim(torch.tensor([8.0, -14.0] * 16, device=dev, dtype=torch.float32).repeat(16, 1), rot_m).to(torch.bfloat16)
        ref_mx = torch.ones((16, 32), device=dev, dtype=torch.bfloat16)
        _require(tuple(w_u1.shape) == (16, 32) and torch.equal(w_u1, ref_u1), "Mock U1_G32 dequant failed")
        _require(tuple(w_mx.shape) == (16, 32) and torch.equal(w_mx, ref_mx), "Mock MXFP8_G32 dequant failed")

    exp_rot = _require_strict_int(prereg["immutable_anchors"]["slqw_rot_mode"], "anc.slqw_rot_mode")
    slqw_info = inspect_slqw_v2_header(_siliqwen2_slqw_path(), expected_rot_mode=exp_rot, verify_payload_crc=False)
    _require(slqw_info["bytes"] == int(prereg["siliqwen2_slqw_bytes"]) and slqw_info["rot_mode"] == exp_rot, "Cached .slqw header mismatch")
    with SafeTensorsPreReader(_model_snapshot_dir() / "model.safetensors") as sf_real:
        _require(sf_real.header_sha256 == prereg["safetensors_header_sha256"], "Cached BF16 safetensors header SHA mismatch")
    from transformers import AutoTokenizer
    tok_real = AutoTokenizer.from_pretrained(str(_model_snapshot_dir()), local_files_only=True)
    exp_bos = _require_strict_int(prereg["immutable_anchors"]["explicit_bos_token_id"], "anc.explicit_bos_token_id")
    _require(exp_bos == QWEN2_BOS_TOKEN_ID, "explicit_bos_token_id mismatch")
    verify_tokenizer_bos_contract(tok_real, exp_bos)
    real_c_ids = _resolve_choice_token_ids(tok_real, prereg["immutable_anchors"]["choice_token_ids_qwen2"])

    sys.stdout.write(json.dumps({
        "status": "TORCH_SELFTEST_PASS",
        "max_4c_slice_diff": round(max_4c_slice_diff, 8),
        "max_kl_k1_vs_k1": round(max_self_kl, 8),
        "mean_kl_k1_vs_k2": round(mean_k1_k2_kl, 6),
        "max_kv_lans_diff": round(max_kv_diff, 8),
        "mock_arms_evaluated": len(eval_specs),
        "real_choice_token_ids": real_c_ids,
        "cached_slqw_bytes": slqw_info["bytes"],
        "cached_slqw_rot_mode": slqw_info["rot_mode"],
        "zero_autograd": True,
    }, sort_keys=True, indent=2) + "\n")
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 3: --run-live-gpu (1-Pass Guarded RTX 3080 Live Run, 0 B Teardown)
# ---------------------------------------------------------------------------

def _pack_eval_arm_compact(recs: Sequence[dict[str, Any]]) -> dict[str, list[Any]]:
    return {
        "acc_01": [int(r["acc_01"]) for r in recs],
        "acc_norm": [int(r["acc_norm"]) for r in recs],
        "ans_acc_tok": [int(r["ans_acc_tok"]) for r in recs],
        "L_ans": [float(r["L_ans"]) for r in recs],
    }


def _verify_live_sanity(weights: dict[str, Any], tok: Any, dev: Any) -> dict[str, float]:
    import torch
    import torch.nn.functional as f_nn

    ids = encode_with_explicit_bos(tok, "The capital of France is Paris and the boiling point of water is 100 degrees Celsius.")
    with torch.inference_mode():
        in_t = torch.tensor([ids], device=dev, dtype=torch.long)
        cos, sin = _rope_cos_sin(len(ids), weights["inv_freq"], 1)
        h = eval_layer_range(weights["w_emb"][in_t], weights["layers"], 0, len(weights["layers"]), cos, sin)
        lg = _eval_lm_head_logits(rms_norm_exact(h[:, :-1, :], weights["final_nw"]).reshape(-1, QWEN2_HIDDEN_SIZE), weights["w_emb"], None, None)
        nll = float(f_nn.cross_entropy(lg, in_t[:, 1:].reshape(-1)).item())
        del in_t, cos, sin, h, lg
    _require(math.isfinite(nll) and 0.2 < nll < 8.0, f"Sanity NLL anomaly: {nll}")
    return {"sanity_nll": round(nll, 4)}


def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Must execute under host_resource_guard.py --exec")
    _require(torch.cuda.is_available(), "CUDA GPU required")

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG.json SHA mismatch: {prereg_sha}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir, check_unlisted=False)
    r5_probes = run_r5_closure_probes(prereg, prereg_sha)

    slqw_path = _siliqwen2_slqw_path()
    anc_cfg = prereg["immutable_anchors"]
    exp_rot = _require_strict_int(anc_cfg["slqw_rot_mode"], "anc.slqw_rot_mode")
    slqw_pre = inspect_slqw_v2_header(slqw_path, expected_rot_mode=exp_rot, verify_payload_crc=False)
    _require(slqw_pre["bytes"] == int(prereg["siliqwen2_slqw_bytes"]) and slqw_pre["rot_mode"] == exp_rot, "Pre-BF16 .slqw check failed")

    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    exp_bos = _require_strict_int(anc_cfg["explicit_bos_token_id"], "anc.explicit_bos_token_id")
    _require(exp_bos == QWEN2_BOS_TOKEN_ID, "explicit_bos_token_id mismatch")
    verify_tokenizer_bos_contract(tok, exp_bos)
    choice_token_ids = _resolve_choice_token_ids(tok, anc_cfg["choice_token_ids_qwen2"])

    bm = load_all_benchmarks_s231(prereg, tok)
    qa_fit_prompts = prepare_unlabeled_qa_choice_prompts(bm["qa_unlab_fit"], tok, choice_token_ids)
    qa_val_prompts = prepare_unlabeled_qa_choice_prompts(bm["qa_unlab_val"], tok, choice_token_ids)
    cal_tasks = prepare_mcq_tasks(bm["cal"], tok)
    eval_tasks = prepare_mcq_tasks(bm["eval"], tok)
    suites = [str(t["suite"]) for t in eval_tasks]

    val_mod = int(prereg["zo_config"]["cal_val_mod"])
    sup_fit_idxs = [i for i in range(len(cal_tasks)) if (i % val_mod) != 0]
    sup_val_idxs = [i for i in range(len(cal_tasks)) if (i % val_mod) == 0]
    _require(len(sup_fit_idxs) > 0 and len(sup_val_idxs) > 0, "Empty sup cal_fit/cal_val")

    rng_sh = random.Random(int(prereg["zo_config"]["shuffle_label_seed"]))
    shuf_labels_all = [
        ((int(t["gold_idx"]) + rng_sh.randint(1, len(t["opt_a_ids"]) - 1)) % len(t["opt_a_ids"]))
        for t in cal_tasks
    ]

    mid_band = [int(x) for x in prereg["loop_config"]["middle_band"]]
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])
    eta_bf_cal = float(prereg["loop_config"]["eta_bf16_cal"])

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.reset_peak_memory_stats(dev)

    t0 = time.monotonic()

    def _prog(msg: str) -> None:
        sys.stderr.write(f"[S231 +{time.monotonic() - t0:6.1f}s] {msg}\n")
        sys.stderr.flush()

    def _execute_all_gpu() -> dict[str, Any]:
        tot_tokens = 0

        # Phase 0: BF16 prefix L0..L15 strictly on unlabeled WT2_cal_all (80x128), then free GPU
        def _phase0_bf16_prefix() -> tuple[dict[str, Any], dict[int, dict[str, Any]], int]:
            _prog("Phase 0: loading BF16 prefix L0..L15 on UNLABELED WT2_cal (80x128)")
            bf_pre = load_bf16_prefix_weights(snap / "model.safetensors", dev, prereg, tail_start)
            bf_refs = capture_bf16_cal_trajectories(bf_pre, bm["wt_cal_all"], prereg, dev, eta_cal=eta_bf_cal, batch_seqs=16)
            bf_mid_cpu = {li: {k: v.detach().cpu() for k, v in bf_pre["layers"][li].items()} for li in mid_band}
            tk0 = int(bf_refs["tokens_processed"])
            del bf_pre
            return bf_refs, bf_mid_cpu, tk0

        bf_cal_refs, bf_mid_cpu, tk0 = _phase0_bf16_prefix()
        tot_tokens += tk0
        gc.collect()
        torch.cuda.empty_cache()
        _prog(f"Phase 0 done ({tk0} toks); BF16 freed (alloc={torch.cuda.memory_allocated(dev)} B)")

        # Phase 1: Single SiliQwen 2.0 load (.slqw v2 with payload CRC32) + WT2-ONLY LoopQuant L12..L15
        _prog("Phase 1: loading SiliQwen 2.0 (.slqw v2) onto RTX 3080")
        w_sq = load_all_slqw_weights(slqw_path, dev, prereg)
        sanity = _verify_live_sanity(w_sq, tok, dev)
        _prog(f"SiliQwen 2.0 loaded (sanity_nll={sanity['sanity_nll']}); calibrating WT2-only S210 LoopQuant L12..L15")

        lq_bundle = calibrate_loopquant_l12_15(
            w_sq, bf_mid_cpu, bm["wt_cal_all"], bf_cal_refs, prereg, dev, eta_cal=eta_bf_cal, batch_seqs=16,
        )
        tot_tokens += int(lq_bundle["tokens_processed"])
        lq_diag = lq_bundle["diagnostics"]
        del bf_cal_refs, bf_mid_cpu
        gc.collect()
        torch.cuda.empty_cache()
        _prog(
            f"WT2-only LoopQuant done: MSE cut {lq_diag['min_func_mse_cut_pct']:.1f}-{lq_diag['max_func_mse_cut_pct']:.1f}%, "
            f"cal H15 drift cut {lq_diag['cal_h15_drift_cut_pct']:+.2f}%, overhead +{lq_diag['overhead_bpw']:.5f} bpw"
        )

        # Phase 2: Build strictly zero-label QA bases (LQ K2 & native K1), SUP basis, & hoists
        _prog("Phase 2: building unlabeled 4-choice QA bases, SUP basis, & hoists")
        specs_qa_lq_k2, specs_qa_base_k1, param_order, tk_b1 = build_readout_lora_specs_unlabeled_qa(
            w_sq, qa_fit_prompts, choice_token_ids, prereg, dev,
            mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"], batch_items=16,
        )
        specs_sup_lq_k2, param_order_sup, tk_b2, _ = build_readout_lora_specs_cal(
            w_sq, cal_tasks, prereg, dev,
            mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
            also_build_k1=False, batch_items=8,
        )
        _require(param_order == param_order_sup, "QA LF vs SUP param_order mismatch")

        noise_seed = int(prereg["zo_config"]["noise_choice_perm_seed"])
        qa_fit_hoist, tk_hq1 = hoist_qa_choice_states(
            w_sq, qa_fit_prompts, choice_token_ids, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"],
            noise_seed=noise_seed, batch_items=32,
        )
        qa_val_hoist, tk_hq2 = hoist_qa_choice_states(
            w_sq, qa_val_prompts, choice_token_ids, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"],
            noise_seed=noise_seed + 1, batch_items=32,
        )
        wt_fit_hoist, tk_hw1 = hoist_wt2_states_s231(
            w_sq, bm["wt_cal_fit"], prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], batch_seqs=16,
        )
        wt_val_hoist, tk_hw2 = hoist_wt2_states_s231(
            w_sq, bm["wt_cal_val"], prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], batch_seqs=16,
        )
        sup_hoist, tk_hs = hoist_cal_h15(
            w_sq, cal_tasks, bm["wt_cal_val"], prereg, dev, k_passes=2,
            mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"], batch_seqs=48,
        )
        tot_tokens += tk_b1 + tk_b2 + tk_hq1 + tk_hq2 + tk_hw1 + tk_hw2 + tk_hs

        # Phase 3: Step-0 paired ZO-BOLT, Q-RGE2 bias, & 4-choice QA SNR diagnostics
        _prog("Phase 3: running Step-0 ZO-BOLT & 4-choice head_logprobs SNR diagnostics")
        step0_diag, tk_s0 = run_step0_diagnostics_s231(
            w_sq, tail_start, qa_fit_hoist, wt_fit_hoist, specs_qa_lq_k2, param_order, prereg, dev,
        )
        tot_tokens += tk_s0
        _prog(
            f"Step-0 diag: KL0={step0_diag['step0_mean_qa_kl_nats']:.4f} nat, H0={step0_diag['step0_mean_qa_ent_nats']:.4f} nat, "
            f"var_cut={step0_diag['zobolt_var_cut_ratio']:.1f}x, "
            f"qrge2={step0_diag['qrge2_abs_diag_bias']:.4f} vs qrge1={step0_diag['qrge1_abs_diag_bias']:.4f}, "
            f"SNR(kl={step0_diag['step0_snr_qa_choice_kl']:.2f}, ent={step0_diag['step0_snr_qa_choice_ent']:.2f}, kl+wt2={step0_diag['step0_snr_qa_choice_kl_wt2']:.2f})"
        )

        # Phase 4: Train all 21 adapted runs (7 families x 3 seeds, 0 B backprop)
        specs_by_src = {
            "qa_lq_k2": specs_qa_lq_k2,
            "qa_base_k1": specs_qa_base_k1,
            "sup_lq_k2": specs_sup_lq_k2,
        }
        arm_thetas: dict[str, Any] = {}
        train_stats: dict[str, Any] = {}

        for fam in ADAPTED_FAMILIES:
            fc = FAMILY_SPECS[fam]
            for s_id in SEEDS_3:
                rn = f"{fam}_s{s_id}"
                _prog(f"Phase 4: training {rn} (mode={fc['mode']}, src={fc['h15_src']})")
                if fc["mode"] in ("sup_lans", "r5_shuf_lans"):
                    is_shuf = (fc["mode"] == "r5_shuf_lans")
                    th_b, st, tk_tr = train_sup_or_shuf_lans_arm(
                        rn, w_sq, tail_start, sup_hoist, sup_fit_idxs, sup_val_idxs,
                        specs_sup_lq_k2, param_order, prereg, dev, seed_id=s_id,
                        labels_override_all=shuf_labels_all if is_shuf else None,
                        arm_mode=str(fc["mode"]), r5_require_nonzero_step=is_shuf,
                    )
                else:
                    hkey = "h15_base_k1" if fc["h15_src"] == "base_k1" else "h15_lq_k2"
                    th_b, st, tk_tr = train_lf_qa_zo_arm(
                        rn, w_sq, tail_start, qa_fit_hoist, qa_val_hoist, wt_fit_hoist, wt_val_hoist,
                        specs_by_src[fc["basis_src"]], param_order, prereg, dev,
                        seed_id=s_id, arm_mode=str(fc["mode"]), h15_key=hkey,
                    )
                tot_tokens += tk_tr
                arm_thetas[rn] = th_b
                train_stats[rn] = st
                _prog(
                    f"Done {rn}: snr={st['pooled_split_half_snr']:.2f}, acc={st['accepted_steps']}/{st['n_steps']}, "
                    f"best_step={st['best_val_step']}, ||th||={st['best_theta_norm']:.3f} (hd={st['best_lm_head_norm']:.3f}), "
                    f"qrge_bias={st['qrge_abs_diag_bias']:.4f}"
                )

        del qa_fit_hoist, qa_val_hoist, wt_fit_hoist, wt_val_hoist, sup_hoist
        gc.collect()
        torch.cuda.empty_cache()

        # Phase 5: Shared-prefix held-out eval ONCE across all 24 arms
        _prog(f"Phase 5: scoring held-out eval (N={len(eval_tasks)}) + 4c-letter + WT2_eval across {len(ALL_EVAL_ARMS)} arms")
        eval_specs: list[dict[str, Any]] = [
            {"name": "K1_FROZEN", "h15_src": "base_k1", "lora_specs": None, "adapters": None},
            {"name": "K2_FROZEN", "h15_src": "base_k2", "lora_specs": None, "adapters": None},
            {"name": "K2_LQ_ONLY", "h15_src": "lq_k2", "lora_specs": None, "adapters": None},
        ]
        for fam in ADAPTED_FAMILIES:
            fc = FAMILY_SPECS[fam]
            for s_id in SEEDS_3:
                rn = f"{fam}_s{s_id}"
                th_cpu = arm_thetas[rn]
                is_zero_th = (float(th_cpu.abs().max().item()) == 0.0)
                eval_specs.append({
                    "name": rn,
                    "h15_src": str(fc["h15_src"]),
                    "lora_specs": None if is_zero_th else specs_by_src[fc["basis_src"]],
                    "adapters": None if is_zero_th else unpack_theta_to_adapters(th_cpu.to(dev), param_order),
                })

        ev_recs, tk_ev = score_eval_tasks_shared_prefix_kv(
            w_sq, eval_tasks, eval_specs, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], chunk_items=64,
            compute_prompt_nll=False,
        )
        tot_tokens += tk_ev
        _prog(f"Phase 5a done (ARC-E 800 + ARC-C 300 KV eval, {tk_ev} toks); starting 4c-letter eval")
        ce_out, tk_ce = score_eval_qa_choice_all_arms(
            w_sq, bm["eval"], tok, choice_token_ids, eval_specs, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], chunk_items=64,
        )
        tot_tokens += tk_ce
        _prog(f"Phase 5b done (4c-letter eval, {tk_ce} toks); starting WT2_eval")
        wt_out, tk_wt = score_wt2_eval_all_arms(
            w_sq, bm["wt_eval"], eval_specs, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], batch_seqs=16,
        )
        tot_tokens += tk_wt

        eval_arms_packed = {bn: _pack_eval_arm_compact(ev_recs[bn]) for bn in ALL_EVAL_ARMS}
        peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        _prog(f"Eval complete; peak_vram_gib={peak_vram_gib:.3f}; releasing all GPU tensors")

        del eval_specs, arm_thetas, specs_qa_lq_k2, specs_qa_base_k1, specs_sup_lq_k2, specs_by_src, lq_bundle, w_sq
        return {
            "sanity": sanity,
            "eval_arms": eval_arms_packed,
            "choice_eval": ce_out,
            "wt2_eval": wt_out,
            "train_stats": train_stats,
            "step0_diagnostics": step0_diag,
            "loopquant_diagnostics": lq_diag,
            "total_tokens": tot_tokens,
            "peak_vram_gib": peak_vram_gib,
        }

    with NvmlEnergyMonitor(
        device_index=0,
        sample_hz=100.0,
        known_throttle_mask=int(anc_cfg["nvml_known_throttle_mask"]),
        min_samples=int(anc_cfg["nvml_min_samples"]),
        min_hz=float(anc_cfg["nvml_min_hz"]),
    ) as mon:
        res = _execute_all_gpu()
        gc.collect()
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        alloc_after = int(torch.cuda.memory_allocated(dev))
    nvml_summary = mon.summary(int(res["total_tokens"]))

    _require(alloc_after == 0, f"VRAM leak after teardown: {alloc_after} B")

    outcomes = {
        "schema": "aletheia.outcomes.w27.s231_qa_selfdistill_k2.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "eval_item_ids": [str(t["item_id"]) for t in eval_tasks],
        "eval_suites": suites,
        "eval_arms": res["eval_arms"],
        "choice_eval": res["choice_eval"],
        "wt2_eval": res["wt2_eval"],
        "train_stats": res["train_stats"],
        "step0_diagnostics": res["step0_diagnostics"],
        "loopquant_diagnostics": res["loopquant_diagnostics"],
        "sanity_checks": res["sanity"],
        "nvml_telemetry": nvml_summary,
        "runtime_stats": {
            "peak_vram_gib": res["peak_vram_gib"],
            "backprop_bytes": 0,
            "cuda_alloc_after_bytes": alloc_after,
            "total_tokens_processed": int(res["total_tokens"]),
            "rot_mode": exp_rot,
        },
    }
    outcomes_raw = compact_json_bytes(outcomes)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    atomic_write_bytes(tdir / OUTCOMES_FILENAME, outcomes_raw)

    hyg_dir_post = scan_track_text_hygiene(tdir, check_unlisted=True)
    hyg_all = {**hyg_py, **hyg_dir_post}
    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, r5_probes, enforce_full_eval_count=True)
    report_text = render_stage1_report(verdict)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_text)

    scan_track_text_hygiene(tdir, check_unlisted=True)
    _prog(
        f"Flushed verdict ({verdict['decision']}, best_lf={verdict['best_lf_arm']}, "
        f"capture={verdict['capture_fraction']*100:.1f}%, shuf_capture={verdict['shuf_capture_fraction']*100:.1f}%, "
        f"KG-1={verdict['kill_gates']['KG-1']['pass']}, KG-2={verdict['kill_gates']['KG-2']['pass']}, "
        f"KG-3={verdict['kill_gates']['KG-3']['pass']}, KG-4={verdict['kill_gates']['KG-4']['pass']})"
    )
    sys.stdout.write(json.dumps({
        "status": "LIVE_GPU_DONE",
        "decision": verdict["decision"],
        "overall_pass": verdict["overall_pass"],
        "best_lf_arm": verdict["best_lf_arm"],
        "capture_fraction": round(verdict["capture_fraction"], 4),
        "shuf_capture_fraction": round(verdict["shuf_capture_fraction"], 4),
        "kill_gates": {k: verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "peak_vram_gib": round(res["peak_vram_gib"], 3),
        "cuda_alloc_after_bytes": alloc_after,
        "nvml_avg_power_w": round(nvml_summary["nvml_avg_power_w"], 2),
        "energy_wh_run": round(nvml_summary["energy_wh_run"], 6),
        "nvml_complete": nvml_summary["telemetry_complete"],
    }, sort_keys=True, indent=2) + "\n")
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 4: --check (Pure-Stdlib Offline Re-Derivation & R4 Parity)
# ---------------------------------------------------------------------------

def run_check_verdict() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG.json SHA mismatch: {prereg_sha}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir, check_unlisted=True)
    hyg_all = {**hyg_py, **hyg_dir}
    r5_probes = run_r5_closure_probes(prereg, prereg_sha)

    outcomes_raw = _read_regular_bytes_nofollow(tdir / OUTCOMES_FILENAME, max_bytes=MAX_JSON_BYTES)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    outcomes = parse_json_bytes_strict(outcomes_raw, OUTCOMES_FILENAME)

    rederived = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, r5_probes, enforce_full_eval_count=True)
    on_disk_raw = _read_regular_bytes_nofollow(tdir / VERDICT_FILENAME, max_bytes=MAX_JSON_BYTES)
    on_disk = parse_json_bytes_strict(on_disk_raw, VERDICT_FILENAME)
    _require(_strict_json_eq(rederived, on_disk), "Re-derived STAGE1_VERDICT.json differs from disk")

    rederived_rep = render_stage1_report(rederived)
    on_disk_rep = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME, max_bytes=4 * 1024 * 1024).decode("utf-8")
    _require(rederived_rep == on_disk_rep, "Re-derived STAGE1_REPORT.md differs from disk")

    sys.stdout.write(json.dumps({
        "status": "CHECK_PASS",
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "best_lf_arm": rederived["best_lf_arm"],
        "capture_fraction": round(rederived["capture_fraction"], 4),
        "shuf_capture_fraction": round(rederived["shuf_capture_fraction"], 4),
        "kill_gates": {k: rederived["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "r5_closure_probes": r5_probes["passed_count"],
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _sha256_bytes(on_disk_raw),
        "report_sha256": _sha256_bytes(on_disk_rep.encode("utf-8")),
    }, sort_keys=True, indent=2) + "\n")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Track S231 (EXP-Q110c): Unlabeled QA 4-Choice head_logprobs Self-Distillation on SiliQwen 2.0 K=2")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--cpu-selftest", action="store_true", help="Pure-stdlib exact-Q proofs + 92 R5 probes + AST/hygiene checks")
    g.add_argument("--torch-selftest", action="store_true", help="CPU mock Qwen2 end-to-end LoopQuant + 4-choice QA KL/ENT/KL+WT2 + SUP/SHUF/R5 test")
    g.add_argument("--run-live-gpu", action="store_true", help="1-Pass guarded RTX 3080 live run")
    g.add_argument("--check", action="store_true", help="Pure-stdlib offline deterministic verdict & report parity check")
    args = ap.parse_args()
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return run_check_verdict()
    raise GateFailureError("No CLI mode selected")


if __name__ == "__main__":
    raise SystemExit(main())
