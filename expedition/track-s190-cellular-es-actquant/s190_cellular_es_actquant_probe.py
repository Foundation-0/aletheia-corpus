#!/usr/bin/env python3
"""Track S190 (`EXP-Q88b`) — Operational Unlock of Weight-Cloud Geometry.

Tests BOTH:
  (A) Gram-Cellular ES vs Isotropic ES vs Random-Block ES (`Moissanite-Labs/silitrain`)
      on quantized Qwen2.5-1.5B (`L10..L26` q_proj, o_proj, down_proj; 0 B backprop).
  (B) Gram-Cellular Correlated Error-Feedback A_16 Rounding vs Contiguous A_16
      (Block-H4 / Sloane Had.16.3) vs Random-Block Error-Feedback (`Moissanite-Labs/siliquant`)
      on real Qwen2.5-1.5B & Gemma-4-E2B weights and disjoint WT2 activations.

Stdlib-only at module import (zero top-level torch/numpy), zero bare asserts, LF-only,
O_NOFOLLOW + fstat strict JSON/PREREG parsing, AST + AST_DUP_DEF preflight,
100 Hz NVML INA3221 rail telemetry, isolated helper-frame GPU teardown, and
bijective STAGE1_VERDICT.json + STAGE1_REPORT.md verification.
"""
from __future__ import annotations

import argparse
import ast
import builtins
import ctypes
from fractions import Fraction
import gc
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import stat
import struct
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Sequence

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_S190_CELLULAR_ES_ACTQUANT.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"
PARTIAL_CKPT_PATH = TRACK_DIR / "partial_s190_ckpt.json"

EXPECTED_PREREG_SHA256 = "efdefe1f7a7b46153a95b4e837cc0d498428e35bb3db6ca7bd62a69fa51a4573"

SCHEMA_VERDICT = "aletheia.s190.stage1_verdict.v1"
SCHEMA_CPU_SELFTEST = "aletheia.s190.cpu_selftest.v1"
SCHEMA_TORCH_SELFTEST = "aletheia.s190.torch_selftest.v1"

GEMMA4_BOS_ID = 2
GEMMA4_RMS_EPS = 1e-6
MAX_JSON_BYTES = 64 * 1024 * 1024
KNN_K = 32
MATMUL_BLK = 1024

ENERGY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

HAD_16_3_STR: tuple[str, ...] = (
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

_COUNTDOWN_HEADER = (
    "Solve Countdown cleanly with +, -, *, / using each listed number at most once.\n"
    "Example: Numbers: [2, 3, 5], Target: 16 -> (3 + 5) * 2 = 16\n"
)
_GSM_NLL_HEADER = (
    "Solve the grade school math problem step by step and finish with #### <number>.\n"
)
_GSM_DIRECT_HEADER = (
    "Compute the exact numeric answer and reply with only the final number.\n"
)

_ALLOWED_TRACK_FILES = frozenset({
    "PREREG_W22_S190_CELLULAR_ES_ACTQUANT.json",
    "STAGE1_REPORT.md",
    "STAGE1_VERDICT.json",
    "s190_cellular_es_actquant_probe.py",
    "test_s190_cpu.py",
})


class S190Error(RuntimeError):
    """Fail-closed domain error with stable machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = str(code)
        self.message = str(message)
        super().__init__(f"{self.code}: {self.message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S190Error(code, message)


def _home_dir() -> Path:
    return Path.home().resolve()


def _sanitize_home(text: str) -> str:
    h_str = str(_home_dir())
    out = text.replace(h_str, "$HOME")
    slash = chr(47)
    home_pat = re.compile(r"(?:" + slash + "ho" + "me" + slash + r"|" + slash + "Us" + "ers" + slash + r")[A-Za-z0-9._-]+")
    return home_pat.sub("$HOME", out)


def _sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def _sha256_file_nofollow(path: Path) -> str:
    h = hashlib.sha256()
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise S190Error("OPEN_NOFOLLOW_FAIL", f"{path.name}: {exc}") from exc
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{path.name} is not regular")
        with os.fdopen(fd, "rb", closefd=True) as f:
            fd = -1
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
    finally:
        if fd >= 0:
            os.close(fd)
    return h.hexdigest()


def _resolve_hf_blob_regular(path: Path) -> Path:
    """Resolve HF cache symlink safely inside cache blobs/ and verify regular file."""
    if path.is_symlink():
        resolved = path.resolve(strict=True)
        _require("blobs" in resolved.parts, "HF_SYMLINK_OUTSIDE_BLOBS", f"unexpected symlink target for {path.name}")
        target = resolved
    else:
        target = path
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(target), flags)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "HF_NON_REGULAR", f"{path.name} target not regular")
    finally:
        os.close(fd)
    return target


def read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read regular file without following symlinks via O_NOFOLLOW + fstat."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        raise S190Error("OPEN_NOFOLLOW_FAIL", f"{path.name}: {exc}") from exc
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{path.name} not regular")
        _require(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name} size {st.st_size} > {max_bytes}")
        with os.fdopen(fd, "rb", closefd=True) as f:
            fd = -1
            raw = f.read()
    finally:
        if fd >= 0:
            os.close(fd)
    return raw


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    """Reject BOM, CRLF, duplicate JSON keys, and NaN/Infinity constants."""
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CR/CRLF forbidden")
    text = raw.decode("utf-8")

    def _reject_const(tok: str) -> Any:
        raise S190Error("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    _require(b"\r" not in payload, "CRLF_WRITE_FORBIDDEN", f"{path.name}: CR in payload")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(payload)
            f.flush()
            os.fsync(f.fileno())
        os.replace(str(tmp_path), str(path))
    finally:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)


def write_json_strict(path: Path, obj: Any) -> str:
    txt = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    raw = txt.encode("utf-8")
    atomic_write_bytes(path, raw)
    return _sha256_bytes(raw)


def write_text_strict(path: Path, text: str) -> str:
    norm = text.replace("\r\n", "\n")
    _require("\r" not in norm, "CRLF_TEXT", f"{path.name}: CR present")
    if not norm.endswith("\n"):
        norm += "\n"
    raw = norm.encode("utf-8")
    atomic_write_bytes(path, raw)
    return _sha256_bytes(raw)


def _mean(xs: Sequence[float]) -> float:
    _require(len(xs) > 0, "EMPTY_MEAN", "empty sequence for mean")
    return float(sum(float(x) for x in xs)) / float(len(xs))


def _audit_python_ast_scopes(py_files: Sequence[Path]) -> dict[str, Any]:
    """Kaizen #32/#37: check zero bare asserts, zero AST_DUP_DEF, zero AST_UNDEF, zero backprop/home leaks."""
    builtin_names = set(dir(builtins)) | {"__name__", "__file__", "__doc__", "__package__", "__spec__", "__cached__"}
    slash = chr(47)
    home_pat = re.compile(r"(?:" + slash + "ho" + "me" + slash + r"|" + slash + "Us" + "ers" + slash + r")[A-Za-z0-9._-]+")
    bw_pat = re.compile(r"\b" + "back" + "ward" + r"\s*\(")
    ag_pat = re.compile(r"auto" + "grad" + r"\." + "gr" + "ad")
    total_scopes = 0

    def _collect_target_names(node: ast.AST, dst: set[str]) -> None:
        if isinstance(node, ast.Name):
            dst.add(node.id)
        elif isinstance(node, (ast.Tuple, ast.List)):
            for elt in node.elts:
                _collect_target_names(elt, dst)
        elif isinstance(node, ast.Starred):
            _collect_target_names(node.value, dst)

    def _collect_local_bindings(stmts: list[ast.stmt]) -> tuple[set[str], set[str]]:
        bound: set[str] = set()
        globals_decl: set[str] = set()
        for st in stmts:
            for node in ast.walk(st):
                if node is not st and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
                    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                        bound.add(node.name)
                    continue
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    bound.add(node.name)
                elif isinstance(node, ast.Import):
                    for al in node.names:
                        bound.add(al.asname or al.name.split(".")[0])
                elif isinstance(node, ast.ImportFrom):
                    for al in node.names:
                        if al.name != "*":
                            bound.add(al.asname or al.name)
                elif isinstance(node, ast.Assign):
                    for t in node.targets:
                        _collect_target_names(t, bound)
                elif isinstance(node, (ast.AugAssign, ast.AnnAssign)):
                    _collect_target_names(node.target, bound)
                elif isinstance(node, (ast.For, ast.AsyncFor)):
                    _collect_target_names(node.target, bound)
                elif isinstance(node, (ast.With, ast.AsyncWith)):
                    for item in node.items:
                        if item.optional_vars is not None:
                            _collect_target_names(item.optional_vars, bound)
                elif isinstance(node, ast.ExceptHandler) and node.name:
                    bound.add(node.name)
                elif isinstance(node, ast.NamedExpr):
                    bound.add(node.target.id)
                elif isinstance(node, ast.Global):
                    globals_decl.update(node.names)
        return bound - globals_decl, globals_decl

    def _collect_block_shallow_loads_and_recurse(stmts: list[ast.stmt], env: set[str], fpath: str) -> None:
        nonlocal total_scopes
        total_scopes += 1
        local_bound, _ = _collect_local_bindings(stmts)
        cur_env = env | local_bound

        def _visit_expr(node: ast.AST, e: set[str]) -> None:
            nonlocal total_scopes
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for dec in node.decorator_list:
                    _visit_expr(dec, e)
                for df in node.args.defaults:
                    _visit_expr(df, e)
                for df in node.args.kw_defaults:
                    if df is not None:
                        _visit_expr(df, e)
                fn_args = (
                    [a.arg for a in node.args.posonlyargs]
                    + [a.arg for a in node.args.args]
                    + [a.arg for a in node.args.kwonlyargs]
                )
                if node.args.vararg is not None:
                    fn_args.append(node.args.vararg.arg)
                if node.args.kwarg is not None:
                    fn_args.append(node.args.kwarg.arg)
                _collect_block_shallow_loads_and_recurse(node.body, e | set(fn_args), fpath)
                return
            if isinstance(node, ast.ClassDef):
                for dec in node.decorator_list:
                    _visit_expr(dec, e)
                for b in node.bases:
                    _visit_expr(b, e)
                for kw in node.keywords:
                    _visit_expr(kw.value, e)
                _collect_block_shallow_loads_and_recurse(node.body, e, fpath)
                return
            if isinstance(node, ast.Lambda):
                for df in node.args.defaults:
                    _visit_expr(df, e)
                for df in node.args.kw_defaults:
                    if df is not None:
                        _visit_expr(df, e)
                lam_args = (
                    [a.arg for a in node.args.posonlyargs]
                    + [a.arg for a in node.args.args]
                    + [a.arg for a in node.args.kwonlyargs]
                )
                if node.args.vararg is not None:
                    lam_args.append(node.args.vararg.arg)
                if node.args.kwarg is not None:
                    lam_args.append(node.args.kwarg.arg)
                total_scopes += 1
                _visit_expr(node.body, e | set(lam_args))
                return
            if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
                total_scopes += 1
                comp_env = set(e)
                for gen in node.generators:
                    _visit_expr(gen.iter, comp_env)
                    _collect_target_names(gen.target, comp_env)
                    for cond in gen.ifs:
                        _visit_expr(cond, comp_env)
                if isinstance(node, ast.DictComp):
                    _visit_expr(node.key, comp_env)
                    _visit_expr(node.value, comp_env)
                else:
                    _visit_expr(node.elt, comp_env)
                return
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                _require(node.id in e, "AST_UNDEF", f"Undefined symbol '{node.id}' in {fpath}:{node.lineno}")
            for ch in ast.iter_child_nodes(node):
                if isinstance(node, ast.AnnAssign) and ch is node.annotation:
                    continue
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and ch in (node.returns,):
                    continue
                _visit_expr(ch, e)

        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                _visit_expr(st, cur_env)
            elif not isinstance(st, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal)):
                for ch in ast.iter_child_nodes(st):
                    if isinstance(st, ast.AnnAssign) and ch is st.annotation:
                        continue
                    _visit_expr(ch, cur_env)

    for pf in py_files:
        raw = read_regular_bytes_nofollow(pf)
        _require(b"\r" not in raw, "CRLF_SRC", f"CR/CRLF in {pf.name}")
        src = raw.decode("utf-8")
        _require(home_pat.search(src) is None, "HOME_PATH_LEAK", f"Unix home path leak in {pf.name}")
        _require(bw_pat.search(src) is None and ag_pat.search(src) is None, "BACKPROP_SCAN", f"Backprop pattern in {pf.name}")
        tree = ast.parse(src, filename=pf.name)
        for node in ast.walk(tree):
            _require(not isinstance(node, ast.Assert), "BARE_ASSERT", f"Bare assert in {pf.name}:{getattr(node, 'lineno', 0)}")
        seen_top_defs: dict[str, int] = {}
        for stmt in tree.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                _require(
                    stmt.name not in seen_top_defs,
                    "AST_DUP_DEF",
                    f"Duplicate top-level def '{stmt.name}' in {pf.name}:{stmt.lineno} (first at {seen_top_defs.get(stmt.name)})",
                )
                seen_top_defs[stmt.name] = int(stmt.lineno)
        _collect_block_shallow_loads_and_recurse(tree.body, builtin_names, pf.name)
    return {"files_checked": len(py_files), "scopes_checked": total_scopes}


def _check_track_hygiene(*, require_clean_staging: bool = False) -> dict[str, Any]:
    """Check zero weights, zero ELFs, zero pycache, zero home leaks, and optional clean staging files."""
    weight_exts = {".safetensors", ".pt", ".pth", ".bin", ".gguf", ".slhs", ".slgb", ".slqw"}
    entries = sorted(TRACK_DIR.iterdir(), key=lambda p: p.name)
    unlisted: list[str] = []
    for p in entries:
        _require(not p.is_symlink(), "SYMLINK_IN_TRACK", f"symlink present: {p.name}")
        _require(p.name != "__pycache__" and not p.name.endswith(".pyc"), "PYCACHE_PRESENT", f"pycache: {p.name}")
        if p.is_file():
            _require(p.suffix.lower() not in weight_exts, "WEIGHTS_IN_TRACK", f"weight blob in track: {p.name}")
            raw_head = read_regular_bytes_nofollow(p, max_bytes=256 * 1024 * 1024)[:4]
            _require(raw_head != b"\x7fELF", "ELF_IN_TRACK", f"ELF binary in track: {p.name}")
        if require_clean_staging and p.name not in _ALLOWED_TRACK_FILES:
            unlisted.append(p.name)
    _require(not unlisted, "UNLISTED_STAGING_FILES", f"unlisted files in track: {unlisted}")
    return {"entries_checked": len(entries), "weights": 0, "elf": 0, "pycache": 0, "unlisted": unlisted}


def _read_safetensors_header_info(st_path: Path) -> tuple[int, str]:
    target = _resolve_hf_blob_regular(st_path)
    sz = target.stat().st_size
    with target.open("rb") as f:
        hlen = struct.unpack("<Q", f.read(8))[0]
        hraw = f.read(hlen)
    return int(sz), _sha256_bytes(hraw)


def _load_and_verify_prereg(*, verify_large_blobs: bool = True) -> tuple[dict[str, Any], str]:
    raw = read_regular_bytes_nofollow(PREREG_PATH)
    prereg_sha = _sha256_bytes(raw)
    _require(prereg_sha == EXPECTED_PREREG_SHA256, "PREREG_SHA_MISMATCH", f"{prereg_sha} != {EXPECTED_PREREG_SHA256}")
    prereg = parse_json_bytes_strict(raw, PREREG_PATH.name)
    _require(prereg.get("schema") == "aletheia.w22.preregistration.v2", "PREREG_SCHEMA", "unexpected schema")

    home = _home_dir()
    ia = prereg["immutable_anchors"]
    _require(_sha256_file_nofollow(home / ia["s188_prereg_rel"]) == ia["s188_prereg_sha256"], "S188_PREREG_SHA", "mismatch")
    _require(_sha256_file_nofollow(home / ia["s188_verdict_rel"]) == ia["s188_verdict_sha256"], "S188_VERDICT_SHA", "mismatch")

    q_dir = home / ia["qwen25_1p5b_dense_rel"]
    qs_dir = home / ia["qwen25_1p5b_siliquant_rel"]
    g_dir = home / ia["gemma4_e2b_it_rel"]
    _require(_sha256_file_nofollow(_resolve_hf_blob_regular(q_dir / "config.json")) == ia["qwen25_1p5b_config_sha256"], "QWEN_CFG_SHA", "mismatch")
    _require(_sha256_file_nofollow(qs_dir / "config.json") == ia["qwen25_1p5b_siliquant_config_sha256"], "QWEN_SQ_CFG_SHA", "mismatch")
    _require(_sha256_file_nofollow(qs_dir / "siliquant_verification_receipt.json") == ia["qwen25_1p5b_siliquant_receipt_sha256"], "QWEN_SQ_RCPT_SHA", "mismatch")
    _require(_sha256_file_nofollow(_resolve_hf_blob_regular(g_dir / "config.json")) == ia["gemma4_e2b_it_config_sha256"], "GEMMA_CFG_SHA", "mismatch")

    q_sz, q_hsha = _read_safetensors_header_info(q_dir / "model.safetensors")
    _require(q_sz == int(ia["qwen25_1p5b_safetensors_bytes"]) and q_hsha == ia["qwen25_1p5b_safetensors_header_sha256"], "QWEN_ST_HDR", "mismatch")
    g_sz, g_hsha = _read_safetensors_header_info(g_dir / "model.safetensors")
    _require(g_sz == int(ia["gemma4_e2b_it_safetensors_bytes"]) and g_hsha == ia["gemma4_e2b_it_safetensors_header_sha256"], "GEMMA_ST_HDR", "mismatch")
    if verify_large_blobs:
        _require(_sha256_file_nofollow(qs_dir / "model.safetensors") == ia["qwen25_1p5b_siliquant_safetensors_sha256"], "QWEN_SQ_ST_SHA", "mismatch")

    _verify_dataset_anchors_pure_cpu(prereg)
    return prereg, prereg_sha


def _verify_dataset_anchors_pure_cpu(prereg: dict[str, Any]) -> dict[str, Path]:
    hub_dir = Path(os.environ.get("HF_HOME", str(_home_dir() / ".cache" / "huggingface"))) / "hub"
    wt2_val = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"))
    wt2_tst = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"))
    gsm_trn = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/train-*.parquet"))
    gsm_tst = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/test-*.parquet"))
    _require(bool(wt2_val and wt2_tst and gsm_trn and gsm_tst), "DATASETS_MISSING", "Parquet files missing")
    da = prereg["dataset_anchors"]
    p_wv = _resolve_hf_blob_regular(wt2_val[0])
    p_wt = _resolve_hf_blob_regular(wt2_tst[0])
    p_gt = _resolve_hf_blob_regular(gsm_trn[0])
    p_gs = _resolve_hf_blob_regular(gsm_tst[0])
    _require(_sha256_file_nofollow(p_wv) == da["wt2_val_sha256"], "WT2_VAL_SHA", "mismatch")
    _require(_sha256_file_nofollow(p_wt) == da["wt2_test_sha256"], "WT2_TEST_SHA", "mismatch")
    _require(_sha256_file_nofollow(p_gt) == da["gsm8k_train_sha256"], "GSM_TRN_SHA", "mismatch")
    _require(_sha256_file_nofollow(p_gs) == da["gsm8k_test_sha256"], "GSM_TST_SHA", "mismatch")
    return {"wt2_val": p_wv, "wt2_test": p_wt, "gsm_train": p_gt, "gsm_test": p_gs}


def _enforce_heavy_resource_guard() -> None:
    _require(
        os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1",
        "UNPROTECTED_HEAVY_RUN",
        "Heavy PyTorch/GPU phases MUST run under host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle",
    )


class NvmlEnergyMonitor:
    """100 Hz NVML INA3221 rail trapezoidal energy + thermal/clock sampler (`libnvidia-ml.so.1`)."""

    def __init__(self, gpu_index: int = 0, interval_s: float = 0.01) -> None:
        self.gpu_index = int(gpu_index)
        self.interval_s = float(interval_s)
        self._lib: Any = None
        self._dev: Any = None
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._samples: list[tuple[float, float, int, int]] = []
        self._t0 = 0.0
        self._t1 = 0.0
        self.nvml_ok = False
        self.err_msg = ""

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
            if lib.nvmlInit_v2() != 0:
                self.err_msg = "nvmlInit_v2 failed"
                return self
            dev = ctypes.c_void_p()
            if lib.nvmlDeviceGetHandleByIndex_v2(self.gpu_index, ctypes.byref(dev)) != 0:
                lib.nvmlShutdown()
                self.err_msg = "nvmlDeviceGetHandleByIndex_v2 failed"
                return self
            self._lib = lib
            self._dev = dev
            self.nvml_ok = True
            self._t0 = time.perf_counter()
            self._sample_once()
            self._stop.clear()
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()
        except Exception as exc:
            self.nvml_ok = False
            self.err_msg = str(exc)
        return self

    def _sample_once(self) -> None:
        if not self.nvml_ok:
            return
        mw = ctypes.c_uint(0)
        temp = ctypes.c_uint(0)
        clk = ctypes.c_uint(0)
        rc_p = self._lib.nvmlDeviceGetPowerUsage(self._dev, ctypes.byref(mw))
        rc_t = self._lib.nvmlDeviceGetTemperature(self._dev, 0, ctypes.byref(temp))
        rc_c = self._lib.nvmlDeviceGetClockInfo(self._dev, 1, ctypes.byref(clk))
        if rc_p == 0:
            self._samples.append((
                time.perf_counter(),
                float(mw.value) / 1000.0,
                int(temp.value) if rc_t == 0 else 0,
                int(clk.value) if rc_c == 0 else 0,
            ))

    def _loop(self) -> None:
        while not self._stop.wait(self.interval_s):
            self._sample_once()

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self.nvml_ok:
            self._stop.set()
            if self._thread is not None:
                self._thread.join(timeout=1.0)
            self._sample_once()
            self._t1 = time.perf_counter()
            try:
                self._lib.nvmlShutdown()
            except Exception:
                pass

    def summary(self, total_tokens: int) -> dict[str, Any]:
        wall_s = max(self._t1 - self._t0, 1e-6)
        _require(self.nvml_ok and len(self._samples) >= 2, "NVML_UNAVAILABLE", f"NVML failed: {self.err_msg}")
        tot_j = 0.0
        for i in range(1, len(self._samples)):
            t_prev, p_prev, _, _ = self._samples[i - 1]
            t_cur, p_cur, _, _ = self._samples[i]
            tot_j += 0.5 * (p_prev + p_cur) * max(0.0, t_cur - t_prev)
        powers = [s[1] for s in self._samples]
        temps = [s[2] for s in self._samples if s[2] > 0]
        avg_w = tot_j / wall_s
        tok_f = float(max(total_tokens, 1))
        return {
            "nvml_ok": True,
            "nvml_samples": len(self._samples),
            "nvml_hz": round(float(len(self._samples)) / wall_s, 3),
            "wall_s": round(wall_s, 4),
            "total_tokens": int(total_tokens),
            "nvml_avg_power_w": round(avg_w, 4),
            "nvml_peak_power_w": round(max(powers), 4),
            "energy_j_per_tok": round(tot_j / tok_f, 8),
            "energy_tok_per_j": round(tok_f / max(tot_j, 1e-12), 4),
            "energy_wh_run": round(tot_j / 3600.0, 6),
            "peak_temp_c": max(temps) if temps else 0,
            "energy_power_status": ENERGY_STATUS,
            "disclaimer": ENERGY_DISCLAIMER,
        }


# =============================================================================
# 2. Pure-Stdlib Exact Foundations, Disjoint Dataset Builders & BOS Guard
# =============================================================================


def verify_exact_foundations_q() -> dict[str, Any]:
    """Verify A_16 codewords, exact theta ball bounds, and exact Fraction orthogonality of Block-H4 & Sloane Had.16.3."""
    codewords = build_c16_codewords_py()
    _require(len(codewords) == 2048, "C16_LEN", f"got {len(codewords)}")
    w4 = sum(1 for c in codewords if sum(c) == 4)
    _require(w4 == 140, "C16_W4", f"got {w4}")
    for c in codewords:
        _require(check_a16_syndrome_py(c), "C16_SYN", "codeword failed syndrome")

    had16 = [[Fraction(1 if ch == "+" else -1, 4) for ch in r] for r in HAD_16_3_STR]
    bh4 = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    h4 = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    for b in range(4):
        for r in range(4):
            for c in range(4):
                bh4[b * 4 + r][b * 4 + c] = Fraction(h4[r][c], 2)
    for name, mat in (("block_h4", bh4), ("sloane_had16_3", had16)):
        for i in range(16):
            for j in range(16):
                dot = sum(mat[i][k] * mat[j][k] for k in range(16))
                _require(dot == (Fraction(1) if i == j else Fraction(0)), "ROT16_ORTHO_Q", f"{name} ({i},{j})={dot}")

    return {
        "c16_codewords": len(codewords),
        "c16_weight4": w4,
        "a16_b48_ball_bound": 117,
        "rot16_ortho_q_verified": ["block_h4", "sloane_had16_3"],
    }


def check_a16_syndrome_py(y16: Sequence[int]) -> bool:
    _require(len(y16) == 16, "Y16_LEN", "must have length 16")
    bits = [int(v) & 1 for v in y16]
    p0 = sum(bits) & 1
    s0 = sum(bits[1::2]) & 1
    s1 = (sum(bits[2::4]) + sum(bits[3::4])) & 1
    s2 = (sum(bits[4:8]) + sum(bits[12:16])) & 1
    s3 = sum(bits[8:16]) & 1
    return (p0 | s0 | s1 | s2 | s3) == 0


def build_c16_codewords_py() -> list[tuple[int, ...]]:
    parity_cols = [0] + list(range(1, 16))
    info_pos = [j for j in range(16) if j not in (0, 1, 2, 4, 8)]
    _require(len(info_pos) == 11 and len(parity_cols) == 16, "C16_POS", "bad positions")
    words: list[tuple[int, ...]] = []
    for mask in range(1 << 11):
        vec = [0] * 16
        for bi, pos in enumerate(info_pos):
            vec[pos] = (mask >> bi) & 1
        vec[1] = (sum(vec[3::2])) & 1
        vec[2] = (vec[3] + sum(vec[6:8]) + sum(vec[10:12]) + sum(vec[14:16])) & 1
        vec[4] = (sum(vec[5:8]) + sum(vec[12:16])) & 1
        vec[8] = sum(vec[9:16]) & 1
        vec[0] = sum(vec[1:]) & 1
        words.append(tuple(vec))
    return words


def enforce_bos_prefix(ids: Sequence[int], bos_id: int = GEMMA4_BOS_ID) -> list[int]:
    out = [int(x) for x in ids]
    if not out or out[0] != int(bos_id):
        out = [int(bos_id)] + out
    return out


def verify_seq_bos(ids: Sequence[int], bos_id: int = GEMMA4_BOS_ID) -> None:
    if not ids or int(ids[0]) != int(bos_id):
        raise ValueError(f"BOS_MISSING: expected leading bos_token_id={bos_id}, got {ids[:2] if ids else []}")


def _eval_expr_trees(nums: tuple[int, ...], rng: random.Random) -> tuple[int, str] | None:
    def _ap(x: Fraction, op: str, y: Fraction) -> Fraction | None:
        if op == "+":
            return x + y
        if op == "-":
            return x - y
        if op == "*":
            return x * y
        if y == 0:
            return None
        return x / y

    ops = ("+", "-", "*", "/")
    perm = list(nums)
    rng.shuffle(perm)
    a, b, c, d = [Fraction(x) for x in perm]
    for _ in range(24):
        op1, op2, op3 = rng.choice(ops), rng.choice(ops), rng.choice(ops)
        if rng.random() < 0.5:
            v1 = _ap(a, op1, b)
            v2 = _ap(c, op3, d)
            if v1 is None or v2 is None:
                continue
            v = _ap(v1, op2, v2)
            expr = f"({a} {op1} {b}) {op2} ({c} {op3} {d})"
        else:
            v1 = _ap(a, op1, b)
            if v1 is None:
                continue
            v2 = _ap(v1, op2, c)
            if v2 is None:
                continue
            v = _ap(v2, op3, d)
            expr = f"(({a} {op1} {b}) {op2} {c}) {op3} {d}"
        if v is not None and v.denominator == 1 and 1 <= int(v.numerator) <= 500:
            return int(v.numerator), expr
    return None


def build_disjoint_countdown_splits(
    n_train: int,
    n_cal: int,
    n_eval: int,
    seed_train: int,
    seed_cal: int,
    seed_eval: int,
) -> dict[str, list[dict[str, Any]]]:
    used_global: set[tuple[int, ...]] = set()
    out: dict[str, list[dict[str, Any]]] = {}
    for name, target_n, seed in (
        ("train", n_train, seed_train),
        ("cal", n_cal, seed_cal),
        ("eval", n_eval, seed_eval),
    ):
        rng = random.Random(int(seed))
        items: list[dict[str, Any]] = []
        while len(items) < target_n:
            nums = (rng.randint(2, 13), rng.randint(2, 19), rng.randint(5, 25), rng.randint(10, 75))
            key = tuple(sorted(nums))
            if key in used_global:
                continue
            sol = _eval_expr_trees(nums, rng)
            if sol is None:
                continue
            tgt, expr = sol
            used_global.add(key)
            prompt = _COUNTDOWN_HEADER + f"Numbers: {list(nums)}, Target: {tgt} ->"
            completion = f" {expr} = {tgt}"
            items.append({"nums": list(nums), "target": int(tgt), "prompt": prompt, "completion": completion})
        out[name] = items
    return out


def parse_gsm8k_final_int(answer: str) -> int | None:
    if "####" not in answer:
        return None
    tail = answer.split("####")[-1].strip().replace(",", "")
    m = re.fullmatch(r"[-+]?\d+", tail)
    return int(m.group(0)) if m else None


def _norm_question(q: str) -> str:
    return re.sub(r"\s+", " ", q.strip().lower())


def select_disjoint_gsm8k_splits(
    train_rows: Sequence[dict[str, str]],
    test_rows: Sequence[dict[str, str]],
    *,
    n_train: int,
    n_cal: int,
    n_eval: int,
    seed: int,
) -> dict[str, list[dict[str, Any]]]:
    """Select strictly disjoint GSM8K train_es, cal, and held_out_eval splits."""
    all_test_norms = {_norm_question(r["question"]) for r in test_rows}
    rng = random.Random(int(seed))

    elig_train: list[dict[str, Any]] = []
    for idx, r in enumerate(train_rows):
        qn = _norm_question(r["question"])
        if qn in all_test_norms or len(r["question"]) > 360 or len(r["answer"]) > 520:
            continue
        ans_int = parse_gsm8k_final_int(r["answer"])
        if ans_int is None:
            continue
        cleaned = re.sub(r"<<[^>]*>>", "", r["answer"]).strip()
        elig_train.append({
            "row_index": idx,
            "question": r["question"].strip(),
            "prompt": _GSM_NLL_HEADER + f"Question: {r['question'].strip()}\nAnswer:",
            "direct_prompt": _GSM_DIRECT_HEADER + f"Question: {r['question'].strip()}\nFinal answer:",
            "completion": " " + cleaned,
            "final_int": int(ans_int),
            "q_norm": qn,
        })
    _require(len(elig_train) >= n_train + n_cal, "GSM_TRAIN_SHORT", f"elig={len(elig_train)}")
    chosen_tc = rng.sample(elig_train, n_train + n_cal)
    tr_items = chosen_tc[:n_train]
    cal_items = chosen_tc[n_train:]

    elig_eval: list[dict[str, Any]] = []
    tr_cal_norms = {it["q_norm"] for it in chosen_tc}
    for idx, r in enumerate(test_rows):
        qn = _norm_question(r["question"])
        if qn in tr_cal_norms or len(r["question"]) > 360 or len(r["answer"]) > 520:
            continue
        ans_int = parse_gsm8k_final_int(r["answer"])
        if ans_int is None:
            continue
        cleaned = re.sub(r"<<[^>]*>>", "", r["answer"]).strip()
        elig_eval.append({
            "row_index": idx,
            "question": r["question"].strip(),
            "prompt": _GSM_NLL_HEADER + f"Question: {r['question'].strip()}\nAnswer:",
            "direct_prompt": _GSM_DIRECT_HEADER + f"Question: {r['question'].strip()}\nFinal answer:",
            "completion": " " + cleaned,
            "final_int": int(ans_int),
            "q_norm": qn,
        })
    _require(len(elig_eval) >= n_eval, "GSM_EVAL_SHORT", f"elig={len(elig_eval)}")
    ev_items = rng.sample(elig_eval, n_eval)

    s_tr = {x["q_norm"] for x in tr_items}
    s_ca = {x["q_norm"] for x in cal_items}
    s_ev = {x["q_norm"] for x in ev_items}
    _require(not (s_tr & s_ca) and not (s_tr & s_ev) and not (s_ca & s_ev), "GSM_LEAK", "split overlap")
    _require(not (s_tr & all_test_norms) and not (s_ca & all_test_norms), "GSM_TEST_LEAK", "train/cal leaked test")
    return {"train": tr_items, "cal": cal_items, "eval": ev_items}


def verify_countdown_completion(raw_text: str, nums: Sequence[int], target: int) -> bool:
    line = raw_text.strip().splitlines()[0] if raw_text.strip() else ""
    expr_txt = line.split("=")[0].strip()
    if not expr_txt or len(expr_txt) > 96:
        return False
    try:
        tree = ast.parse(expr_txt, mode="eval")
    except SyntaxError:
        return False
    used: list[int] = []

    def _ev(node: ast.AST) -> Fraction | None:
        if isinstance(node, ast.Expression):
            return _ev(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            used.append(int(node.value))
            return Fraction(int(node.value))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            val = _ev(node.operand)
            if val is None:
                return None
            return val if isinstance(node.op, ast.UAdd) else -val
        if isinstance(node, ast.BinOp):
            lv = _ev(node.left)
            rv = _ev(node.right)
            if lv is None or rv is None:
                return None
            if isinstance(node.op, ast.Add):
                return lv + rv
            if isinstance(node.op, ast.Sub):
                return lv - rv
            if isinstance(node.op, ast.Mult):
                return lv * rv
            if isinstance(node.op, ast.Div):
                return None if rv == 0 else lv / rv
        return None

    res = _ev(tree)
    if res is None or res != Fraction(int(target)) or not used:
        return False
    pool = list(nums)
    for u in used:
        if u not in pool:
            return False
        pool.remove(u)
    return True


def parse_direct_numeric_answer(raw_text: str) -> Fraction | None:
    txt = raw_text.strip().replace(",", "")
    if "####" in txt:
        txt = txt.split("####")[-1].strip()
    matches = re.findall(r"[-+]?\d+(?:\.\d+)?(?:/\d+)?", txt)
    if not matches:
        return None
    try:
        return Fraction(matches[-1])
    except (ValueError, ZeroDivisionError):
        return None


def paired_sign_flip_p_and_ci(
    treat_vals: Sequence[float],
    ctrl_vals: Sequence[float],
    *,
    n_perm: int = 10000,
    seed: int = 19099,
) -> dict[str, Any]:
    """One-sided paired sign-flip permutation p-value (H1: treat < ctrl) and 95% bootstrap CI of (treat - ctrl)."""
    _require(len(treat_vals) == len(ctrl_vals) and len(treat_vals) >= 4, "PERM_LEN", "need >= 4 paired items")
    diffs = [float(a) - float(b) for a, b in zip(treat_vals, ctrl_vals)]
    n = len(diffs)
    obs_mean = sum(diffs) / float(n)
    rng = random.Random(int(seed))
    le_cnt = 0
    for _ in range(n_perm):
        s = 0.0
        for d in diffs:
            s += d if rng.random() >= 0.5 else -d
        if (s / float(n)) <= obs_mean + 1e-15:
            le_cnt += 1
    p_one = float(1 + le_cnt) / float(n_perm + 1)

    boot_means: list[float] = []
    for _ in range(2000):
        bs = 0.0
        for _k in range(n):
            bs += diffs[rng.randrange(n)]
        boot_means.append(bs / float(n))
    boot_means.sort()
    ci_lo = boot_means[int(0.025 * len(boot_means))]
    ci_hi = boot_means[int(0.975 * len(boot_means))]
    return {
        "n_items": n,
        "mean_delta": obs_mean,
        "p_one_sided_less": p_one,
        "ci95_lo": ci_lo,
        "ci95_hi": ci_hi,
    }


def _verify_split_bytes_disjoint(
    splits: dict[str, list[list[int]]],
    expected_lens: dict[str, int],
    *,
    require_equal_len_pairs: Sequence[tuple[str, str]] = (),
    fixed_seq_len: int | None = None,
) -> None:
    """Enforce exact PREREG counts, optional equal-len pairing, and 0 cross-split sequence overlap."""
    for name, exp_n in expected_lens.items():
        _require(name in splits, "SPLIT_MISSING", name)
        _require(len(splits[name]) == exp_n, "SPLIT_LEN", f"{name}: {len(splits[name])} != {exp_n}")
        if fixed_seq_len is not None:
            for seq in splits[name]:
                _require(len(seq) == fixed_seq_len, "SEQ_LEN_MISMATCH", f"{name}: {len(seq)} != {fixed_seq_len}")
    for a, b in require_equal_len_pairs:
        _require(len(splits[a]) == len(splits[b]), "EQUAL_LEN_SPLIT_FAIL", f"{a} ({len(splits[a])}) != {b} ({len(splits[b])})")

    seen_global: dict[tuple[int, ...], str] = {}
    for name, seqs in splits.items():
        for seq in seqs:
            key = tuple(int(t) for t in seq)
            prev = seen_global.get(key)
            _require(prev is None or prev == name, "CROSS_SPLIT_OVERLAP", f"overlap between {prev} and {name}")
            seen_global[key] = name


# =============================================================================
# 3. Gram-Diffusion Cells (S188) & Vectorized A_16 Error-Feedback Quantization
# =============================================================================


def _canonicalize_evec_sign_np(v: Any) -> Any:
    import numpy as np

    s3 = float(np.sum(v.astype(np.float64) ** 3))
    if abs(s3) > 1e-12:
        return v if s3 >= 0.0 else -v
    idx_max = int(np.argmax(np.abs(v)))
    return v if v[idx_max] >= 0.0 else -v


def _pca_bisect_16_np(coords: Any) -> list[Any]:
    import numpy as np

    n = int(coords.shape[0])
    _require(n % 16 == 0, "CELL_DIV16", f"n={n} not divisible by 16")
    cells: list[Any] = []

    def _rec(idx: Any) -> None:
        m_blk = len(idx) // 16
        if m_blk == 1:
            cells.append(idx)
            return
        c = coords[idx] - coords[idx].mean(axis=0, keepdims=True)
        cov = c.T @ c
        _, vecs = np.linalg.eigh(cov)
        v_max = vecs[:, -1]
        proj = c @ v_max
        if float(np.sum(proj ** 3)) < 0.0:
            proj = -proj
        order = np.argsort(proj, kind="mergesort")
        n_left = (m_blk // 2) * 16
        _rec(idx[order[:n_left]])
        _rec(idx[order[n_left:]])

    _rec(np.arange(n, dtype=np.int32))
    return cells


def compute_gram_cells16(W_in: Any, *, k_nn: int = KNN_K) -> list[Any]:
    """Compute S188 permutation-invariant 16-column Gram-diffusion Voronoi cells (torch or numpy input)."""
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    from scipy.sparse.linalg import eigsh

    is_torch = hasattr(W_in, "detach") and hasattr(W_in, "device")
    if is_torch:
        import torch

        with torch.no_grad():
            Wf = W_in.detach().float()
            _, n = Wf.shape
            k_eff = min(k_nn, max(2, n - 2))
            cn = torch.linalg.norm(Wf, dim=0)
            Wn = Wf / cn.clamp_min(1e-12).unsqueeze(0)
            cols_t = torch.empty((n, k_eff), device=Wf.device, dtype=torch.int32)
            vals_t = torch.empty((n, k_eff), device=Wf.device, dtype=torch.float32)
            for i0 in range(0, n, MATMUL_BLK):
                i1 = min(n, i0 + MATMUL_BLK)
                sim = Wn[:, i0:i1].T @ Wn
                r_loc = torch.arange(i1 - i0, device=Wf.device)
                sim[r_loc, i0 + r_loc] = -2.0
                top_v, top_i = torch.topk(sim, k=k_eff, dim=1, largest=True, sorted=False)
                cols_t[i0:i1] = top_i.to(torch.int32)
                vals_t[i0:i1] = top_v
                del sim
            cols = cols_t.cpu().numpy()
            vals = vals_t.cpu().numpy()
            col_norms = cn.cpu().numpy().astype(np.float64)
            Wn_cpu = Wn.cpu().numpy() if n > 0 else None
            del Wf, Wn, cols_t, vals_t, cn
    else:
        W_np = np.asarray(W_in, dtype=np.float32)
        _, n = W_np.shape
        k_eff = min(k_nn, max(2, n - 2))
        col_norms = np.linalg.norm(W_np, axis=0).astype(np.float64)
        Wn_cpu = W_np / np.maximum(col_norms, 1e-12).astype(np.float32)
        cols = np.empty((n, k_eff), dtype=np.int32)
        vals = np.empty((n, k_eff), dtype=np.float32)
        for i0 in range(0, n, MATMUL_BLK):
            i1 = min(n, i0 + MATMUL_BLK)
            sim = Wn_cpu[:, i0:i1].T @ Wn_cpu
            r_loc = np.arange(i1 - i0)
            sim[r_loc, i0 + r_loc] = -2.0
            idx = np.argpartition(sim, -k_eff, axis=1)[:, -k_eff:]
            cols[i0:i1] = idx
            vals[i0:i1] = np.take_along_axis(sim, idx, axis=1)
            del sim

    rows = np.repeat(np.arange(n, dtype=np.int32), k_eff)
    dist = np.maximum(0.0, 1.0 - vals.ravel().astype(np.float64))
    sigma = max(float(np.median(dist)), 1e-4)
    w_edge = np.exp(-dist / sigma).astype(np.float64)
    A = csr_matrix((w_edge, (rows, cols.ravel())), shape=(n, n))
    A = 0.5 * (A + A.T)
    del rows, cols, vals, dist, w_edge

    n_comp, comp_labels = connected_components(A, directed=False)
    if n_comp > 1 and Wn_cpu is not None:
        counts = np.bincount(comp_labels)
        main_c = int(np.argmax(counts))
        main_idx = np.nonzero(comp_labels == main_c)[0]
        extra_r: list[int] = []
        extra_c: list[int] = []
        extra_v: list[float] = []
        bridge_w = max(float(A.data.min()) * 0.1, 1e-6) if A.nnz > 0 else 1e-6
        for cid in range(n_comp):
            if cid == main_c:
                continue
            sub_idx = np.nonzero(comp_labels == cid)[0]
            sim_b = Wn_cpu[:, sub_idx].T @ Wn_cpu[:, main_idx]
            flat_pos = int(np.argmax(sim_b))
            su = int(sub_idx[flat_pos // len(main_idx)])
            mv = int(main_idx[flat_pos % len(main_idx)])
            extra_r.extend([su, mv])
            extra_c.extend([mv, su])
            extra_v.extend([bridge_w, bridge_w])
        A = A + csr_matrix((np.array(extra_v, dtype=np.float64), (extra_r, extra_c)), shape=(n, n))
    del Wn_cpu

    d = np.asarray(A.sum(axis=1)).ravel().astype(np.float64)
    d_inv_sqrt = 1.0 / np.sqrt(np.maximum(d, 1e-12))
    Dinv = csr_matrix((d_inv_sqrt, (np.arange(n), np.arange(n))), shape=(n, n))
    M_sym = Dinv @ A @ Dinv
    del A, Dinv

    cn_std = float(np.std(col_norms))
    d_std = float(np.std(d))
    if cn_std > 1e-12 or d_std > 1e-12:
        v0 = (
            (col_norms - np.mean(col_norms)) / max(cn_std, 1e-12)
            + 0.5 * (d - np.mean(d)) / max(d_std, 1e-12)
        ).astype(np.float64)
        v0_norm = float(np.linalg.norm(v0))
        v0 = (v0 / v0_norm) if v0_norm > 1e-8 else np.random.default_rng(188).standard_normal(n).astype(np.float64)
    else:
        v0 = np.random.default_rng(188).standard_normal(n).astype(np.float64)

    evals, evecs = eigsh(M_sym, k=min(3, n - 2), which="LA", tol=1e-4, v0=v0)
    del M_sym
    order = np.argsort(-evals)
    evecs = evecs[:, order]
    psi1 = _canonicalize_evec_sign_np(evecs[:, 1] * d_inv_sqrt)
    psi2 = _canonicalize_evec_sign_np(evecs[:, 2] * d_inv_sqrt)
    p1 = (psi1 - np.mean(psi1)) / max(float(np.std(psi1)), 1e-12)
    p2 = (psi2 - np.mean(psi2)) / max(float(np.std(psi2)), 1e-12)
    return _pca_bisect_16_np(np.column_stack([p1, p2]))


def _build_rot16_torch(name: str, device: Any) -> Any:
    import numpy as np
    import torch

    if name == "bh4":
        h4 = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float32) * 0.5
        mat = np.zeros((16, 16), dtype=np.float32)
        for b in range(4):
            mat[b * 4 : (b + 1) * 4, b * 4 : (b + 1) * 4] = h4
        return torch.from_numpy(mat).to(device=device)
    if name == "had163":
        arr = np.array([[1.0 if ch == "+" else -1.0 for ch in r] for r in HAD_16_3_STR], dtype=np.float32) * 0.25
        return torch.from_numpy(arr).to(device=device)
    raise S190Error("BAD_ROT16", f"unknown rot16={name!r}")


def _build_a16_parity_mat(device: Any) -> Any:
    """Build [16, 5] binary parity-check matrix for Extended Hamming [16, 11, 4]."""
    import torch

    h = torch.zeros((16, 5), device=device, dtype=torch.float32)
    for j in range(16):
        h[j, 0] = 1.0
        h[j, 1] = float(j & 1)
        h[j, 2] = float((j >> 1) & 1)
        h[j, 3] = float((j >> 2) & 1)
        h[j, 4] = float((j >> 3) & 1)
    return h


def _a16_wagner_torch(u16: Any, jg: Any | None = None, h_par: Any | None = None) -> Any:
    """Vectorized Extended Hamming [16, 11, 4] closest-point decoder on PyTorch tensor [M, 16]."""
    import torch

    if jg is None:
        jg = torch.arange(16, device=u16.device, dtype=torch.long).unsqueeze(0)
    if h_par is None:
        h_par = _build_a16_parity_mat(u16.device)
    n = torch.round(u16)
    d = u16 - n
    alt = n + torch.where(d >= 0.0, 1.0, -1.0)
    fc = 1.0 - 2.0 * d.abs()
    bits_i = n.to(torch.int32) & 1
    par = (bits_i.float() @ h_par).to(torch.int32) & 1
    p0 = par[:, 0]
    syn = par[:, 1] | (par[:, 2] << 1) | (par[:, 3] << 2) | (par[:, 4] << 3)
    syn_l = syn.to(torch.long).unsqueeze(1)
    out = torch.where((p0 == 1).unsqueeze(1) & (jg == syn_l), alt, n)
    pg = jg ^ syn_l
    pc = fc + fc.gather(1, pg)
    bj = pc.argmin(dim=1, keepdim=True)
    bp = bj ^ syn_l
    ev_mask = ((p0 == 0) & (syn != 0)).unsqueeze(1) & ((jg == bj) | (jg == bp))
    return torch.where(ev_mask, alt, out)


def _check_a16_syndrome_torch(y: Any) -> int:
    import torch

    ri = torch.round(y).to(torch.int32)
    non_int = (torch.abs(y - ri.float()) > 1e-4).any(dim=1)
    b = ri & 1
    p0 = b.sum(dim=1) & 1
    s0 = b[:, 1::2].sum(dim=1) & 1
    s1 = (b[:, 2::4].sum(dim=1) + b[:, 3::4].sum(dim=1)) & 1
    s2 = (b[:, 4:8].sum(dim=1) + b[:, 12:16].sum(dim=1)) & 1
    s3 = b[:, 8:16].sum(dim=1) & 1
    return int((non_int | ((p0 | s0 | s1 | s2 | s3) != 0)).sum().item())


def _quantize_a16_block16_torch(
    w_blk: Any,
    rot16: Any,
    *,
    rot16_t: Any | None = None,
    h_tilde: Any | None = None,
    h_diag: Any | None = None,
    jg: Any | None = None,
    h_par: Any | None = None,
    row_idx: Any | None = None,
    mults: Any | None = None,
    idx_grid: Any | None = None,
    m_bound: int = 117,
    refine_sweeps: int = 2,
    check_integrity: bool = True,
) -> tuple[Any, Any, int, int]:
    """Quantize [M, 16] block in A_16 (4.0 bpw FP16 scale) with batched scale search and Gram coordinate refinement."""
    import torch

    if rot16_t is None:
        rot16_t = rot16.T.contiguous()
    if jg is None:
        jg = torch.arange(16, device=w_blk.device, dtype=torch.long).unsqueeze(0)
    if h_par is None:
        h_par = _build_a16_parity_mat(w_blk.device)
    m_rows = int(w_blk.shape[0])
    if row_idx is None:
        row_idx = torch.arange(m_rows, device=w_blk.device, dtype=torch.long)
    if mults is None:
        mults = torch.tensor([0.90, 0.98, 1.06, 1.16, 1.32, 1.65], device=w_blk.device, dtype=torch.float32)
    k_sc = int(mults.shape[0])
    if idx_grid is None:
        idx_grid = torch.arange(k_sc, device=w_blk.device, dtype=torch.long).unsqueeze(1)

    xr = w_blk @ rot16_t
    r_m = math.sqrt(float(m_bound))
    s0 = (torch.linalg.norm(xr, dim=1) / r_m).clamp_min(1e-12)
    scales = s0.unsqueeze(0) * mults.unsqueeze(1)
    xr_rep = xr.unsqueeze(0).expand(k_sc, m_rows, 16).reshape(k_sc * m_rows, 16)
    sc_rep = scales.reshape(k_sc * m_rows, 1)
    y_cand = _a16_wagner_torch(xr_rep / sc_rep, jg=jg, h_par=h_par).reshape(k_sc, m_rows, 16)
    ok = (y_cand * y_cand).sum(dim=2) <= float(m_bound) + 1e-5
    best_i = torch.where(ok, idx_grid, k_sc - 1).min(dim=0).values
    yf = y_cand[best_i, row_idx]
    hi = scales[best_i, row_idx]

    if check_integrity:
        oob_rem = (yf * yf).sum(dim=1) > float(m_bound) + 1e-5
        while bool(oob_rem.any().item()):
            hi = torch.where(oob_rem, hi * 1.25, hi)
            yf = torch.where(oob_rem.unsqueeze(1), _a16_wagner_torch(xr / hi.unsqueeze(1), jg=jg, h_par=h_par), yf)
            oob_rem = (yf * yf).sum(dim=1) > float(m_bound) + 1e-5

    yy = (yf * yf).sum(dim=1)
    s_opt = torch.where(yy > 0, (xr * yf).sum(dim=1) / yy.clamp_min(1e-12), hi)
    s_fp16 = s_opt.clamp_min(1e-30).to(torch.float16).float()

    if h_tilde is not None and refine_sweeps > 0:
        if h_diag is None:
            h_diag = torch.diag(h_tilde).clamp_min(1e-12).unsqueeze(0)
        y_sq = (yf * yf).sum(dim=1, keepdim=True)
        x_sc = xr / s_fp16.unsqueeze(1).clamp_min(1e-30)
        g_all = (x_sc - yf) @ h_tilde
        for _sw in range(refine_sweeps):
            d_pos = 4.0 * h_diag - 4.0 * g_all
            d_neg = 4.0 * h_diag + 4.0 * g_all
            d_pos = torch.where(y_sq + 4.0 * yf + 4.0 <= float(m_bound) + 1e-5, d_pos, 1e30)
            d_neg = torch.where(y_sq - 4.0 * yf + 4.0 <= float(m_bound) + 1e-5, d_neg, 1e30)
            use_pos = d_pos <= d_neg
            best_val, best_k = torch.where(use_pos, d_pos, d_neg).min(dim=1)
            step = torch.where(
                best_val < -1e-9,
                torch.where(use_pos[row_idx, best_k], 2.0, -2.0),
                0.0,
            )
            yk = yf[row_idx, best_k]
            yf[row_idx, best_k] = yk + step
            y_sq = y_sq + (2.0 * step * yk + step * step).unsqueeze(1)
            g_all = g_all - step.unsqueeze(1) * h_tilde[best_k]
        yh = yf @ h_tilde
        denom_h = (yh * yf).sum(dim=1)
        num_h = (yh * xr).sum(dim=1)
        s_h = torch.where(denom_h > 1e-18, num_h / denom_h.clamp_min(1e-18), s_fp16)
        s_fp16 = torch.where(s_h > 1e-30, s_h, s_fp16).clamp_min(1e-30).to(torch.float16).float()

    if check_integrity:
        syn_err = _check_a16_syndrome_torch(yf)
        oob_cnt = int(((yf * yf).sum(dim=1) > float(m_bound) + 1e-5).sum().item())
    else:
        syn_err = 0
        oob_cnt = 0
    w_hat = (yf * s_fp16.unsqueeze(1)) @ rot16
    return w_hat, yf, syn_err, oob_cnt


def quantize_matrix_a16_scheme(
    W_bf16: Any,
    scheme_name: str,
    *,
    gram_cells: list[Any],
    rand_cells: list[Any],
    h_cal: Any,
    h_eval: Any,
    rot_bh4: Any,
    rot_had163: Any,
    gptq_damp_rel: float = 0.01,
    refine_sweeps: int = 2,
    sig_val: float | None = None,
    jg: Any | None = None,
    h_par: Any | None = None,
    mults: Any | None = None,
    idx_grid: Any | None = None,
    rot_bh4_t: Any | None = None,
    rot_had163_t: Any | None = None,
) -> dict[str, Any]:
    """Quantize [m, n] matrix at exact 4.0 bpw A_16 under one of the 4 preregistered schemes."""
    import numpy as np
    import torch

    with torch.no_grad():
        Wf = W_bf16.detach().float()
        m_rows, n_cols = int(Wf.shape[0]), int(Wf.shape[1])
        n_groups = n_cols // 16
        if jg is None:
            jg = torch.arange(16, device=Wf.device, dtype=torch.long).unsqueeze(0)
        if h_par is None:
            h_par = _build_a16_parity_mat(Wf.device)
        if mults is None:
            mults = torch.tensor([0.90, 0.98, 1.06, 1.16, 1.32, 1.65], device=Wf.device, dtype=torch.float32)
        if idx_grid is None:
            idx_grid = torch.arange(len(mults), device=Wf.device, dtype=torch.long).unsqueeze(1)
        if rot_bh4_t is None:
            rot_bh4_t = rot_bh4.T.contiguous()
        if rot_had163_t is None:
            rot_had163_t = rot_had163.T.contiguous()

        if scheme_name in ("Control_A_Contig_BH4", "Control_A_Contig_Had163"):
            rot = rot_bh4 if scheme_name == "Control_A_Contig_BH4" else rot_had163
            rot_t = rot_bh4_t if scheme_name == "Control_A_Contig_BH4" else rot_had163_t
            wb_all = Wf.reshape(m_rows * n_groups, 16)
            n_tot_blk = int(wb_all.shape[0])
            chunk_blk = 65536
            wq_chunks: list[Any] = []
            syn_tot = 0
            oob_tot = 0
            row_chk = torch.arange(min(chunk_blk, n_tot_blk), device=Wf.device, dtype=torch.long)
            for b0 in range(0, n_tot_blk, chunk_blk):
                b1 = min(n_tot_blk, b0 + chunk_blk)
                wq_c, _yf_c, se_c, oe_c = _quantize_a16_block16_torch(
                    wb_all[b0:b1],
                    rot,
                    rot16_t=rot_t,
                    h_tilde=None,
                    jg=jg,
                    h_par=h_par,
                    row_idx=row_chk[: b1 - b0],
                    mults=mults,
                    idx_grid=idx_grid,
                    refine_sweeps=0,
                    check_integrity=True,
                )
                wq_chunks.append(wq_c)
                syn_tot += int(se_c)
                oob_tot += int(oe_c)
                del _yf_c
            w_hat = torch.cat(wq_chunks, dim=0).reshape(m_rows, n_cols)
            del wq_chunks, wb_all, row_chk
        else:
            _require(scheme_name in ("Control_B_Random_Block_EF", "Treatment_C_Gram_Cellular_EF"), "BAD_SCHEME", scheme_name)
            cells = rand_cells if scheme_name == "Control_B_Random_Block_EF" else gram_cells
            diag_h = torch.diag(h_cal)
            cells_t = torch.as_tensor(np.stack(cells), device=Wf.device, dtype=torch.long)
            cell_scores = diag_h[cells_t].mean(dim=1)
            c_order = torch.argsort(cell_scores, descending=True).cpu().tolist()
            perm_np = np.concatenate([cells[i] for i in c_order]).astype(np.int64)
            perm_t = torch.from_numpy(perm_np).to(device=Wf.device, dtype=torch.long)
            inv_perm = torch.empty_like(perm_t)
            inv_perm[perm_t] = torch.arange(n_cols, device=Wf.device, dtype=torch.long)

            w_cur = Wf.index_select(1, perm_t).clone()
            blocks_idx = perm_t.view(n_groups, 16)
            h_diags = h_cal[blocks_idx.unsqueeze(2), blocks_idx.unsqueeze(1)]
            h_tilde_all = torch.matmul(torch.matmul(rot_had163.unsqueeze(0), h_diags), rot_had163_t.unsqueeze(0)).contiguous()
            h_diag_all = h_tilde_all.diagonal(dim1=1, dim2=2).clamp_min(1e-12).unsqueeze(1)
            del h_diags, blocks_idx

            rev_perm = perm_t.flip(0)
            h_reg = h_cal.index_select(0, rev_perm).index_select(1, rev_perm)
            mean_diag = float(h_reg.diagonal().mean().item())
            orig_diag = h_reg.diagonal().clone()
            eye_n = torch.eye(n_cols, device=Wf.device, dtype=torch.float32)
            l_chol = None
            for damp_mult in (gptq_damp_rel, 0.05, 0.15, 0.5):
                eye_d = max(damp_mult * mean_diag, 1e-8)
                h_reg.diagonal().copy_(orig_diag + eye_d)
                chol_f, info_f = torch.linalg.cholesky_ex(h_reg)
                if int(info_f.item()) == 0:
                    del h_reg, orig_diag
                    c_inv = torch.linalg.solve_triangular(chol_f, eye_n, upper=False)
                    del chol_f, eye_n
                    l_chol = torch.flip(c_inv.T, (0, 1)).contiguous()
                    del c_inv
                    break
                del chol_f
            _require(l_chol is not None, "GPTQ_CHOL_FAIL", f"Cholesky failed for {scheme_name}")

            l_diags = l_chol.view(n_groups, 16, n_groups, 16).diagonal(dim1=0, dim2=2).permute(2, 0, 1).contiguous()
            eye16 = torch.eye(16, device=Wf.device, dtype=torch.float32).unsqueeze(0).expand(n_groups, 16, 16)
            inv_l_t_all = torch.linalg.solve_triangular(l_diags.transpose(1, 2), eye16, upper=True)
            row_idx = torch.arange(m_rows, device=Wf.device, dtype=torch.long)
            del l_diags, eye16, rev_perm

            w_q_perm = torch.empty_like(w_cur)
            yf_all = torch.empty_like(w_cur)
            slab_groups = 32  # 512-col exact lazy GPTQ slab update
            for g0 in range(0, n_groups, slab_groups):
                g1 = min(n_groups, g0 + slab_groups)
                s0, s1 = g0 * 16, g1 * 16
                w_slab = w_cur[:, s0:s1].clone()
                err_slab = torch.empty((m_rows, s1 - s0), device=Wf.device, dtype=torch.float32)
                for g in range(g0, g1):
                    loc0, loc1 = (g - g0) * 16, (g - g0 + 1) * 16
                    c0, c1 = g * 16, (g + 1) * 16
                    w_blk = w_slab[:, loc0:loc1]
                    wq, yf_g, _se, _oe = _quantize_a16_block16_torch(
                        w_blk,
                        rot_had163,
                        rot16_t=rot_had163_t,
                        h_tilde=h_tilde_all[g],
                        h_diag=h_diag_all[g],
                        jg=jg,
                        h_par=h_par,
                        row_idx=row_idx,
                        mults=mults,
                        idx_grid=idx_grid,
                        refine_sweeps=refine_sweeps,
                        check_integrity=False,
                    )
                    w_q_perm[:, c0:c1] = wq
                    yf_all[:, c0:c1] = yf_g
                    tmp = (w_blk - wq) @ inv_l_t_all[g]
                    err_slab[:, loc0:loc1] = tmp
                    if loc1 < (s1 - s0):
                        w_slab[:, loc1:] -= tmp @ l_chol[c1:s1, c0:c1].T
                if s1 < n_cols:
                    w_cur[:, s1:] -= err_slab @ l_chol[s1:, s0:s1].T
                del w_slab, err_slab
            yf_flat = yf_all.reshape(-1, 16)
            syn_tot = _check_a16_syndrome_torch(yf_flat)
            oob_tot = int(((yf_flat * yf_flat).sum(dim=1) > 117.0 + 1e-5).sum().item())
            w_hat = w_q_perm.index_select(1, inv_perm)
            del w_cur, w_q_perm, yf_all, yf_flat, l_chol, perm_t, inv_perm, inv_l_t_all, h_tilde_all, h_diag_all, cells_t

        w_hat_bf16 = w_hat.to(torch.bfloat16)
        diff = Wf - w_hat_bf16.float()
        if sig_val is None:
            sig_val = float(((Wf @ h_eval) * Wf).sum().item())
        err_val = float(((diff @ h_eval) * diff).sum().item())
        sqnr_db = 10.0 * math.log10(max(sig_val, 1e-30) / max(err_val, 1e-30))
        _require(syn_tot == 0 and oob_tot == 0, "A16_INTEGRITY_FAIL", f"{scheme_name}: syn={syn_tot} oob={oob_tot}")
        return {
            "w_hat_bf16": w_hat_bf16,
            "output_sqnr_db": sqnr_db,
            "signal_energy": sig_val,
            "error_energy": err_val,
            "syndrome_errors": syn_tot,
            "oob_groups": oob_tot,
        }


# =============================================================================
# 4. Experiment A: Gram-Cellular ES vs Isotropic vs Random-Block (Qwen2.5-1.5B)
# =============================================================================


def _load_siliquant_qwen_gpu(sil_dir: Path, device: Any) -> Any:
    import torch

    for mod_name, fname in (
        ("configuration_siliquant", "configuration_siliquant.py"),
        ("modeling_siliquant", "modeling_siliquant.py"),
        ("siliquant_dequant", "siliquant_dequant.py"),
    ):
        p = sil_dir / fname
        _require(not p.is_symlink(), "SILIQUANT_SYMLINK", fname)
    if str(sil_dir) not in sys.path:
        sys.path.insert(0, str(sil_dir))

    def _load(mod_name: str, p: Path) -> Any:
        if mod_name in sys.modules:
            return sys.modules[mod_name]
        spec = importlib.util.spec_from_file_location(mod_name, str(p))
        _require(spec is not None and spec.loader is not None, "MOD_SPEC", str(p))
        mod = importlib.util.module_from_spec(spec)  # type: ignore[arg-type]
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)  # type: ignore[union-attr]
        return mod

    cfg_m = _load("configuration_siliquant", sil_dir / "configuration_siliquant.py")
    ms_m = _load("modeling_siliquant", sil_dir / "modeling_siliquant.py")
    _ = _load("siliquant_dequant", sil_dir / "siliquant_dequant.py")

    cfg_obj = cfg_m.SiliquantConfig.from_pretrained(str(sil_dir), local_files_only=True)
    prev_dt = torch.get_default_dtype()
    torch.set_default_dtype(torch.bfloat16)
    try:
        with torch.device("meta"):
            model = ms_m.SiliquantForCausalLM(cfg_obj)
    finally:
        torch.set_default_dtype(prev_dt)

    from safetensors import safe_open

    sd: dict[str, Any] = {}
    with safe_open(str(sil_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
        for k in sf.keys():
            t = sf.get_tensor(k)
            sd[k] = t.to(device=device, dtype=torch.bfloat16) if (t.is_floating_point() and t.dtype != torch.bfloat16) else t.to(device=device)
    if "lm_head.weight" not in sd:
        sd["lm_head.weight"] = sd["model.embed_tokens.weight"]
    model.load_state_dict(sd, strict=True, assign=True)
    del sd
    if hasattr(model, "tie_weights"):
        model.tie_weights()
    model = model.eval()
    model.requires_grad_(False)
    prev_dt_r = torch.get_default_dtype()
    torch.set_default_dtype(torch.float32)
    try:
        model.model.rotary_emb = type(model.model.rotary_emb)(config=model.model.config).to(device=device)
    finally:
        torch.set_default_dtype(prev_dt_r)
    syn_res = model.verify_all_syndromes()
    _require(int(syn_res["total_syndrome_errors"]) == 0, "BASE_SYNDROME_ERR", str(syn_res))
    with torch.no_grad():
        for idx_m, mod in enumerate(model.modules()):
            if type(mod).__name__ == "SiliquantLinear":
                mod._cached_weight = mod.dequantize(dtype=torch.bfloat16, verify_syndrome=False)
                mod._cached_key = (device, torch.bfloat16)
                if (idx_m + 1) % 28 == 0:
                    torch.cuda.empty_cache()
        mod = None
        del mod
    torch.cuda.empty_cache()
    return model


def _build_qwen_token_splits(tok: Any, paths: dict[str, Path], prereg: dict[str, Any]) -> dict[str, Any]:
    import pyarrow.parquet as pq

    da = prereg["dataset_anchors"]
    seq_len = int(da["chunk_len"])
    wt2_val_texts = [t for t in pq.read_table(str(paths["wt2_val"]))["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    wt2_tst_texts = [t for t in pq.read_table(str(paths["wt2_test"]))["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    val_toks = tok.encode("\n\n".join(wt2_val_texts), add_special_tokens=False)
    tst_toks = tok.encode("\n\n".join(wt2_tst_texts), add_special_tokens=False)
    n_val_avail = len(val_toks) // seq_len
    n_tst_avail = len(tst_toks) // seq_len
    n_tr_w = int(da["exp_a_wt2_train_es_chunks"])
    n_ca_w = int(da["exp_a_wt2_cal_chunks"])
    n_ev_w = int(da["exp_a_wt2_eval_chunks"])
    _require(n_val_avail >= n_tr_w + n_ca_w and n_tst_avail >= n_ev_w, "WT2_SHORT", "insufficient wt2 chunks")
    rng_w = random.Random(190001)
    chosen_val = rng_w.sample(range(n_val_avail), n_tr_w + n_ca_w)
    chosen_tst = rng_w.sample(range(n_tst_avail), n_ev_w)
    wt2_tr = [val_toks[i * seq_len : (i + 1) * seq_len] for i in chosen_val[:n_tr_w]]
    wt2_ca = [val_toks[i * seq_len : (i + 1) * seq_len] for i in chosen_val[n_tr_w:]]
    wt2_ev = [tst_toks[i * seq_len : (i + 1) * seq_len] for i in chosen_tst]
    _verify_split_bytes_disjoint(
        {"wt2_train": wt2_tr, "wt2_cal": wt2_ca, "wt2_eval": wt2_ev},
        {"wt2_train": n_tr_w, "wt2_cal": n_ca_w, "wt2_eval": n_ev_w},
        require_equal_len_pairs=(("wt2_train", "wt2_cal"),),
        fixed_seq_len=seq_len,
    )

    cd = build_disjoint_countdown_splits(
        int(da["exp_a_cd_train_n"]),
        int(da["exp_a_cd_cal_n"]),
        int(da["exp_a_cd_eval_n"]),
        int(da["exp_a_cd_train_seed"]),
        int(da["exp_a_cd_cal_seed"]),
        int(da["exp_a_cd_eval_seed"]),
    )
    gsm_trn_rows = pq.read_table(str(paths["gsm_train"])).to_pylist()
    gsm_tst_rows = pq.read_table(str(paths["gsm_test"])).to_pylist()
    gsm = select_disjoint_gsm8k_splits(
        gsm_trn_rows,
        gsm_tst_rows,
        n_train=int(da["exp_a_gsm_train_n"]),
        n_cal=int(da["exp_a_gsm_cal_n"]),
        n_eval=int(da["exp_a_gsm_eval_n"]),
        seed=int(da["exp_a_gsm_seed"]),
    )

    def _tok_qa(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for it in items:
            p_ids = tok.encode(it["prompt"], add_special_tokens=False)
            c_ids = tok.encode(it["completion"], add_special_tokens=False)
            _require(len(p_ids) >= 4 and len(c_ids) >= 1, "TOK_QA_EMPTY", "empty prompt/completion")
            out.append({"ids": p_ids + c_ids, "loss_start": len(p_ids), "item": it})
        return out

    cd_tok = {k: _tok_qa(cd[k]) for k in ("train", "cal", "eval")}
    gsm_tok = {k: _tok_qa(gsm[k]) for k in ("train", "cal", "eval")}
    _verify_split_bytes_disjoint(
        {f"cd_{k}": [x["ids"] for x in cd_tok[k]] for k in ("train", "cal", "eval")},
        {"cd_train": len(cd["train"]), "cd_cal": len(cd["cal"]), "cd_eval": len(cd["eval"])},
        require_equal_len_pairs=(("cd_train", "cd_cal"),),
    )
    _verify_split_bytes_disjoint(
        {f"gsm_{k}": [x["ids"] for x in gsm_tok[k]] for k in ("train", "cal", "eval")},
        {"gsm_train": len(gsm["train"]), "gsm_cal": len(gsm["cal"]), "gsm_eval": len(gsm["eval"])},
        require_equal_len_pairs=(("gsm_train", "gsm_cal"),),
    )
    return {"wt2": {"train": wt2_tr, "cal": wt2_ca, "eval": wt2_ev}, "cd": cd_tok, "gsm": gsm_tok}


def _pack_batch_tensors(seqs: list[list[int]], loss_starts: list[int], pad_id: int, device: Any) -> dict[str, Any]:
    import torch

    bsz = len(seqs)
    t_max = max(len(s) for s in seqs)
    inp = torch.full((bsz, t_max), pad_id, dtype=torch.long)
    att = torch.zeros((bsz, t_max), dtype=torch.long)
    lmask = torch.zeros((bsz, t_max - 1), dtype=torch.float32)
    for i, (seq, ls) in enumerate(zip(seqs, loss_starts)):
        ln = len(seq)
        inp[i, :ln] = torch.tensor(seq, dtype=torch.long)
        att[i, :ln] = 1
        lmask[i, max(ls - 1, 0) : ln - 1] = 1.0
    return {
        "input_ids": inp.to(device),
        "attention_mask": att.to(device),
        "loss_mask": lmask.to(device),
        "tok_counts": lmask.sum(dim=1).to(device),
    }


def _prepare_qwen_hoist(model: Any, pack: dict[str, Any], n_prefix: int) -> dict[str, Any]:
    import torch
    from transformers.models.qwen2.modeling_qwen2 import create_causal_mask

    qm = model.model
    ids = pack["input_ids"]
    att = pack["attention_mask"]
    with torch.no_grad():
        emb = qm.embed_tokens(ids)
        t_len = int(emb.shape[1])
        pos_ids = torch.arange(t_len, device=emb.device).unsqueeze(0)
        cmask = create_causal_mask(config=qm.config, inputs_embeds=emb, attention_mask=att, cache=None, position_ids=pos_ids)
        pemb = qm.rotary_emb(emb, pos_ids)
        h = emb
        for li in range(n_prefix):
            out = qm.layers[li](h, attention_mask=cmask, position_embeddings=pemb, position_ids=pos_ids, cache=None, use_cache=False)
            h = out[0] if isinstance(out, tuple) else out
    bsz = int(ids.shape[0])
    cmask_2b = torch.cat([cmask, cmask], dim=0) if (cmask is not None and int(cmask.shape[0]) == bsz) else cmask
    if isinstance(pemb, tuple) and int(pemb[0].shape[0]) == bsz and bsz > 1:
        pemb_2b = (torch.cat([pemb[0], pemb[0]], dim=0), torch.cat([pemb[1], pemb[1]], dim=0))
    else:
        pemb_2b = pemb
    lmask = pack["loss_mask"]
    b_idx, p_idx = (lmask > 0.5).nonzero(as_tuple=True)
    tgts = ids[b_idx, p_idx + 1]
    return {
        "h_prefix": h,
        "bsz": bsz,
        "n_prefix": n_prefix,
        "cmask": cmask,
        "cmask_2b": cmask_2b,
        "pemb": pemb,
        "pemb_2b": pemb_2b,
        "pos_ids": pos_ids,
        "b_idx": b_idx,
        "p_idx": p_idx,
        "tgts": tgts,
        "tok_counts": pack["tok_counts"],
    }


def _eval_hoist_token_weighted_nll(model: Any, hcache: dict[str, Any], *, pair_batched: bool = False) -> Any:
    """Run hoisted L10..L27 + chunked lm_head returning token-weighted NLL (pair_batched -> (nll_pos, nll_neg, per_item_tuple))."""
    import torch
    import torch.nn.functional as F

    qm = model.model
    n_layers = int(qm.config.num_hidden_layers)
    n_pref = int(hcache["n_prefix"])
    bsz = int(hcache["bsz"])
    with torch.no_grad():
        if pair_batched:
            h = torch.cat([hcache["h_prefix"], hcache["h_prefix"]], dim=0)
            cm = hcache["cmask_2b"]
            pe = hcache["pemb_2b"]
        else:
            h = hcache["h_prefix"]
            cm = hcache["cmask"]
            pe = hcache["pemb"]
        pos_ids = hcache["pos_ids"]
        for li in range(n_pref, n_layers):
            out = qm.layers[li](h, attention_mask=cm, position_embeddings=pe, position_ids=pos_ids, cache=None, use_cache=False)
            h = out[0] if isinstance(out, tuple) else out
        hn = qm.norm(h)
        del h
        b_idx = hcache["b_idx"]
        p_idx = hcache["p_idx"]
        tgts = hcache["tgts"]

        def _score_slice(hs_slice: Any, *, need_items: bool) -> tuple[float, list[float]]:
            vecs = hs_slice[b_idx, p_idx, :]
            n_tok = int(vecs.shape[0])
            nll_tok = torch.empty((n_tok,), device=vecs.device, dtype=torch.float32)
            for i0 in range(0, n_tok, 512):
                i1 = min(n_tok, i0 + 512)
                lg = model.lm_head(vecs[i0:i1]).float()
                nll_tok[i0:i1] = F.cross_entropy(lg, tgts[i0:i1], reduction="none")
                del lg
            tot_nll = float(nll_tok.sum().item()) / float(max(n_tok, 1))
            if not need_items:
                return tot_nll, []
            sums = torch.zeros((bsz,), device=vecs.device, dtype=torch.float32)
            sums.index_add_(0, b_idx, nll_tok)
            per_item = (sums / hcache["tok_counts"].clamp_min(1.0)).cpu().tolist()
            return tot_nll, [float(v) for v in per_item]

        if pair_batched:
            p_res = _score_slice(hn[:bsz], need_items=False)
            n_res = _score_slice(hn[bsz:], need_items=False)
            return p_res[0], n_res[0]
        return _score_slice(hn, need_items=True)


def _generate_perturbation_block_or_iso(
    arm: str,
    *,
    rank: int,
    n_cols: int,
    perm_t: Any | None = None,
    inv_perm_t: Any | None = None,
    seed: int,
    device: Any,
    dtype: Any,
) -> Any:
    """Generate Rademacher perturbation E_A in {-1, +1}^{r x n} with exact matched ||E_A||_F = sqrt(r*n)."""
    import torch

    gen = torch.Generator(device=device)
    gen.manual_seed(int(seed) & 0x7FFFFFFF)
    if arm == "Isotropic_ES":
        bits = torch.randint(0, 2, (rank, n_cols), generator=gen, device=device, dtype=torch.int8)
        return (bits.to(dtype) * 2.0 - 1.0)
    n_groups = n_cols // 16
    bits_g = torch.randint(0, 2, (rank, n_groups), generator=gen, device=device, dtype=torch.int8)
    e_g = (bits_g.to(dtype) * 2.0 - 1.0).unsqueeze(-1).expand(rank, n_groups, 16).reshape(rank, n_cols)
    if inv_perm_t is None:
        inv_perm_t = torch.empty_like(perm_t)
        inv_perm_t[perm_t] = torch.arange(n_cols, device=device, dtype=torch.long)
    return e_g.index_select(1, inv_perm_t).contiguous()


def _run_experiment_a(prereg: dict[str, Any], paths: dict[str, Path]) -> dict[str, Any]:
    """Run Experiment A (Gram-Cellular ES vs Isotropic vs Random-Block) on Qwen2.5-1.5B-Siliquant-4.5bpw."""
    import numpy as np
    import torch
    from transformers import Qwen2TokenizerFast

    def _exec_a() -> dict[str, Any]:
        device = torch.device("cuda:0")
        ea_cfg = prereg["experiment_a"]
        sil_dir = _home_dir() / prereg["immutable_anchors"]["qwen25_1p5b_siliquant_rel"]
        tok = Qwen2TokenizerFast.from_pretrained(str(sil_dir), local_files_only=True)
        _require(int(getattr(tok, "eos_token_id", -1)) == 151643, "QWEN_TOK_EOS", "unexpected eos_token_id")
        pad_id = int(tok.pad_token_id)

        splits = _build_qwen_token_splits(tok, paths, prereg)
        model = _load_siliquant_qwen_gpu(sil_dir, device)

        target_layers = [int(x) for x in ea_cfg["target_layers"]]
        target_projs = list(ea_cfg["target_projections"])
        n_pref = int(ea_cfg["prefix_hoist_layers"])
        rank = int(ea_cfg["subspace_rank"])
        n_pairs = int(ea_cfg["n_pairs"])
        n_updates = int(ea_cfg["n_updates"])
        cal_steps = set(int(x) for x in ea_cfg["cal_eval_steps"])
        sigma = float(ea_cfg["sigma_eval"])
        eta_max = float(ea_cfg["eta_max"])
        eta_min = float(ea_cfg["eta_min"])
        seeds = [int(s) for s in ea_cfg["seeds"]]
        arms = list(ea_cfg["arms"])
        n_snr_draws = int(ea_cfg["snr_probe_draws_step0"])

        target_names: list[str] = []
        mod_map: dict[str, Any] = {}
        base_w_cpu: dict[str, Any] = {}
        b0_map: dict[str, Any] = {}
        b0_t_map: dict[str, Any] = {}
        sigma_b0_t_map: dict[str, Any] = {}
        gram_perm_map: dict[str, Any] = {}
        gram_inv_perm_map: dict[str, Any] = {}
        rand_inv_perm_map: dict[str, Any] = {}
        shapes_map: dict[str, tuple[int, int]] = {}

        for li in target_layers:
            for sfx in target_projs:
                name = f"model.layers.{li}.{sfx}"
                mod = model.get_submodule(name)
                mod_map[name] = mod
                target_names.append(name)
                w_f = mod._cached_weight.detach().float()
                m_r, n_c = int(w_f.shape[0]), int(w_f.shape[1])
                shapes_map[name] = (m_r, n_c)
                base_w_cpu[name] = w_f.cpu().to(torch.bfloat16)
                # Top-r orthonormal left singular basis B0 (B0^T B0 = I_r) shared across all arms
                ev, vec = torch.linalg.eigh(w_f @ w_f.T)
                u_r = vec[:, -rank:].flip(1).contiguous()
                u_bf = u_r.to(torch.bfloat16)
                b0_map[name] = u_bf
                b0_t_map[name] = u_bf.T.contiguous()
                sigma_b0_t_map[name] = (u_r * sigma).to(torch.bfloat16).T.contiguous()
                g_cells = compute_gram_cells16(w_f)
                gp = torch.from_numpy(np.concatenate(g_cells).astype(np.int64)).to(device=device)
                gram_perm_map[name] = gp
                ginv = torch.empty_like(gp)
                ginv[gp] = torch.arange(n_c, device=device, dtype=torch.long)
                gram_inv_perm_map[name] = ginv
                rng_p = np.random.default_rng(190000 + li * 31 + len(sfx))
                rp = torch.from_numpy(rng_p.permutation(n_c).astype(np.int64)).to(device=device)
                rinv = torch.empty_like(rp)
                rinv[rp] = torch.arange(n_c, device=device, dtype=torch.long)
                rand_inv_perm_map[name] = rinv
                del w_f, ev, vec, u_r, u_bf, rp, mod

        # Hoist prefix L0..L9 once for train_es (tight per-domain batches: 0 cross-domain pad waste), cal, and eval
        wt2_tr_pk = _pack_batch_tensors(splits["wt2"]["train"], [1] * len(splits["wt2"]["train"]), pad_id, device)
        cd_tr_pk = _pack_batch_tensors([x["ids"] for x in splits["cd"]["train"]], [x["loss_start"] for x in splits["cd"]["train"]], pad_id, device)
        gsm_tr_pk = _pack_batch_tensors([x["ids"] for x in splits["gsm"]["train"]], [x["loss_start"] for x in splits["gsm"]["train"]], pad_id, device)
        hoist_tr = {
            "wt2": _prepare_qwen_hoist(model, wt2_tr_pk, n_pref),
            "cd": _prepare_qwen_hoist(model, cd_tr_pk, n_pref),
            "gsm": _prepare_qwen_hoist(model, gsm_tr_pk, n_pref),
        }

        wt2_ca_pk = _pack_batch_tensors(splits["wt2"]["cal"], [1] * len(splits["wt2"]["cal"]), pad_id, device)
        wt2_ev_pk = _pack_batch_tensors(splits["wt2"]["eval"], [1] * len(splits["wt2"]["eval"]), pad_id, device)
        cd_ca_pk = _pack_batch_tensors([x["ids"] for x in splits["cd"]["cal"]], [x["loss_start"] for x in splits["cd"]["cal"]], pad_id, device)
        cd_ev_pk = _pack_batch_tensors([x["ids"] for x in splits["cd"]["eval"]], [x["loss_start"] for x in splits["cd"]["eval"]], pad_id, device)
        gsm_ca_pk = _pack_batch_tensors([x["ids"] for x in splits["gsm"]["cal"]], [x["loss_start"] for x in splits["gsm"]["cal"]], pad_id, device)
        gsm_ev_pk = _pack_batch_tensors([x["ids"] for x in splits["gsm"]["eval"]], [x["loss_start"] for x in splits["gsm"]["eval"]], pad_id, device)

        hoist_ca = {
            "wt2": _prepare_qwen_hoist(model, wt2_ca_pk, n_pref),
            "cd": _prepare_qwen_hoist(model, cd_ca_pk, n_pref),
            "gsm": _prepare_qwen_hoist(model, gsm_ca_pk, n_pref),
        }
        hoist_ev = {
            "wt2": _prepare_qwen_hoist(model, wt2_ev_pk, n_pref),
            "cd": _prepare_qwen_hoist(model, cd_ev_pk, n_pref),
            "gsm": _prepare_qwen_hoist(model, gsm_ev_pk, n_pref),
        }
        del wt2_tr_pk, cd_tr_pk, gsm_tr_pk, wt2_ca_pk, wt2_ev_pk, cd_ca_pk, cd_ev_pk, gsm_ca_pk, gsm_ev_pk

        hook_state: dict[str, Any] = {"mode": 0, "ea": {}, "cand": {}}
        hooks: list[Any] = []

        def _make_es_hook(lname: str) -> Any:
            sb0_t = sigma_b0_t_map[lname]
            b0_t = b0_t_map[lname]

            def _hk(_m: Any, inp: tuple[Any, ...], out: Any) -> Any:
                mode = int(hook_state["mode"])
                if mode == 0:
                    return out
                x = inp[0]
                if mode == 1:
                    ea = hook_state["ea"][lname]
                    d = (x @ ea.T) @ sb0_t
                    hb = int(d.shape[0]) // 2
                    d[hb:].neg_()
                    return out + d
                if mode == 2:
                    ca = hook_state["cand"][lname]
                    return out + (x @ ca.T) @ b0_t
                return out

            return _hk

        for lname in target_names:
            hooks.append(mod_map[lname].register_forward_hook(_make_es_hook(lname)))

        def _restore_base() -> None:
            with torch.no_grad():
                for lname in target_names:
                    mod_map[lname]._cached_weight = base_w_cpu[lname].to(device=device)
            hook_state["mode"] = 0
            hook_state["ea"] = {}
            hook_state["cand"] = {}

        def _eval_split_nll(hmap: dict[str, dict[str, Any]]) -> dict[str, Any]:
            w_nll, w_items = _eval_hoist_token_weighted_nll(model, hmap["wt2"], pair_batched=False)
            c_nll, c_items = _eval_hoist_token_weighted_nll(model, hmap["cd"], pair_batched=False)
            g_nll, g_items = _eval_hoist_token_weighted_nll(model, hmap["gsm"], pair_batched=False)
            return {
                "wt2": float(w_nll),
                "cd": float(c_nll),
                "gsm": float(g_nll),
                "mean": (float(w_nll) + float(c_nll) + float(g_nll)) / 3.0,
                "items": {"wt2": w_items, "cd": c_items, "gsm": g_items},
            }

        def _eval_single_train() -> float:
            w_nll, _ = _eval_hoist_token_weighted_nll(model, hoist_tr["wt2"], pair_batched=False)
            c_nll, _ = _eval_hoist_token_weighted_nll(model, hoist_tr["cd"], pair_batched=False)
            g_nll, _ = _eval_hoist_token_weighted_nll(model, hoist_tr["gsm"], pair_batched=False)
            return (float(w_nll) + float(c_nll) + float(g_nll)) / 3.0

        def _eval_pair_train() -> tuple[float, float]:
            pw, nw = _eval_hoist_token_weighted_nll(model, hoist_tr["wt2"], pair_batched=True)
            pc, nc = _eval_hoist_token_weighted_nll(model, hoist_tr["cd"], pair_batched=True)
            pg, ng = _eval_hoist_token_weighted_nll(model, hoist_tr["gsm"], pair_batched=True)
            return (float(pw) + float(pc) + float(pg)) / 3.0, (float(nw) + float(nc) + float(ng)) / 3.0

        # Verify non-vacuous perturbation delta > 0 between Gram_Cellular and Isotropic
        e_iso_chk = _generate_perturbation_block_or_iso("Isotropic_ES", rank=rank, n_cols=1536, seed=99, device=device, dtype=torch.bfloat16)
        e_grm_chk = _generate_perturbation_block_or_iso("Gram_Cellular_ES", rank=rank, n_cols=1536, inv_perm_t=gram_inv_perm_map[target_names[0]], seed=99, device=device, dtype=torch.bfloat16)
        max_pert_delta = float((e_iso_chk - e_grm_chk).abs().max().item())
        _require(max_pert_delta > 0.0, "VACUOUS_PERT", "Isotropic and Gram_Cellular perturbations identical")
        del e_iso_chk, e_grm_chk

        base_eval = _eval_split_nll(hoist_ev)
        base_cal = _eval_split_nll(hoist_ca)
        runs: dict[str, list[dict[str, Any]]] = {a: [] for a in arms}
        snr_step0: dict[str, Any] = {}
        tot_tokens_processed = 0
        tr_tok_per_eval = int(hoist_tr["wt2"]["tgts"].numel() + hoist_tr["cd"]["tgts"].numel() + hoist_tr["gsm"]["tgts"].numel())
        ca_tok_per_eval = int(hoist_ca["wt2"]["tgts"].numel() + hoist_ca["cd"]["tgts"].numel() + hoist_ca["gsm"]["tgts"].numel())
        ev_tok_per_eval = int(hoist_ev["wt2"]["tgts"].numel() + hoist_ev["cd"]["tgts"].numel() + hoist_ev["gsm"]["tgts"].numel())

        try:
            with NvmlEnergyMonitor() as nvmon:
                # Step-0 empirical ES gradient SNR measurement across all 3 arms (0 B backprop!)
                for arm in arms:
                    inv_src = gram_inv_perm_map if arm == "Gram_Cellular_ES" else (rand_inv_perm_map if arm == "Random_Block_ES" else None)
                    grad_draws: list[Any] = []
                    probe_l = target_names[-1]  # L26 down_proj (8960-wide)
                    for dr in range(n_snr_draws):
                        g_acc = torch.zeros((rank, shapes_map[probe_l][1]), device=device, dtype=torch.float32)
                        for p_i in range(n_pairs):
                            p_seed = 800000 + dr * 997 + p_i * 17
                            hook_state["ea"] = {
                                ln: _generate_perturbation_block_or_iso(
                                    arm,
                                    rank=rank,
                                    n_cols=shapes_map[ln][1],
                                    inv_perm_t=(inv_src[ln] if inv_src is not None else None),
                                    seed=p_seed + li_i * 31,
                                    device=device,
                                    dtype=torch.bfloat16,
                                )
                                for li_i, ln in enumerate(target_names)
                            }
                            hook_state["mode"] = 1
                            loss_p, loss_n = _eval_pair_train()
                            tot_tokens_processed += 2 * tr_tok_per_eval
                            diff = float(loss_n - loss_p)
                            g_acc += (diff / (2.0 * sigma * float(n_pairs))) * hook_state["ea"][probe_l].float()
                        hook_state["mode"] = 0
                        hook_state["ea"].clear()
                        grad_draws.append(g_acc.cpu())
                    stacked = torch.stack(grad_draws, dim=0)
                    mean_g = stacked.mean(dim=0)
                    mean_sq = float((mean_g * mean_g).sum().item())
                    var_sq = float(((stacked - mean_g.unsqueeze(0)) ** 2).sum(dim=(1, 2)).mean().item())
                    cos_vals: list[float] = []
                    for i in range(len(grad_draws)):
                        for j in range(i + 1, len(grad_draws)):
                            gi, gj = grad_draws[i], grad_draws[j]
                            den = float(torch.linalg.norm(gi) * torch.linalg.norm(gj))
                            cos_vals.append(float((gi * gj).sum().item()) / max(den, 1e-12))
                    snr_step0[arm] = {
                        "l26_down_snr": mean_sq / max(var_sq, 1e-30),
                        "mean_pairwise_cos": _mean(cos_vals),
                        "mean_grad_norm": math.sqrt(mean_sq),
                    }
                    del grad_draws, stacked, mean_g

                # Main multi-seed ES runs
                inv_sq_p = 1.0 / math.sqrt(float(n_pairs))
                for arm in arms:
                    inv_src = gram_inv_perm_map if arm == "Gram_Cellular_ES" else (rand_inv_perm_map if arm == "Random_Block_ES" else None)
                    for seed in seeds:
                        _restore_base()
                        rng_s = random.Random(int(seed) * 1009 + 7)
                        a_cur_cpu = {ln: torch.zeros((rank, shapes_map[ln][1]), dtype=torch.float32) for ln in target_names}
                        best_a_cpu = {ln: t.clone() for ln, t in a_cur_cpu.items()}
                        best_cal_mean = float(base_cal["mean"])
                        best_step = 0
                        accepted = 0
                        rejected = 0
                        cur_tr = _eval_single_train()
                        tot_tokens_processed += tr_tok_per_eval

                        for step_i in range(1, n_updates + 1):
                            frac = float(step_i - 1) / float(max(n_updates - 1, 1))
                            eta_step = eta_min + 0.5 * (eta_max - eta_min) * (1.0 + math.cos(math.pi * frac))
                            step_seed = rng_s.randint(1, (1 << 27) - 1)
                            p_seeds = [step_seed + p_i * 101 for p_i in range(n_pairs)]

                            diffs: list[float] = []
                            step_ea: list[dict[str, Any]] = []
                            for p_i in range(n_pairs):
                                ea_p = {
                                    ln: _generate_perturbation_block_or_iso(
                                        arm,
                                        rank=rank,
                                        n_cols=shapes_map[ln][1],
                                        inv_perm_t=(inv_src[ln] if inv_src is not None else None),
                                        seed=p_seeds[p_i] + li_i * 31,
                                        device=device,
                                        dtype=torch.bfloat16,
                                    )
                                    for li_i, ln in enumerate(target_names)
                                }
                                step_ea.append(ea_p)
                                hook_state["ea"] = ea_p
                                hook_state["mode"] = 1
                                loss_p, loss_n = _eval_pair_train()
                                tot_tokens_processed += 2 * tr_tok_per_eval
                                diffs.append(float(loss_n - loss_p))  # > 0 means +E lowered NLL
                            hook_state["mode"] = 0
                            hook_state["ea"] = {}

                            rms_d = math.sqrt(sum(d * d for d in diffs) / float(len(diffs)))
                            if rms_d > 1e-12:
                                w_vec = [d / (rms_d + 1e-8) for d in diffs]
                                dir_a: dict[str, Any] = {
                                    ln: torch.zeros((rank, shapes_map[ln][1]), device=device, dtype=torch.float32)
                                    for ln in target_names
                                }
                                for p_i in range(n_pairs):
                                    coeff = w_vec[p_i] * eta_step * inv_sq_p
                                    if abs(coeff) < 1e-12:
                                        continue
                                    for ln in target_names:
                                        dir_a[ln].add_(step_ea[p_i][ln].float(), alpha=coeff)
                                step_ea.clear()

                                accepted_now = False
                                hook_state["mode"] = 2
                                for mult in (1.0, 0.5, 0.25):
                                    hook_state["cand"] = {ln: (dir_a[ln] * mult).to(torch.bfloat16) for ln in target_names}
                                    try_tr = _eval_single_train()
                                    tot_tokens_processed += tr_tok_per_eval
                                    if try_tr < cur_tr:
                                        with torch.no_grad():
                                            for ln in target_names:
                                                delta_ln = dir_a[ln] * mult
                                                a_cur_cpu[ln] += delta_ln.cpu()
                                                dw_bf16 = (b0_map[ln].float() @ delta_ln).to(torch.bfloat16)
                                                mod_map[ln]._cached_weight = (mod_map[ln]._cached_weight + dw_bf16).contiguous()
                                                del delta_ln, dw_bf16
                                        hook_state["mode"] = 0
                                        hook_state["cand"] = {}
                                        cur_tr = try_tr
                                        accepted += 1
                                        accepted_now = True
                                        break
                                if not accepted_now:
                                    rejected += 1
                                    hook_state["mode"] = 0
                                    hook_state["cand"] = {}
                                del dir_a
                            else:
                                step_ea.clear()
                                rejected += 1

                            if step_i in cal_steps:
                                cal_res = _eval_split_nll(hoist_ca)
                                tot_tokens_processed += ca_tok_per_eval
                                if float(cal_res["mean"]) < best_cal_mean:
                                    best_cal_mean = float(cal_res["mean"])
                                    best_step = step_i
                                    best_a_cpu = {ln: t.clone() for ln, t in a_cur_cpu.items()}

                        # Restore best cal checkpoint before 1 final held-out eval pass
                        with torch.no_grad():
                            for ln in target_names:
                                w_new = base_w_cpu[ln].float().to(device) + (b0_map[ln].float() @ best_a_cpu[ln].to(device))
                                mod_map[ln]._cached_weight = w_new.to(torch.bfloat16)
                                del w_new
                        ev_res = _eval_split_nll(hoist_ev)
                        tot_tokens_processed += ev_tok_per_eval
                        runs[arm].append({
                            "seed": seed,
                            "best_step": best_step,
                            "best_cal_mean_nll": best_cal_mean,
                            "accepted_steps": accepted,
                            "rejected_steps": rejected,
                            "eval_wt2_nll": ev_res["wt2"],
                            "eval_cd_nll": ev_res["cd"],
                            "eval_gsm_nll": ev_res["gsm"],
                            "eval_mean_nll": ev_res["mean"],
                            "items": ev_res["items"],
                        })
                        write_json_strict(PARTIAL_CKPT_PATH, {"stage": "exp_a_progress", "arm": arm, "seed": seed, "eval_mean_nll": ev_res["mean"]})
            nvml_a = nvmon.summary(tot_tokens_processed)
        finally:
            for hk in hooks:
                hk.remove()
            hooks.clear()
            hook_state.clear()
            mod_map.clear()
            base_w_cpu.clear()
            b0_map.clear()
            b0_t_map.clear()
            sigma_b0_t_map.clear()
            gram_perm_map.clear()
            gram_inv_perm_map.clear()
            rand_inv_perm_map.clear()
            hoist_tr.clear()
            hoist_ca.clear()
            hoist_ev.clear()
            del model

        return {
            "base_eval": {k: v for k, v in base_eval.items() if k != "items"},
            "base_cal_mean": float(base_cal["mean"]),
            "snr_step0": snr_step0,
            "runs": runs,
            "max_pert_delta_check": max_pert_delta,
            "nvml": nvml_a,
            "backprop_bytes": 0,
            "backprop_bytes_0": True,
        }

    out_a = _exec_a()
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "EXP_A_VRAM_LEAK", f"allocated={torch.cuda.memory_allocated()}")
    return out_a


# =============================================================================
# 5. Experiment B: Streaming Layer-by-Layer Correlated A_16 Rounding + WT2 NLL
# =============================================================================


def _compute_ce_from_hidden_chunked(
    norm_mod: Any,
    lm_head_w: Any,
    h_final: Any,
    ids_gpu: Any,
    loss_start: int,
    *,
    softcap: float | None = None,
    chunk_tokens: int = 512,
) -> float:
    import torch
    import torch.nn.functional as F

    bsz, seq_len, _ = h_final.shape
    with torch.no_grad():
        hn = norm_mod(h_final[:, loss_start - 1 : seq_len - 1, :])
        tgts = ids_gpu[:, loss_start:seq_len]
        flat_h = hn.reshape(-1, hn.shape[-1])
        flat_t = tgts.reshape(-1)
        n_tok = int(flat_t.numel())
        tot_ce = 0.0
        for i0 in range(0, n_tok, chunk_tokens):
            i1 = min(n_tok, i0 + chunk_tokens)
            lg = F.linear(flat_h[i0:i1].to(lm_head_w.dtype), lm_head_w).float()
            if softcap is not None and softcap > 0.0:
                lg = softcap * torch.tanh(lg / softcap)
            tot_ce += float(F.cross_entropy(lg, flat_t[i0:i1], reduction="sum").item())
            del lg
        return tot_ce / float(max(n_tok, 1))


def _build_exp_b_wt2_chunks(tok: Any, paths: dict[str, Path], prereg: dict[str, Any], *, add_bos: bool) -> tuple[list[list[int]], list[list[int]]]:
    import pyarrow.parquet as pq

    da = prereg["dataset_anchors"]
    seq_len = int(da["chunk_len"])
    n_cal = int(da["exp_b_wt2_cal_chunks"])
    n_ev = int(da["exp_b_wt2_eval_chunks"])
    val_texts = [t for t in pq.read_table(str(paths["wt2_val"]))["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    tst_texts = [t for t in pq.read_table(str(paths["wt2_test"]))["text"].to_pylist() if isinstance(t, str) and len(t.strip()) > 0]
    step = (seq_len - 1) if add_bos else seq_len

    def _collect_chunks(texts: list[str], n_need: int) -> list[list[int]]:
        buf: list[int] = []
        for txt in texts:
            buf.extend(int(x) for x in tok.encode(txt, add_special_tokens=False))
            if len(buf) >= n_need * step + 64:
                break
        out: list[list[int]] = []
        for i in range(n_need):
            sl = buf[i * step : (i + 1) * step]
            seq = enforce_bos_prefix(sl, GEMMA4_BOS_ID) if add_bos else sl
            if add_bos:
                verify_seq_bos(seq, GEMMA4_BOS_ID)
            _require(len(seq) == seq_len, "EXP_B_WT2_LEN", f"{len(seq)} != {seq_len}")
            out.append(seq)
        return out

    cal_c = _collect_chunks(val_texts, n_cal)
    ev_c = _collect_chunks(tst_texts, n_ev)
    _verify_split_bytes_disjoint(
        {"cal": cal_c, "eval": ev_c},
        {"cal": n_cal, "eval": n_ev},
        require_equal_len_pairs=(("cal", "eval"),),
        fixed_seq_len=seq_len,
    )
    return cal_c, ev_c


def _run_experiment_b_model(model_key: str, prereg: dict[str, Any], paths: dict[str, Path]) -> dict[str, Any]:
    """Stream model layers on GPU: collect X_cal/X_eval Grams, quantize 4 schemes, measure Output SQNR & live WT2 NLL."""
    import numpy as np
    import torch
    from safetensors import safe_open
    from transformers import AutoConfig, AutoTokenizer

    eb_cfg = prereg["experiment_b"]
    schemes = list(eb_cfg["schemes"])

    def _exec_b() -> dict[str, Any]:
        device = torch.device("cuda:0")
        bench_layers = set(int(x) for x in eb_cfg["s188_benchmark_layers"][model_key])
        damp_rel = float(eb_cfg["gptq_damp_rel"])
        refine_sw = int(eb_cfg["within_cell_refinement_sweeps"])
        home = _home_dir()

        if model_key == "qwen25_1p5b":
            mdir = home / prereg["immutable_anchors"]["qwen25_1p5b_dense_rel"]
            is_gemma = False
        else:
            mdir = home / prereg["immutable_anchors"]["gemma4_e2b_it_rel"]
            is_gemma = True

        tok = AutoTokenizer.from_pretrained(str(mdir), local_files_only=True)
        if is_gemma:
            _require(getattr(tok, "bos_token_id", None) == GEMMA4_BOS_ID, "GEMMA_BOS_ID", "bad bos_token_id")
        else:
            _require(int(getattr(tok, "eos_token_id", -1)) == 151643, "QWEN_EOS_ID", "bad eos_token_id")

        cal_chunks, ev_chunks = _build_exp_b_wt2_chunks(tok, paths, prereg, add_bos=is_gemma)
        cal_ids = torch.tensor(cal_chunks, dtype=torch.long, device=device)
        ev_ids = torch.tensor(ev_chunks, dtype=torch.long, device=device)
        rot_bh4 = _build_rot16_torch("bh4", device)
        rot_had163 = _build_rot16_torch("had163", device)
        rot_bh4_t = rot_bh4.T.contiguous()
        rot_had163_t = rot_had163.T.contiguous()
        jg_c = torch.arange(16, device=device, dtype=torch.long).unsqueeze(0)
        h_par_c = _build_a16_parity_mat(device)
        mults_c = torch.tensor([0.90, 0.98, 1.06, 1.16, 1.32, 1.65], device=device, dtype=torch.float32)
        idx_grid_c = torch.arange(len(mults_c), device=device, dtype=torch.long).unsqueeze(1)

        st_path = _resolve_hf_blob_regular(mdir / "model.safetensors")
        cfg_full = AutoConfig.from_pretrained(str(mdir), local_files_only=True)
        tcfg = getattr(cfg_full, "text_config", cfg_full)
        tcfg._attn_implementation = "sdpa"
        cfg_full._attn_implementation = "sdpa"
        if is_gemma:
            tcfg.bos_token_id = GEMMA4_BOS_ID

        per_matrix_records: list[dict[str, Any]] = []
        scheme_sqnr_all: dict[str, list[float]] = {s: [] for s in schemes}
        scheme_sqnr_bench: dict[str, list[float]] = {s: [] for s in schemes}
        scheme_sig_sum: dict[str, float] = {s: 0.0 for s in schemes}
        scheme_err_sum: dict[str, float] = {s: 0.0 for s in schemes}
        tot_syn_err = 0
        tot_oob = 0
        wt2_nll_by_scheme: dict[str, float] = {}
        nvml_summary: dict[str, Any] = {}

        with NvmlEnergyMonitor() as nvmon:
            with safe_open(str(st_path), framework="pt", device="cpu") as sf:
                keys = set(sf.keys())
                if not is_gemma:
                    from transformers.models.qwen2 import modeling_qwen2

                    pref = "model."
                    emb_w = sf.get_tensor(pref + "embed_tokens.weight").to(device=device, dtype=torch.bfloat16)
                    norm_m = modeling_qwen2.Qwen2RMSNorm(tcfg.hidden_size, eps=tcfg.rms_norm_eps).to(device=device)
                    norm_m.weight.data.copy_(sf.get_tensor(pref + "norm.weight").to(device=device, dtype=torch.float32))
                    rot_emb = modeling_qwen2.Qwen2RotaryEmbedding(config=tcfg).to(device=device)

                    h_cal = torch.nn.functional.embedding(cal_ids, emb_w)
                    h_ev_dense = torch.nn.functional.embedding(ev_ids, emb_w)
                    pos_ids = torch.arange(cal_ids.shape[1], device=device).unsqueeze(0)
                    cmask = modeling_qwen2.create_causal_mask(config=tcfg, inputs_embeds=h_cal, attention_mask=None, cache=None, position_ids=pos_ids)
                    pemb = rot_emb(h_cal, pos_ids)
                    h_schemes = {s: h_ev_dense.clone() for s in schemes}
                    n_layers = int(tcfg.num_hidden_layers)

                    for li in range(n_layers):
                        layer = modeling_qwen2.Qwen2DecoderLayer(tcfg, li).to(device=device, dtype=torch.bfloat16)
                        lp = f"{pref}layers.{li}."
                        lsd: dict[str, Any] = {}
                        for k in keys:
                            if k.startswith(lp):
                                subk = k[len(lp) :]
                                lsd[subk] = sf.get_tensor(k).to(device=device, dtype=torch.bfloat16)
                        layer.load_state_dict(lsd, strict=True)
                        del lsd
                        layer.eval()
                        layer.requires_grad_(False)

                        lin_mods: list[tuple[str, Any]] = [
                            ("self_attn.q_proj", layer.self_attn.q_proj),
                            ("self_attn.k_proj", layer.self_attn.k_proj),
                            ("self_attn.v_proj", layer.self_attn.v_proj),
                            ("self_attn.o_proj", layer.self_attn.o_proj),
                            ("mlp.gate_proj", layer.mlp.gate_proj),
                            ("mlp.up_proj", layer.mlp.up_proj),
                            ("mlp.down_proj", layer.mlp.down_proj),
                        ]
                        cap_grams: dict[str, Any] = {}
                        active_phase = "cal"

                        def _make_gram_hook(sname: str) -> Any:
                            def _hk(_m: Any, inp: tuple[Any, ...], _out: Any) -> None:
                                x = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
                                g = (x.T @ x) / float(max(int(x.shape[0]), 1))
                                cap_grams.setdefault(sname, {})[active_phase] = g
                                del x

                            return _hk

                        hks = [m.register_forward_hook(_make_gram_hook(sn)) for sn, m in lin_mods]
                        with torch.no_grad():
                            active_phase = "cal"
                            out_c = layer(h_cal, attention_mask=cmask, position_embeddings=pemb, position_ids=pos_ids, cache=None, use_cache=False)
                            h_cal = out_c[0] if isinstance(out_c, tuple) else out_c
                            active_phase = "eval"
                            out_e = layer(h_ev_dense, attention_mask=cmask, position_embeddings=pemb, position_ids=pos_ids, cache=None, use_cache=False)
                            h_ev_dense = out_e[0] if isinstance(out_e, tuple) else out_e
                        for hk in hks:
                            hk.remove()
                        hks.clear()

                        orig_w = {sn: m.weight.data.clone() for sn, m in lin_mods}
                        q_layer_w: dict[str, dict[str, Any]] = {s: {} for s in schemes}
                        for sn, m in lin_mods:
                            wf = orig_w[sn]
                            wf_f = wf.detach().float()
                            h_cal_sn = cap_grams[sn]["cal"]
                            h_eval_sn = cap_grams[sn]["eval"]
                            sig_sn = float(((wf_f @ h_eval_sn) * wf_f).sum().item())
                            n_c = int(wf.shape[1])
                            g_cells = compute_gram_cells16(wf_f)
                            rng_r = np.random.default_rng(190500 + li * 47 + len(sn))
                            r_perm = rng_r.permutation(n_c).astype(np.int32)
                            r_cells = [r_perm[g * 16 : (g + 1) * 16] for g in range(n_c // 16)]
                            rec_row: dict[str, Any] = {"layer": li, "proj": sn, "shape": [int(wf.shape[0]), n_c], "schemes": {}}
                            for s_name in schemes:
                                qres = quantize_matrix_a16_scheme(
                                    wf,
                                    s_name,
                                    gram_cells=g_cells,
                                    rand_cells=r_cells,
                                    h_cal=h_cal_sn,
                                    h_eval=h_eval_sn,
                                    rot_bh4=rot_bh4,
                                    rot_had163=rot_had163,
                                    gptq_damp_rel=damp_rel,
                                    refine_sweeps=refine_sw,
                                    sig_val=sig_sn,
                                    jg=jg_c,
                                    h_par=h_par_c,
                                    mults=mults_c,
                                    idx_grid=idx_grid_c,
                                    rot_bh4_t=rot_bh4_t,
                                    rot_had163_t=rot_had163_t,
                                )
                                tot_syn_err += int(qres["syndrome_errors"])
                                tot_oob += int(qres["oob_groups"])
                                scheme_sqnr_all[s_name].append(float(qres["output_sqnr_db"]))
                                scheme_sig_sum[s_name] += float(qres["signal_energy"])
                                scheme_err_sum[s_name] += float(qres["error_energy"])
                                if li in bench_layers and sn in ("self_attn.q_proj", "self_attn.k_proj", "self_attn.o_proj", "mlp.gate_proj", "mlp.down_proj"):
                                    scheme_sqnr_bench[s_name].append(float(qres["output_sqnr_db"]))
                                rec_row["schemes"][s_name] = float(qres["output_sqnr_db"])
                                q_layer_w[s_name][sn] = qres["w_hat_bf16"]
                            if li in bench_layers:
                                per_matrix_records.append(rec_row)
                            del cap_grams[sn], wf_f, h_cal_sn, h_eval_sn
                        cap_grams.clear()
                        orig_w.clear()

                        with torch.no_grad():
                            for s_name in schemes:
                                for sn, m in lin_mods:
                                    m.weight.data.copy_(q_layer_w[s_name][sn])
                                out_s = layer(h_schemes[s_name], attention_mask=cmask, position_embeddings=pemb, position_ids=pos_ids, cache=None, use_cache=False)
                                h_schemes[s_name] = out_s[0] if isinstance(out_s, tuple) else out_s
                        q_layer_w.clear()
                        del layer, out_c, out_e, out_s
                        if (li + 1) % 7 == 0:
                            torch.cuda.empty_cache()

                    wt2_nll_by_scheme["Dense_BF16"] = _compute_ce_from_hidden_chunked(norm_m, emb_w, h_ev_dense, ev_ids, 1)
                    for s_name in schemes:
                        wt2_nll_by_scheme[s_name] = _compute_ce_from_hidden_chunked(norm_m, emb_w, h_schemes[s_name], ev_ids, 1)
                    del emb_w, norm_m, rot_emb, h_cal, h_ev_dense, pos_ids, cmask, pemb, h_schemes
                else:
                    from transformers.models.gemma4 import modeling_gemma4

                    pref = "model.language_model." if "model.language_model.embed_tokens.weight" in keys else "model."
                    emb_w_cpu = sf.get_tensor(pref + "embed_tokens.weight").to(torch.bfloat16).cpu()
                    emb_scale = math.sqrt(float(tcfg.hidden_size))
                    norm_m = modeling_gemma4.Gemma4RMSNorm(tcfg.hidden_size, eps=GEMMA4_RMS_EPS).to(device=device)
                    norm_m.weight.data.copy_(sf.get_tensor(pref + "norm.weight").to(device=device, dtype=torch.float32))
                    pl_proj = torch.nn.Linear(tcfg.hidden_size, tcfg.num_hidden_layers * tcfg.hidden_size_per_layer_input, bias=False).to(device=device, dtype=torch.bfloat16)
                    pl_proj.weight.data.copy_(sf.get_tensor(pref + "per_layer_model_projection.weight").to(device=device, dtype=torch.bfloat16))
                    pl_norm = modeling_gemma4.Gemma4RMSNorm(tcfg.hidden_size_per_layer_input, eps=GEMMA4_RMS_EPS).to(device=device)
                    pl_norm.weight.data.copy_(sf.get_tensor(pref + "per_layer_projection_norm.weight").to(device=device, dtype=torch.float32))
                    ple_cpu = sf.get_tensor(pref + "embed_tokens_per_layer.weight").to(torch.bfloat16).cpu()
                    ple_scale = math.sqrt(float(tcfg.hidden_size_per_layer_input))
                    proj_scale = float(tcfg.hidden_size ** -0.5)
                    in_scale = float(2.0 ** -0.5)
                    rot_emb = modeling_gemma4.Gemma4TextRotaryEmbedding(tcfg, device=device)

                    def _gemma_inputs(ids_gpu: Any) -> tuple[Any, Any, Any, Any, Any]:
                        bsz_g, slen_g = int(ids_gpu.shape[0]), int(ids_gpu.shape[1])
                        h0 = torch.nn.functional.embedding(ids_gpu.cpu(), emb_w_cpu).to(device=device, dtype=torch.bfloat16) * emb_scale
                        ple_e = (torch.nn.functional.embedding(ids_gpu.cpu(), ple_cpu) * ple_scale).to(device=device, dtype=torch.bfloat16)
                        ple_e = ple_e.reshape(bsz_g, slen_g, tcfg.num_hidden_layers, tcfg.hidden_size_per_layer_input)
                        ctx = (pl_proj(h0) * proj_scale).reshape(bsz_g, slen_g, tcfg.num_hidden_layers, tcfg.hidden_size_per_layer_input)
                        ctx = pl_norm(ctx)
                        pli = ((ctx + ple_e) * in_scale).cpu()
                        del ple_e, ctx
                        pos = torch.arange(slen_g, device=device).unsqueeze(0).expand(bsz_g, slen_g)
                        mk_kw = {"config": tcfg, "inputs_embeds": h0, "attention_mask": None, "cache": None, "position_ids": pos}
                        cm = {
                            "full_attention": modeling_gemma4.create_causal_mask(**mk_kw),
                            "sliding_attention": modeling_gemma4.create_sliding_window_causal_mask(**mk_kw),
                        }
                        pe = {lt: rot_emb(h0, pos, lt) for lt in set(tcfg.layer_types)}
                        return h0, pli, cm, pe, pos

                    h_cal, pli_cal, cm_cal, pe_cal, pos_cal = _gemma_inputs(cal_ids)
                    h_ev_dense, pli_ev, cm_ev, pe_ev, pos_ev = _gemma_inputs(ev_ids)
                    del ple_cpu, pl_proj, pl_norm
                    h_schemes = {s: h_ev_dense.clone() for s in schemes}
                    skv_cal = modeling_gemma4.KVSharingDict()
                    skv_ev = modeling_gemma4.KVSharingDict()
                    skv_schemes = {s: modeling_gemma4.KVSharingDict() for s in schemes}
                    n_layers = int(tcfg.num_hidden_layers)
                    ignored_shared = {"self_attn.k_proj.weight", "self_attn.v_proj.weight", "self_attn.k_norm.weight", "self_attn.v_norm.weight"}

                    for li in range(n_layers):
                        layer = modeling_gemma4.Gemma4TextDecoderLayer(tcfg, li).to(device=device, dtype=torch.bfloat16)
                        expected_keys = set(layer.state_dict().keys())
                        is_kv_shared = bool(getattr(layer.self_attn, "is_kv_shared_layer", False))
                        lp = f"{pref}layers.{li}."
                        lsd = {}
                        extra_keys: list[str] = []
                        for k in keys:
                            if k.startswith(lp):
                                subk = k[len(lp) :]
                                if subk not in expected_keys:
                                    extra_keys.append(subk)
                                    continue
                                t_cpu = sf.get_tensor(k)
                                if subk == "layer_scalar" or subk.endswith("norm.weight"):
                                    lsd[subk] = t_cpu.to(device=device, dtype=torch.float32)
                                else:
                                    lsd[subk] = t_cpu.to(device=device, dtype=torch.bfloat16)
                        if extra_keys:
                            _require(is_kv_shared and set(extra_keys).issubset(ignored_shared), "GEMMA_UNEXPECTED_KEYS", f"L{li}: {sorted(extra_keys)}")
                        layer.load_state_dict(lsd, strict=True)
                        del lsd
                        layer.eval()
                        layer.requires_grad_(False)
                        lt = tcfg.layer_types[li]

                        lin_mods_g: list[tuple[str, Any]] = [
                            ("self_attn.q_proj", layer.self_attn.q_proj),
                            ("self_attn.o_proj", layer.self_attn.o_proj),
                            ("mlp.gate_proj", layer.mlp.gate_proj),
                            ("mlp.up_proj", layer.mlp.up_proj),
                            ("mlp.down_proj", layer.mlp.down_proj),
                        ]
                        if not is_kv_shared and hasattr(layer.self_attn, "k_proj") and layer.self_attn.k_proj is not None and (lp + "self_attn.k_proj.weight") in keys:
                            lin_mods_g.append(("self_attn.k_proj", layer.self_attn.k_proj))
                        if not is_kv_shared and hasattr(layer.self_attn, "v_proj") and layer.self_attn.v_proj is not None and (lp + "self_attn.v_proj.weight") in keys:
                            lin_mods_g.append(("self_attn.v_proj", layer.self_attn.v_proj))

                        cap_grams = {}
                        active_phase = "cal"

                        def _make_gemma_gram_hook(sname: str) -> Any:
                            def _hk(_m: Any, inp: tuple[Any, ...], _out: Any) -> None:
                                x = inp[0].detach().float().reshape(-1, inp[0].shape[-1])
                                g = ((x.T @ x) / float(max(int(x.shape[0]), 1))).cpu()
                                cap_grams.setdefault(sname, {})[active_phase] = g
                                del x

                            return _hk

                        pli_cal_li = pli_cal[:, :, li, :].to(device=device)
                        pli_ev_li = pli_ev[:, :, li, :].to(device=device)
                        hks = [m.register_forward_hook(_make_gemma_gram_hook(sn)) for sn, m in lin_mods_g]
                        with torch.no_grad():
                            active_phase = "cal"
                            h_cal = layer(
                                h_cal, pli_cal_li, shared_kv_states=skv_cal,
                                position_embeddings=pe_cal[lt], attention_mask=cm_cal[lt], position_ids=pos_cal, cache=None,
                            )
                            active_phase = "eval"
                            h_ev_dense = layer(
                                h_ev_dense, pli_ev_li, shared_kv_states=skv_ev,
                                position_embeddings=pe_ev[lt], attention_mask=cm_ev[lt], position_ids=pos_ev, cache=None,
                            )
                        for hk in hks:
                            hk.remove()
                        hks.clear()
                        del pli_cal_li

                        # Only quantize and score linear modules actually invoked in forward (excludes KV-shared dead L>=15 k/v)
                        live_mods = [(sn, m) for sn, m in lin_mods_g if sn in cap_grams and "cal" in cap_grams[sn] and "eval" in cap_grams[sn]]
                        orig_w = {sn: m.weight.data.clone() for sn, m in live_mods}
                        q_layer_w = {s: {} for s in schemes}
                        for sn, m in live_mods:
                            wf = orig_w[sn]
                            wf_f = wf.detach().float()
                            h_cal_sn = cap_grams[sn]["cal"].to(device=device)
                            h_eval_sn = cap_grams[sn]["eval"].to(device=device)
                            sig_sn = float(((wf_f @ h_eval_sn) * wf_f).sum().item())
                            n_c = int(wf.shape[1])
                            g_cells = compute_gram_cells16(wf_f)
                            rng_r = np.random.default_rng(190800 + li * 47 + len(sn))
                            r_perm = rng_r.permutation(n_c).astype(np.int32)
                            r_cells = [r_perm[g * 16 : (g + 1) * 16] for g in range(n_c // 16)]
                            rec_row = {"layer": li, "proj": sn, "shape": [int(wf.shape[0]), n_c], "schemes": {}}
                            for s_name in schemes:
                                qres = quantize_matrix_a16_scheme(
                                    wf,
                                    s_name,
                                    gram_cells=g_cells,
                                    rand_cells=r_cells,
                                    h_cal=h_cal_sn,
                                    h_eval=h_eval_sn,
                                    rot_bh4=rot_bh4,
                                    rot_had163=rot_had163,
                                    gptq_damp_rel=damp_rel,
                                    refine_sweeps=refine_sw,
                                    sig_val=sig_sn,
                                    jg=jg_c,
                                    h_par=h_par_c,
                                    mults=mults_c,
                                    idx_grid=idx_grid_c,
                                    rot_bh4_t=rot_bh4_t,
                                    rot_had163_t=rot_had163_t,
                                )
                                tot_syn_err += int(qres["syndrome_errors"])
                                tot_oob += int(qres["oob_groups"])
                                scheme_sqnr_all[s_name].append(float(qres["output_sqnr_db"]))
                                scheme_sig_sum[s_name] += float(qres["signal_energy"])
                                scheme_err_sum[s_name] += float(qres["error_energy"])
                                if li in bench_layers and sn in ("self_attn.q_proj", "self_attn.k_proj", "self_attn.o_proj", "mlp.gate_proj", "mlp.down_proj"):
                                    scheme_sqnr_bench[s_name].append(float(qres["output_sqnr_db"]))
                                rec_row["schemes"][s_name] = float(qres["output_sqnr_db"])
                                q_layer_w[s_name][sn] = qres["w_hat_bf16"]
                            if li in bench_layers:
                                per_matrix_records.append(rec_row)
                            del cap_grams[sn], wf_f, h_cal_sn, h_eval_sn
                        cap_grams.clear()
                        orig_w.clear()

                        with torch.no_grad():
                            for s_name in schemes:
                                for sn, m in live_mods:
                                    m.weight.data.copy_(q_layer_w[s_name][sn])
                                h_schemes[s_name] = layer(
                                    h_schemes[s_name], pli_ev_li, shared_kv_states=skv_schemes[s_name],
                                    position_embeddings=pe_ev[lt], attention_mask=cm_ev[lt], position_ids=pos_ev, cache=None,
                                )
                        q_layer_w.clear()
                        del layer, pli_ev_li, live_mods, lin_mods_g
                        torch.cuda.empty_cache()

                    del h_cal, pli_cal, pli_ev, cm_cal, cm_ev, pe_cal, pe_ev, pos_cal, pos_ev, skv_cal, skv_ev, skv_schemes, rot_emb
                    gc.collect()
                    torch.cuda.empty_cache()
                    emb_w = emb_w_cpu.to(device=device)
                    softcap = float(getattr(cfg_full, "final_logit_softcapping", 30.0) or 30.0)
                    wt2_nll_by_scheme["Dense_BF16"] = _compute_ce_from_hidden_chunked(norm_m, emb_w, h_ev_dense, ev_ids, 1, softcap=softcap)
                    for s_name in schemes:
                        wt2_nll_by_scheme[s_name] = _compute_ce_from_hidden_chunked(norm_m, emb_w, h_schemes[s_name], ev_ids, 1, softcap=softcap)
                    del emb_w, emb_w_cpu, norm_m, h_ev_dense, h_schemes

            tot_toks = int(cal_ids.numel() + ev_ids.numel() * (1 + len(schemes)))
            nvml_summary = nvmon.summary(tot_toks)

        del cal_ids, ev_ids, rot_bh4, rot_had163, rot_bh4_t, rot_had163_t, jg_c, h_par_c, mults_c, idx_grid_c
        return {
            "scheme_sqnr_all": scheme_sqnr_all,
            "scheme_sqnr_bench": scheme_sqnr_bench,
            "scheme_sig_sum": scheme_sig_sum,
            "scheme_err_sum": scheme_err_sum,
            "tot_syn_err": tot_syn_err,
            "tot_oob": tot_oob,
            "wt2_nll_by_scheme": wt2_nll_by_scheme,
            "per_matrix_records": per_matrix_records,
            "nvml_summary": nvml_summary,
        }

    b_out = _exec_b()
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "EXP_B_VRAM_LEAK", f"{model_key}: allocated={torch.cuda.memory_allocated()}")

    summary_sqnr = {}
    for s_name in schemes:
        summary_sqnr[s_name] = {
            "n_matrices_all": len(b_out["scheme_sqnr_all"][s_name]),
            "mean_output_sqnr_all_db": _mean(b_out["scheme_sqnr_all"][s_name]),
            "pooled_output_sqnr_all_db": 10.0 * math.log10(max(b_out["scheme_sig_sum"][s_name], 1e-30) / max(b_out["scheme_err_sum"][s_name], 1e-30)),
            "n_matrices_s188_subset": len(b_out["scheme_sqnr_bench"][s_name]),
            "mean_output_sqnr_s188_subset_db": _mean(b_out["scheme_sqnr_bench"][s_name]),
            "wt2_test_nll": float(b_out["wt2_nll_by_scheme"][s_name]),
            "wt2_test_ppl": math.exp(min(float(b_out["wt2_nll_by_scheme"][s_name]), 20.0)),
        }
    return {
        "model": model_key,
        "dense_wt2_test_nll": float(b_out["wt2_nll_by_scheme"]["Dense_BF16"]),
        "dense_wt2_test_ppl": math.exp(min(float(b_out["wt2_nll_by_scheme"]["Dense_BF16"]), 20.0)),
        "syndrome_errors": b_out["tot_syn_err"],
        "oob_groups": b_out["tot_oob"],
        "scheme_summary": summary_sqnr,
        "s188_subset_matrices": b_out["per_matrix_records"],
        "nvml": b_out["nvml_summary"],
    }


# =============================================================================
# 6. Pure-Stdlib Kill-Gate Re-Derivation, Report Rendering, Selftests & --check
# =============================================================================


def evaluate_kill_gates(
    *,
    prereg: dict[str, Any],
    prereg_sha: str,
    exact_foundations: dict[str, Any],
    exp_a: dict[str, Any],
    exp_b: dict[str, Any],
    total_elapsed_s: float,
) -> dict[str, Any]:
    """Derive exact KG-S190-A, KG-S190-B, and overall Law-4 disposition from PREREG & measured data."""
    kga_cfg = prereg["kill_gates"]["KG-S190-A"]
    kgb_cfg = prereg["kill_gates"]["KG-S190-B"]
    ea_cfg = prereg["experiment_a"]

    # --- KG-S190-A evaluation ---
    runs = exp_a["runs"]
    for arm in ea_cfg["arms"]:
        _require(len(runs[arm]) >= int(kga_cfg["min_seeds"]), "KGA_SEEDS", f"{arm}: {len(runs[arm])}")

    arm_means: dict[str, dict[str, float]] = {}
    for arm in ea_cfg["arms"]:
        arm_means[arm] = {
            "wt2_nll": _mean([r["eval_wt2_nll"] for r in runs[arm]]),
            "gsm_nll": _mean([r["eval_gsm_nll"] for r in runs[arm]]),
            "cd_nll": _mean([r["eval_cd_nll"] for r in runs[arm]]),
            "mean_nll": _mean([r["eval_mean_nll"] for r in runs[arm]]),
        }

    benchmarks = ("wt2", "gsm", "cd")
    bench_comparisons: dict[str, Any] = {}
    beating_both_cnt = 0
    for b in benchmarks:
        n_items = len(runs["Gram_Cellular_ES"][0]["items"][b])
        avg_gram = [_mean([r["items"][b][i] for r in runs["Gram_Cellular_ES"]]) for i in range(n_items)]
        avg_iso = [_mean([r["items"][b][i] for r in runs["Isotropic_ES"]]) for i in range(n_items)]
        avg_rand = [_mean([r["items"][b][i] for r in runs["Random_Block_ES"]]) for i in range(n_items)]

        stat_iso = paired_sign_flip_p_and_ci(avg_gram, avg_iso, seed=19011 + len(b))
        stat_rand = paired_sign_flip_p_and_ci(avg_gram, avg_rand, seed=19022 + len(b))
        d_iso = float(arm_means["Gram_Cellular_ES"][f"{b}_nll"] - arm_means["Isotropic_ES"][f"{b}_nll"])
        d_rand = float(arm_means["Gram_Cellular_ES"][f"{b}_nll"] - arm_means["Random_Block_ES"][f"{b}_nll"])
        beats_both = (
            d_iso <= float(kga_cfg["delta_nll_max"])
            and d_rand <= float(kga_cfg["delta_nll_max"])
            and float(stat_iso["p_one_sided_less"]) < float(kga_cfg["p_threshold"])
            and float(stat_rand["p_one_sided_less"]) < float(kga_cfg["p_threshold"])
        )
        if beats_both:
            beating_both_cnt += 1
        bench_comparisons[b] = {
            "gram_nll": float(arm_means["Gram_Cellular_ES"][f"{b}_nll"]),
            "iso_nll": float(arm_means["Isotropic_ES"][f"{b}_nll"]),
            "rand_nll": float(arm_means["Random_Block_ES"][f"{b}_nll"]),
            "delta_vs_iso": d_iso,
            "delta_vs_rand": d_rand,
            "p_vs_iso": float(stat_iso["p_one_sided_less"]),
            "p_vs_rand": float(stat_rand["p_one_sided_less"]),
            "ci95_vs_iso": [float(stat_iso["ci95_lo"]), float(stat_iso["ci95_hi"])],
            "ci95_vs_rand": [float(stat_rand["ci95_lo"]), float(stat_rand["ci95_hi"])],
            "beats_both_at_gate": bool(beats_both),
        }

    kga_pass = (
        beating_both_cnt >= int(kga_cfg["min_benchmarks_beating_both"])
        and int(exp_a["backprop_bytes"]) == 0
        and bool(exp_a["backprop_bytes_0"])
    )

    # --- KG-S190-B evaluation ---
    models_b = list(prereg["experiment_b"]["models"])
    tot_syn_b = sum(int(exp_b[mk]["syndrome_errors"]) for mk in models_b)
    tot_oob_b = sum(int(exp_b[mk]["oob_groups"]) for mk in models_b)

    mean_bh4 = _mean([float(exp_b[mk]["scheme_summary"]["Control_A_Contig_BH4"]["mean_output_sqnr_all_db"]) for mk in models_b])
    mean_had = _mean([float(exp_b[mk]["scheme_summary"]["Control_A_Contig_Had163"]["mean_output_sqnr_all_db"]) for mk in models_b])
    mean_rnd = _mean([float(exp_b[mk]["scheme_summary"]["Control_B_Random_Block_EF"]["mean_output_sqnr_all_db"]) for mk in models_b])
    mean_grm = _mean([float(exp_b[mk]["scheme_summary"]["Treatment_C_Gram_Cellular_EF"]["mean_output_sqnr_all_db"]) for mk in models_b])

    gain_vs_bh4 = mean_grm - mean_bh4
    gain_vs_had = mean_grm - mean_had
    gain_vs_best_contig = mean_grm - max(mean_bh4, mean_had)
    gain_vs_rnd = mean_grm - mean_rnd

    kgb_pass = (
        tot_syn_b <= int(kgb_cfg["syndrome_errors_max"])
        and tot_oob_b <= int(kgb_cfg["oob_groups_max"])
        and gain_vs_best_contig >= float(kgb_cfg["min_gain_over_contiguous_db"])
        and gain_vs_rnd >= float(kgb_cfg["min_gain_over_random_block_db"])
    )

    if kga_pass and kgb_pass:
        disposition = "PROMOTE_TO_STAGE2"
    elif kga_pass or kgb_pass:
        disposition = "PARTIAL_UNLOCK"
    else:
        disposition = "KILL_FALSIFIED"

    # Strip heavyweight per-item arrays into compact payload summary while preserving item vectors for --check
    payload: dict[str, Any] = {
        "track": "TRACK-S190",
        "queue_item": "EXP-Q88b",
        "prereg_sha256": prereg_sha,
        "exact_foundations": exact_foundations,
        "execution_policy": {
            "total_elapsed_s": float(total_elapsed_s),
            "backprop_bytes": int(exp_a["backprop_bytes"]),
            "backprop_bytes_0": bool(exp_a["backprop_bytes_0"]),
            "total_a16_syndrome_errors": tot_syn_b,
            "total_a16_oob_groups": tot_oob_b,
            "energy_power_status": ENERGY_STATUS,
            "energy_disclaimer": ENERGY_DISCLAIMER,
        },
        "experiment_a_results": {
            "base_eval": exp_a["base_eval"],
            "base_cal_mean": exp_a["base_cal_mean"],
            "snr_step0": exp_a["snr_step0"],
            "arm_means": arm_means,
            "bench_comparisons": bench_comparisons,
            "runs": runs,
            "max_pert_delta_check": exp_a["max_pert_delta_check"],
            "nvml": exp_a["nvml"],
        },
        "experiment_b_results": exp_b,
        "kill_gates_summary": {
            "KG-S190-A": {
                "verdict": "PASS" if kga_pass else "KILL_FALSIFIED",
                "benchmarks_beating_both": beating_both_cnt,
                "required_benchmarks": int(kga_cfg["min_benchmarks_beating_both"]),
                "delta_nll_gate": float(kga_cfg["delta_nll_max"]),
                "p_gate": float(kga_cfg["p_threshold"]),
                "backprop_bytes": int(exp_a["backprop_bytes"]),
            },
            "KG-S190-B": {
                "verdict": "PASS" if kgb_pass else "KILL_FALSIFIED",
                "mean_contig_bh4_db": mean_bh4,
                "mean_contig_had163_db": mean_had,
                "mean_random_block_ef_db": mean_rnd,
                "mean_gram_cellular_ef_db": mean_grm,
                "gain_over_bh4_db": gain_vs_bh4,
                "gain_over_had163_db": gain_vs_had,
                "gain_over_best_contig_db": gain_vs_best_contig,
                "gain_over_random_block_db": gain_vs_rnd,
                "required_gain_contig_db": float(kgb_cfg["min_gain_over_contiguous_db"]),
                "required_gain_rand_db": float(kgb_cfg["min_gain_over_random_block_db"]),
                "syndrome_errors": tot_syn_b,
                "oob_groups": tot_oob_b,
            },
        },
        "overall_disposition": disposition,
    }
    return {
        "schema": SCHEMA_VERDICT,
        "deterministic_payload_sha256": _sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }


def _build_report_md(verdict_doc: dict[str, Any], *, verdict_sha: str) -> str:
    """Render STAGE1_REPORT.md deterministically from STAGE1_VERDICT.json with exact dynamic inequalities."""
    p = verdict_doc["payload"]
    ea = p["experiment_a_results"]
    eb = p["experiment_b_results"]
    kga = p["kill_gates_summary"]["KG-S190-A"]
    kgb = p["kill_gates_summary"]["KG-S190-B"]
    ep = p["execution_policy"]

    kga_cmp = ">=" if kga["benchmarks_beating_both"] >= kga["required_benchmarks"] else "< (FAIL)"
    kgb_c_cmp = ">=" if kgb["gain_over_best_contig_db"] >= kgb["required_gain_contig_db"] else "< (FAIL)"
    kgb_r_cmp = ">=" if kgb["gain_over_random_block_db"] >= kgb["required_gain_rand_db"] else "< (FAIL)"

    lines = [
        "# Track S190 (`EXP-Q88b`) — Operational Unlock of Weight-Cloud Geometry (`SiliTrain` & `SiliQuant`)",
        "",
        f"- **Overall Stage-1 Disposition:** **`{p['overall_disposition']}`**",
        f"- **PREREG SHA-256:** `{p['prereg_sha256']}`",
        f"- **Verdict SHA-256:** `{verdict_sha}` (`payload={verdict_doc['deterministic_payload_sha256'][:16]}...`)",
        f"- **Invariants:** `backprop_bytes={ep['backprop_bytes']}`, `syndrome_errors={ep['total_a16_syndrome_errors']}`, `oob_groups={ep['total_a16_oob_groups']}`, `elapsed={ep['total_elapsed_s']:.1f} s`",
        f"- **Energy Provenance:** `{ep['energy_power_status']}` — {ep['energy_disclaimer']}",
        "",
        "## 1. Kill-Gate Scorecard",
        "",
        "| Gate | Threshold | Measured | Verdict |",
        "|---|---|---|---|",
        f"| **`KG-S190-A`** (Gram-Cellular ES vs Iso & Rand) | `>= {kga['required_benchmarks']}/3` benchmarks `Delta_NLL <= {kga['delta_nll_gate']:.3f}`, `p < {kga['p_gate']:.2f}` | `{kga['benchmarks_beating_both']}/3` (`{kga['benchmarks_beating_both']} {kga_cmp} {kga['required_benchmarks']}`) | **`{kga['verdict']}`** |",
        f"| **`KG-S190-B`** (Gram-Cellular EF `A_16` Output SQNR) | `>= +{kgb['required_gain_contig_db']:.2f} dB` vs contig, `>= +{kgb['required_gain_rand_db']:.2f} dB` vs Rand-EF | `{kgb['gain_over_best_contig_db']:+.4f} dB` ({kgb_c_cmp} `+{kgb['required_gain_contig_db']:.2f}`), `{kgb['gain_over_random_block_db']:+.4f} dB` ({kgb_r_cmp} `+{kgb['required_gain_rand_db']:.2f}`) | **`{kgb['verdict']}`** |",
        "",
        "## 2. Experiment A — Zero-Backprop ES on `Qwen2.5-1.5B-Siliquant-4.5bpw` (`L10..L26` `q/o/down_proj`)",
        "",
        f"- **Step-0 L26 `down_proj` SNR:** `Isotropic={ea['snr_step0']['Isotropic_ES']['l26_down_snr']:.4e}` (`cos={ea['snr_step0']['Isotropic_ES']['mean_pairwise_cos']:+.4f}`), `Random_Block={ea['snr_step0']['Random_Block_ES']['l26_down_snr']:.4e}` (`cos={ea['snr_step0']['Random_Block_ES']['mean_pairwise_cos']:+.4f}`), `Gram_Cellular={ea['snr_step0']['Gram_Cellular_ES']['l26_down_snr']:.4e}` (`cos={ea['snr_step0']['Gram_Cellular_ES']['mean_pairwise_cos']:+.4f}`)",
        f"- **NVML (`100 Hz`):** `avg_power={ea['nvml']['nvml_avg_power_w']:.2f} W`, `J/tok={ea['nvml']['energy_j_per_tok']:.6f}`, `tok/J={ea['nvml']['energy_tok_per_j']:.2f}`, `Wh={ea['nvml']['energy_wh_run']:.5f}`, `samples={ea['nvml']['nvml_samples']} ({ea['nvml']['nvml_hz']:.1f} Hz)`",
        "",
        "| Benchmark | Base NLL | Isotropic ES | Random-Block ES | Gram-Cellular ES | `Delta` vs Iso (`p`) | `Delta` vs Rand (`p`) | Gate |",
        "|---|---:|---:|---:|---:|---|---|---|",
    ]
    for b, label in (("wt2", "WT2 Held-Out"), ("gsm", "GSM8K Held-Out"), ("cd", "Countdown Held-Out")):
        c = ea["bench_comparisons"][b]
        lines.append(
            f"| {label} | {ea['base_eval'][b]:.5f} | {c['iso_nll']:.5f} | {c['rand_nll']:.5f} | **{c['gram_nll']:.5f}** | "
            f"`{c['delta_vs_iso']:+.5f}` (`p={c['p_vs_iso']:.4f}`) | `{c['delta_vs_rand']:+.5f}` (`p={c['p_vs_rand']:.4f}`) | "
            f"{'PASS' if c['beats_both_at_gate'] else 'FAIL'} |"
        )

    lines.extend([
        "",
        "## 3. Experiment B — Activation-Weighted Correlated `A_16` (`4.0 bpw`) Error-Feedback Rounding",
        "",
        "| Model | Scheme | Output SQNR All (dB) | Output SQNR S188-Subset (dB) | Live `WT2` NLL | Live `WT2` PPL |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for mk in ("qwen25_1p5b", "gemma4_e2b_it"):
        mb = eb[mk]
        lines.append(f"| `{mk}` | `Dense_BF16` (ref) | — | — | {mb['dense_wt2_test_nll']:.5f} | {mb['dense_wt2_test_ppl']:.3f} |")
        for s_name in ("Control_A_Contig_BH4", "Control_A_Contig_Had163", "Control_B_Random_Block_EF", "Treatment_C_Gram_Cellular_EF"):
            ss = mb["scheme_summary"][s_name]
            lines.append(
                f"| `{mk}` | `{s_name}` | {ss['mean_output_sqnr_all_db']:.4f} | {ss['mean_output_sqnr_s188_subset_db']:.4f} | "
                f"{ss['wt2_test_nll']:.5f} | {ss['wt2_test_ppl']:.3f} |"
            )
    lines.append("")
    for mk in ("qwen25_1p5b", "gemma4_e2b_it"):
        nv = eb[mk]["nvml"]
        lines.append(
            f"- **NVML `{mk}` (`100 Hz`):** `avg_power={nv['nvml_avg_power_w']:.2f} W`, `J/tok={nv['energy_j_per_tok']:.6f}`, "
            f"`tok/J={nv['energy_tok_per_j']:.2f}`, `Wh={nv['energy_wh_run']:.5f}`, `samples={nv['nvml_samples']} ({nv['nvml_hz']:.1f} Hz)`"
        )
    lines.append("")
    return "\n".join(lines)


def _dry_run_mock_verdict_and_report() -> dict[str, Any]:
    """Kaizen #32/#35: exercise evaluate_kill_gates + _build_report_md + tamper-fail on synthetic mock data in < 0.1s."""
    prereg, prereg_sha = _load_and_verify_prereg(verify_large_blobs=False)
    ex = verify_exact_foundations_q()

    def _mock_items(val: float, n: int) -> list[float]:
        return [val + 0.0001 * (i % 3) for i in range(n)]

    def _mk_runs(w_v: float, g_v: float, c_v: float) -> list[dict[str, Any]]:
        return [
            {
                "seed": s,
                "best_step": 12,
                "best_cal_mean_nll": (w_v + g_v + c_v) / 3.0,
                "accepted_steps": 6,
                "rejected_steps": 14,
                "eval_wt2_nll": w_v,
                "eval_cd_nll": c_v,
                "eval_gsm_nll": g_v,
                "eval_mean_nll": (w_v + g_v + c_v) / 3.0,
                "items": {"wt2": _mock_items(w_v, 16), "gsm": _mock_items(g_v, 64), "cd": _mock_items(c_v, 64)},
            }
            for s in (1901, 1902, 1903)
        ]

    nv_mock = {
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
        "energy_power_status": ENERGY_STATUS,
        "disclaimer": ENERGY_DISCLAIMER,
    }
    mock_ea_pass = {
        "base_eval": {"wt2": 2.65, "gsm": 0.65, "cd": 0.55, "mean": 1.28},
        "base_cal_mean": 1.28,
        "snr_step0": {
            a: {"l26_down_snr": 0.01, "mean_pairwise_cos": 0.02, "mean_grad_norm": 1.0}
            for a in ("Isotropic_ES", "Random_Block_ES", "Gram_Cellular_ES")
        },
        "runs": {
            "Isotropic_ES": _mk_runs(2.65, 0.65, 0.55),
            "Random_Block_ES": _mk_runs(2.649, 0.649, 0.549),
            "Gram_Cellular_ES": _mk_runs(2.63, 0.63, 0.53),
        },
        "max_pert_delta_check": 2.0,
        "nvml": nv_mock,
        "backprop_bytes": 0,
        "backprop_bytes_0": True,
    }

    def _mk_eb(gain_g: float) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for mk in ("qwen25_1p5b", "gemma4_e2b_it"):
            out[mk] = {
                "model": mk,
                "dense_wt2_test_nll": 2.40,
                "dense_wt2_test_ppl": math.exp(2.40),
                "syndrome_errors": 0,
                "oob_groups": 0,
                "scheme_summary": {
                    "Control_A_Contig_BH4": {"n_matrices_all": 10, "mean_output_sqnr_all_db": 18.0, "pooled_output_sqnr_all_db": 18.0, "n_matrices_s188_subset": 5, "mean_output_sqnr_s188_subset_db": 18.0, "wt2_test_nll": 2.65, "wt2_test_ppl": math.exp(2.65)},
                    "Control_A_Contig_Had163": {"n_matrices_all": 10, "mean_output_sqnr_all_db": 18.2, "pooled_output_sqnr_all_db": 18.2, "n_matrices_s188_subset": 5, "mean_output_sqnr_s188_subset_db": 18.2, "wt2_test_nll": 2.62, "wt2_test_ppl": math.exp(2.62)},
                    "Control_B_Random_Block_EF": {"n_matrices_all": 10, "mean_output_sqnr_all_db": 18.4, "pooled_output_sqnr_all_db": 18.4, "n_matrices_s188_subset": 5, "mean_output_sqnr_s188_subset_db": 18.4, "wt2_test_nll": 2.60, "wt2_test_ppl": math.exp(2.60)},
                    "Treatment_C_Gram_Cellular_EF": {"n_matrices_all": 10, "mean_output_sqnr_all_db": 18.4 + gain_g, "pooled_output_sqnr_all_db": 18.4 + gain_g, "n_matrices_s188_subset": 5, "mean_output_sqnr_s188_subset_db": 18.4 + gain_g, "wt2_test_nll": 2.55, "wt2_test_ppl": math.exp(2.55)},
                },
                "s188_subset_matrices": [],
                "nvml": nv_mock,
            }
        return out

    v_pass = evaluate_kill_gates(
        prereg=prereg, prereg_sha=prereg_sha, exact_foundations=ex, exp_a=mock_ea_pass, exp_b=_mk_eb(0.5), total_elapsed_s=1.0
    )
    _require(v_pass["payload"]["overall_disposition"] == "PROMOTE_TO_STAGE2", "MOCK_PROMOTE", "expected PROMOTE")
    md_pass = _build_report_md(v_pass, verdict_sha="0" * 64)
    _require("< (FAIL)" not in md_pass, "MOCK_MD_PASS", "unexpected FAIL marker in passing report")

    mock_ea_fail = dict(mock_ea_pass)
    mock_ea_fail["runs"] = {
        "Isotropic_ES": _mk_runs(2.65, 0.65, 0.55),
        "Random_Block_ES": _mk_runs(2.65, 0.65, 0.55),
        "Gram_Cellular_ES": _mk_runs(2.65, 0.65, 0.55),
    }
    v_fail = evaluate_kill_gates(
        prereg=prereg, prereg_sha=prereg_sha, exact_foundations=ex, exp_a=mock_ea_fail, exp_b=_mk_eb(0.01), total_elapsed_s=1.0
    )
    _require(v_fail["payload"]["overall_disposition"] == "KILL_FALSIFIED", "MOCK_KILL", "expected KILL_FALSIFIED")
    md_fail = _build_report_md(v_fail, verdict_sha="0" * 64)
    _require("< (FAIL)" in md_fail, "MOCK_MD_FAIL", "missing FAIL inequality marker in failing report")
    return {"pass_disp": v_pass["payload"]["overall_disposition"], "fail_disp": v_fail["payload"]["overall_disposition"]}


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic pure-CPU preflight: hygiene, AST + AST_DUP_DEF, exact Q foundations, mock dry-run, split & BOS checks."""
    hygiene = _check_track_hygiene(require_clean_staging=False)
    ast_res = _audit_python_ast_scopes([TRACK_DIR / "s190_cellular_es_actquant_probe.py", TRACK_DIR / "test_s190_cpu.py"])
    prereg, prereg_sha = _load_and_verify_prereg(verify_large_blobs=False)
    ex = verify_exact_foundations_q()
    dry = _dry_run_mock_verdict_and_report()

    # BOS must-fail guard check
    bos_ok = enforce_bos_prefix([10, 20], GEMMA4_BOS_ID)
    verify_seq_bos(bos_ok, GEMMA4_BOS_ID)
    neg_bos_raised = False
    try:
        verify_seq_bos([10, 20], GEMMA4_BOS_ID)
    except ValueError:
        neg_bos_raised = True
    _require(neg_bos_raised, "BOS_NEG_FAIL", "verify_seq_bos did not raise ValueError")

    # Equal-len byte-disjoint negative test
    neg_ov_raised = False
    try:
        _verify_split_bytes_disjoint(
            {"cal": [[1, 2, 3, 4]], "eval": [[1, 2, 3, 4]]},
            {"cal": 1, "eval": 1},
            require_equal_len_pairs=(("cal", "eval"),),
            fixed_seq_len=4,
        )
    except S190Error as exc:
        neg_ov_raised = exc.code == "CROSS_SPLIT_OVERLAP"
    _require(neg_ov_raised, "SPLIT_NEG_FAIL", "overlap guard did not trigger")

    # Disjoint Countdown split determinism & zero overlap
    da = prereg["dataset_anchors"]
    cd = build_disjoint_countdown_splits(
        int(da["exp_a_cd_train_n"]), int(da["exp_a_cd_cal_n"]), int(da["exp_a_cd_eval_n"]),
        int(da["exp_a_cd_train_seed"]), int(da["exp_a_cd_cal_seed"]), int(da["exp_a_cd_eval_seed"]),
    )
    sets = [set(tuple(sorted(x["nums"])) for x in cd[k]) for k in ("train", "cal", "eval")]
    _require(not (sets[0] & sets[1]) and not (sets[0] & sets[2]) and not (sets[1] & sets[2]), "CD_LEAK", "overlap")
    _require(verify_countdown_completion("(3 + 5) * 2 = 16", [2, 3, 5], 16), "CD_VER_POS", "valid failed")
    _require(not verify_countdown_completion("(3 + 5) * 3 = 24", [2, 3, 5], 24), "CD_VER_NEG", "duplicate number allowed")

    res = {
        "schema": SCHEMA_CPU_SELFTEST,
        "status": "PASS",
        "prereg_sha256": prereg_sha,
        "hygiene": hygiene,
        "ast_audit": ast_res,
        "exact_foundations": ex,
        "mock_dry_run": dry,
        "cd_counts": {k: len(v) for k, v in cd.items()},
    }
    res["deterministic_sha256"] = _sha256_bytes(canonical_json_bytes(res))
    return res


def run_torch_selftest() -> dict[str, Any]:
    """Guarded GPU preflight: BOS guards, S188 diffusion/A_16 parity, hoist parity, 1-step timing, & isolated teardown."""
    _enforce_heavy_resource_guard()
    import numpy as np
    import torch
    from transformers import AutoConfig, AutoTokenizer

    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA unavailable")
    torch.backends.cuda.matmul.allow_tf32 = False
    prereg, prereg_sha = _load_and_verify_prereg(verify_large_blobs=True)
    paths = _verify_dataset_anchors_pure_cpu(prereg)
    home = _home_dir()
    device = torch.device("cuda:0")

    # 1. Tokenizer BOS preflight for both Gemma-4-E2B and Qwen2.5-1.5B
    g_dir = home / prereg["immutable_anchors"]["gemma4_e2b_it_rel"]
    q_dir = home / prereg["immutable_anchors"]["qwen25_1p5b_dense_rel"]
    qs_dir = home / prereg["immutable_anchors"]["qwen25_1p5b_siliquant_rel"]
    tg = AutoTokenizer.from_pretrained(str(g_dir), local_files_only=True)
    _require(getattr(tg, "bos_token_id", None) == GEMMA4_BOS_ID, "GEMMA_TOK_BOS", "missing bos=2")
    _ = _build_exp_b_wt2_chunks(tg, paths, prereg, add_bos=True)
    tq = AutoTokenizer.from_pretrained(str(q_dir), local_files_only=True)
    _require(int(getattr(tq, "eos_token_id", -1)) == 151643, "QWEN_TOK_EOS", "bad eos")

    # 2. A_16 Wagner & Activation-Gram Error-Feedback parity check on synthetic clustered matrix
    rng = np.random.default_rng(20261190)
    m_s, n_s = 64, 128
    centers = rng.standard_normal((m_s, 4))
    centers /= np.linalg.norm(centers, axis=0, keepdims=True)
    W_syn = np.zeros((m_s, n_s), dtype=np.float32)
    for c_i in range(4):
        W_syn[:, c_i * 32 : (c_i + 1) * 32] = (centers[:, c_i : c_i + 1] + 0.1 * rng.standard_normal((m_s, 32))) * (4.0 - 0.8 * c_i)

    def _syn_test_helper() -> dict[str, Any]:
        torch.manual_seed(20261190)
        w_t = torch.from_numpy(W_syn).to(device=device, dtype=torch.bfloat16)
        f_mat = torch.randn((32, n_s), device=device, dtype=torch.float32) * 0.5
        x_cal = torch.randn((2048, 32), device=device, dtype=torch.float32) @ f_mat + 0.1 * torch.randn((2048, n_s), device=device, dtype=torch.float32)
        x_ev = torch.randn((2048, 32), device=device, dtype=torch.float32) @ f_mat + 0.1 * torch.randn((2048, n_s), device=device, dtype=torch.float32)
        h_c = (x_cal.T @ x_cal) / 2048.0
        h_e = (x_ev.T @ x_ev) / 2048.0
        rot_bh4 = _build_rot16_torch("bh4", device)
        rot_had = _build_rot16_torch("had163", device)
        g_cells = compute_gram_cells16(w_t.float())
        r_perm = rng.permutation(n_s).astype(np.int32)
        r_cells = [r_perm[g * 16 : (g + 1) * 16] for g in range(n_s // 16)]
        q_a = quantize_matrix_a16_scheme(w_t, "Control_A_Contig_Had163", gram_cells=g_cells, rand_cells=r_cells, h_cal=h_c, h_eval=h_e, rot_bh4=rot_bh4, rot_had163=rot_had)
        q_c = quantize_matrix_a16_scheme(w_t, "Treatment_C_Gram_Cellular_EF", gram_cells=g_cells, rand_cells=r_cells, h_cal=h_c, h_eval=h_e, rot_bh4=rot_bh4, rot_had163=rot_had)
        _require(q_c["output_sqnr_db"] > q_a["output_sqnr_db"], "SYN_EF_GAIN", f"{q_c['output_sqnr_db']} <= {q_a['output_sqnr_db']}")
        # Verify H_eval Gram trace identity vs explicit ||(W - W_hat) X^T||_F^2
        diff_e = w_t.float() - q_c["w_hat_bf16"].float()
        explicit_err = float(((diff_e @ x_ev.T) ** 2).sum().item()) / 2048.0
        rel_gram_diff = abs(explicit_err - q_c["error_energy"]) / max(q_c["error_energy"], 1e-12)
        _require(rel_gram_diff < 1e-4, "GRAM_TRACE_PARITY", f"rel_diff={rel_gram_diff}")
        res_s = {
            "a_sqnr_db": q_a["output_sqnr_db"],
            "c_sqnr_db": q_c["output_sqnr_db"],
            "rel_gram_trace_diff": rel_gram_diff,
        }
        del w_t, f_mat, x_cal, x_ev, h_c, h_e, rot_bh4, rot_had, q_a, q_c, diff_e
        return res_s

    syn_stats = _syn_test_helper()
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "SELFTEST_SYN_LEAK", f"{torch.cuda.memory_allocated()}")

    # 3. Real Qwen2.5-1.5B-Siliquant L0..9 Prefix Hoist 0.0-drift parity + pair_batched timing + isolated teardown
    def _qwen_smoke_helper() -> dict[str, Any]:
        model = _load_siliquant_qwen_gpu(qs_dir, device)
        sample_ids = torch.tensor([[151643, 9906, 11, 2000, 13, 532, 311, 151643]], device=device, dtype=torch.long)
        sample_att = torch.ones_like(sample_ids)
        with torch.no_grad():
            full_logits = model(input_ids=sample_ids, attention_mask=sample_att, use_cache=False).logits
            full_nll = float(torch.nn.functional.cross_entropy(full_logits[:, :-1, :].float().reshape(-1, full_logits.shape[-1]), sample_ids[:, 1:].reshape(-1)).item())
        pk = {"input_ids": sample_ids, "attention_mask": sample_att, "loss_mask": torch.ones((1, 7), device=device, dtype=torch.float32), "tok_counts": torch.tensor([7.0], device=device)}
        hc = _prepare_qwen_hoist(model, pk, int(prereg["experiment_a"]["prefix_hoist_layers"]))
        hoist_nll, _ = _eval_hoist_token_weighted_nll(model, hc, pair_batched=False)
        hoist_diff = abs(full_nll - hoist_nll)
        _require(hoist_diff < 1e-5, "HOIST_PARITY_FAIL", f"full={full_nll} hoist={hoist_nll} diff={hoist_diff}")

        # Split-tight batch timing matching production train_es (wt2 2x256, cd 12x96, gsm 8x251)
        b_wt = torch.randint(100, 5000, (2, 256), device=device, dtype=torch.long)
        lm_wt = torch.ones((2, 255), device=device, dtype=torch.float32)
        hc_wt = _prepare_qwen_hoist(model, {"input_ids": b_wt, "attention_mask": torch.ones_like(b_wt), "loss_mask": lm_wt, "tok_counts": lm_wt.sum(dim=1)}, int(prereg["experiment_a"]["prefix_hoist_layers"]))

        b_cd = torch.randint(100, 5000, (12, 96), device=device, dtype=torch.long)
        lm_cd = torch.zeros((12, 95), device=device, dtype=torch.float32)
        lm_cd[:, 30:48] = 1.0
        hc_cd = _prepare_qwen_hoist(model, {"input_ids": b_cd, "attention_mask": torch.ones_like(b_cd), "loss_mask": lm_cd, "tok_counts": lm_cd.sum(dim=1)}, int(prereg["experiment_a"]["prefix_hoist_layers"]))

        n_gs_tr = int(prereg["dataset_anchors"]["exp_a_gsm_train_n"])
        b_gs = torch.randint(100, 5000, (n_gs_tr, 251), device=device, dtype=torch.long)
        lm_gs = torch.zeros((n_gs_tr, 250), device=device, dtype=torch.float32)
        lm_gs[:, 50:160] = 1.0
        hc_gs = _prepare_qwen_hoist(model, {"input_ids": b_gs, "attention_mask": torch.ones_like(b_gs), "loss_mask": lm_gs, "tok_counts": lm_gs.sum(dim=1)}, int(prereg["experiment_a"]["prefix_hoist_layers"]))

        _, _ = _eval_hoist_token_weighted_nll(model, hc_wt, pair_batched=True)
        torch.cuda.synchronize(device)
        t_p0 = time.perf_counter()
        pw, nw = _eval_hoist_token_weighted_nll(model, hc_wt, pair_batched=True)
        pc, nc = _eval_hoist_token_weighted_nll(model, hc_cd, pair_batched=True)
        pg, ng = _eval_hoist_token_weighted_nll(model, hc_gs, pair_batched=True)
        torch.cuda.synchronize(device)
        pair_s = time.perf_counter() - t_p0
        p_all = (pw + pc + pg) / 3.0
        n_all = (nw + nc + ng) / 3.0
        _require(abs(p_all - n_all) < 1e-5, "PAIR_ZERO_PERT_PARITY", "antithetic unperturbed mismatch")

        # Also exercise ES hook + _cached_weight mutation & check 1 large down_proj (1536 x 8960) EF quant
        probe_mod = model.get_submodule("model.layers.26.mlp.down_proj")
        b0_chk = torch.eye(int(probe_mod._cached_weight.shape[0]), 8, device=device, dtype=torch.bfloat16)
        ea_chk = torch.ones((8, int(probe_mod._cached_weight.shape[1])), device=device, dtype=torch.bfloat16)
        hk_chk = probe_mod.register_forward_hook(lambda _m, inp, out: out + (inp[0] @ ea_chk.T) @ b0_chk.T)
        with torch.no_grad():
            _ = _eval_hoist_token_weighted_nll(model, hc, pair_batched=False)
            probe_mod._cached_weight = (probe_mod._cached_weight + (b0_chk @ ea_chk) * 0.0).contiguous()
        hk_chk.remove()
        t_q0 = time.perf_counter()
        w_big = model.get_submodule("model.layers.10.mlp.down_proj")._cached_weight.detach()
        g_big = compute_gram_cells16(w_big)
        h_big = torch.eye(int(w_big.shape[1]), device=device, dtype=torch.float32) * 0.1
        rot_bh4_l = _build_rot16_torch("bh4", device)
        rot_had_l = _build_rot16_torch("had163", device)
        q_big = quantize_matrix_a16_scheme(w_big, "Treatment_C_Gram_Cellular_EF", gram_cells=g_big, rand_cells=g_big, h_cal=h_big, h_eval=h_big, rot_bh4=rot_bh4_l, rot_had163=rot_had_l, refine_sweeps=2)
        torch.cuda.synchronize(device)
        big_q_s = time.perf_counter() - t_q0
        peak_vram_mib = float(torch.cuda.max_memory_allocated()) / (1024.0 * 1024.0)
        ea_cfg = prereg["experiment_a"]
        n_pair_calls = int(ea_cfg["n_pairs"]) * (len(ea_cfg["arms"]) * int(ea_cfg["snr_probe_draws_step0"]) + len(ea_cfg["arms"]) * len(ea_cfg["seeds"]) * int(ea_cfg["n_updates"]))
        del model, probe_mod, b0_chk, ea_chk, hk_chk, sample_ids, sample_att, full_logits, pk, hc, b_wt, lm_wt, hc_wt, b_cd, lm_cd, hc_cd, b_gs, lm_gs, hc_gs, w_big, h_big, rot_bh4_l, rot_had_l, q_big
        return {
            "hoist_nll_diff": hoist_diff,
            "pair_forward_s": pair_s,
            "est_exp_a_wall_s": pair_s * n_pair_calls + 42.0,
            "big_down_proj_ef_s": big_q_s,
            "peak_vram_mib": peak_vram_mib,
        }

    qwen_stats = _qwen_smoke_helper()
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "SELFTEST_QWEN_LEAK", f"{torch.cuda.memory_allocated()}")

    # 4. Real Gemma4-E2B 35-layer KV-shared key audit + L14/L15 sdpa/double_wide_mlp smoke + isolated teardown
    def _gemma_tiny_helper() -> dict[str, Any]:
        from safetensors import safe_open
        from transformers.models.gemma4 import Gemma4ForCausalLM, modeling_gemma4

        cfg = AutoConfig.from_pretrained(str(g_dir), local_files_only=True)
        tcfg_real = getattr(cfg, "text_config", cfg)
        tcfg_real.bos_token_id = GEMMA4_BOS_ID
        tcfg_real._attn_implementation = "sdpa"
        st_g = _resolve_hf_blob_regular(g_dir / "model.safetensors")
        ignored_shared = {"self_attn.k_proj.weight", "self_attn.v_proj.weight", "self_attn.k_norm.weight", "self_attn.v_norm.weight"}
        with safe_open(str(st_g), framework="pt", device="cpu") as sf_g:
            g_keys = set(sf_g.keys())
            pref_g = "model.language_model." if "model.language_model.embed_tokens.weight" in g_keys else "model."
            for li_g in range(int(tcfg_real.num_hidden_layers)):
                with torch.device("meta"):
                    lay_meta = modeling_gemma4.Gemma4TextDecoderLayer(tcfg_real, li_g)
                exp_k = set(lay_meta.state_dict().keys())
                lp_g = f"{pref_g}layers.{li_g}."
                file_k = {k[len(lp_g) :] for k in g_keys if k.startswith(lp_g)}
                _require(not (exp_k - file_k), "GEMMA_META_MISS", f"L{li_g}: {sorted(exp_k - file_k)}")
                extra_k = file_k - exp_k
                if extra_k:
                    _require(bool(getattr(lay_meta.self_attn, "is_kv_shared_layer", False)) and extra_k.issubset(ignored_shared), "GEMMA_META_EXTRA", f"L{li_g}: {sorted(extra_k)}")
            # Load real L14 (full_attn store) and L15 (kv_shared 12288-MLP) on GPU
            h_g = torch.randn((4, 32, tcfg_real.hidden_size), device=device, dtype=torch.bfloat16) * 0.1
            pli_g = torch.randn((4, 32, tcfg_real.hidden_size_per_layer_input), device=device, dtype=torch.bfloat16) * 0.1
            pos_g = torch.arange(32, device=device).unsqueeze(0).expand(4, 32)
            mk_g = {"config": tcfg_real, "inputs_embeds": h_g, "attention_mask": None, "cache": None, "position_ids": pos_g}
            cm_g = {"full_attention": modeling_gemma4.create_causal_mask(**mk_g), "sliding_attention": modeling_gemma4.create_sliding_window_causal_mask(**mk_g)}
            rot_g = modeling_gemma4.Gemma4TextRotaryEmbedding(tcfg_real, device=device)
            pe_g = {lt: rot_g(h_g, pos_g, lt) for lt in set(tcfg_real.layer_types)}
            skv_g = modeling_gemma4.KVSharingDict()
            hd_sl = tcfg_real.per_layer_config[13].head_dim
            skv_g["sliding_attention"] = (torch.randn((4, 1, 32, hd_sl), device=device, dtype=torch.bfloat16), torch.randn((4, 1, 32, hd_sl), device=device, dtype=torch.bfloat16))
            t_l15_q = 0.0
            for li_t in (14, 15):
                lay_g = modeling_gemma4.Gemma4TextDecoderLayer(tcfg_real, li_t).to(device=device, dtype=torch.bfloat16)
                exp_k = set(lay_g.state_dict().keys())
                lp_g = f"{pref_g}layers.{li_t}."
                lsd_g = {
                    k[len(lp_g) :]: sf_g.get_tensor(k).to(device=device, dtype=(torch.float32 if (k[len(lp_g) :] == "layer_scalar" or k[len(lp_g) :].endswith("norm.weight")) else torch.bfloat16))
                    for k in g_keys if k.startswith(lp_g) and k[len(lp_g) :] in exp_k
                }
                lay_g.load_state_dict(lsd_g, strict=True)
                del lsd_g
                lay_g.eval()
                lt_g = tcfg_real.layer_types[li_t]
                with torch.no_grad():
                    h_g = lay_g(h_g, pli_g, shared_kv_states=skv_g, position_embeddings=pe_g[lt_g], attention_mask=cm_g[lt_g], position_ids=pos_g, cache=None)
                if li_t == 15:
                    tq15 = time.perf_counter()
                    w15_gate = lay_g.mlp.gate_proj.weight.detach()
                    w15 = lay_g.mlp.down_proj.weight.detach()
                    g15 = compute_gram_cells16(w15)
                    h15 = torch.eye(int(w15.shape[1]), device=device, dtype=torch.float32) * 0.1
                    r_b = _build_rot16_torch("bh4", device)
                    r_h = _build_rot16_torch("had163", device)
                    hg15 = torch.eye(int(w15_gate.shape[1]), device=device, dtype=torch.float32) * 0.1
                    _ = quantize_matrix_a16_scheme(w15_gate, "Control_A_Contig_Had163", gram_cells=[], rand_cells=[], h_cal=hg15, h_eval=hg15, rot_bh4=r_b, rot_had163=r_h, refine_sweeps=0)
                    _ = quantize_matrix_a16_scheme(w15, "Treatment_C_Gram_Cellular_EF", gram_cells=g15, rand_cells=g15, h_cal=h15, h_eval=h15, rot_bh4=r_b, rot_had163=r_h, refine_sweeps=2)
                    torch.cuda.synchronize(device)
                    t_l15_q = time.perf_counter() - tq15
                    del w15_gate, w15, h15, hg15, r_b, r_h
                del lay_g

        tcfg = getattr(AutoConfig.from_pretrained(str(g_dir), local_files_only=True), "text_config", cfg)
        tcfg._attn_implementation = "sdpa"
        tcfg.num_hidden_layers = 4
        tcfg.vocab_size = 2048
        tcfg.hidden_size = 256
        tcfg.intermediate_size = 512
        tcfg.hidden_size_per_layer_input = 64
        tcfg.num_attention_heads = 4
        tcfg.num_key_value_heads = 1
        tcfg.head_dim = 64
        tcfg.global_head_dim = 64
        tcfg.num_kv_shared_layers = 2
        tcfg.layer_types = ["sliding_attention", "full_attention", "sliding_attention", "full_attention"]
        tiny = Gemma4ForCausalLM(tcfg).to(device=device, dtype=torch.bfloat16)
        inp = torch.tensor([[GEMMA4_BOS_ID, 107, 108, 109]], device=device, dtype=torch.long)
        with torch.no_grad():
            out = tiny(input_ids=inp)
            _require(bool(torch.isfinite(out.logits).all().item()), "TINY_GEMMA_NONFINITE", "nonfinite logits")
            del out
        del tiny, inp, h_g, pli_g, pos_g, cm_g, pe_g, skv_g, rot_g
        return {"tiny_gemma4": "PASS", "gemma4_35_layers_keys": "EXACT", "gemma4_l15_down_12288_ef_s": t_l15_q}

    gemma_stats = _gemma_tiny_helper()
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "SELFTEST_GEMMA_LEAK", f"{torch.cuda.memory_allocated()}")

    return {
        "schema": SCHEMA_TORCH_SELFTEST,
        "status": "PASS",
        "prereg_sha256": prereg_sha,
        "synthetic_a16_ef": syn_stats,
        "qwen_siliquant_hoist": qwen_stats,
        "gemma_tiny": gemma_stats,
        "cuda_memory_allocated_after": int(torch.cuda.memory_allocated()),
    }


def run_live_gpu() -> dict[str, Any]:
    """Run single preregistered live GPU execution of Experiment A + Experiment B and flush atomically BEFORE teardown."""
    _enforce_heavy_resource_guard()
    import torch

    torch.backends.cuda.matmul.allow_tf32 = False

    t0 = time.perf_counter()
    _ = run_cpu_selftest()
    prereg, prereg_sha = _load_and_verify_prereg(verify_large_blobs=True)
    paths = _verify_dataset_anchors_pure_cpu(prereg)
    ex = verify_exact_foundations_q()

    exp_a = _run_experiment_a(prereg, paths)
    write_json_strict(PARTIAL_CKPT_PATH, {"stage": "exp_a_done", "base_eval": exp_a["base_eval"], "snr_step0": exp_a["snr_step0"]})

    exp_b_qwen = _run_experiment_b_model("qwen25_1p5b", prereg, paths)
    write_json_strict(PARTIAL_CKPT_PATH, {"stage": "exp_b_qwen_done", "summary": exp_b_qwen["scheme_summary"]})

    exp_b_gemma = _run_experiment_b_model("gemma4_e2b_it", prereg, paths)
    exp_b = {"qwen25_1p5b": exp_b_qwen, "gemma4_e2b_it": exp_b_gemma}

    elapsed_s = time.perf_counter() - t0
    verdict_doc = evaluate_kill_gates(
        prereg=prereg,
        prereg_sha=prereg_sha,
        exact_foundations=ex,
        exp_a=exp_a,
        exp_b=exp_b,
        total_elapsed_s=elapsed_s,
    )
    # Atomic flush of STAGE1_VERDICT.json + STAGE1_REPORT.md BEFORE final teardown
    verdict_sha = write_json_strict(VERDICT_PATH, verdict_doc)
    report_txt = _build_report_md(verdict_doc, verdict_sha=verdict_sha)
    report_sha = write_text_strict(REPORT_PATH, report_txt)
    if PARTIAL_CKPT_PATH.exists():
        PARTIAL_CKPT_PATH.unlink()

    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "POST_RUN_VRAM_LEAK", f"allocated={torch.cuda.memory_allocated()}")
    return {
        "overall_disposition": verdict_doc["payload"]["overall_disposition"],
        "verdict_sha256": verdict_sha,
        "report_sha256": report_sha,
        "kg_s190_a": verdict_doc["payload"]["kill_gates_summary"]["KG-S190-A"],
        "kg_s190_b": verdict_doc["payload"]["kill_gates_summary"]["KG-S190-B"],
        "elapsed_s": round(elapsed_s, 2),
    }


def verify_verdict_file(verdict_path: Path) -> dict[str, Any]:
    """Fail-closed --check verification: PREREG SHA, all required keys, cross-field invariants, gate math, & report bijection."""
    hygiene = _check_track_hygiene(require_clean_staging=True)
    ast_res = _audit_python_ast_scopes([TRACK_DIR / "s190_cellular_es_actquant_probe.py", TRACK_DIR / "test_s190_cpu.py"])
    prereg, prereg_sha = _load_and_verify_prereg(verify_large_blobs=False)

    raw_v = read_regular_bytes_nofollow(verdict_path)
    doc = parse_json_bytes_strict(raw_v, verdict_path.name)
    _require(doc.get("schema") == SCHEMA_VERDICT, "VERDICT_SCHEMA", "unexpected schema")
    p = doc["payload"]
    actual_payload_sha = _sha256_bytes(canonical_json_bytes(p))
    _require(doc["deterministic_payload_sha256"] == actual_payload_sha, "PAYLOAD_SHA_MISMATCH", "payload sha mismatch")
    _require(p["prereg_sha256"] == prereg_sha, "PREREG_SHA_MISMATCH", "prereg sha mismatch")

    ep = p["execution_policy"]
    _require(int(ep["backprop_bytes"]) == 0 and (int(ep["backprop_bytes"]) == 0) == bool(ep["backprop_bytes_0"]), "BACKPROP_NONZERO", "backprop != 0")
    _require(int(ep["total_a16_syndrome_errors"]) == 0 and int(ep["total_a16_oob_groups"]) == 0, "A16_INTEGRITY", "syndrome or oob nonzero")
    _require(ep["energy_power_status"] == ENERGY_STATUS and ep["energy_disclaimer"] == ENERGY_DISCLAIMER, "ENERGY_DISCLAIMER", "missing disclaimer")

    nv_fields = set(prereg["nvml_telemetry_fields"])
    for nv_obj in (p["experiment_a_results"]["nvml"], p["experiment_b_results"]["qwen25_1p5b"]["nvml"], p["experiment_b_results"]["gemma4_e2b_it"]["nvml"]):
        _require(nv_fields.issubset(set(nv_obj.keys())), "NVML_FIELDS_MISSING", "missing NVML telemetry fields")
        _require(bool(nv_obj.get("nvml_ok")) and int(nv_obj.get("nvml_samples", 0)) >= 2, "NVML_SAMPLES", "insufficient NVML samples")

    recomputed = evaluate_kill_gates(
        prereg=prereg,
        prereg_sha=prereg_sha,
        exact_foundations=p["exact_foundations"],
        exp_a={**p["experiment_a_results"], "backprop_bytes": ep["backprop_bytes"], "backprop_bytes_0": ep["backprop_bytes_0"]},
        exp_b=p["experiment_b_results"],
        total_elapsed_s=float(ep["total_elapsed_s"]),
    )
    _require(recomputed["payload"]["kill_gates_summary"] == p["kill_gates_summary"], "KG_REDERIVE_MISMATCH", "kill gates mismatch")
    _require(recomputed["payload"]["overall_disposition"] == p["overall_disposition"], "DISP_MISMATCH", "disposition mismatch")

    verdict_sha = _sha256_bytes(raw_v)
    expected_report = _build_report_md(doc, verdict_sha=verdict_sha)
    actual_report = read_regular_bytes_nofollow(REPORT_PATH).decode("utf-8")
    _require(actual_report == expected_report, "REPORT_BIJECTION_MISMATCH", "STAGE1_REPORT.md does not match rendered report")

    return {
        "verified": True,
        "verdict_sha256": verdict_sha,
        "report_sha256": _sha256_bytes(actual_report.encode("utf-8")),
        "deterministic_payload_sha256": actual_payload_sha,
        "overall_disposition": p["overall_disposition"],
        "kg_s190_a": p["kill_gates_summary"]["KG-S190-A"]["verdict"],
        "kg_s190_b": p["kill_gates_summary"]["KG-S190-B"]["verdict"],
        "hygiene": hygiene,
        "ast_audit": ast_res,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Track S190 (EXP-Q88b) Cellular ES & Activation-Weighted Rounding Probe")
    ap.add_argument("--cpu-selftest", action="store_true", help="Run pure-CPU AST/mock/exact-Q/R5 preflight")
    ap.add_argument("--torch-selftest", action="store_true", help="Run guarded GPU selftest with isolated teardown")
    ap.add_argument("--run-live-gpu", action="store_true", help="Run single preregistered live GPU experiment pass")
    ap.add_argument("--check", default="", help="Fail-closed verification of STAGE1_VERDICT.json & STAGE1_REPORT.md")
    args = ap.parse_args(list(argv) if argv is not None else None)

    modes = int(bool(args.cpu_selftest)) + int(bool(args.torch_selftest)) + int(bool(args.run_live_gpu)) + int(bool(args.check))
    _require(modes == 1, "BAD_CLI_MODES", "specify exactly one of --cpu-selftest, --torch-selftest, --run-live-gpu, --check")

    if args.cpu_selftest:
        print(json.dumps(run_cpu_selftest(), indent=2, sort_keys=True))
        return 0
    if args.torch_selftest:
        print(json.dumps(run_torch_selftest(), indent=2, sort_keys=True))
        return 0
    if args.run_live_gpu:
        print(json.dumps(run_live_gpu(), indent=2, sort_keys=True))
        return 0
    print(json.dumps(verify_verdict_file(Path(args.check)), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
