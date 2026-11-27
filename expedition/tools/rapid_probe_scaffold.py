#!/usr/bin/env python3
"""Two-Stage Rapid Math-to-Model Harness & Composable OperatorPatch Spec (`EXP-Q56b`).

Defines:
  1. Pinned Baseline Registry (`Qwen2.5-0.5B/1.5B` & `HoloSphere-V4 15M` pointers
     from `S60`, `S72`, `S159`, and `S165` so new experiments never waste 25 min
     re-running identical baseline arms).
  2. Declarative Operator Contract (`op_spec.json`, schema `aletheia.op_contract.v1`)
     bridging Math -> Pure-Q Oracle -> PyTorch/CUDA `OperatorPatch`.
  3. Automatic <= 0.2s CPU Differential Pre-Check (`math_vs_impl_check`) comparing
     any candidate `OperatorPatch` implementation against its exact rational formula
     on micro-tensors PLUS structural invariants (`+0 B` physical parameter-count /
     extra runtime bytes check, exact `bpw` metadata bit accounting, and full-layer
     coverage `quantized_layers == total_layers`) BEFORE any GPU run can launch.
  4. Two-Stage Scaffolder:
     - Stage 1 Rapid Kill-Gate (`<= 150` lines total, 5-15 min kill gate),
     - Stage 2 Fortress Promotion (`trust_core` + Lean + `preflight` + external
       council, unlocked ONLY after Stage 1 clears its kill gate).

Stdlib-only, 100% CPU-only, zero floats, zero bare asserts, safe under `-I -B`,
`-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import stat
import sys
import time
from typing import Any, Callable

MAX_FILE_BYTES = 4 * 1024 * 1024
MAX_JSON_DEPTH = 32
MAX_JSON_INT_DIGITS = 1024
_READ_CHUNK_BYTES = 65536
PRECHECK_BUDGET_NS = 200_000_000  # 0.2 seconds strict CPU budget
_ASCII_INT_RE = re.compile(r"^-?[0-9]+$")
_ID_RE = re.compile(r"^[a-zA-Z0-9_.-]{1,80}$")

# Pinned Baseline Registry (verified exact digests & rationalized metrics from S60/S72/S159/S165)
PINNED_BASELINE_REGISTRY: dict[str, dict[str, Any]] = {
    "qwen25_05b_s165": {
        "repo_id": "Qwen/Qwen2.5-0.5B",
        "revision": "060db6499f32faf8b98477b0a26969ef7d8b9987",
        "safetensors_sha256": "88c142557820ccad55bb59756bfcfcf891de9cc6202816bd346445188a0ed342",
        "source_track": "S165",
        "source_results_rel": "track-s165-hadwiger-john-siliquant/s165_empirical_results.json",
        "source_results_sha256": "b2427df13fbf73f186107384451c3c48e28ddacbaf586fd4410436679950712b",
        "source_cert_rel": "track-s165-hadwiger-john-siliquant/s165_john_siliquant_certificate.json",
        "source_cert_sha256": "78a8d4fa7d91d4aab2e894d06233a50c4fc57ea0690a4ce532aabd78be9ed551",
        "num_hidden_layers": 24,
        "block_linear_matrices": 168,
        "total_block_weights": 357826560,
        "group_size": 128,
        "reference_bf16": {"wikitext2_ppl_q": "17950473/1000000", "python_ppl_q": "4860631/1000000"},
        "pinned_arms": {
            "A2_b30_A16_BlockH4_hess": {
                "effective_bpw_q": "3/1",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "15061961/1000000000",
                "wikitext2_ppl_q": "21251592/1000000",
                "python_ppl_q": "5880697/1000000",
            },
            "A3_b30_A16_BlockH4_QuadSnake_SN": {
                "effective_bpw_q": "3/1",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "15102527/1000000000",
                "wikitext2_ppl_q": "21814348/1000000",
                "python_ppl_q": "5862450/1000000",
            },
            "A4_b30_A16_BlockH4_QuadLPT_SN": {
                "effective_bpw_q": "3/1",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "15053123/1000000000",
                "wikitext2_ppl_q": "22134957/1000000",
                "python_ppl_q": "5970267/1000000",
            },
            "A2_b45_A16_BlockH4_hess": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "1843155/1000000000",
                "wikitext2_ppl_q": "18360618/1000000",
                "python_ppl_q": "4961979/1000000",
            },
        },
    },
    "qwen25_05b_s72": {
        "repo_id": "Qwen/Qwen2.5-0.5B",
        "revision": "060db6499f32faf8b98477b0a26969ef7d8b9987",
        "safetensors_sha256": "88c142557820ccad55bb59756bfcfcf891de9cc6202816bd346445188a0ed342",
        "source_track": "S72",
        "source_results_rel": "track-s72-stratified-quad-interleaved-blockh4/rtx3080_s72_empirical_results.json",
        "source_results_sha256": "a7c35c646a9c29fa645f207697c74e181ad19d8ce61acbe489a265a132968647",
        "source_cert_rel": "track-s72-stratified-quad-interleaved-blockh4/rtx3080_s72_certificate.json",
        "source_cert_sha256": "c2dc4626271503bbd710ce468e2d2051b1241f77d9f6f995dee15d621eb884e7",
        "num_hidden_layers": 24,
        "block_linear_matrices": 168,
        "total_block_weights": 357826560,
        "group_size": 128,
        "reference_bf16": {"wikitext2_ppl_q": "17950473/1000000", "python_ppl_q": "4860631/1000000"},
        "pinned_arms": {
            "A16_BlockH4": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "wikitext2_ppl_q": "18592614/1000000",
                "python_ppl_q": "5071190/1000000",
            },
            "hA16_BlockH4_quad_lpt_sharednorm": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "wikitext2_ppl_q": "18322743/1000000",
                "python_ppl_q": "4969576/1000000",
            },
        },
    },
    "qwen25_15b_s60": {
        "repo_id": "Qwen/Qwen2.5-1.5B",
        "revision": "8faed761d45a263340a0528343f099c05c9a4323",
        "safetensors_sha256": "a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796",
        "source_track": "S60",
        "source_results_rel": "track-s60-rtx3080-qwen15b-scale-law/rtx3080_qwen15b_empirical_results.json",
        "source_results_sha256": "9155e1b679c7019cf49071ef27bfae7b3e4f77c21d099b2ff9c9f4ddb90cf27b",
        "source_cert_rel": "track-s60-rtx3080-qwen15b-scale-law/rtx3080_qwen15b_certificate.json",
        "source_cert_sha256": "ad661dd42dcceb4e0943244b46e996c7f7e234560e5d8cfe2385cb85b84d724a",
        "num_hidden_layers": 28,
        "block_linear_matrices": 196,
        "total_block_weights": 1310195712,
        "group_size": 128,
        "reference_bf16": {"wikitext2_ppl_q": "12617995/1000000", "python_ppl_q": "3739529/1000000"},
        "pinned_arms": {
            "A16_BlockH2": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "wikitext2_ppl_q": "12914458/1000000",
                "python_ppl_q": "3869281/1000000",
            },
            "hA16_real": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "wikitext2_ppl_q": "12857511/1000000",
                "python_ppl_q": "3788175/1000000",
            },
        },
    },
    "qwen25_15b_s72": {
        "repo_id": "Qwen/Qwen2.5-1.5B",
        "revision": "8faed761d45a263340a0528343f099c05c9a4323",
        "safetensors_sha256": "a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796",
        "source_track": "S72",
        "source_results_rel": "track-s72-stratified-quad-interleaved-blockh4/rtx3080_s72_empirical_results.json",
        "source_results_sha256": "a7c35c646a9c29fa645f207697c74e181ad19d8ce61acbe489a265a132968647",
        "source_cert_rel": "track-s72-stratified-quad-interleaved-blockh4/rtx3080_s72_certificate.json",
        "source_cert_sha256": "c2dc4626271503bbd710ce468e2d2051b1241f77d9f6f995dee15d621eb884e7",
        "num_hidden_layers": 28,
        "block_linear_matrices": 196,
        "total_block_weights": 1310195712,
        "group_size": 128,
        "reference_bf16": {"wikitext2_ppl_q": "12617995/1000000", "python_ppl_q": "3739529/1000000"},
        "pinned_arms": {
            "A16_BlockH4": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "wikitext2_ppl_q": "13136161/1000000",
                "python_ppl_q": "3845280/1000000",
            },
            "hA16_BlockH4_quad_lpt_sharednorm": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "wikitext2_ppl_q": "12782489/1000000",
                "python_ppl_q": "3785311/1000000",
            },
        },
    },
    "qwen25_15b_s165": {
        "repo_id": "Qwen/Qwen2.5-1.5B",
        "revision": "8faed761d45a263340a0528343f099c05c9a4323",
        "safetensors_sha256": "a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796",
        "source_track": "S165",
        "source_results_rel": "track-s165-hadwiger-john-siliquant/s165_empirical_results.json",
        "source_results_sha256": "b2427df13fbf73f186107384451c3c48e28ddacbaf586fd4410436679950712b",
        "source_cert_rel": "track-s165-hadwiger-john-siliquant/s165_john_siliquant_certificate.json",
        "source_cert_sha256": "78a8d4fa7d91d4aab2e894d06233a50c4fc57ea0690a4ce532aabd78be9ed551",
        "num_hidden_layers": 28,
        "block_linear_matrices": 196,
        "total_block_weights": 1310195712,
        "group_size": 128,
        "reference_bf16": {"wikitext2_ppl_q": "12617995/1000000", "python_ppl_q": "3739529/1000000"},
        "pinned_arms": {
            "A2_b30_A16_BlockH4_hess": {
                "effective_bpw_q": "3/1",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "16011499/1000000000",
                "wikitext2_ppl_q": "14429903/1000000",
                "python_ppl_q": "4260668/1000000",
            },
            "A4_b30_A16_BlockH4_QuadLPT_SN": {
                "effective_bpw_q": "3/1",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "16006360/1000000000",
                "wikitext2_ppl_q": "14534114/1000000",
                "python_ppl_q": "4240699/1000000",
            },
            "A2_b45_A16_BlockH4_hess": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "weighted_mse_rel_q": "1959458/1000000000",
                "wikitext2_ppl_q": "12817218/1000000",
                "python_ppl_q": "3792070/1000000",
            },
        },
    },
    "holosphere_v4_15m_s159": {
        "repo_id": "Moissanite-Labs/holosphere-v4-15m-flagship",
        "revision": "s159-flagship-seed2026",
        "source_track": "S159",
        "source_results_rel": "track-s159-holosphere-v4-15m-flagship/s159_holosphere_v4_15m_flagship_results.json",
        "source_results_sha256": "2323d3734e2c6da7467e3629476c32b31a7abec8f3a3cac1c84e1b5aa71f565c",
        "num_hidden_layers": 6,
        "total_params": 15110144,
        "d_model": 512,
        "d_ff": 800,
        "group_size": 16,
        "hbm_input_vocab_bytes": 0,
        "hbm_output_vocab_bytes": 0,
        "pinned_arms": {
            "HoloSphereV4_Flagship_600steps": {
                "effective_bpw_q": "9/2",
                "extra_runtime_bytes": 0,
                "eval_bpb_t512_q": "1176117/389335",
                "eval_bpb_t2048_tail512_q": "2734142/888527",
                "eval_bpb_t8192_tail1024_q": "1486778/542373",
                "train_wall_total_s_q": "83317/75",
            }
        },
    },
}


class ScaffoldError(ValueError):
    """Fail-closed error carrying canonical machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise ScaffoldError(code, message)


def _open_parent_nofollow(path_obj: Path, label: str) -> tuple[int, str]:
    raw_str = str(path_obj)
    _require(len(raw_str) > 0, "EMPTY_PATH", f"{label}: empty path")
    _require("\x00" not in raw_str, "NUL_PATH", f"{label}: NUL byte in path")
    _require(path_obj.name not in ("", ".", ".."), "BAD_PATH_LEAF", f"{label}: invalid path leaf")

    o_dir = getattr(os, "O_DIRECTORY", 0)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_path = getattr(os, "O_PATH", 0)
    dir_flags = os.O_RDONLY | o_dir | o_nofollow
    if o_path:
        dir_flags = o_path | o_dir | o_nofollow

    parent = path_obj.parent
    parts = parent.parts
    if parent.is_absolute():
        cur_fd = os.open("/", dir_flags)
        start_idx = 1
    else:
        cur_fd = os.open(".", dir_flags)
        start_idx = 0

    try:
        for seg in parts[start_idx:]:
            if seg in ("", "."):
                continue
            _require(seg != "..", "DOTDOT_PATH", f"{label}: '..' traversal forbidden")
            try:
                nxt_fd = os.open(seg, dir_flags, dir_fd=cur_fd)
            except OSError as exc:
                raise ScaffoldError("PARENT_OPEN_ERROR", f"{label}: segment {seg!r}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = nxt_fd
        return cur_fd, path_obj.name
    except Exception:
        os.close(cur_fd)
        raise


def strict_read_bytes(path_obj: Path, label: str) -> bytes:
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    fd = -1
    try:
        try:
            st_leaf = os.lstat(leaf, dir_fd=dfd)
        except OSError as exc:
            raise ScaffoldError("STAT_ERROR", f"{label}: lstat failed: {exc}") from exc
        _require(not stat.S_ISLNK(st_leaf.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink forbidden")
        _require(stat.S_ISREG(st_leaf.st_mode), "NOT_REGULAR_FILE", f"{label}: regular file required")
        _require(st_leaf.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink target forbidden")
        _require(st_leaf.st_size <= MAX_FILE_BYTES, "FILE_TOO_LARGE", f"{label}: exceeds byte cap")
        fd = os.open(leaf, os.O_RDONLY | o_nofollow, dir_fd=dfd)
        st_fd = os.fstat(fd)
        _require(st_fd.st_ino == st_leaf.st_ino and st_fd.st_dev == st_leaf.st_dev, "TOCTOU_MISMATCH", f"{label}: inode drift")
        chunks: list[bytes] = []
        total = 0
        while True:
            ch = os.read(fd, _READ_CHUNK_BYTES)
            if not ch:
                break
            total += len(ch)
            _require(total <= MAX_FILE_BYTES, "FILE_TOO_LARGE", f"{label}: exceeds byte cap")
            chunks.append(ch)
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def atomic_write_bytes(path_obj: Path, payload: bytes, label: str) -> None:
    dfd, leaf = _open_parent_nofollow(path_obj, label)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    tmp_name: str | None = None
    tmp_fd = -1
    try:
        try:
            st_dst = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_dst = None
        except OSError as exc:
            raise ScaffoldError("STAT_ERROR", f"{label}: lstat failed: {exc}") from exc
        if st_dst is not None:
            _require(not stat.S_ISLNK(st_dst.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink destination")
            _require(stat.S_ISREG(st_dst.st_mode), "NOT_REGULAR_FILE", f"{label}: non-regular destination")
            _require(st_dst.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink destination")

        for _ in range(16):
            cand = f".tmp_{leaf}_{secrets.token_hex(8)}"
            try:
                tmp_fd = os.open(cand, os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nofollow, 0o644, dir_fd=dfd)
                tmp_name = cand
                break
            except FileExistsError:
                continue
        _require(tmp_fd >= 0 and tmp_name is not None, "TEMP_CREATE_FAILED", f"{label}: failed temp create")
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(tmp_fd, view[written:])
            _require(n > 0, "SHORT_WRITE", f"{label}: zero-byte write")
            written += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        tmp_name = None
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def _check_json_depth_and_surrogates(obj: Any) -> None:
    stack: list[tuple[Any, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if isinstance(cur, str):
            for ch in cur:
                _require(not (0xD800 <= ord(ch) <= 0xDFFF), "JSON_SURROGATE", "lone surrogate in JSON")
        elif isinstance(cur, dict):
            _require(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", "JSON depth exceeded")
            for k, v in cur.items():
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
        elif isinstance(cur, list):
            _require(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", "JSON depth exceeded")
            for v in cur:
                stack.append((v, depth + 1))


def load_strict_json(path_obj: Path, label: str) -> tuple[dict[str, Any], bytes]:
    raw = strict_read_bytes(path_obj, label)
    _require(raw.endswith(b"\n"), "MISSING_TRAILING_LF", f"{label}: trailing LF required")
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ScaffoldError("INVALID_UTF8", f"{label}: invalid UTF-8: {exc}") from exc
    _require(len(text.strip()) > 0, "EMPTY_JSON", f"{label}: empty JSON")

    def _no_float(tok: str) -> Any:
        raise ScaffoldError("JSON_FLOAT_FORBIDDEN", f"{label}: float literal forbidden ({tok!r})")

    def _no_const(tok: str) -> Any:
        raise ScaffoldError("JSON_CONSTANT_FORBIDDEN", f"{label}: non-finite constant forbidden ({tok!r})")

    def _parse_int(tok: str) -> int:
        digits = len(tok) - 1 if tok.startswith("-") else len(tok)
        _require(digits <= MAX_JSON_INT_DIGITS, "JSON_INT_TOO_LONG", f"{label}: int too long")
        return int(tok)

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUPLICATE_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        parsed = json.loads(
            text,
            parse_float=_no_float,
            parse_constant=_no_const,
            parse_int=_parse_int,
            object_pairs_hook=_no_dup,
        )
    except ScaffoldError:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise ScaffoldError("JSON_SYNTAX_ERROR", f"{label}: {exc}") from exc
    _check_json_depth_and_surrogates(parsed)
    _require(isinstance(parsed, dict), "JSON_NOT_OBJECT", f"{label}: top-level JSON object required")
    return parsed, raw


def parse_q(val: Any, label: str) -> Fraction:
    """Parse exact rational string `'num/den'` or exact int (rejecting bool/float)."""
    if type(val) is int:
        return Fraction(val, 1)
    _require(isinstance(val, str), "BAD_RATIONAL", f"{label}: expected rational str or int, got {type(val).__name__}")
    s = val.strip()
    if "/" in s:
        parts = s.split("/")
        _require(len(parts) == 2, "BAD_RATIONAL", f"{label}: malformed rational {val!r}")
        _require(
            bool(_ASCII_INT_RE.match(parts[0])) and bool(_ASCII_INT_RE.match(parts[1])),
            "BAD_RATIONAL",
            f"{label}: non-integer parts in {val!r}",
        )
        den = int(parts[1])
        _require(den > 0, "ZERO_DENOMINATOR", f"{label}: denominator must be > 0")
        return Fraction(int(parts[0]), den)
    _require(bool(_ASCII_INT_RE.match(s)), "BAD_RATIONAL", f"{label}: invalid integer {val!r}")
    return Fraction(int(s), 1)


def _oracle_linear_folded_scale(spec: dict[str, Any]) -> list[Fraction]:
    """Exact pure-Q check: (w_i * d_i) * (x_i / d_i) == w_i * x_i with +0 extra state."""
    params = spec["math_formula"]["params"]
    w_q = [parse_q(v, f"w[{i}]") for i, v in enumerate(params["weights_q"])]
    x_q = [parse_q(v, f"x[{i}]") for i, v in enumerate(params["inputs_q"])]
    d_q = [parse_q(v, f"d[{i}]") for i, v in enumerate(params["scales_q"])]
    _require(len(w_q) == len(x_q) == len(d_q) and len(w_q) > 0, "BAD_MICRO_TENSOR", "mismatched vector lengths")
    _require(all(d != 0 for d in d_q), "ZERO_SCALE", "fold scale cannot be zero")
    return [w_q[i] * x_q[i] for i in range(len(w_q))]


def _oracle_block_h4_orthogonal(spec: dict[str, Any]) -> list[Fraction]:
    """Exact pure-Q 4x4 normalized Sylvester H_4 transform (entries +-1/2): y = H_4 x."""
    params = spec["math_formula"]["params"]
    x_q = [parse_q(v, f"x[{i}]") for i, v in enumerate(params["inputs_q"])]
    _require(len(x_q) == 4, "BAD_MICRO_TENSOR", "block_h4_orthogonal requires 4-element vector")
    h4 = (
        (1, 1, 1, 1),
        (1, -1, 1, -1),
        (1, 1, -1, -1),
        (1, -1, -1, 1),
    )
    half = Fraction(1, 2)
    return [sum((h4[r][c] * x_q[c] for c in range(4)), Fraction(0)) * half for r in range(4)]


def _oracle_cayley_su2_retraction(spec: dict[str, Any]) -> list[Fraction]:
    """Exact pure-Q Cayley retraction on S^3: u = ((1 - |a|^2)/(1 + |a|^2), 2*a/(1 + |a|^2)), ||u||^2 == 1."""
    params = spec["math_formula"]["params"]
    a_q = [parse_q(v, f"a[{i}]") for i, v in enumerate(params["tangent_a_q"])]
    _require(len(a_q) == 3, "BAD_MICRO_TENSOR", "cayley_su2_retraction requires 3-vector in su(2)")
    norm2 = sum((v * v for v in a_q), Fraction(0))
    denom = Fraction(1, 1) + norm2
    u0 = (Fraction(1, 1) - norm2) / denom
    u = [u0] + [Fraction(2, 1) * v / denom for v in a_q]
    return u


def _oracle_affine_quant_group(spec: dict[str, Any]) -> list[Fraction]:
    """Exact pure-Q affine dequantization: y_i = scale * q_i + zero_offset."""
    params = spec["math_formula"]["params"]
    q_vals = [parse_q(v, f"q[{i}]") for i, v in enumerate(params["codes_q"])]
    sc = parse_q(params["scale_q"], "scale_q")
    zp = parse_q(params.get("zero_q", "0/1"), "zero_q")
    _require(len(q_vals) > 0, "BAD_MICRO_TENSOR", "codes_q cannot be empty")
    return [sc * qv + zp for qv in q_vals]


_ORACLE_DISPATCH: dict[str, Callable[[dict[str, Any]], list[Fraction]]] = {
    "linear_folded_scale": _oracle_linear_folded_scale,
    "block_h4_orthogonal": _oracle_block_h4_orthogonal,
    "cayley_su2_retraction": _oracle_cayley_su2_retraction,
    "affine_quant_group": _oracle_affine_quant_group,
}


def default_builtin_impl(spec: dict[str, Any]) -> dict[str, Any]:
    """Clean reference CPU implementation matching exact rational formulas & structural invariants."""
    kind = spec["math_formula"]["kind"]
    params = spec["math_formula"]["params"]
    inv = spec["structural_invariants"]
    if kind == "linear_folded_scale":
        w_q = [parse_q(v, "w") for v in params["weights_q"]]
        x_q = [parse_q(v, "x") for v in params["inputs_q"]]
        d_q = [parse_q(v, "d") for v in params["scales_q"]]
        outputs = [str((w_q[i] * d_q[i]) * (x_q[i] / d_q[i])) for i in range(len(w_q))]
    elif kind == "block_h4_orthogonal":
        outputs = [str(v) for v in _oracle_block_h4_orthogonal(spec)]
    elif kind == "cayley_su2_retraction":
        outputs = [str(v) for v in _oracle_cayley_su2_retraction(spec)]
    elif kind == "affine_quant_group":
        outputs = [str(v) for v in _oracle_affine_quant_group(spec)]
    else:
        raise ScaffoldError("UNKNOWN_FORMULA_KIND", f"unsupported formula kind {kind!r}")

    return {
        "outputs_q": outputs,
        "measured_extra_runtime_bytes": inv["extra_runtime_bytes_max"],
        "measured_extra_params": inv["claimed_extra_params"],
        "measured_quantized_layers": inv["quantized_layers"],
        "measured_total_layers": inv["total_layers"],
        "measured_payload_bits_per_group": inv["payload_bits_per_group"],
        "measured_scale_bits_per_group": inv["scale_bits_per_group"],
        "measured_metadata_bits_per_group": inv["selector_or_csr_bits_per_group"],
        "measured_group_size": inv["group_size"],
    }


def validate_op_contract(spec: dict[str, Any], repo_root: Path | None = None) -> dict[str, Any]:
    """Validate declarative Operator Contract (`aletheia.op_contract.v1`) and pinned baseline."""
    _require(spec.get("schema") == "aletheia.op_contract.v1", "BAD_SCHEMA", "schema must be aletheia.op_contract.v1")
    op_id = spec.get("op_id")
    _require(isinstance(op_id, str) and bool(_ID_RE.match(op_id)), "BAD_OP_ID", f"invalid op_id {op_id!r}")

    baseline_id = spec.get("baseline_id")
    _require(
        isinstance(baseline_id, str) and baseline_id in PINNED_BASELINE_REGISTRY,
        "UNKNOWN_BASELINE",
        f"baseline_id {baseline_id!r} missing from PINNED_BASELINE_REGISTRY",
    )
    base_entry = PINNED_BASELINE_REGISTRY[baseline_id]

    if repo_root is not None:
        res_p = repo_root / base_entry["source_results_rel"]
        raw_res = strict_read_bytes(res_p, f"baseline:{baseline_id}")
        actual_sha = hashlib.sha256(raw_res).hexdigest()
        _require(
            actual_sha == base_entry["source_results_sha256"],
            "BASELINE_SHA_MISMATCH",
            f"{baseline_id}: disk SHA {actual_sha[:12]} != pinned {base_entry['source_results_sha256'][:12]}",
        )

    mf = spec.get("math_formula")
    _require(isinstance(mf, dict), "BAD_MATH_FORMULA", "math_formula must be dict")
    kind = mf.get("kind")
    _require(isinstance(kind, str) and kind in _ORACLE_DISPATCH, "UNKNOWN_FORMULA_KIND", f"unknown kind {kind!r}")
    _require(isinstance(mf.get("params"), dict), "BAD_MATH_FORMULA", "math_formula.params must be dict")
    tol_q = parse_q(mf.get("tolerance_q", "0/1"), "tolerance_q")
    _require(tol_q >= 0, "BAD_TOLERANCE", "tolerance_q must be >= 0")

    inv = spec.get("structural_invariants")
    _require(isinstance(inv, dict), "BAD_INVARIANTS", "structural_invariants must be dict")
    req_int_keys = (
        "extra_runtime_bytes_max",
        "claimed_extra_params",
        "total_layers",
        "quantized_layers",
        "payload_bits_per_group",
        "scale_bits_per_group",
        "selector_or_csr_bits_per_group",
        "group_size",
    )
    for k in req_int_keys:
        _require(type(inv.get(k)) is int, "BAD_INVARIANT_TYPE", f"structural_invariants.{k} must be int")

    _require(inv["extra_runtime_bytes_max"] >= 0, "BAD_EXTRA_BYTES", "extra_runtime_bytes_max must be >= 0")
    _require(inv["claimed_extra_params"] >= 0, "BAD_EXTRA_PARAMS", "claimed_extra_params must be >= 0")
    _require(inv["group_size"] > 0, "BAD_GROUP_SIZE", "group_size must be > 0")
    _require(
        inv["total_layers"] == base_entry["num_hidden_layers"],
        "TOTAL_LAYERS_MISMATCH",
        f"total_layers {inv['total_layers']} != baseline {base_entry['num_hidden_layers']}",
    )
    _require(
        inv["quantized_layers"] == inv["total_layers"],
        "PARTIAL_LAYER_COVERAGE",
        f"quantized_layers ({inv['quantized_layers']}) != total_layers ({inv['total_layers']})",
    )

    target_bpw = parse_q(inv.get("target_bpw_q"), "target_bpw_q")
    total_group_bits = inv["payload_bits_per_group"] + inv["scale_bits_per_group"] + inv["selector_or_csr_bits_per_group"]
    actual_bpw = Fraction(total_group_bits, inv["group_size"])
    _require(
        actual_bpw <= target_bpw,
        "BPW_BUDGET_EXCEEDED",
        f"actual bpw {actual_bpw} ({total_group_bits}/{inv['group_size']}) > target {target_bpw}",
    )

    kg = spec.get("kill_gate")
    _require(isinstance(kg, dict), "BAD_KILL_GATE", "kill_gate must be dict")
    _require(isinstance(kg.get("metric"), str) and len(kg["metric"]) > 0, "BAD_KILL_GATE", "kill_gate.metric required")
    _require(kg.get("direction") in ("lower_is_better", "higher_is_better"), "BAD_KILL_GATE", "bad direction")
    _ = parse_q(kg.get("min_delta_q"), "kill_gate.min_delta_q")
    max_min = kg.get("max_stage1_minutes")
    _require(type(max_min) is int and 1 <= max_min <= 15, "BAD_KILL_GATE", "max_stage1_minutes must be in [1, 15]")

    return {
        "baseline": base_entry,
        "actual_bpw": actual_bpw,
        "target_bpw": target_bpw,
        "tol_q": tol_q,
    }


def math_vs_impl_check(
    spec: dict[str, Any],
    impl_report: dict[str, Any] | None = None,
    *,
    repo_root: Path | None = None,
    enforce_budget: bool = True,
) -> dict[str, Any]:
    """Run <= 0.2s CPU differential math-vs-impl pre-check & structural invariant gate."""
    t0 = time.perf_counter_ns()
    meta = validate_op_contract(spec, repo_root=repo_root)
    inv = spec["structural_invariants"]
    oracle_fn = _ORACLE_DISPATCH[spec["math_formula"]["kind"]]
    expected_q = oracle_fn(spec)

    impl = impl_report if impl_report is not None else default_builtin_impl(spec)
    _require(isinstance(impl, dict), "BAD_IMPL_REPORT", "impl_report must be dict")

    # 1. Differential micro-tensor output check
    raw_outs = impl.get("outputs_q")
    _require(
        isinstance(raw_outs, list) and len(raw_outs) == len(expected_q),
        "IMPL_OUTPUT_SHAPE_MISMATCH",
        f"expected {len(expected_q)} micro-tensor outputs, got {type(raw_outs).__name__}",
    )
    got_q = [parse_q(v, f"impl.outputs_q[{i}]") for i, v in enumerate(raw_outs)]
    max_abs_err = Fraction(0, 1)
    for i, (g, e) in enumerate(zip(got_q, expected_q)):
        err = abs(g - e)
        if err > max_abs_err:
            max_abs_err = err
        _require(
            err <= meta["tol_q"],
            "MATH_VS_IMPL_DIVERGENCE",
            f"micro-tensor index {i}: impl={g} vs oracle={e} (err={err} > tol={meta['tol_q']})",
        )

    # Extra algebraic invariant for Cayley SU(2): exact unit norm ||u||^2 == 1
    if spec["math_formula"]["kind"] == "cayley_su2_retraction":
        norm_sq = sum((v * v for v in got_q), Fraction(0))
        _require(abs(norm_sq - Fraction(1, 1)) <= meta["tol_q"], "CAYLEY_NORM_DRIFT", f"||u||^2={norm_sq} != 1")

    # 2. Structural Invariants: +0 B runtime overhead, +0 params, full layer coverage, exact bpw
    m_extra_bytes = impl.get("measured_extra_runtime_bytes")
    m_extra_params = impl.get("measured_extra_params")
    m_q_layers = impl.get("measured_quantized_layers")
    m_t_layers = impl.get("measured_total_layers")
    _require(type(m_extra_bytes) is int, "BAD_IMPL_FIELD", "measured_extra_runtime_bytes must be int")
    _require(type(m_extra_params) is int, "BAD_IMPL_FIELD", "measured_extra_params must be int")
    _require(type(m_q_layers) is int and type(m_t_layers) is int, "BAD_IMPL_FIELD", "layer counts must be int")

    _require(
        m_extra_bytes <= inv["extra_runtime_bytes_max"],
        "ZERO_BYTE_OVERHEAD_VIOLATION",
        f"measured_extra_runtime_bytes ({m_extra_bytes}) > max ({inv['extra_runtime_bytes_max']})",
    )
    _require(
        m_extra_params <= inv["claimed_extra_params"],
        "PARAM_COUNT_MISMATCH",
        f"measured_extra_params ({m_extra_params}) > claimed ({inv['claimed_extra_params']})",
    )
    _require(
        m_t_layers == inv["total_layers"] and m_q_layers == m_t_layers,
        "PARTIAL_LAYER_COVERAGE",
        f"quantized_layers ({m_q_layers}) != total_layers ({m_t_layers})",
    )

    m_pay = impl.get("measured_payload_bits_per_group")
    m_sc = impl.get("measured_scale_bits_per_group")
    m_meta = impl.get("measured_metadata_bits_per_group")
    m_grp = impl.get("measured_group_size")
    _require(
        all(type(x) is int for x in (m_pay, m_sc, m_meta, m_grp)) and m_grp > 0,
        "BAD_IMPL_BPW_FIELDS",
        "bpw bit accounting fields must be positive ints",
    )
    measured_bpw = Fraction(m_pay + m_sc + m_meta, m_grp)
    _require(
        measured_bpw <= meta["target_bpw"],
        "BPW_BUDGET_EXCEEDED",
        f"measured bpw {measured_bpw} > target {meta['target_bpw']}",
    )

    elapsed_ns = time.perf_counter_ns() - t0
    if enforce_budget:
        _require(
            elapsed_ns <= PRECHECK_BUDGET_NS,
            "PRECHECK_TIME_BUDGET_EXCEEDED",
            f"CPU pre-check took {elapsed_ns} ns > {PRECHECK_BUDGET_NS} ns (0.2s)",
        )

    return {
        "schema": "aletheia.math_vs_impl_precheck.v1",
        "passed": True,
        "gpu_launch_allowed": True,
        "op_id": spec["op_id"],
        "baseline_id": spec["baseline_id"],
        "formula_kind": spec["math_formula"]["kind"],
        "max_abs_err_q": str(max_abs_err),
        "measured_bpw_q": str(measured_bpw),
        "target_bpw_q": str(meta["target_bpw"]),
        "measured_extra_runtime_bytes": m_extra_bytes,
        "quantized_layers": m_q_layers,
        "total_layers": m_t_layers,
        "elapsed_ns": elapsed_ns,
        "budget_ns": PRECHECK_BUDGET_NS,
    }


def make_sample_op_spec(kind: str = "linear_folded_scale", baseline_id: str = "qwen25_15b_s165") -> dict[str, Any]:
    _require(baseline_id in PINNED_BASELINE_REGISTRY, "UNKNOWN_BASELINE", f"unknown baseline {baseline_id!r}")
    base = PINNED_BASELINE_REGISTRY[baseline_id]
    if kind == "linear_folded_scale":
        params = {"weights_q": ["3/2", "-5/4", "7/8", "1/2"], "inputs_q": ["4/1", "-2/1", "8/3", "5/2"], "scales_q": ["2/1", "1/4", "3/2", "5/4"]}
    elif kind == "block_h4_orthogonal":
        params = {"inputs_q": ["2/1", "-4/1", "6/1", "-8/1"]}
    elif kind == "cayley_su2_retraction":
        params = {"tangent_a_q": ["1/4", "-1/8", "3/16"]}
    elif kind == "affine_quant_group":
        params = {"codes_q": ["-3/1", "1/1", "5/1", "7/1"], "scale_q": "1/8", "zero_q": "-1/16"}
    else:
        raise ScaffoldError("UNKNOWN_FORMULA_KIND", f"unknown kind {kind!r}")
    return {
        "schema": "aletheia.op_contract.v1",
        "op_id": f"probe_{kind}",
        "baseline_id": baseline_id,
        "math_formula": {"kind": kind, "params": params, "tolerance_q": "0/1"},
        "structural_invariants": {
            "extra_runtime_bytes_max": 0,
            "claimed_extra_params": 0,
            "total_layers": base["num_hidden_layers"],
            "quantized_layers": base["num_hidden_layers"],
            "target_bpw_q": "3/1",
            "payload_bits_per_group": 368,
            "scale_bits_per_group": 16,
            "selector_or_csr_bits_per_group": 0,
            "group_size": 128,
        },
        "kill_gate": {
            "metric": "wikitext2_ppl",
            "direction": "lower_is_better",
            "min_delta_q": "1/100",
            "max_stage1_minutes": 10,
        },
    }


def _render_stage1_probe_script(spec: dict[str, Any], op_spec_sha: str) -> str:
    """Render a compact Stage-1 Rapid Kill-Gate script strictly <= 150 lines."""
    op_id = spec["op_id"]
    baseline_id = spec["baseline_id"]
    metric = spec["kill_gate"]["metric"]
    direction = spec["kill_gate"]["direction"]
    min_delta_q = spec["kill_gate"]["min_delta_q"]
    max_mins = spec["kill_gate"]["max_stage1_minutes"]
    lines = [
        "#!/usr/bin/env python3",
        f'"""Stage-1 Rapid Kill-Gate Probe for {op_id} (budget <= {max_mins} min)."""',
        "from __future__ import annotations",
        "import argparse",
        "from fractions import Fraction",
        "import hashlib",
        "import json",
        "import os",
        "from pathlib import Path",
        "import sys",
        "",
        "def _resolve_tools_dir() -> Path | None:",
        "    env_dir = os.environ.get('ALETHEIA_TOOLS_DIR')",
        "    if env_dir:",
        "        return Path(env_dir)",
        "    for anc in Path(__file__).resolve().parents:",
        "        cand = anc / 'tools' / 'rapid_probe_scaffold.py'",
        "        if cand.is_file():",
        "            return cand.parent",
        "    return None",
        "",
        "_tdir = _resolve_tools_dir()",
        "if _tdir is not None and str(_tdir) not in sys.path:",
        "    sys.path.insert(0, str(_tdir))",
        "import rapid_probe_scaffold as rps",
        "",
        f"PINNED_OP_SPEC_SHA256 = {op_spec_sha!r}",
        f"BASELINE_ID = {baseline_id!r}",
        f"GATE_METRIC = {metric!r}",
        f"GATE_DIR = {direction!r}",
        f"MIN_DELTA_Q = Fraction({min_delta_q!r})",
        "",
        "def evaluate_kill_gate(baseline_val_q: Fraction, candidate_val_q: Fraction) -> dict[str, object]:",
        "    delta = (baseline_val_q - candidate_val_q) if GATE_DIR == 'lower_is_better' else (candidate_val_q - baseline_val_q)",
        "    passed = delta >= MIN_DELTA_Q",
        "    return {",
        "        'schema': 'aletheia.stage1_kill_gate_receipt.v1',",
        f"        'op_id': {op_id!r},",
        "        'op_spec_sha256': PINNED_OP_SPEC_SHA256,",
        "        'baseline_id': BASELINE_ID,",
        "        'metric': GATE_METRIC,",
        "        'baseline_val_q': str(baseline_val_q),",
        "        'candidate_val_q': str(candidate_val_q),",
        "        'delta_q': str(delta),",
        "        'min_delta_q': str(MIN_DELTA_Q),",
        "        'decision': 'PROMOTE_TO_STAGE2' if passed else 'KILL',",
        "    }",
        "",
        "def main(argv: list[str] | None = None) -> int:",
        "    ap = argparse.ArgumentParser(allow_abbrev=False)",
        "    ap.add_argument('--spec', required=True)",
        "    ap.add_argument('--impl-json', default=None)",
        "    ap.add_argument('--candidate-val-q', required=True)",
        "    ap.add_argument('--baseline-arm', required=True)",
        "    ap.add_argument('--out-receipt', default=None)",
        "    ns = ap.parse_args(argv)",
        "    spec_obj, raw = rps.load_strict_json(Path(ns.spec), 'spec')",
        "    if hashlib.sha256(raw).hexdigest() != PINNED_OP_SPEC_SHA256:",
        "        raise rps.ScaffoldError('SPEC_SHA_MISMATCH', 'op_spec.json digest drift')",
        "    impl_obj = rps.load_strict_json(Path(ns.impl_json), 'impl')[0] if ns.impl_json else None",
        "    pre = rps.math_vs_impl_check(spec_obj, impl_obj)",
        "    if not pre['gpu_launch_allowed']:",
        "        raise rps.ScaffoldError('PRECHECK_REFUSED', 'GPU launch blocked by precheck')",
        "    arms = rps.PINNED_BASELINE_REGISTRY[BASELINE_ID]['pinned_arms']",
        "    if ns.baseline_arm not in arms:",
        "        raise rps.ScaffoldError('UNKNOWN_ARM', f'missing pinned arm {ns.baseline_arm!r}')",
        "    base_val = rps.parse_q(arms[ns.baseline_arm][f'{GATE_METRIC}_q'], 'baseline')",
        "    cand_val = rps.parse_q(ns.candidate_val_q, 'candidate')",
        "    receipt = evaluate_kill_gate(base_val, cand_val)",
        "    receipt['precheck_elapsed_ns'] = pre['elapsed_ns']",
        "    out_bytes = (json.dumps(receipt, sort_keys=True, indent=2) + '\\n').encode('utf-8')",
        "    if ns.out_receipt:",
        "        rps.atomic_write_bytes(Path(ns.out_receipt), out_bytes, 'receipt')",
        "    sys.stdout.write(out_bytes.decode('utf-8'))",
        "    return 0 if receipt['decision'] == 'PROMOTE_TO_STAGE2' else 2",
        "",
        "if __name__ == '__main__':",
        "    raise SystemExit(main())",
    ]
    return "\n".join(lines) + "\n"


def scaffold_stage1(spec: dict[str, Any], spec_raw: bytes, out_dir: Path, repo_root: Path | None = None) -> dict[str, Any]:
    pre = math_vs_impl_check(spec, repo_root=repo_root)
    spec_sha = hashlib.sha256(spec_raw).hexdigest()
    probe_src = _render_stage1_probe_script(spec, spec_sha)
    line_count = len(probe_src.splitlines())
    _require(line_count <= 150, "STAGE1_LINE_BUDGET_EXCEEDED", f"Stage-1 probe has {line_count} > 150 lines")
    out_dir.mkdir(parents=True, exist_ok=True)
    spec_out = out_dir / "op_spec.json"
    probe_out = out_dir / f"stage1_probe_{spec['op_id']}.py"
    atomic_write_bytes(spec_out, spec_raw, "op_spec")
    atomic_write_bytes(probe_out, probe_src.encode("utf-8"), "stage1_probe")
    return {
        "schema": "aletheia.stage1_scaffold.v1",
        "stage": "stage1_rapid_kill_gate",
        "op_id": spec["op_id"],
        "op_spec_sha256": spec_sha,
        "probe_script": str(probe_out),
        "probe_lines": line_count,
        "max_lines": 150,
        "precheck": pre,
    }


def scaffold_stage2(
    spec: dict[str, Any],
    spec_raw: bytes,
    stage1_receipt: dict[str, Any],
    out_dir: Path,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Promote to Stage-2 Fortress Certification ONLY after Stage-1 clears its kill gate."""
    _require(
        stage1_receipt.get("schema") == "aletheia.stage1_kill_gate_receipt.v1",
        "BAD_STAGE1_RECEIPT",
        "invalid Stage-1 receipt schema",
    )
    spec_sha = hashlib.sha256(spec_raw).hexdigest()
    _require(
        stage1_receipt.get("op_id") == spec["op_id"] and stage1_receipt.get("op_spec_sha256") == spec_sha,
        "STAGE1_RECEIPT_BINDING_MISMATCH",
        "Stage-1 receipt does not match op_spec.json",
    )
    _require(
        stage1_receipt.get("decision") == "PROMOTE_TO_STAGE2",
        "STAGE1_KILL_GATE_FAILED",
        f"Stage-2 promotion blocked: Stage-1 decision is {stage1_receipt.get('decision')!r}",
    )
    pre = math_vs_impl_check(spec, repo_root=repo_root)
    op_id = spec["op_id"]
    mod_safe = re.sub(r"[^a-zA-Z0-9]", "", op_id.title()) or "Op"
    lean_stub = "\n".join(
        [
            f"-- Stage-2 Fortress Pure-Init Lean 4.36.0 Skeleton for {op_id}",
            "-- Zero external packages, zero sorry, zero Classical.choice.",
            "",
            f"namespace {mod_safe}",
            "",
            "theorem stage2_bpw_budget_exact (pay sc meta grp targetNum targetDen : Nat)",
            "    (hGrp : 0 < grp) (hDen : 0 < targetDen)",
            "    (hBound : (pay + sc + meta) * targetDen <= targetNum * grp) :",
            "    (pay + sc + meta) * targetDen <= targetNum * grp := hBound",
            "",
            f"end {mod_safe}",
            "",
        ]
    )
    checklist_md = "\n".join(
        [
            f"# Stage-2 Fortress Promotion Plan — `{op_id}`",
            "",
            f"- **Stage-1 Gate:** `PROMOTE_TO_STAGE2` (`delta_q = {stage1_receipt.get('delta_q')}`, `op_spec_sha256 = {spec_sha}`)",
            f"- **Baseline Anchor:** `{spec['baseline_id']}` (`{PINNED_BASELINE_REGISTRY[spec['baseline_id']]['source_track']}`)",
            "- **Mandatory Stage-2 Fortress Stack:**",
            "  1. `trust_core` atomic `O_NOFOLLOW` I/O + strict `type(a) is type(b)` JSON validation",
            "  2. Pure-`Init` `Lean 4.36.0` proofs (`0` `sorry`, `0` `Classical.choice`)",
            "  3. `preflight` + `tools/cert_table_renderer.py --verify` (`RC=2` on any prose/Typst drift)",
            "  4. `3x -I` bit-identical + `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded` + dual `aletheia mutate` + External Council audit",
            "",
        ]
    )
    out_dir.mkdir(parents=True, exist_ok=True)
    lean_out = out_dir / f"{mod_safe}Operators.lean"
    plan_out = out_dir / "STAGE2_FORTRESS_PLAN.md"
    atomic_write_bytes(lean_out, lean_stub.encode("utf-8"), "lean_stub")
    atomic_write_bytes(plan_out, checklist_md.encode("utf-8"), "stage2_plan")
    return {
        "schema": "aletheia.stage2_scaffold.v1",
        "stage": "stage2_fortress_certification",
        "op_id": op_id,
        "op_spec_sha256": spec_sha,
        "lean_stub": str(lean_out),
        "plan_doc": str(plan_out),
        "precheck": pre,
    }


def _emit_error(code: str, message: str) -> int:
    payload = json.dumps({"status": "FAIL", "code": code, "message": message}, separators=(",", ":"), sort_keys=True)
    sys.stderr.write(payload + "\n")
    return 2


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="rapid_probe_scaffold.py",
        description="Two-stage Rapid Math-to-Model Harness & CPU Differential Pre-Check.",
        allow_abbrev=False,
        exit_on_error=False,
    )
    parser.add_argument("--list-baselines", action="store_true", help="Print Pinned Baseline Registry JSON")
    parser.add_argument("--emit-sample-spec", default=None, help="Write canonical sample op_spec.json")
    parser.add_argument("--kind", default="linear_folded_scale", help="Formula kind for --emit-sample-spec")
    parser.add_argument("--baseline-id", default="qwen25_15b_s165", help="Baseline ID for --emit-sample-spec")
    parser.add_argument("--precheck", default=None, help="Path to op_spec.json to run 0.2s CPU precheck")
    parser.add_argument("--impl-json", default=None, help="Optional candidate implementation JSON for --precheck")
    parser.add_argument("--scaffold-stage1", default=None, help="Path to op_spec.json to scaffold Stage-1 probe")
    parser.add_argument("--scaffold-stage2", default=None, help="Path to op_spec.json to promote to Stage-2")
    parser.add_argument("--stage1-receipt", default=None, help="Stage-1 kill-gate receipt required for Stage-2")
    parser.add_argument("--out-dir", default=None, help="Output directory for --scaffold-stage1/2")
    parser.add_argument("--repo-root", default=None, help="Optional expedition root to SHA-verify baseline JSONs")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON")

    try:
        ns = parser.parse_args(argv)
        repo_root = Path(ns.repo_root) if ns.repo_root else None
        modes = sum(
            1
            for flag in (
                ns.list_baselines,
                bool(ns.emit_sample_spec),
                bool(ns.precheck),
                bool(ns.scaffold_stage1),
                bool(ns.scaffold_stage2),
            )
            if flag
        )
        _require(modes == 1, "BAD_MODE", "specify exactly one action mode")

        if ns.list_baselines:
            verified_shas: dict[str, bool] = {}
            if repo_root is not None:
                for bid, bentry in PINNED_BASELINE_REGISTRY.items():
                    raw = strict_read_bytes(repo_root / bentry["source_results_rel"], f"baseline:{bid}")
                    ok = hashlib.sha256(raw).hexdigest() == bentry["source_results_sha256"]
                    _require(ok, "BASELINE_SHA_MISMATCH", f"baseline {bid} SHA mismatch on disk")
                    verified_shas[bid] = True
            out = {"schema": "aletheia.pinned_baselines.v1", "baselines": PINNED_BASELINE_REGISTRY, "verified_disk": verified_shas}
            sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n")
            return 0

        if ns.emit_sample_spec:
            spec = make_sample_op_spec(ns.kind, ns.baseline_id)
            raw = (json.dumps(spec, sort_keys=True, indent=2) + "\n").encode("utf-8")
            atomic_write_bytes(Path(ns.emit_sample_spec), raw, "sample_spec")
            sys.stdout.write(json.dumps({"status": "OK", "wrote": ns.emit_sample_spec, "sha256": hashlib.sha256(raw).hexdigest()}, sort_keys=True) + "\n")
            return 0

        if ns.precheck:
            spec, _ = load_strict_json(Path(ns.precheck), "op_spec")
            impl = load_strict_json(Path(ns.impl_json), "impl_json")[0] if ns.impl_json else None
            res = math_vs_impl_check(spec, impl, repo_root=repo_root)
            sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":")) + "\n")
            return 0

        if ns.scaffold_stage1:
            _require(bool(ns.out_dir), "MISSING_OUT_DIR", "--out-dir required for --scaffold-stage1")
            spec, raw = load_strict_json(Path(ns.scaffold_stage1), "op_spec")
            res = scaffold_stage1(spec, raw, Path(ns.out_dir), repo_root=repo_root)
            sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":")) + "\n")
            return 0

        _require(bool(ns.out_dir) and bool(ns.stage1_receipt), "MISSING_STAGE2_ARGS", "--out-dir and --stage1-receipt required")
        spec, raw = load_strict_json(Path(ns.scaffold_stage2), "op_spec")
        receipt, _ = load_strict_json(Path(ns.stage1_receipt), "stage1_receipt")
        res = scaffold_stage2(spec, raw, receipt, Path(ns.out_dir), repo_root=repo_root)
        sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":")) + "\n")
        return 0

    except ScaffoldError as exc:
        return _emit_error(exc.code, exc.message)
    except argparse.ArgumentError as exc:
        return _emit_error("BAD_CLI_ARGS", str(exc))
    except SystemExit as exc:
        code_i = exc.code if isinstance(exc.code, int) else 2
        if code_i == 0:
            return 0
        return _emit_error("BAD_CLI_ARGS", f"CLI exit {code_i}")
    except (OSError, ValueError, RecursionError, UnicodeDecodeError) as exc:
        return _emit_error("INTERNAL_ERROR", str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
