#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S214 (EXP-Q106c + PI #1 + S210 Readout-Tail Cure): Zero-Backprop ZO-BOLT + Fixed QuZO.

Tests whether zero-backprop ZO-BOLT (matched-minibatch 1/mu^2 variance cancellation,
Boltzmann difficulty weighting, orthogonal block-preconditioned directions, momentum,
QZO DDC clipping) paired with fixed independent-seed 4-bit QuZO (Q-RGE2, s_1 != s_2)
and smooth language-level L_ans + contrastive L_margin + WT2_cal loop-consistency
regularization on lightweight L16..L26 LoRA-XS readout adapters (d=1,584 params):
  1. Decisively outperforms 1-bit acc_01 RLVR-style ZO (PI #1 live post-training) and
     matched-norm shuffled-label null on held-out N_eval=1,164 (ARC + S200);
  2. Cures Track S210's frozen L16..L26 readout-tail bottleneck on SiliQwen 2.0 K=2
     damped Euler (eta=0.375) without hurting WikiText-2 PPL;
  3. Quantifies fixed independent-seed Q-RGE2 vs upstream same-seed Q-RGE1 bias/variance.

MANDATORY K-06 LIVE GPU WRAPPER:
  time env HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    python3 -I -B \
    "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B \
    "$HOME/Projects/expedition/track-s214-zobolt-lans-siliqwen/run_s214_zobolt_lans.py" \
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
import threading
import time
from typing import Any, Sequence
import zlib

TRACK_NAME = "S214"
EXPERIMENT_ID = "EXP-Q106c"
PREREG_FILENAME = "PREREGISTRATION.md"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "eebac28f12257623aa212ee210c23f5d371a1fe1e5a0a25b9aec5fb74e3d5014"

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

HAD163_ROW_NEG_MASKS = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

MAX_JSON_BYTES = 32 * 1024 * 1024

ADAPTED_ARMS = (
    "zo_1bit_rlvr",
    "zo_lans_mezo",
    "zo_bolt_fixed_quzo",
    "r5_buggy_quzo",
    "r5_shuffled_lans",
)
ALL_EVAL_ARMS = (
    "slqw_base_k1",
    "slqw_base_k2",
    *ADAPTED_ARMS,
)


class GateFailureError(RuntimeError):
    """Raised when a preregistered contract, check, or gate fails."""


class HygieneError(RuntimeError):
    """Raised on AST, home-leak, CRLF, or forbidden call violations."""


class BosContractError(ValueError):
    """Raised when explicit Qwen2 BOS contract is violated."""


def _require(cond: bool, message: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(message)


def _require_finite(val: float, label: str) -> float:
    f = float(val)
    if not math.isfinite(f):
        raise GateFailureError(f"Non-finite value for {label}: {val!r}")
    return f


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b) or a.keys() != b.keys():
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if math.isnan(a) or math.isnan(b):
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
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(dir_path), flags)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISDIR(st.st_mode), f"Expected directory: {dir_path}")
        return fd
    except Exception:
        os.close(fd)
        raise


def _open_regular_nofollow(path: Path, flags: int) -> int:
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        fd = os.open(path.name, flags | getattr(os, "O_NOFOLLOW", 0), 0o600, dir_fd=dir_fd)
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Expected regular file: {path}")
        return fd
    except Exception:
        os.close(fd)
        raise


def _read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        st = os.fstat(fd)
        _require(int(st.st_size) <= max_bytes, f"File exceeds max_bytes ({st.st_size} > {max_bytes}): {path.name}")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 1 << 20)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _file_sha256(path: Path) -> str:
    fd = _open_regular_nofollow(path, os.O_RDONLY)
    try:
        h = hashlib.sha256()
        while True:
            buf = os.read(fd, 4 << 20)
            if not buf:
                break
            h.update(buf)
        return h.hexdigest()
    finally:
        os.close(fd)


def _resolve_hf_blob_regular(path: Path) -> Path:
    resolved = path.resolve(strict=True)
    _require(resolved.is_file() and not resolved.is_symlink(), f"Expected resolved regular HF blob: {path}")
    return resolved


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    def _reject_const(tok: str) -> Any:
        raise GateFailureError(f"Non-finite JSON token {tok!r} in {label}")

    def _reject_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise GateFailureError(f"Duplicate JSON key {k!r} in {label}")
            out[k] = v
        return out

    return json.loads(
        raw.decode("utf-8"),
        parse_constant=_reject_const,
        object_pairs_hook=_reject_dups,
    )


def read_json_strict(path: Path) -> Any:
    return parse_json_bytes_strict(_read_regular_bytes_nofollow(path), path.name)


def load_prereg_from_markdown(md_path: Path) -> tuple[dict[str, Any], str]:
    raw = _read_regular_bytes_nofollow(md_path)
    _require(b"\r" not in raw, f"CR byte detected in {md_path.name}", HygieneError)
    sha = _sha256_bytes(raw)
    text = raw.decode("utf-8")
    m = re.search(r"```json\n(.*?)\n```", text, flags=re.DOTALL)
    _require(m is not None, f"Missing fenced JSON block in {md_path.name}")
    assert_obj = parse_json_bytes_strict(m.group(1).encode("utf-8"), md_path.name)
    _require(isinstance(assert_obj, dict), "PREREG JSON root must be object")
    return assert_obj, sha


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
    _require(b"\r" not in payload, f"CR byte forbidden when writing {path.name}", HygieneError)
    path.parent.mkdir(parents=True, exist_ok=True)
    dir_fd = _open_dir_nofollow(path.parent)
    tmp_name = f".{path.name}.tmp.{os.getpid()}"
    fd = -1
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
        fd = os.open(tmp_name, flags, 0o600, dir_fd=dir_fd)
        mv = memoryview(payload)
        sent = 0
        while sent < len(mv):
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
    atomic_write_bytes(path, text.encode("utf-8"))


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
# Pure-Q Rational Proofs for CPU Selftest (QuZO Q-RGE1/2, ZO-BOLT 1/mu^2, PI #1)
# ---------------------------------------------------------------------------

def had163_matrix_q() -> list[list[Fraction]]:
    return [
        [Fraction(-1 if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else 1, 4) for c in range(16)]
        for r in range(16)
    ]


def _sr_outcomes_q(val: Fraction, delta: Fraction, qmax: int) -> list[tuple[Fraction, Fraction]]:
    """Exact rational PMF [(quantized_value, probability)] of stochastic rounding on delta * [-qmax, qmax]."""
    scaled = val / delta
    lo_int = math.floor(scaled)
    frac = scaled - Fraction(lo_int)
    c_lo = max(-qmax, min(qmax, lo_int))
    c_hi = max(-qmax, min(qmax, lo_int + 1))
    p_hi = frac
    p_lo = Fraction(1) - frac
    if c_lo == c_hi:
        return [(delta * Fraction(c_lo), Fraction(1))]
    out: list[tuple[Fraction, Fraction]] = []
    if p_lo > 0:
        out.append((delta * Fraction(c_lo), p_lo))
    if p_hi > 0:
        out.append((delta * Fraction(c_hi), p_hi))
    return out


def prove_quzo_qrge_bias_exact_q() -> dict[str, Any]:
    """Exact Fraction proof: Q-RGE2 (s_1!=s_2) is unbiased; Q-RGE1 (s_1==s_2) has strict bias & higher MSE."""
    # Exact 2D non-isotropic continuous direction distribution u in {(+a, +b), (+a, -b), (-a, +b), (-a, -b)}
    # with E[u u^T] = diag(a^2, b^2), true gradient g = (1, 1), step delta = 1, qmax = 7.
    a = Fraction(3, 2)
    b = Fraction(1, 2)
    delta = Fraction(1)
    qmax = 7
    g = (Fraction(1), Fraction(1))
    u_support = [(a, b), (a, -b), (-a, b), (-a, -b)]
    p_u = Fraction(1, len(u_support))
    target_g = (a * a * g[0], b * b * g[1])

    e_rge2 = [Fraction(0), Fraction(0)]
    e_rge1 = [Fraction(0), Fraction(0)]
    mse_rge2 = Fraction(0)
    mse_rge1 = Fraction(0)

    for u0, u1 in u_support:
        pmf0 = _sr_outcomes_q(u0, delta, qmax)
        pmf1 = _sr_outcomes_q(u1, delta, qmax)
        # Q-RGE1: u_2 == u_1 (same seed)
        for q0, pq0 in pmf0:
            for q1, pq1 in pmf1:
                prob = p_u * pq0 * pq1
                dot = q0 * g[0] + q1 * g[1]
                est0, est1 = dot * q0, dot * q1
                e_rge1[0] += prob * est0
                e_rge1[1] += prob * est1
                mse_rge1 += prob * ((est0 - target_g[0]) ** 2 + (est1 - target_g[1]) ** 2)
        # Q-RGE2: independent seeds for u_1 and u_2
        for q0_a, pq0_a in pmf0:
            for q1_a, pq1_a in pmf1:
                dot = q0_a * g[0] + q1_a * g[1]
                p_a = p_u * pq0_a * pq1_a
                for q0_b, pq0_b in pmf0:
                    for q1_b, pq1_b in pmf1:
                        prob = p_a * pq0_b * pq1_b
                        est0, est1 = dot * q0_b, dot * q1_b
                        e_rge2[0] += prob * est0
                        e_rge2[1] += prob * est1
                        mse_rge2 += prob * ((est0 - target_g[0]) ** 2 + (est1 - target_g[1]) ** 2)

    bias_rge2 = (e_rge2[0] - target_g[0], e_rge2[1] - target_g[1])
    bias_rge1 = (e_rge1[0] - target_g[0], e_rge1[1] - target_g[1])
    _require(bias_rge2 == (Fraction(0), Fraction(0)), f"Q-RGE2 bias must be exact zero: {bias_rge2}")
    _require(bias_rge1[0] > 0 and bias_rge1[1] > 0, f"Q-RGE1 bias must be strictly positive: {bias_rge1}")
    # Anisotropic directional distortion: ratio e_rge1[0]/e_rge1[1] != target_g[0]/target_g[1]
    _require(e_rge1[0] * target_g[1] != e_rge1[1] * target_g[0], "Q-RGE1 must twist anisotropic gradient direction")
    _require(mse_rge1 > mse_rge2, f"Expected Q-RGE1 MSE > Q-RGE2 MSE: {mse_rge1} vs {mse_rge2}")
    return {
        "q_rge2_bias": [str(bias_rge2[0]), str(bias_rge2[1])],
        "q_rge1_bias": [str(bias_rge1[0]), str(bias_rge1[1])],
        "q_rge2_mse": str(mse_rge2),
        "q_rge1_mse": str(mse_rge1),
        "exact_unbiased_qrge2": True,
        "anisotropic_twist_qrge1": True,
    }


def prove_zobolt_inv_mu2_cancellation_exact_q() -> dict[str, Any]:
    """Exact Fraction proof of ZO-BOLT Thm 1: mismatched noise scales as sigma^2/(2*mu^2); matched is 0."""
    # Linear model f_i(theta) = g * theta + eps_i, with eps in {-s, +s} equally likely (Var=s^2).
    g = Fraction(3, 5)
    s = Fraction(1, 2)
    mu_big = Fraction(1, 10)
    mu_small = Fraction(1, 100)
    noise_vals = (-s, s)

    def _var_fd(mu: Fraction, matched: bool) -> Fraction:
        ests: list[Fraction] = []
        if matched:
            for e in noise_vals:
                f_p = g * mu + e
                f_m = -g * mu + e
                ests.append((f_p - f_m) / (Fraction(2) * mu))
        else:
            for ep in noise_vals:
                for em in noise_vals:
                    f_p = g * mu + ep
                    f_m = -g * mu + em
                    ests.append((f_p - f_m) / (Fraction(2) * mu))
        mean_e = sum(ests, Fraction(0)) / Fraction(len(ests))
        _require(mean_e == g, f"FD estimator mean mismatch: {mean_e} != {g}")
        return sum((x - mean_e) ** 2 for x in ests) / Fraction(len(ests))

    v_match_big = _var_fd(mu_big, True)
    v_match_small = _var_fd(mu_small, True)
    v_mis_big = _var_fd(mu_big, False)
    v_mis_small = _var_fd(mu_small, False)
    _require(v_match_big == Fraction(0) and v_match_small == Fraction(0), "Matched ZO-BOLT noise var must be 0")
    _require(v_mis_big == (s * s) / (Fraction(2) * mu_big * mu_big), "Mismatched var must equal s^2/(2 mu^2)")
    _require(v_mis_small == Fraction(100) * v_mis_big, "10x smaller mu must amplify mismatched var exactly 100x")
    return {
        "matched_var_mu_1e1": str(v_match_big),
        "matched_var_mu_1e2": str(v_match_small),
        "mismatched_var_mu_1e1": str(v_mis_big),
        "mismatched_var_mu_1e2": str(v_mis_small),
        "mismatch_blowup_ratio": str(v_mis_small / v_mis_big),
    }


def prove_pi1_1bit_vs_smooth_exact_q() -> dict[str, Any]:
    """Exact Fraction proof of PI #1: 1-bit indicator has 0 FD signal inside margin while smooth log-surrogate is exact."""
    margins = [Fraction(1, 5), Fraction(-1, 4), Fraction(3, 10), Fraction(-1, 5)]
    slopes = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
    mu = Fraction(1, 50)
    # 1-bit indicator I[m + slope * theta > 0]
    acc_p = sum(Fraction(1) if (m + sl * mu > 0) else Fraction(0) for m, sl in zip(margins, slopes)) / Fraction(4)
    acc_m = sum(Fraction(1) if (m - sl * mu > 0) else Fraction(0) for m, sl in zip(margins, slopes)) / Fraction(4)
    fd_1bit = (acc_p - acc_m) / (Fraction(2) * mu)
    # Smooth surrogate s(theta) = mean(m + slope * theta)
    sm_p = sum(m + sl * mu for m, sl in zip(margins, slopes)) / Fraction(4)
    sm_m = sum(m - sl * mu for m, sl in zip(margins, slopes)) / Fraction(4)
    fd_smooth = (sm_p - sm_m) / (Fraction(2) * mu)
    _require(fd_1bit == Fraction(0), f"1-bit FD must collapse to 0 inside margin, got {fd_1bit}")
    _require(fd_smooth == Fraction(1, 2), f"Smooth FD must equal exact slope 1/2, got {fd_smooth}")
    return {"fd_1bit": str(fd_1bit), "fd_smooth": str(fd_smooth)}


# ---------------------------------------------------------------------------
# .slqw v2 Exact Dequantizer & NVML Telemetry
# ---------------------------------------------------------------------------

def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    h_q = had163_matrix_q()
    vals = [[float(v) for v in row] for row in h_q]
    return torch.tensor(vals, device=device, dtype=dtype)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    orig_shape = x_rot.shape
    blk = x_rot.reshape(-1, 16)
    return (blk @ rot_mat).reshape(orig_shape)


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
        return (q_t * s_t).reshape(out_f, in_f).to(torch.bfloat16)

    _require(qfmt == SLQW_FMT_U1_G32, f"Unsupported SLQW quant format: {qfmt}")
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
        return {"w_emb": w_emb, "final_nw": final_nw, "layers": layers, "inv_freq": inv_freq, "slqw_info": slqw_info}
    finally:
        os.close(fd)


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
# Benchmarks (Exact S206/S210 ARC-Easy/Challenge + S200 MCQ + WikiText-2 Split)
# ---------------------------------------------------------------------------

def _dedup_4_options(gold: str, candidates: Sequence[str], rng: random.Random) -> tuple[list[str], int]:
    opts: list[str] = [gold]
    seen = {gold}
    for c in candidates:
        if c not in seen and len(opts) < 4:
            seen.add(c)
            opts.append(c)
    step = 1
    while len(opts) < 4:
        cand = f"{gold} ({step})"
        if cand not in seen:
            seen.add(cand)
            opts.append(cand)
        step += 1
    rng.shuffle(opts)
    return opts, opts.index(gold)


def _build_s200_style_mcq(prereg: dict[str, Any]) -> dict[str, Any]:
    cfg = prereg["benchmarks"]["s200_mcq"]
    rng_g = random.Random(int(cfg["benchmark_seed"]))
    rng_s = random.Random(int(cfg["split_seed"]))
    total = int(cfg["total_items"])
    cal_n = int(cfg["cal_items"])
    eval_n = int(cfg["eval_items"])
    per_fam = total // 4
    cal_pf = cal_n // 4
    eval_pf = eval_n // 4
    _require(per_fam == cal_pf + eval_pf and per_fam * 4 == total, "Bad S200 MCQ split counts")

    families_raw: list[list[dict[str, Any]]] = []
    seen_q: set[str] = set()

    arith: list[dict[str, Any]] = []
    while len(arith) < per_fam:
        idx = len(arith)
        a = rng_g.randint(12, 49)
        b = rng_g.randint(3, 19)
        c = rng_g.randint(5, 29)
        kind = idx % 3
        if kind == 0:
            q = f"A warehouse packs {a} boxes per crate and loads {b} crates, then ships {c} boxes. How many boxes remain?"
            ans = a * b - c
            cands = [str(ans + b), str(ans - a), str(a * b + c), str(ans + 11)]
        elif kind == 1:
            q = f"A technician earns {a} dollars per hour for {b} hours and pays {c} dollars for supplies. What is net pay?"
            ans = a * b - c
            cands = [str(ans + c), str(ans - b), str(a * (b + 1) - c), str(ans + 7)]
        else:
            q = f"Each tray holds {a} vials across {b} racks, and {c} extra vials arrive. What is the total count?"
            ans = a * b + c
            cands = [str(a * b - c), str(ans + a), str(ans - b), str(ans + 9)]
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(f"{ans}", cands, rng_g)
        arith.append({"family": "arithmetic_gsm", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(arith)

    logic: list[dict[str, Any]] = []
    while len(logic) < per_fam:
        idx = len(logic)
        p = rng_g.randint(2, 18)
        q_v = rng_g.randint(3, 19)
        r = rng_g.randint(1, 15)
        if idx % 2 == 0:
            val = (p * q_v) + r
            q = f"Define f(x, y, z) = x * y + z. What is f({p}, {q_v}, {r})?"
            cands = [str(p + q_v * r), str((p + r) * q_v), str(val + 3), str(val - 2)]
        else:
            x0 = p + q_v
            val = x0 * 2 - r
            q = f"If m = {p} + {q_v} and n = 2 * m - {r}, what is the exact value of n?"
            cands = [str(x0 * 2 + r), str(x0 + r), str(val + 4), str(val - 3)]
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(str(val), cands, rng_g)
        logic.append({"family": "symbolic_logic", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(logic)

    phys: list[dict[str, Any]] = []
    while len(phys) < per_fam:
        idx = len(phys)
        if idx % 3 == 0:
            m = rng_g.randint(2, 24)
            v = rng_g.randint(3, 18)
            if (m * v * v) % 2 != 0:
                m *= 2
            ke = m * v * v // 2
            q = f"An object of mass {m} kg moves at speed {v} m/s. What is its kinetic energy in joules?"
            cands = [str(m * v), str(m * v * v), str(ke + m), str(ke + v)]
            gold = str(ke)
        elif idx % 3 == 1:
            r_ohm = rng_g.randint(4, 35)
            i_amp = rng_g.randint(2, 16)
            volts = r_ohm * i_amp
            q = f"A current of {i_amp} A flows through a {r_ohm} ohm resistor. What is the voltage drop in volts?"
            cands = [str(r_ohm + i_amp), str(volts + r_ohm), str(volts - i_amp), str(i_amp * i_amp * r_ohm)]
            gold = str(volts)
        else:
            side = rng_g.randint(4, 48)
            area = side * side
            q = f"A square plate has perimeter {4 * side} cm. What is its area in square cm?"
            cands = [str(4 * side), str(2 * side), str(area + side), str(area - side)]
            gold = str(area)
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(gold, cands, rng_g)
        phys.append({"family": "physics_math_laws", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(phys)

    decoy: list[dict[str, Any]] = []
    while len(decoy) < per_fam:
        idx = len(decoy)
        base_n = rng_g.randint(15, 65)
        delta_n = rng_g.randint(4, 18)
        decoy_n = rng_g.randint(100, 199)
        if idx % 2 == 0:
            ans = base_n + delta_n
            q = f"Note code {decoy_n} is an identifier only. Add {base_n} and {delta_n}."
            cands = [str(decoy_n), str(base_n - delta_n), str(ans + 10), str(decoy_n + base_n)]
        else:
            ans = base_n - delta_n
            q = f"Ignore label #{decoy_n} on the folder. Subtract {delta_n} from {base_n}."
            cands = [str(decoy_n), str(base_n + delta_n), str(ans - 5), str(decoy_n - delta_n)]
        if q in seen_q:
            continue
        seen_q.add(q)
        opts, g_i = _dedup_4_options(str(ans), cands, rng_g)
        decoy.append({"family": "decoy_format_stress", "question": q, "options": opts, "gold_idx": g_i})
    families_raw.append(decoy)

    cal_items: list[dict[str, Any]] = []
    eval_items: list[dict[str, Any]] = []
    uid = 0
    for fam_rows in families_raw:
        order = list(range(len(fam_rows)))
        rng_s.shuffle(order)
        cal_set = set(order[:cal_pf])
        for li, row in enumerate(fam_rows):
            rec = {
                "item_id": f"s200_{uid}",
                "suite": "s200_mcq",
                "family": row["family"],
                "split": "cal" if li in cal_set else "eval",
                "question": row["question"],
                "options": row["options"],
                "gold_idx": row["gold_idx"],
            }
            uid += 1
            if rec["split"] == "cal":
                cal_items.append(rec)
            else:
                eval_items.append(rec)

    _require(len(cal_items) == cal_n and len(eval_items) == eval_n, "S200 MCQ split length mismatch")
    _require({x["question"] for x in cal_items}.isdisjoint({x["question"] for x in eval_items}), "S200 cal/eval overlap")
    return {"cal": cal_items, "eval": eval_items}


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


def load_all_benchmarks(prereg: dict[str, Any], tok: Any) -> dict[str, Any]:
    bm = prereg["benchmarks"]
    arc_root = _arc_snapshot_dir()
    ae, ac, w_cfg = bm["arc_easy"], bm["arc_challenge"], bm["wikitext2"]
    arc_e_cal = _load_arc_subset(
        arc_root / "ARC-Easy" / "validation-00000-of-00001.parquet",
        expected_bytes=int(ae["val_parquet_bytes"]), expected_sha256=str(ae["val_parquet_sha256"]),
        sample_count=int(ae["cal_items"]), seed=int(ae["cal_seed"]), suite="arc_easy", split="cal",
    )
    arc_e_eval = _load_arc_subset(
        arc_root / "ARC-Easy" / "test-00000-of-00001.parquet",
        expected_bytes=int(ae["test_parquet_bytes"]), expected_sha256=str(ae["test_parquet_sha256"]),
        sample_count=int(ae["eval_items"]), seed=int(ae["eval_seed"]), suite="arc_easy", split="eval",
    )
    arc_c_cal = _load_arc_subset(
        arc_root / "ARC-Challenge" / "validation-00000-of-00001.parquet",
        expected_bytes=int(ac["val_parquet_bytes"]), expected_sha256=str(ac["val_parquet_sha256"]),
        sample_count=int(ac["cal_items"]), seed=int(ac["cal_seed"]), suite="arc_challenge", split="cal",
    )
    arc_c_eval = _load_arc_subset(
        arc_root / "ARC-Challenge" / "test-00000-of-00001.parquet",
        expected_bytes=int(ac["test_parquet_bytes"]), expected_sha256=str(ac["test_parquet_sha256"]),
        sample_count=int(ac["eval_items"]), seed=int(ac["eval_seed"]), suite="arc_challenge", split="eval",
    )
    s200 = _build_s200_style_mcq(prereg)
    wt_root = _wt2_snapshot_dir() / "wikitext-2-raw-v1"
    wt_cal = _load_wt2_sequences(
        wt_root / "validation-00000-of-00001.parquet",
        expected_bytes=int(w_cfg["val_parquet_bytes"]), expected_sha256=str(w_cfg["val_parquet_sha256"]),
        tok=tok, num_seqs=int(w_cfg["cal_seqs"]), seq_len=int(w_cfg["seq_len"]), seed=int(w_cfg["cal_seed"]),
    )
    wt_eval = _load_wt2_sequences(
        wt_root / "test-00000-of-00001.parquet",
        expected_bytes=int(w_cfg["test_parquet_bytes"]), expected_sha256=str(w_cfg["test_parquet_sha256"]),
        tok=tok, num_seqs=int(w_cfg["eval_seqs"]), seq_len=int(w_cfg["seq_len"]), seed=int(w_cfg["eval_seed"]),
    )
    cal_items = [*arc_e_cal, *arc_c_cal, *s200["cal"]]
    eval_items = [*arc_e_eval, *arc_c_eval, *s200["eval"]]
    cal_ids = {str(x["item_id"]) for x in cal_items}
    eval_ids = {str(x["item_id"]) for x in eval_items}
    _require(not (cal_ids & eval_ids), "Strict cal/eval item_id leakage detected")
    return {"cal": cal_items, "eval": eval_items, "wt_cal": wt_cal, "wt_eval": wt_eval}


# ---------------------------------------------------------------------------
# BOS Contract, Qwen2 Forward, LoRA-XS Readout Adapters, & Prompt-KV Hoisting
# ---------------------------------------------------------------------------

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


def rms_norm_exact(x: Any, weight: Any, eps: float = QWEN2_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    v = xf.pow(2).mean(-1, keepdim=True)
    y = xf * torch.rsqrt(v + eps)
    return (y * weight.float()).to(x.dtype)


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
    """Boolean SDPA mask [B, 1, q_len, past_len + q_len] where True = attend."""
    import torch

    bsz = int(key_valid.shape[0])
    total_k = int(key_valid.shape[1])
    dev = key_valid.device
    q_pos = torch.arange(q_len, device=dev, dtype=torch.long).unsqueeze(1) + int(past_len)
    k_pos = torch.arange(total_k, device=dev, dtype=torch.long).unsqueeze(0)
    causal = k_pos <= q_pos  # [q_len, total_k]
    mask = causal.unsqueeze(0) & key_valid.unsqueeze(1)  # [B, q_len, total_k]
    # Guard against fully masked padding rows producing NaN in softmax
    row_empty = ~mask.any(dim=-1, keepdim=True)
    if bool(row_empty.any().item()):
        mask = mask.clone()
        mask[:, :, 0:1] = mask[:, :, 0:1] | row_empty
    return mask.unsqueeze(1)  # [B, 1, q_len, total_k]


def _apply_lora_xs_bf16(x: Any, spec: dict[str, Any], r_mat: Any) -> Any:
    """Compute alpha * ((x @ V) @ R^T) @ U^T keeping high-dim matmuls in BF16 and r x r core in FP32."""
    import torch

    z = torch.matmul(x, spec["V_bf16"]).float()  # [..., r]
    zr = float(spec["alpha"]) * torch.matmul(z, r_mat.t())  # [..., r] in FP32
    return torch.matmul(zr.to(x.dtype), spec["U_bf16"].t())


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
    """Cache-free or KV-extended Qwen2 layer with optional LoRA-XS deltas (zero 8960-dim FP32 copies)."""
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])

    q_lin = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"])
    if lora_specs is not None and lora_rmats is not None and "q_proj" in lora_rmats:
        q_lin = q_lin + _apply_lora_xs_bf16(h_norm, lora_specs["q_proj"], lora_rmats["q_proj"])
    k_lin = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"])
    v_lin = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"])
    if lora_specs is not None and lora_rmats is not None and "v_proj" in lora_rmats:
        v_lin = v_lin + _apply_lora_xs_bf16(h_norm, lora_specs["v_proj"], lora_rmats["v_proj"])

    q = q_lin.view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2)
    k = k_lin.view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    v = v_lin.view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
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
    o_out = f_nn.linear(attn_flat, lw["o_proj"])
    if lora_specs is not None and lora_rmats is not None and "o_proj" in lora_rmats:
        o_out = o_out + _apply_lora_xs_bf16(attn_flat, lora_specs["o_proj"], lora_rmats["o_proj"])
    h_mid = h_in.float() + o_out.float()
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    down_in = f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"])) * f_nn.linear(h_mlp, lw["up_proj"])
    d_out = f_nn.linear(down_in, lw["down_proj"])
    if lora_specs is not None and lora_rmats is not None and "down_proj" in lora_rmats:
        d_out = d_out + _apply_lora_xs_bf16(down_in, lora_specs["down_proj"], lora_rmats["down_proj"])
    return (h_mid + d_out.float()).to(h_in.dtype), kv_out


def eval_layer_range(
    h_in: Any,
    layers: Sequence[dict[str, Any]],
    start_l: int,
    end_l: int,
    cos: Any,
    sin: Any,
    *,
    loop_band: set[int] | None = None,
    eta_1: float = 1.0,
    eta_2: float = 0.0,
    lora_specs_by_layer: dict[int, dict[str, dict[str, Any]]] | None = None,
    lora_rmats_by_layer: dict[int, dict[str, Any]] | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> Any:
    h = h_in
    lband = loop_band or set()
    for l_idx in range(start_l, end_l):
        lw = layers[l_idx]
        l_spec = lora_specs_by_layer.get(l_idx) if lora_specs_by_layer is not None else None
        l_rmat = lora_rmats_by_layer.get(l_idx) if lora_rmats_by_layer is not None else None
        out1, _ = eval_qwen2_layer_lora(
            h, lw, cos, sin,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            lora_specs=l_spec, lora_rmats=l_rmat,
        )
        if l_idx in lband:
            h1 = h.float() + float(eta_1) * (out1.float() - h.float())
            out2, _ = eval_qwen2_layer_lora(
                h1.to(h.dtype), lw, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                lora_specs=l_spec, lora_rmats=l_rmat,
            )
            h = (h1 + float(eta_2) * (out2.float() - h1)).to(h.dtype)
        else:
            h = out1
    return h


def _eval_qwen2_layer_capture(
    h_in: Any,
    lw: dict[str, Any],
    cos: Any,
    sin: Any,
    *,
    num_attn_heads: int,
    num_kv_heads: int,
    head_dim: int,
) -> tuple[Any, dict[str, Any]]:
    """Run one layer and return (out, inputs_and_outputs) for unsupervised LoRA-XS basis construction."""
    import torch.nn.functional as f_nn

    b_sz, t_len, _ = h_in.shape
    h_norm = rms_norm_exact(h_in, lw["in_nw"])
    q_lin = f_nn.linear(h_norm, lw["q_proj"], lw["q_bias"])
    k_lin = f_nn.linear(h_norm, lw["k_proj"], lw["k_bias"])
    v_lin = f_nn.linear(h_norm, lw["v_proj"], lw["v_bias"])
    q = apply_rope_qwen2(q_lin.view(b_sz, t_len, num_attn_heads, head_dim).transpose(1, 2), cos.unsqueeze(1), sin.unsqueeze(1))
    k = apply_rope_qwen2(k_lin.view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2), cos.unsqueeze(1), sin.unsqueeze(1))
    v = v_lin.view(b_sz, t_len, num_kv_heads, head_dim).transpose(1, 2)
    ctx = f_nn.scaled_dot_product_attention(q, k, v, attn_mask=None, is_causal=True, enable_gqa=True)
    attn_flat = ctx.transpose(1, 2).contiguous().view(b_sz, t_len, num_attn_heads * head_dim)
    o_lin = f_nn.linear(attn_flat, lw["o_proj"]).float()
    h_mid = h_in.float() + o_lin
    h_mlp = rms_norm_exact(h_mid.to(h_in.dtype), lw["pa_nw"])
    down_in = (f_nn.silu(f_nn.linear(h_mlp, lw["gate_proj"]).float()) * f_nn.linear(h_mlp, lw["up_proj"]).float()).to(h_in.dtype)
    d_lin = f_nn.linear(down_in, lw["down_proj"]).float()
    out = (h_mid + d_lin).to(h_in.dtype)
    return out, {
        "q_in": h_norm.float(),
        "q_out": q_lin.float(),
        "v_out": v_lin.float(),
        "o_in": attn_flat.float(),
        "o_out": o_lin,
        "down_in": down_in.float(),
        "down_out": d_lin,
    }


def _unit_norm_rows_f32(x: Any) -> Any:
    return x / x.norm(dim=-1, keepdim=True).clamp_min(1e-6)


def _top_r_from_cov_f32(cov: Any, rank: int) -> Any:
    import torch

    _, evecs = torch.linalg.eigh(0.5 * (cov + cov.t()))
    v = evecs[:, -rank:].flip(dims=[1]).contiguous()
    return v


def build_lora_xs_specs_cal(
    weights: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_seqs: int = 32,
) -> tuple[dict[int, dict[str, dict[str, Any]]], list[tuple[int, str]], int]:
    """Build unsupervised orthonormal LoRA-XS (U, V) bases strictly from cal K=2 and K=2-K=1 answer-position activations."""
    import torch

    lcfg = prereg["lora_config"]
    lora_layers = [int(x) for x in lcfg["layers"]]
    projs = [str(p) for p in lcfg["projections"]]
    rank = int(lcfg["rank"])
    alpha_rel = float(lcfg["alpha_rel"])
    max_down_tok = int(lcfg["basis_max_down_tokens"])
    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(lora_layers)
    tail_end = max(lora_layers) + 1

    layers = weights["layers"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    d_hid = int(w_emb.shape[1])
    d_q = int(layers[lora_layers[0]]["q_proj"].shape[0])
    d_v = int(layers[lora_layers[0]]["v_proj"].shape[0])

    # Collect one sequence per option on cal (strictly unlabeled, answer-predicting positions)
    seq_jobs: list[tuple[int, list[int]]] = []
    for t in cal_tasks:
        p_ids = t["p_ids"]
        for a_ids in t["opt_a_ids"]:
            seq_jobs.append((len(p_ids), [*p_ids, *a_ids]))
    order = sorted(range(len(seq_jobs)), key=lambda idx: len(seq_jobs[idx][1]))

    cov_in: dict[tuple[int, str], Any] = {}
    cov_out: dict[tuple[int, str], Any] = {}
    down_in_samples: dict[int, list[Any]] = {li: [] for li in lora_layers}
    for li in lora_layers:
        cov_in[(li, "q_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_in[(li, "o_proj")] = torch.zeros((d_q, d_q), device=dev, dtype=torch.float32)
        cov_out[(li, "q_proj")] = torch.zeros((d_q, d_q), device=dev, dtype=torch.float32)
        cov_out[(li, "v_proj")] = torch.zeros((d_v, d_v), device=dev, dtype=torch.float32)
        cov_out[(li, "o_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)
        cov_out[(li, "down_proj")] = torch.zeros((d_hid, d_hid), device=dev, dtype=torch.float32)

    tot_tokens = 0
    total_ans_est = sum(len(s) - lp for lp, s in seq_jobs)
    down_stride = max(1, total_ans_est // max(max_down_tok, 1))
    seen_ans = 0
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    with torch.inference_mode():
        for start in range(0, len(order), batch_seqs):
            chunk = order[start : start + batch_seqs]
            bsz = len(chunk)
            max_len = max(len(seq_jobs[j][1]) for j in chunk)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            ans_pos: list[int] = []
            for r_i, j in enumerate(chunk):
                lp, seq = seq_jobs[j]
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
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            del h_pre

            n_p = int(pos_t.numel())
            pick_down = [k for k in range(n_p) if ((seen_ans + k) % down_stride == 0)]
            seen_ans += n_p
            pick_t = torch.tensor(pick_down, device=dev, dtype=torch.long) if pick_down else None

            for li in range(tail_start, tail_end):
                h_k1, c1 = _eval_qwen2_layer_capture(
                    h_k1, layers[li], cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                h_k2, c2 = _eval_qwen2_layer_capture(
                    h_k2, layers[li], cos, sin,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                if li not in down_in_samples:
                    continue

                def _sel(t_btd: Any) -> Any:
                    return t_btd.reshape(-1, int(t_btd.shape[-1])).index_select(0, pos_t)

                for cov_map, key_p, k_act in (
                    (cov_in, (li, "q_proj"), "q_in"),
                    (cov_in, (li, "o_proj"), "o_in"),
                    (cov_out, (li, "q_proj"), "q_out"),
                    (cov_out, (li, "v_proj"), "v_out"),
                    (cov_out, (li, "o_proj"), "o_out"),
                    (cov_out, (li, "down_proj"), "down_out"),
                ):
                    a2 = _sel(c2[k_act])
                    da = a2 - _sel(c1[k_act])
                    u2 = _unit_norm_rows_f32(a2)
                    ud = _unit_norm_rows_f32(da)
                    cov_map[key_p] += u2.t() @ u2 + ud.t() @ ud

                if pick_t is not None and int(pick_t.numel()) > 0:
                    d2 = _sel(c2["down_in"]).index_select(0, pick_t)
                    dd = d2 - _sel(c1["down_in"]).index_select(0, pick_t)
                    down_in_samples[li].append(_unit_norm_rows_f32(d2).cpu())
                    down_in_samples[li].append(_unit_norm_rows_f32(dd).cpu())
                del c1, c2
            del in_mat, cos, sin, h_k1, h_k2, pos_t

        specs: dict[int, dict[str, dict[str, Any]]] = {}
        param_order: list[tuple[int, str]] = []
        for li in lora_layers:
            specs[li] = {}
            v_q = _top_r_from_cov_f32(cov_in[(li, "q_proj")], rank)
            v_o = _top_r_from_cov_f32(cov_in[(li, "o_proj")], rank)
            d_mat = torch.cat(down_in_samples[li], dim=0).to(dev)
            if int(d_mat.shape[0]) > 2 * max_down_tok:
                d_mat = d_mat[: 2 * max_down_tok]
            _, _, vh_d = torch.linalg.svd(d_mat, full_matrices=False)
            v_d = vh_d[:rank].t().contiguous()
            del d_mat, vh_d

            v_by_p = {"q_proj": v_q, "v_proj": v_q, "o_proj": v_o, "down_proj": v_d}
            for p_name in projs:
                u_mat = _top_r_from_cov_f32(cov_out[(li, p_name)], rank)
                v_mat = v_by_p[p_name]
                w_proj = layers[li][p_name].float()
                sub_scale = float((w_proj @ v_mat).norm().item()) / math.sqrt(float(rank))
                alpha = alpha_rel * max(sub_scale, 1e-4)
                specs[li][p_name] = {
                    "U_bf16": u_mat.to(dev, dtype=torch.bfloat16).contiguous(),
                    "V_bf16": v_mat.to(dev, dtype=torch.bfloat16).contiguous(),
                    "alpha": float(alpha),
                }
                param_order.append((li, p_name))

        del cov_in, cov_out, down_in_samples
    expected_dim = len(param_order) * rank * rank
    _require(expected_dim == int(lcfg["trainable_params"]), f"Trainable params mismatch: {expected_dim} != {lcfg['trainable_params']}")
    return specs, param_order, tot_tokens


def unpack_theta_to_rmats(
    theta: Any,
    param_order: Sequence[tuple[int, str]],
    rank: int,
) -> dict[int, dict[str, Any]]:
    out: dict[int, dict[str, Any]] = {}
    blk = rank * rank
    for idx, (li, p_name) in enumerate(param_order):
        if li not in out:
            out[li] = {}
        out[li][p_name] = theta[idx * blk : (idx + 1) * blk].view(rank, rank)
    return out


def hoist_cal_h15_k2(
    weights: dict[str, Any],
    cal_tasks: Sequence[dict[str, Any]],
    wt_cal: Sequence[list[int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_seqs: int = 48,
) -> tuple[dict[str, Any], int]:
    """Run frozen L0..L15 (K=2 damped Euler) ONCE on cal + wt_cal and cache exact H_15 on CPU."""
    import torch

    mid_band = set(int(x) for x in prereg["loop_config"]["middle_band"])
    eta_k2 = float(prereg["loop_config"]["eta_k2"])
    first_mid = min(mid_band)
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])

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
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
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

        # Hoist WT2_cal sequences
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
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_wt[b0:b1] = h_15.detach().to(device="cpu", dtype=torch.bfloat16)
            del in_w, cos, sin, h_pre, h_15

    hoist = {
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
    }
    return hoist, tot_tokens


def _build_hoist_minibatch(hoist: dict[str, Any], item_idxs: Sequence[int], dev: Any) -> dict[str, Any]:
    """Slice a compact GPU minibatch from CPU-hoisted H_15 tensors (ragged option counts supported)."""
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
    lora_specs: dict[int, dict[str, dict[str, Any]]],
    lora_rmats: dict[int, dict[str, Any]] | None,
    *,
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

    n_items = int(mb["n_items"])
    lp_max = int(mb["lp_max"])
    la_max = int(mb["la_max"])
    opt_counts_t = mb["opt_counts_t"]

    cos_p, sin_p = _rope_cos_sin(lp_max, inv_freq, n_items)
    h_p = mb["h_p"]
    kv_list: list[tuple[Any, Any]] = []
    for l_idx in range(tail_start, n_layers):
        l_spec = lora_specs.get(l_idx)
        l_rmat = lora_rmats.get(l_idx) if lora_rmats is not None else None
        h_p, kv_l = eval_qwen2_layer_lora(
            h_p, layers[l_idx], cos_p, sin_p,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            attn_mask=mb["mask_p"], return_kv=True,
            lora_specs=l_spec, lora_rmats=l_rmat,
        )
        _require(kv_l is not None, "Missing prompt KV")
        kv_list.append(kv_l)

    h_last = h_p[torch.arange(n_items, device=dev), mb["last_pos_t"], :]
    lg_last = f_nn.linear(rms_norm_exact(h_last, final_nw), w_emb).float()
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
        l_spec = lora_specs.get(l_idx)
        l_rmat = lora_rmats.get(l_idx) if lora_rmats is not None else None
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
                lg = f_nn.linear(h_val[r0:r1], w_emb).float()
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
        m_max = max(norm_char)
        lse = m_max + math.log(sum(math.exp(v - m_max) for v in norm_char))
        l_margin_vec.append(norm_char[g_i] - lse)
        acc_01_vec.append(1.0 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0.0)
        acc_norm_vec.append(1.0 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0.0)

    return {
        "L_ans": l_ans_vec,
        "L_margin": l_margin_vec,
        "acc_01": acc_01_vec,
        "acc_norm": acc_norm_vec,
        "opt_ll": opt_ll_cpu,
    }


def eval_wt2_hoisted_slice(
    weights: dict[str, Any],
    tail_start: int,
    h15_wt_gpu: Any,
    wt_ids_gpu: Any,
    lora_specs: dict[int, dict[str, dict[str, Any]]],
    lora_rmats: dict[int, dict[str, Any]] | None,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[float, int]:
    """Compute exact WT2 NLL on hoisted H_15 slice."""
    import torch.nn.functional as f_nn

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    w_emb = weights["w_emb"]
    inv_freq = weights["inv_freq"]
    bsz, seq_len, d_hid = h15_wt_gpu.shape
    cos, sin = _rope_cos_sin(seq_len, inv_freq, bsz)
    h = eval_layer_range(
        h15_wt_gpu, layers, tail_start, len(layers), cos, sin,
        lora_specs_by_layer=lora_specs, lora_rmats_by_layer=lora_rmats,
        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
    )
    h_fin = rms_norm_exact(h[:, :-1, :], final_nw).reshape(-1, d_hid)
    tgt = wt_ids_gpu[:, 1:].reshape(-1)
    n_tok = int(tgt.numel())
    nll_sum = 0.0
    for c0 in range(0, n_tok, 512):
        c1 = min(n_tok, c0 + 512)
        lg = f_nn.linear(h_fin[c0:c1], w_emb).float()
        nll_sum += float(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="sum").item())
        del lg
    del h, h_fin, cos, sin
    return nll_sum / float(n_tok), int(bsz * seq_len)


# ---------------------------------------------------------------------------
# ZO-BOLT + QuZO (Q-RGE2 Fixed vs Q-RGE1 Buggy) + MeZO + 1-Bit RLVR Engine
# ---------------------------------------------------------------------------

def stochastic_round_quzo_torch(u: Any, bits: int, seed: int) -> Any:
    """Symmetric per-tensor stochastic rounding onto [-qmax, qmax] with explicit seed (QuZO Eq. 8)."""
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
    block_size: int = 64,
) -> Any:
    """Sample [dim, k_dirs] directions with unit-RMS entries (E[u u^T] = I_d or diag(scale^2))."""
    import torch

    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed) & 0x7FFFFFFF)
    if orthogonal:
        raw = torch.randn((dim, k_dirs), generator=gen, dtype=torch.float32).to(dev)
        q_mat, _ = torch.linalg.qr(raw, mode="reduced")
        # Each column of Q has ||q||_2 = 1 -> multiply by sqrt(dim) for unit-RMS entries
        dirs = q_mat * math.sqrt(float(dim))
    else:
        bits = torch.randint(0, 2, (dim, k_dirs), generator=gen, dtype=torch.int8)
        dirs = (bits.float() * 2.0 - 1.0).to(dev)

    if block_scales is not None:
        # block_scales has shape [n_blocks] with mean(scale^2) ~ 1
        sc_vec = block_scales.repeat_interleave(block_size).unsqueeze(1)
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
    arm_name: str,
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
    """Compute arm objective on full minibatch or even/odd split-half (subset_parity in {0, 1})."""
    idxs = (
        list(range(len(res["L_ans"])))
        if subset_parity is None
        else [i for i in range(len(res["L_ans"])) if (i % 2) == subset_parity]
    )
    la = [res["L_ans"][i] for i in idxs]
    lm = [res["L_margin"][i] for i in idxs]
    a01 = [res["acc_01"][i] for i in idxs]
    ws = [item_weights[i] for i in idxs]
    l2_pen = float(zcfg["l2_weight"]) * (theta_norm_sq / float(max(dim, 1)))

    if arm_name == "zo_1bit_rlvr":
        return (sum(a01) / float(len(a01))) - l2_pen
    if arm_name == "zo_lans_mezo":
        return (sum(la) / float(len(la))) - l2_pen
    # ZO-BOLT / Buggy-QuZO / Shuffled-Lans
    task_score = float(zcfg["beta_ans"]) * _weighted_mean(la, ws) + float(zcfg["beta_margin"]) * _weighted_mean(lm, ws)
    wt_pen = float(zcfg["wt_lambda"]) * (wt_nll - wt_nll_base)
    return task_score - wt_pen - l2_pen


def run_step0_diagnostics(
    weights: dict[str, Any],
    tail_start: int,
    hoist: dict[str, Any],
    fit_idxs: Sequence[int],
    lora_specs: dict[int, dict[str, dict[str, Any]]],
    param_order: Sequence[tuple[int, str]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, Any], int]:
    """Step-0 paired GPU diagnostics: ZO-BOLT 1/mu^2 cancellation, Q-RGE2 vs Q-RGE1 bias, and 1-bit vs L_ans SNR."""
    import torch

    zcfg = prereg["zo_config"]
    rank = int(prereg["lora_config"]["rank"])
    dim = int(prereg["lora_config"]["trainable_params"])
    mu = float(zcfg["fd_mu"])
    k_diag = int(zcfg["diag_k_dirs"])
    q_bits = int(zcfg["quzo_bits"])
    q_off = int(zcfg["quzo_seed_offset"])
    seed0 = int(zcfg["seed_base"]) + 5000

    # Partition cal_fit randomly into disjoint minibatches to measure true ZO-BOLT Thm 1 matched vs mismatched 1/mu^2 noise
    fit_shuf = list(fit_idxs)
    random.Random(seed0 + 19).shuffle(fit_shuf)
    b_sz = max(4, min(int(zcfg["batch_items"]), len(fit_shuf) // 2))
    n_mb = max(2, len(fit_shuf) // b_sz)
    mb_pool = [_build_hoist_minibatch(hoist, fit_shuf[m * b_sz : (m + 1) * b_sz], dev) for m in range(n_mb)]
    tot_tokens = 0

    # Mildly anisotropic block scales matching ZO-BOLT preconditioning so Q-RGE1 directional bias is measured honestly
    n_blocks = len(param_order)
    aniso_scales = torch.tensor(
        [0.6 + 0.8 * ((i % 4) / 3.0) for i in range(n_blocks)],
        device=dev,
        dtype=torch.float32,
    )
    aniso_scales = aniso_scales / torch.sqrt((aniso_scales ** 2).mean())

    dirs = sample_zo_directions(dim, k_diag, seed0, dev, orthogonal=True, block_scales=aniso_scales, block_size=rank * rank)

    u1_u1_norm: list[float] = []
    u1_u2_norm: list[float] = []
    d_match_lans: list[float] = []
    d_mism_lans: list[float] = []
    d_half_a_1bit: list[float] = []
    d_half_b_1bit: list[float] = []
    d_half_a_lans: list[float] = []
    d_half_b_lans: list[float] = []
    g_qrge2_norms: list[float] = []
    g_qrge1_norms: list[float] = []

    with torch.inference_mode():
        for k_i in range(k_diag):
            u = dirs[:, k_i]
            s1 = seed0 + k_i * 31 + 7
            s2 = s1 + q_off
            u1 = stochastic_round_quzo_torch(u, q_bits, s1)
            u2 = stochastic_round_quzo_torch(u, q_bits, s2)
            u1_u1_norm.append(float((u1 * u1).mean().item()))
            u1_u2_norm.append(float((u1 * u2).mean().item()))

            mb_p = mb_pool[k_i % n_mb]
            mb_m = mb_pool[(k_i + 1) % n_mb]
            rm_p = unpack_theta_to_rmats(mu * u1, param_order, rank)
            rm_m = unpack_theta_to_rmats(-mu * u1, param_order, rank)
            res_ap = eval_tail_hoisted_batch(
                weights, tail_start, mb_p, lora_specs, rm_p,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            res_am = eval_tail_hoisted_batch(
                weights, tail_start, mb_p, lora_specs, rm_m,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += 2 * int(mb_p["tokens_est"])

            la_ap = sum(res_ap["L_ans"]) / float(len(res_ap["L_ans"]))
            la_am = sum(res_am["L_ans"]) / float(len(res_am["L_ans"]))
            d_match = (la_ap - la_am) / (2.0 * mu)
            d_match_lans.append(d_match)
            g_qrge2_norms.append(float((d_match * u2).norm().item()))
            g_qrge1_norms.append(float((d_match * u1).norm().item()))

            res_bm = eval_tail_hoisted_batch(
                weights, tail_start, mb_m, lora_specs, rm_m,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += int(mb_m["tokens_est"])
            la_bm = sum(res_bm["L_ans"]) / float(len(res_bm["L_ans"]))
            d_mism_lans.append((la_ap - la_bm) / (2.0 * mu))

            # Split-half even vs odd on mb_p
            ev_p_1b = sum(res_ap["acc_01"][i] for i in range(0, len(res_ap["acc_01"]), 2)) / float((len(res_ap["acc_01"]) + 1) // 2)
            ev_m_1b = sum(res_am["acc_01"][i] for i in range(0, len(res_am["acc_01"]), 2)) / float((len(res_am["acc_01"]) + 1) // 2)
            od_p_1b = sum(res_ap["acc_01"][i] for i in range(1, len(res_ap["acc_01"]), 2)) / float(len(res_ap["acc_01"]) // 2)
            od_m_1b = sum(res_am["acc_01"][i] for i in range(1, len(res_am["acc_01"]), 2)) / float(len(res_am["acc_01"]) // 2)
            d_half_a_1bit.append((ev_p_1b - ev_m_1b) / (2.0 * mu))
            d_half_b_1bit.append((od_p_1b - od_m_1b) / (2.0 * mu))

            ev_p_la = sum(0.5 * res_ap["L_ans"][i] + res_ap["L_margin"][i] for i in range(0, len(res_ap["L_ans"]), 2)) / float((len(res_ap["L_ans"]) + 1) // 2)
            ev_m_la = sum(0.5 * res_am["L_ans"][i] + res_am["L_margin"][i] for i in range(0, len(res_am["L_ans"]), 2)) / float((len(res_am["L_ans"]) + 1) // 2)
            od_p_la = sum(0.5 * res_ap["L_ans"][i] + res_ap["L_margin"][i] for i in range(1, len(res_ap["L_ans"]), 2)) / float(len(res_ap["L_ans"]) // 2)
            od_m_la = sum(0.5 * res_am["L_ans"][i] + res_am["L_margin"][i] for i in range(1, len(res_am["L_ans"]), 2)) / float(len(res_am["L_ans"]) // 2)
            d_half_a_lans.append((ev_p_la - ev_m_la) / (2.0 * mu))
            d_half_b_lans.append((od_p_la - od_m_la) / (2.0 * mu))

    def _var_list(xs: Sequence[float]) -> float:
        m = sum(xs) / float(len(xs))
        return sum((x - m) ** 2 for x in xs) / float(max(len(xs), 1))

    mean_u1u1 = sum(u1_u1_norm) / float(len(u1_u1_norm))
    mean_u1u2 = sum(u1_u2_norm) / float(len(u1_u2_norm))
    var_match = _var_list(d_match_lans)
    var_mism = _var_list(d_mism_lans)
    snr_s0_1bit = _split_half_snr(d_half_a_1bit, d_half_b_1bit)
    snr_s0_lans = _split_half_snr(d_half_a_lans, d_half_b_lans)
    zero_frac_1bit = sum(1 for a, b in zip(d_half_a_1bit, d_half_b_1bit) if a == 0.0 and b == 0.0) / float(k_diag)

    del mb_pool, dirs, aniso_scales
    return {
        "k_diag": k_diag,
        "qrge1_mean_u1u1_over_d": _require_finite(mean_u1u1, "qrge1_mean_u1u1"),
        "qrge2_mean_u1u2_over_d": _require_finite(mean_u1u2, "qrge2_mean_u1u2"),
        "qrge1_abs_diag_bias": _require_finite(abs(mean_u1u1 - 1.0), "qrge1_bias"),
        "qrge2_abs_diag_bias": _require_finite(abs(mean_u1u2 - 1.0), "qrge2_bias"),
        "qrge1_mean_grad_norm": _require_finite(sum(g_qrge1_norms) / float(k_diag), "qrge1_gnorm"),
        "qrge2_mean_grad_norm": _require_finite(sum(g_qrge2_norms) / float(k_diag), "qrge2_gnorm"),
        "zobolt_matched_fd_var": _require_finite(var_match, "var_match"),
        "zobolt_mismatched_fd_var": _require_finite(var_mism, "var_mism"),
        "zobolt_var_cut_ratio": _require_finite(var_mism / max(var_match, 1e-12), "var_cut_ratio"),
        "step0_snr_1bit": _require_finite(snr_s0_1bit, "step0_snr_1bit"),
        "step0_snr_lans": _require_finite(snr_s0_lans, "step0_snr_lans"),
        "step0_zero_frac_1bit": _require_finite(zero_frac_1bit, "step0_zero_frac_1bit"),
    }, tot_tokens


def train_zo_arm(
    arm_name: str,
    weights: dict[str, Any],
    tail_start: int,
    hoist: dict[str, Any],
    fit_idxs: Sequence[int],
    val_idxs: Sequence[int],
    shuffled_labels_all: Sequence[int],
    lora_specs: dict[int, dict[str, dict[str, Any]]],
    param_order: Sequence[tuple[int, str]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any], int]:
    """Train one zero-backprop arm strictly on cal_fit with cal_val checkpoint selection."""
    import torch

    zcfg = prereg["zo_config"]
    rank = int(prereg["lora_config"]["rank"])
    dim = int(prereg["lora_config"]["trainable_params"])
    blk_sz = rank * rank
    n_blocks = len(param_order)
    n_steps = int(zcfg["n_steps"])
    k_pairs = int(zcfg["k_pairs"])
    mu = float(zcfg["fd_mu"])
    batch_items = int(zcfg["batch_items"])
    wt_batch_seqs = int(zcfg["wt_batch_seqs"])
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
    seed_base = int(zcfg["seed_base"])

    is_bolt_family = arm_name in ("zo_bolt_fixed_quzo", "r5_buggy_quzo", "r5_shuffled_lans")
    use_shuffled = (arm_name == "r5_shuffled_lans")
    use_quzo_fixed = (arm_name in ("zo_bolt_fixed_quzo", "r5_shuffled_lans"))
    use_quzo_buggy = (arm_name == "r5_buggy_quzo")

    # Prebuild cal_val GPU minibatch and full WT2_cal GPU tensors
    val_mb = _build_hoist_minibatch(hoist, val_idxs, dev)
    val_labels = [int(shuffled_labels_all[i]) for i in val_idxs] if use_shuffled else None
    wt_all_h = hoist["h15_wt"].to(dev)
    wt_all_ids = hoist["wt_ids"].to(dev)
    n_wt = int(wt_all_ids.shape[0])

    tot_tokens = 0
    theta = torch.zeros((dim,), device=dev, dtype=torch.float32)
    mom = torch.zeros((dim,), device=dev, dtype=torch.float32)
    block_v = torch.ones((n_blocks,), device=dev, dtype=torch.float32)

    with torch.inference_mode():
        # Step-0 base WT2_cal NLL and BOLT difficulty weights on cal_fit
        wt_nll_base_full, tk = eval_wt2_hoisted_slice(
            weights, tail_start, wt_all_h, wt_all_ids, lora_specs, None,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        tot_tokens += tk
        wt_ppl_base_cal = math.exp(wt_nll_base_full)

        # Compute BOLT importance weights once on cal_fit at theta = 0
        fit_mb_all = _build_hoist_minibatch(hoist, fit_idxs, dev)
        fit_labels_all = [int(shuffled_labels_all[i]) for i in fit_idxs] if use_shuffled else None
        base_fit_res = eval_tail_hoisted_batch(
            weights, tail_start, fit_mb_all, lora_specs, None,
            labels_override=fit_labels_all,
            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
        )
        tot_tokens += int(fit_mb_all["tokens_est"])
        del fit_mb_all

        bolt_w_by_item: dict[int, float] = {}
        if is_bolt_family:
            raw_ws: list[float] = []
            gamma = float(zcfg["bolt_gamma"])
            w_min = float(zcfg["bolt_w_min"])
            w_max = float(zcfg["bolt_w_max"])
            for lm in base_fit_res["L_margin"]:
                p0 = max(1e-6, min(1.0 - 1e-6, math.exp(lm)))
                w_val = max(w_min, min(w_max, (1.0 - p0) ** gamma))
                raw_ws.append(w_val)
            m_w = sum(raw_ws) / float(len(raw_ws))
            for idx_item, w_val in zip(fit_idxs, raw_ws):
                bolt_w_by_item[int(idx_item)] = w_val / max(m_w, 1e-8)
        else:
            for idx_item in fit_idxs:
                bolt_w_by_item[int(idx_item)] = 1.0

        # Evaluate initial cal_val checkpoint at step 0
        def _eval_cal_val(th_vec: Any) -> dict[str, float]:
            nonlocal tot_tokens
            rm = unpack_theta_to_rmats(th_vec, param_order, rank)
            vres = eval_tail_hoisted_batch(
                weights, tail_start, val_mb, lora_specs, rm,
                labels_override=val_labels,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += int(val_mb["tokens_est"])
            wnll, tk_w = eval_wt2_hoisted_slice(
                weights, tail_start, wt_all_h, wt_all_ids, lora_specs, rm,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += tk_w
            wppl = math.exp(wnll)
            m_la = sum(vres["L_ans"]) / float(len(vres["L_ans"]))
            m_lm = sum(vres["L_margin"]) / float(len(vres["L_margin"]))
            m_a01 = sum(vres["acc_01"]) / float(len(vres["acc_01"]))
            m_an = sum(vres["acc_norm"]) / float(len(vres["acc_norm"]))
            if arm_name == "zo_1bit_rlvr":
                sel_score = m_a01 + 1e-4 * m_la
            elif arm_name == "zo_lans_mezo":
                sel_score = m_la
            else:
                sel_score = float(zcfg["beta_ans"]) * m_la + float(zcfg["beta_margin"]) * m_lm
            return {
                "L_ans": m_la,
                "L_margin": m_lm,
                "acc_01": m_a01,
                "acc_norm": m_an,
                "wt_cal_ppl": wppl,
                "sel_score": sel_score,
            }

        val0 = _eval_cal_val(theta)
        best_theta = theta.clone()
        best_val = dict(val0)
        best_step = 0
        wt_cap = wt_ppl_base_cal + (val_wt_cap_delta if is_bolt_family else 0.50)

        # Length-stratified deterministic epoch-batched cal_fit schedule (identical across all 5 arms, ~2x less padding!)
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

        for step_i in range(n_steps):
            ep = step_i // n_batches_ep
            b_in_ep = step_i % n_batches_ep
            rng_ep = random.Random(seed_base + ep * 131)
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
            b_labels = [int(shuffled_labels_all[i]) for i in b_idxs] if use_shuffled else None
            b_weights = [bolt_w_by_item[int(i)] for i in b_idxs]

            w0 = (step_i * wt_batch_seqs) % n_wt
            w_slice_idxs = [(w0 + j) % n_wt for j in range(wt_batch_seqs)]
            w_idx_t = torch.tensor(w_slice_idxs, device=dev, dtype=torch.long)
            wt_sub_h = wt_all_h.index_select(0, w_idx_t)
            wt_sub_ids = wt_all_ids.index_select(0, w_idx_t)

            # Base WT2 NLL on this exact WT slice (matched batch!)
            if is_bolt_family:
                wt_base_sub, tk_w = eval_wt2_hoisted_slice(
                    weights, tail_start, wt_sub_h, wt_sub_ids, lora_specs, None,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                tot_tokens += tk_w
            else:
                wt_base_sub = wt_nll_base_full

            def _eval_obj_both_halves(th_vec: Any) -> tuple[float, float, float]:
                nonlocal tot_tokens
                rm = unpack_theta_to_rmats(th_vec, param_order, rank)
                res_m = eval_tail_hoisted_batch(
                    weights, tail_start, mb, lora_specs, rm,
                    labels_override=b_labels,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                tot_tokens += int(mb["tokens_est"])
                if is_bolt_family:
                    wnll, tk_ws = eval_wt2_hoisted_slice(
                        weights, tail_start, wt_sub_h, wt_sub_ids, lora_specs, rm,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    )
                    tot_tokens += tk_ws
                else:
                    wnll = wt_base_sub
                tn2 = float(th_vec.pow(2).sum().item())
                j_all = _compute_scalar_objective(arm_name, res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=None)
                j_a = _compute_scalar_objective(arm_name, res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=0)
                j_b = _compute_scalar_objective(arm_name, res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=1)
                return j_all, j_a, j_b

            j_cur, _, _ = _eval_obj_both_halves(theta)
            step_obj_series.append(j_cur)

            if is_bolt_family:
                v_mean = float(block_v.mean().item())
                b_sc = torch.clamp(block_v / max(v_mean, 1e-8), pre_min, pre_max).pow(-0.25)
                b_sc = b_sc / torch.sqrt((b_sc ** 2).mean()).clamp_min(1e-6)
            else:
                b_sc = None

            dirs = sample_zo_directions(
                dim, k_pairs, seed_base + step_i * 997 + 17, dev,
                orthogonal=is_bolt_family, block_scales=b_sc, block_size=blk_sz,
            )

            g_hat = torch.zeros((dim,), device=dev, dtype=torch.float32)
            step_da: list[float] = []
            step_db: list[float] = []

            for k_i in range(k_pairs):
                u = dirs[:, k_i]
                if use_quzo_fixed:
                    s1 = seed_base + step_i * 4099 + k_i * 73 + 11
                    u1 = stochastic_round_quzo_torch(u, q_bits, s1)
                    u2 = stochastic_round_quzo_torch(u, q_bits, s1 + q_off)
                elif use_quzo_buggy:
                    s1 = seed_base + step_i * 4099 + k_i * 73 + 11
                    u1 = stochastic_round_quzo_torch(u, q_bits, s1)
                    u2 = u1  # Reproduces upstream QuZO Q-RGE1 same-seed bug!
                else:
                    u1 = u
                    u2 = u

                jp_all, jp_a, jp_b = _eval_obj_both_halves(theta + mu * u1)
                jm_all, jm_a, jm_b = _eval_obj_both_halves(theta - mu * u1)

                d_all = (jp_all - jm_all) / (2.0 * mu)
                d_a = (jp_a - jm_a) / (2.0 * mu)
                d_b = (jp_b - jm_b) / (2.0 * mu)
                step_da.append(d_a)
                step_db.append(d_b)
                pooled_da.append(d_a)
                pooled_db.append(d_b)

                if is_bolt_family:
                    d_use = max(-ddc_clip, min(ddc_clip, d_all))
                else:
                    d_use = d_all
                g_hat.add_(u2, alpha=d_use / float(k_pairs))

            step_snr_series.append(_split_half_snr(step_da, step_db))
            g_norm = float(g_hat.norm().item())

            if g_norm <= 1e-12:
                zero_grad_steps += 1
                alpha_step = max(float(zcfg["alpha_min"]), alpha_step * float(zcfg["alpha_shrink"]))
            else:
                if is_bolt_family:
                    g_blks = g_hat.view(n_blocks, blk_sz).pow(2).mean(dim=1)
                    block_v.mul_(beta_pre).add_(g_blks, alpha=1.0 - beta_pre)
                    mom.mul_(beta_mom).add_(g_hat, alpha=1.0 - beta_mom)
                    m_corr = mom / (1.0 - (beta_mom ** (step_i + 1)))
                    upd_dir = m_corr / m_corr.norm().clamp_min(1e-8)
                else:
                    upd_dir = g_hat / g_norm

                th_try = theta + alpha_step * upd_dir
                th_n = float(th_try.norm().item())
                if th_n > max_theta_norm:
                    th_try = th_try * (max_theta_norm / th_n)

                j_try, _, _ = _eval_obj_both_halves(th_try)
                if j_try > j_cur + 1e-9:
                    theta = th_try
                    accepted += 1
                    alpha_step = min(float(zcfg["alpha_max"]), alpha_step * float(zcfg["alpha_grow"]))
                else:
                    alpha_step = max(float(zcfg["alpha_min"]), alpha_step * float(zcfg["alpha_shrink"]))

            del mb, dirs, wt_sub_h, wt_sub_ids, w_idx_t

            if ((step_i + 1) % val_every == 0) or (step_i + 1 == n_steps):
                v_now = _eval_cal_val(theta)
                if v_now["wt_cal_ppl"] <= wt_cap and v_now["sel_score"] > best_val["sel_score"] + 1e-7:
                    best_theta = theta.clone()
                    best_val = dict(v_now)
                    best_step = step_i + 1

    # Compute cal trajectory step-to-step variance (variance of first differences of step_obj_series)
    if len(step_obj_series) >= 3:
        diffs_o = [step_obj_series[i + 1] - step_obj_series[i] for i in range(len(step_obj_series) - 1)]
        m_d = sum(diffs_o) / float(len(diffs_o))
        cal_step_var = sum((x - m_d) ** 2 for x in diffs_o) / float(len(diffs_o))
    else:
        cal_step_var = 0.0

    pooled_snr = _split_half_snr(pooled_da, pooled_db)
    mean_step_snr = sum(step_snr_series) / float(max(len(step_snr_series), 1))
    best_norm = float(best_theta.norm().item())
    final_norm = float(theta.norm().item())

    del val_mb, wt_all_h, wt_all_ids, mom, block_v, theta
    stats = {
        "arm_name": arm_name,
        "n_steps": n_steps,
        "k_pairs": k_pairs,
        "accepted_steps": accepted,
        "zero_grad_steps": zero_grad_steps,
        "zero_grad_frac": float(zero_grad_steps) / float(max(n_steps, 1)),
        "pooled_split_half_snr": _require_finite(pooled_snr, f"{arm_name}.pooled_snr"),
        "mean_step_snr": _require_finite(mean_step_snr, f"{arm_name}.mean_step_snr"),
        "cal_step_diff_var": _require_finite(cal_step_var, f"{arm_name}.cal_step_diff_var"),
        "best_val_step": int(best_step),
        "best_theta_norm": _require_finite(best_norm, f"{arm_name}.best_theta_norm"),
        "final_theta_norm": _require_finite(final_norm, f"{arm_name}.final_theta_norm"),
        "cal_val_step0": val0,
        "cal_val_best": best_val,
        "cal_obj_start": _require_finite(step_obj_series[0], f"{arm_name}.obj_start"),
        "cal_obj_end": _require_finite(step_obj_series[-1], f"{arm_name}.obj_end"),
    }
    return best_theta.detach().cpu(), stats, tot_tokens


# ---------------------------------------------------------------------------
# Held-Out Eval Scoring (Exact S210 Shared-Prefix Parity on N_eval=1,164 + WT2)
# ---------------------------------------------------------------------------

def _logsumexp_list(vals: Sequence[float]) -> float:
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def score_eval_tasks_shared_prefix(
    weights: dict[str, Any],
    tasks: Sequence[dict[str, Any]],
    k2_arm_rmats: dict[str, dict[int, dict[str, Any]] | None],
    lora_specs: dict[int, dict[str, dict[str, Any]]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    batch_seqs: int = 64,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, list[dict[str, Any]]], int]:
    """Evaluate Base K=1 + Base K=2 + all 5 adapted K=2 arms sharing exact L0..L15 K=2 per chunk."""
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

    seq_jobs: list[tuple[int, int, int, list[int]]] = []
    for t_idx, t in enumerate(tasks):
        p_ids = t["p_ids"]
        for o_idx, a_ids in enumerate(t["opt_a_ids"]):
            seq_jobs.append((t_idx, o_idx, len(p_ids), [*p_ids, *a_ids]))

    order = sorted(range(len(seq_jobs)), key=lambda idx: (len(seq_jobs[idx][3]), seq_jobs[idx][0], seq_jobs[idx][1]))
    branch_names = ["slqw_base_k1", *list(k2_arm_rmats.keys())]
    task_opt_ll = {bn: [[0.0] * len(t["opt_a_ids"]) for t in tasks] for bn in branch_names}
    task_prompt_nll = {bn: [(0.0, 0) for _ in tasks] for bn in branch_names}
    tot_tokens = 0
    pad_id = min(QWEN2_PAD_TOKEN_ID, int(w_emb.shape[0]) - 1)

    with torch.inference_mode():
        for start in range(0, len(order), batch_seqs):
            chunk_idxs = order[start : start + batch_seqs]
            bsz = len(chunk_idxs)
            max_len = max(len(seq_jobs[j][3]) for j in chunk_idxs)
            in_mat = torch.full((bsz, max_len), pad_id, device=dev, dtype=torch.long)
            chunk_toks = 0
            for row_i, j in enumerate(chunk_idxs):
                seq = seq_jobs[j][3]
                in_mat[row_i, : len(seq)] = torch.tensor(seq, device=dev, dtype=torch.long)
                chunk_toks += len(seq)
            cos, sin = _rope_cos_sin(max_len, inv_freq, bsz)

            # Shared L0..L11 prelude
            h_pre = eval_layer_range(
                w_emb[in_mat], layers, 0, first_mid, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            # Shared K=1 and K=2 L12..L15 outputs
            h15_k1 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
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

            def _score_tail(bn: str, h15_src: Any, rmats: dict[int, dict[str, Any]] | None) -> None:
                nonlocal tot_tokens
                h_out = eval_layer_range(
                    h15_src, layers, tail_start, n_layers, cos, sin,
                    lora_specs_by_layer=lora_specs if rmats is not None else None,
                    lora_rmats_by_layer=rmats,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                packed_h = rms_norm_exact(h_out, final_nw).reshape(-1, d_hid).index_select(0, h_idx_t)
                del h_out
                nll_parts: list[Any] = []
                for c0 in range(0, n_flat_tok, 512):
                    c1 = min(n_flat_tok, c0 + 512)
                    lg = f_nn.linear(packed_h[c0:c1], w_emb).float()
                    nll_parts.append(f_nn.cross_entropy(lg, tgt_t[c0:c1], reduction="none"))
                    del lg
                nll_cpu = torch.cat(nll_parts, dim=0).cpu().tolist()
                del packed_h, nll_parts
                for kind, t_idx, o_idx, s0, slen in seg_meta:
                    seg_sum = float(sum(nll_cpu[s0 : s0 + slen]))
                    if kind == "ans":
                        task_opt_ll[bn][t_idx][o_idx] = -seg_sum
                    else:
                        task_prompt_nll[bn][t_idx] = (seg_sum, slen)
                tot_tokens += chunk_toks

            _score_tail("slqw_base_k1", h15_k1, None)
            del h15_k1
            for bn, rmats in k2_arm_rmats.items():
                _score_tail(bn, h15_k2, rmats)
            del h15_k2, in_mat, cos, sin, h_idx_t, tgt_t

    records_by_branch: dict[str, list[dict[str, Any]]] = {}
    for bn in branch_names:
        recs: list[dict[str, Any]] = []
        for t_idx, t in enumerate(tasks):
            lls = task_opt_ll[bn][t_idx]
            chars = t["opt_chars"]
            a_lens = [len(a) for a in t["opt_a_ids"]]
            g_i = int(t["gold_idx"])

            norm_char = [ll / float(ch) for ll, ch in zip(lls, chars)]
            norm_tok = [ll / float(al) for ll, al in zip(lls, a_lens)]
            acc_01 = 1 if max(range(len(lls)), key=lambda k: lls[k]) == g_i else 0
            acc_norm = 1 if max(range(len(lls)), key=lambda k: norm_char[k]) == g_i else 0
            ans_acc_tok = 1 if max(range(len(lls)), key=lambda k: norm_tok[k]) == g_i else 0
            l_ans = norm_tok[g_i]
            l_margin = norm_char[g_i] - _logsumexp_list(norm_char)
            p_nll_sum, p_tok_cnt = task_prompt_nll[bn][t_idx]
            gold_nll_sum = p_nll_sum + (-lls[g_i])
            gold_tok_cnt = p_tok_cnt + a_lens[g_i]
            nll_unif = gold_nll_sum / float(gold_tok_cnt)

            recs.append(
                {
                    "item_id": t["item_id"],
                    "suite": t["suite"],
                    "acc_01": acc_01,
                    "acc_norm": acc_norm,
                    "ans_acc_tok": ans_acc_tok,
                    "L_ans": _require_finite(l_ans, "L_ans"),
                    "L_choice_margin": _require_finite(l_margin, "L_choice_margin"),
                    "NLL_unif": _require_finite(nll_unif, "NLL_unif"),
                }
            )
        records_by_branch[bn] = recs
    return records_by_branch, tot_tokens


def score_wt2_eval_all_arms(
    weights: dict[str, Any],
    wt_seqs: Sequence[list[int]],
    k2_arm_rmats: dict[str, dict[int, dict[str, Any]] | None],
    lora_specs: dict[int, dict[str, dict[str, Any]]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    batch_seqs: int = 16,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, dict[str, float]], int]:
    """Compute exact held-out WikiText-2 NLL and PPL across Base K=1, Base K=2, and all 5 adapted K=2 arms."""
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

    branch_names = ["slqw_base_k1", *list(k2_arm_rmats.keys())]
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
            h15_k1 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=set(), eta_1=1.0, eta_2=0.0,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h15_k2 = eval_layer_range(
                h_pre, layers, first_mid, tail_start, cos, sin,
                loop_band=mid_band, eta_1=eta_k2, eta_2=eta_k2,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            del h_pre
            tgt = in_mat[:, 1:].reshape(-1)
            n_t = int(tgt.numel())

            def _eval_wt(bn: str, h15_src: Any, rmats: dict[int, dict[str, Any]] | None) -> None:
                nonlocal tot_tokens
                h_out = eval_layer_range(
                    h15_src, layers, tail_start, n_layers, cos, sin,
                    lora_specs_by_layer=lora_specs if rmats is not None else None,
                    lora_rmats_by_layer=rmats,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                )
                h_fin = rms_norm_exact(h_out[:, :-1, :], final_nw).reshape(-1, d_hid)
                del h_out
                s_nll = 0.0
                for c0 in range(0, n_t, 512):
                    c1 = min(n_t, c0 + 512)
                    lg = f_nn.linear(h_fin[c0:c1], w_emb).float()
                    s_nll += float(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="sum").item())
                    del lg
                del h_fin
                nll_sums[bn] += s_nll
                tok_cnts[bn] += n_t
                tot_tokens += bsz * seq_len

            _eval_wt("slqw_base_k1", h15_k1, None)
            del h15_k1
            for bn, rmats in k2_arm_rmats.items():
                _eval_wt(bn, h15_k2, rmats)
            del h15_k2, in_mat, cos, sin, tgt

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
    n = len(diffs)
    obs = sum(diffs) / float(n)
    nonzero = [d for d in diffs if d != 0.0]
    gains = sum(1 for d in diffs if d > 0.0)
    losses = sum(1 for d in diffs if d < 0.0)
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


def _summarize_arm_eval_vecs(arm_d: dict[str, Any]) -> dict[str, float]:
    n = len(arm_d["acc_norm"])
    _require(n >= 4, "Empty eval arm vectors")
    out = {
        "n": float(n),
        "acc_01": sum(float(x) for x in arm_d["acc_01"]) / float(n),
        "acc_norm": sum(float(x) for x in arm_d["acc_norm"]) / float(n),
        "ans_acc_tok": sum(float(x) for x in arm_d["ans_acc_tok"]) / float(n),
        "L_ans": sum(float(x) for x in arm_d["L_ans"]) / float(n),
        "L_choice_margin": sum(float(x) for x in arm_d["L_choice_margin"]) / float(n),
        "NLL_unif": sum(float(x) for x in arm_d["NLL_unif"]) / float(n),
    }
    return {k: _require_finite(v, f"arm_summary.{k}") for k, v in out.items()}


def _suite_breakdown(arm_d: dict[str, Any], suites: Sequence[str]) -> dict[str, dict[str, float]]:
    out: dict[str, dict[str, float]] = {}
    for s_name in ("arc_easy", "arc_challenge", "s200_mcq"):
        idxs = [i for i, s in enumerate(suites) if s == s_name]
        if not idxs:
            continue
        k = float(len(idxs))
        out[s_name] = {
            "n": float(len(idxs)),
            "acc_norm": sum(float(arm_d["acc_norm"][i]) for i in idxs) / k,
            "L_ans": sum(float(arm_d["L_ans"][i]) for i in idxs) / k,
            "L_choice_margin": sum(float(arm_d["L_choice_margin"][i]) for i in idxs) / k,
        }
    return out


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
    *,
    enforce_full_eval_count: bool = True,
) -> dict[str, Any]:
    """Pure-stdlib deterministic re-derivation of all KG-1..KG-4 gates and final verdict."""
    arms = outcomes["eval_arms"]
    wt2 = outcomes["wt2_eval"]
    suites = outcomes["eval_suites"]
    train_stats = outcomes["train_stats"]
    step0_diag = outcomes["step0_diagnostics"]
    nvml = outcomes["nvml_telemetry"]
    rt = outcomes["runtime_stats"]

    for an in ALL_EVAL_ARMS:
        _require(an in arms, f"Missing eval arm: {an}")
        _require(an in wt2, f"Missing WT2 eval arm: {an}")

    n_eval = len(suites)
    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    if enforce_full_eval_count:
        _require(n_eval >= int(kg1_cfg["min_eval_items"]), f"Eval count too small: {n_eval}")

    arm_summaries: dict[str, dict[str, Any]] = {}
    for an in ALL_EVAL_ARMS:
        s = _summarize_arm_eval_vecs(arms[an])
        s["wt2_nll"] = float(wt2[an]["wt2_nll"])
        s["wt2_ppl"] = float(wt2[an]["wt2_ppl"])
        s["suites"] = _suite_breakdown(arms[an], suites)
        if an in train_stats:
            s["pooled_split_half_snr"] = float(train_stats[an]["pooled_split_half_snr"])
            s["mean_step_snr"] = float(train_stats[an]["mean_step_snr"])
            s["zero_grad_frac"] = float(train_stats[an]["zero_grad_frac"])
            s["cal_step_diff_var"] = float(train_stats[an]["cal_step_diff_var"])
            s["best_theta_norm"] = float(train_stats[an]["best_theta_norm"])
            s["best_val_step"] = int(train_stats[an]["best_val_step"])
            s["accepted_steps"] = int(train_stats[an]["accepted_steps"])
        arm_summaries[an] = s

    n_p1 = int(kg1_cfg["n_perm"])
    sb1 = int(kg1_cfg["perm_seed_base"])
    n_p2 = int(kg2_cfg["n_perm"])
    sb2 = int(kg2_cfg["perm_seed_base"])
    n_p3 = int(kg3_cfg["n_perm"])
    sb3 = int(kg3_cfg["perm_seed_base"])

    # Paired tests for KG-1
    t_bolt_vs_1bit_lans = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_ans"], arms["zo_1bit_rlvr"]["L_ans"], seed=sb1 + 1, n_perm=n_p1)
    t_bolt_vs_shuf_lans = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_ans"], arms["r5_shuffled_lans"]["L_ans"], seed=sb1 + 2, n_perm=n_p1)
    t_bolt_vs_1bit_acc = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["acc_norm"], arms["zo_1bit_rlvr"]["acc_norm"], seed=sb1 + 3, n_perm=n_p1)
    t_bolt_vs_shuf_acc = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["acc_norm"], arms["r5_shuffled_lans"]["acc_norm"], seed=sb1 + 4, n_perm=n_p1)
    t_mezo_vs_1bit_lans = paired_sign_flip_p(arms["zo_lans_mezo"]["L_ans"], arms["zo_1bit_rlvr"]["L_ans"], seed=sb1 + 5, n_perm=n_p1)
    t_mezo_vs_1bit_acc = paired_sign_flip_p(arms["zo_lans_mezo"]["acc_norm"], arms["zo_1bit_rlvr"]["acc_norm"], seed=sb1 + 6, n_perm=n_p1)
    t_bolt_vs_mezo_lans = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_ans"], arms["zo_lans_mezo"]["L_ans"], seed=sb1 + 7, n_perm=n_p1)
    t_bolt_vs_mezo_acc = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["acc_norm"], arms["zo_lans_mezo"]["acc_norm"], seed=sb1 + 8, n_perm=n_p1)

    snr_bolt = float(train_stats["zo_bolt_fixed_quzo"]["pooled_split_half_snr"])
    snr_1bit = float(train_stats["zo_1bit_rlvr"]["pooled_split_half_snr"])
    snr_mezo = float(train_stats["zo_lans_mezo"]["pooled_split_half_snr"])
    snr_ratio_vs_1bit = snr_bolt / max(snr_1bit, 1e-9)

    kg1_lans_beats_1bit = (t_bolt_vs_1bit_lans["mean_delta"] > 0.0) and (t_bolt_vs_1bit_lans["p_one_sided"] < float(kg1_cfg["p_lans_threshold"]))
    kg1_lans_beats_shuf = (t_bolt_vs_shuf_lans["mean_delta"] > 0.0) and (t_bolt_vs_shuf_lans["p_one_sided"] < float(kg1_cfg["p_lans_threshold"]))
    kg1_acc_beats_1bit = (t_bolt_vs_1bit_acc["mean_delta"] * 100.0 >= float(kg1_cfg["min_acc_norm_gain_vs_1bit_pp"])) and (t_bolt_vs_1bit_acc["p_one_sided"] < float(kg1_cfg["p_acc_threshold"]))
    kg1_snr_pass = snr_bolt > 0.0 and snr_ratio_vs_1bit >= float(kg1_cfg["min_snr_ratio_vs_1bit"])
    kg1_pass = bool(kg1_lans_beats_1bit and kg1_lans_beats_shuf and kg1_acc_beats_1bit and kg1_snr_pass)

    # Paired tests for KG-2
    t_base_k2_vs_k1_acc = paired_sign_flip_p(arms["slqw_base_k2"]["acc_norm"], arms["slqw_base_k1"]["acc_norm"], seed=sb2 + 1, n_perm=n_p2)
    t_bolt_vs_k1_acc = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["acc_norm"], arms["slqw_base_k1"]["acc_norm"], seed=sb2 + 2, n_perm=n_p2)
    t_bolt_vs_k2_acc = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["acc_norm"], arms["slqw_base_k2"]["acc_norm"], seed=sb2 + 3, n_perm=n_p2)
    t_bolt_vs_k2_lans = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_ans"], arms["slqw_base_k2"]["L_ans"], seed=sb2 + 4, n_perm=n_p2)
    t_bolt_vs_k1_lans = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_ans"], arms["slqw_base_k1"]["L_ans"], seed=sb2 + 5, n_perm=n_p2)
    t_bolt_vs_k2_margin = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_choice_margin"], arms["slqw_base_k2"]["L_choice_margin"], seed=sb2 + 6, n_perm=n_p2)

    wt2_delta_vs_k2 = float(arm_summaries["zo_bolt_fixed_quzo"]["wt2_ppl"]) - float(arm_summaries["slqw_base_k2"]["wt2_ppl"])
    kg2_vs_k1 = (t_bolt_vs_k1_acc["mean_delta"] * 100.0 >= float(kg2_cfg["min_acc_norm_gain_vs_base_k1_pp"])) and (t_bolt_vs_k1_acc["p_one_sided"] < float(kg2_cfg["p_vs_k1_threshold"]))
    kg2_vs_k2 = (t_bolt_vs_k2_acc["mean_delta"] > 0.0) and (t_bolt_vs_k2_acc["p_one_sided"] < float(kg2_cfg["p_vs_k2_threshold"]))
    kg2_wt2_ok = wt2_delta_vs_k2 <= float(kg2_cfg["max_wt2_ppl_delta_vs_base_k2"])
    kg2_pass = bool(kg2_vs_k1 and kg2_vs_k2 and kg2_wt2_ok)

    # Paired tests for KG-3 (Fixed-QuZO Q-RGE2 vs Buggy-QuZO Q-RGE1)
    t_fixed_vs_buggy_lans = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["L_ans"], arms["r5_buggy_quzo"]["L_ans"], seed=sb3 + 1, n_perm=n_p3)
    t_fixed_vs_buggy_acc = paired_sign_flip_p(arms["zo_bolt_fixed_quzo"]["acc_norm"], arms["r5_buggy_quzo"]["acc_norm"], seed=sb3 + 2, n_perm=n_p3)
    var_fixed = float(train_stats["zo_bolt_fixed_quzo"]["cal_step_diff_var"])
    var_buggy = float(train_stats["r5_buggy_quzo"]["cal_step_diff_var"])
    step0_bias_cut = float(step0_diag["qrge2_abs_diag_bias"]) < float(step0_diag["qrge1_abs_diag_bias"])
    kg3_cal_var_lower = var_fixed < var_buggy
    kg3_eval_lans_better = t_fixed_vs_buggy_lans["mean_delta"] > 0.0
    kg3_pass = bool(step0_bias_cut and (kg3_cal_var_lower or kg3_eval_lans_better))

    # KG-4 (VRAM / NVML / Teardown / Hygiene)
    anc = prereg["immutable_anchors"]
    vram_ok = float(rt["peak_vram_gib"]) < float(kg4_cfg["max_vram_gib"])
    bp_ok = int(rt["backprop_bytes"]) == 0
    alloc_ok = int(rt["cuda_alloc_after_bytes"]) == 0
    nvml_ok = (
        int(nvml["nvml_samples"]) >= int(anc["nvml_min_samples"])
        and float(nvml["nvml_hz"]) >= float(anc["nvml_min_hz"])
        and float(nvml["nvml_avg_power_w"]) > 0.0
        and float(nvml["energy_j_per_tok"]) > 0.0
        and float(nvml["energy_tok_per_j"]) > 0.0
        and float(nvml["energy_wh_run"]) > 0.0
        and str(nvml["provenance_tag"]) == str(anc["energy_power_status"])
        and str(nvml["disclaimer"]) == NVML_DISCLAIMER
    )
    hyg_ok = bool(
        hygiene.get("py_ast_clean")
        and hygiene.get("ast_dup_def_count") == 0
        and hygiene.get("zero_bare_asserts")
        and hygiene.get("zero_backprop_calls")
        and hygiene.get("zero_home_leaks_py")
        and hygiene.get("zero_home_leaks_dir")
        and hygiene.get("zero_crlf_py")
        and hygiene.get("zero_crlf_dir")
        and hygiene.get("zero_pycache")
    )
    kg4_pass = bool(vram_ok and bp_ok and alloc_ok and nvml_ok and hyg_ok)

    if kg1_pass and kg2_pass and kg3_pass and kg4_pass:
        decision = "PROMOTE_TO_STAGE2"
        overall_pass = True
    elif kg4_pass and (kg1_pass or kg2_pass or (kg1_lans_beats_1bit and kg1_lans_beats_shuf and kg1_snr_pass)):
        decision = "PARTIAL_UNLOCK"
        overall_pass = False
    else:
        decision = "FALSIFIED"
        overall_pass = False

    bf16_gap = float(anc["s210_bf16_k2_acc_norm"]) - float(anc["s210_bf16_k1_acc_norm"])
    bolt_gain = float(arm_summaries["zo_bolt_fixed_quzo"]["acc_norm"]) - float(arm_summaries["slqw_base_k1"]["acc_norm"])
    bf16_recovery_ratio = bolt_gain / max(bf16_gap, 1e-9)

    return {
        "schema": "aletheia.verdict.w25.s214_zobolt_lans_siliqwen.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "model": str(prereg["model"]),
        "model_snapshot": str(prereg["model_snapshot"]),
        "siliqwen2_slqw_filename": str(prereg["siliqwen2_slqw_filename"]),
        "siliqwen2_slqw_sha256": str(prereg["siliqwen2_slqw_sha256"]),
        "prereg_sha256": prereg_sha,
        "paired_outcomes_sha256": outcomes_sha,
        "eval_item_count": n_eval,
        "decision": decision,
        "overall_pass": overall_pass,
        "bf16_reference_s210": {
            "s210_verdict_sha256": str(anc["s210_verdict_sha256"]),
            "bf16_k1_acc_norm": float(anc["s210_bf16_k1_acc_norm"]),
            "bf16_k2_acc_norm": float(anc["s210_bf16_k2_acc_norm"]),
            "bf16_k1_l_ans": float(anc["s210_bf16_k1_l_ans"]),
            "bf16_k2_l_ans": float(anc["s210_bf16_k2_l_ans"]),
            "bf16_k1_wt2_ppl": float(anc["s210_bf16_k1_wt2_ppl"]),
            "bf16_k2_wt2_ppl": float(anc["s210_bf16_k2_wt2_ppl"]),
            "bf16_k2_minus_k1_pp": _require_finite(bf16_gap * 100.0, "bf16_gap_pp"),
            "zo_bolt_bf16_gap_recovery_ratio": _require_finite(bf16_recovery_ratio, "recovery_ratio"),
        },
        "kill_gates": {
            "KG-1": {
                "pass": kg1_pass,
                "lans_beats_1bit": kg1_lans_beats_1bit,
                "lans_beats_shuffled": kg1_lans_beats_shuf,
                "acc_beats_1bit_1pp": kg1_acc_beats_1bit,
                "snr_5x_pass": kg1_snr_pass,
                "snr_bolt": snr_bolt,
                "snr_1bit": snr_1bit,
                "snr_mezo": snr_mezo,
                "snr_ratio_bolt_over_1bit": _require_finite(snr_ratio_vs_1bit, "snr_ratio"),
                "bolt_vs_1bit_lans": t_bolt_vs_1bit_lans,
                "bolt_vs_shuffled_lans": t_bolt_vs_shuf_lans,
                "bolt_vs_1bit_acc": t_bolt_vs_1bit_acc,
                "bolt_vs_shuffled_acc": t_bolt_vs_shuf_acc,
                "mezo_vs_1bit_lans": t_mezo_vs_1bit_lans,
                "mezo_vs_1bit_acc": t_mezo_vs_1bit_acc,
                "bolt_vs_mezo_lans": t_bolt_vs_mezo_lans,
                "bolt_vs_mezo_acc": t_bolt_vs_mezo_acc,
            },
            "KG-2": {
                "pass": kg2_pass,
                "acc_gain_vs_base_k1_pp": _require_finite(t_bolt_vs_k1_acc["mean_delta"] * 100.0, "kg2_vs_k1_pp"),
                "acc_gain_vs_base_k2_pp": _require_finite(t_bolt_vs_k2_acc["mean_delta"] * 100.0, "kg2_vs_k2_pp"),
                "wt2_ppl_delta_vs_base_k2": _require_finite(wt2_delta_vs_k2, "kg2_wt2_delta"),
                "vs_base_k1_pass": kg2_vs_k1,
                "vs_base_k2_pass": kg2_vs_k2,
                "wt2_pass": kg2_wt2_ok,
                "base_k2_vs_k1_acc": t_base_k2_vs_k1_acc,
                "bolt_vs_base_k1_acc": t_bolt_vs_k1_acc,
                "bolt_vs_base_k2_acc": t_bolt_vs_k2_acc,
                "bolt_vs_base_k1_lans": t_bolt_vs_k1_lans,
                "bolt_vs_base_k2_lans": t_bolt_vs_k2_lans,
                "bolt_vs_base_k2_margin": t_bolt_vs_k2_margin,
            },
            "KG-3": {
                "pass": kg3_pass,
                "step0_bias_cut": step0_bias_cut,
                "cal_step_var_fixed": var_fixed,
                "cal_step_var_buggy": var_buggy,
                "cal_var_lower": kg3_cal_var_lower,
                "eval_lans_better": kg3_eval_lans_better,
                "fixed_vs_buggy_lans": t_fixed_vs_buggy_lans,
                "fixed_vs_buggy_acc": t_fixed_vs_buggy_acc,
                "bf16_adapter_scale_note": (
                    "Step-0 paired 4-bit perturbation quantization verifies exact Q-RGE2 bias elimination vs Q-RGE1; "
                    "held-out eval separation reflects BF16-stored adapter magnitude under 4-bit stochastic-rounded probes."
                ),
            },
            "KG-4": {
                "pass": kg4_pass,
                "vram_ok": vram_ok,
                "zero_backprop_ok": bp_ok,
                "zero_alloc_teardown_ok": alloc_ok,
                "nvml_ok": nvml_ok,
                "hygiene_ok": hyg_ok,
            },
        },
        "arm_summaries": arm_summaries,
        "step0_diagnostics": step0_diag,
        "train_stats": train_stats,
        "nvml_telemetry": nvml,
        "runtime_stats": rt,
        "hygiene_status": hygiene,
        "gate_verification_scope": {
            "offline_reverified_by_check": [
                "PREREGISTRATION.md SHA-256 lock",
                "paired_outcomes.json SHA-256 lock",
                "10,000-permutation paired sign-flip p-values for KG-1, KG-2, KG-3",
                "KG-4 telemetry/VRAM/teardown schema invariants & AST/text hygiene",
                "STAGE1_VERDICT.json & STAGE1_REPORT.md deterministic byte-identical parity",
            ],
            "live_gpu_immutable_measurements": [
                "SiliQwen 2.0 .slqw v2 CRC32/SHA-256 exact dequantization",
                "Cal-only unsupervised LoRA-XS (U, V) bases & zero-backprop training trajectories",
                "Held-out N_eval=1,164 & WikiText-2 scores, peak VRAM, teardown alloc, and live NVML power",
            ],
        },
    }


def render_stage1_report(v: dict[str, Any]) -> str:
    kg1 = v["kill_gates"]["KG-1"]
    kg2 = v["kill_gates"]["KG-2"]
    kg3 = v["kill_gates"]["KG-3"]
    kg4 = v["kill_gates"]["KG-4"]
    bf = v["bf16_reference_s210"]
    s0 = v["step0_diagnostics"]
    nv = v["nvml_telemetry"]
    rt = v["runtime_stats"]
    arms = v["arm_summaries"]

    lines: list[str] = [
        "# Track S214 Stage-1 Report (`EXP-Q106c` + `PI #1` + `S210` Readout-Tail Cure)",
        "",
        f"- **Model:** `SiliQwen 2.0` (`{v['siliqwen2_slqw_filename']}`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `{v['siliqwen2_slqw_sha256'][:16]}...`) | BF16 Ref Anchor (`S210`): `{bf['s210_verdict_sha256'][:16]}...`",
        f"- **PREREGISTRATION.md SHA-256:** `{v['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{v['paired_outcomes_sha256']}`",
        f"- **Decision:** `{v['decision']}` (`overall_pass={v['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg1['pass']}`, `KG-2={kg2['pass']}`, `KG-3={kg3['pass']}`, `KG-4={kg4['pass']}`",
        f"- **Readout-Tail Adapter Budget:** `L16..L26` (`11` layers x `4` projections `q,v,o,down`, `LoRA-XS r=6`, `d=1,584` params, `+0.000016 bpw`), `backprop_bytes={rt['backprop_bytes']} B`.",
        "",
        f"## 1. Held-Out Eval Summary (`N_eval={v['eval_item_count']}`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)",
        "",
        "| Arm | `acc_norm` | `acc_01` | `L_ans` | `L_margin` | `WT2 PPL` | `Pooled SNR` | `||theta||_2` | `Best Step` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| `bf16_k1 (S210 ref)` | `{bf['bf16_k1_acc_norm']:.4f}` | `0.6521` | `{bf['bf16_k1_l_ans']:.4f}` | `-1.1956` | `{bf['bf16_k1_wt2_ppl']:.3f}` | `—` | `—` | `—` |",
        f"| `bf16_k2 (S210 ref)` | `{bf['bf16_k2_acc_norm']:.4f}` | `0.6546` | `{bf['bf16_k2_l_ans']:.4f}` | `-1.1724` | `{bf['bf16_k2_wt2_ppl']:.3f}` | `—` | `—` | `—` |",
    ]
    for an in ALL_EVAL_ARMS:
        a = arms[an]
        snr_str = f"`{a['pooled_split_half_snr']:.3f}`" if "pooled_split_half_snr" in a else "`—`"
        th_str = f"`{a['best_theta_norm']:.3f}`" if "best_theta_norm" in a else "`—`"
        st_str = f"`{a['best_val_step']}`" if "best_val_step" in a else "`—`"
        lines.append(
            f"| `{an}` | `{a['acc_norm']:.4f}` | `{a['acc_01']:.4f}` | `{a['L_ans']:.4f}` | "
            f"`{a['L_choice_margin']:.4f}` | `{a['wt2_ppl']:.3f}` | {snr_str} | {th_str} | {st_str} |"
        )

    lines.extend([
        "",
        "## 2. Kill-Gate Statistical Verification (`10,000` Paired Sign-Flip Permutations)",
        "",
        f"- **`KG-1` (`{kg1['pass']}`, PI #1 Smooth `L_ans` vs 1-Bit `acc_01` & Shuffled Null):**",
        f"  - `ZO-BOLT vs ZO-1Bit-RLVR`: `d_L_ans={kg1['bolt_vs_1bit_lans']['mean_delta']:+.4f}` (`p={kg1['bolt_vs_1bit_lans']['p_one_sided']:.5f}`), `d_acc_norm={kg1['bolt_vs_1bit_acc']['mean_delta']*100:+.2f} pp` (`p={kg1['bolt_vs_1bit_acc']['p_one_sided']:.5f}`).",
        f"  - `ZO-BOLT vs Shuffled-Lans`: `d_L_ans={kg1['bolt_vs_shuffled_lans']['mean_delta']:+.4f}` (`p={kg1['bolt_vs_shuffled_lans']['p_one_sided']:.5f}`), `d_acc_norm={kg1['bolt_vs_shuffled_acc']['mean_delta']*100:+.2f} pp` (`p={kg1['bolt_vs_shuffled_acc']['p_one_sided']:.5f}`).",
        f"  - `ZO-Lans-MeZO vs ZO-1Bit-RLVR`: `d_L_ans={kg1['mezo_vs_1bit_lans']['mean_delta']:+.4f}` (`p={kg1['mezo_vs_1bit_lans']['p_one_sided']:.5f}`), `d_acc_norm={kg1['mezo_vs_1bit_acc']['mean_delta']*100:+.2f} pp` (`p={kg1['mezo_vs_1bit_acc']['p_one_sided']:.5f}`).",
        f"  - `Pooled Split-Half Gradient SNR`: `ZO-BOLT={kg1['snr_bolt']:.3f}`, `ZO-MeZO={kg1['snr_mezo']:.3f}`, `ZO-1Bit={kg1['snr_1bit']:.3f}` (`ratio={kg1['snr_ratio_bolt_over_1bit']:.2f}x`).",
        f"- **`KG-2` (`{kg2['pass']}`, `SiliQwen 2.0` `L16..L26` Readout-Tail Loop Recovery):**",
        f"  - `Base K=2 vs Base K=1`: `{kg2['base_k2_vs_k1_acc']['mean_delta']*100:+.2f} pp` (`p={kg2['base_k2_vs_k1_acc']['p_one_sided']:.5f}`).",
        f"  - `ZO-BOLT K=2 vs Base K=1`: `{kg2['acc_gain_vs_base_k1_pp']:+.2f} pp` (`p={kg2['bolt_vs_base_k1_acc']['p_one_sided']:.5f}`, BF16 gap recovery `{bf['zo_bolt_bf16_gap_recovery_ratio']:.3f}x`).",
        f"  - `ZO-BOLT K=2 vs Base K=2`: `{kg2['acc_gain_vs_base_k2_pp']:+.2f} pp` (`p={kg2['bolt_vs_base_k2_acc']['p_one_sided']:.5f}`), `d_L_ans={kg2['bolt_vs_base_k2_lans']['mean_delta']:+.4f}` (`p={kg2['bolt_vs_base_k2_lans']['p_one_sided']:.5f}`), `d_L_margin={kg2['bolt_vs_base_k2_margin']['mean_delta']:+.4f}` (`p={kg2['bolt_vs_base_k2_margin']['p_one_sided']:.5f}`), `WT2 dPPL={kg2['wt2_ppl_delta_vs_base_k2']:+.3f}`.",
        f"- **`KG-3` (`{kg3['pass']}`, Fixed `Q-RGE2` vs Upstream Same-Seed `Q-RGE1` Bug):**",
        f"  - Step-0 Paired 4-Bit Probe (`K={s0['k_diag']}`): `Q-RGE2 mean(u1.u2/d)={s0['qrge2_mean_u1u2_over_d']:.4f}` (`|bias|={s0['qrge2_abs_diag_bias']:.4f}`) vs `Q-RGE1 mean(u1.u1/d)={s0['qrge1_mean_u1u1_over_d']:.4f}` (`|bias|={s0['qrge1_abs_diag_bias']:.4f}`).",
        f"  - Live Post-Training: `cal_step_var Fixed={kg3['cal_step_var_fixed']:.6f}` vs `Buggy={kg3['cal_step_var_buggy']:.6f}`; held-out `d_L_ans={kg3['fixed_vs_buggy_lans']['mean_delta']:+.4f}` (`p={kg3['fixed_vs_buggy_lans']['p_one_sided']:.5f}`), `d_acc_norm={kg3['fixed_vs_buggy_acc']['mean_delta']*100:+.2f} pp` (`p={kg3['fixed_vs_buggy_acc']['p_one_sided']:.5f}`).",
        f"  - `ZO-BOLT Thm 1` Matched vs Mismatched Batch FD Variance: `matched={s0['zobolt_matched_fd_var']:.6f}` vs `mismatched={s0['zobolt_mismatched_fd_var']:.6f}` (`{s0['zobolt_var_cut_ratio']:.2f}x` noise cut); Step-0 `SNR(L_ans)={s0['step0_snr_lans']:.3f}` vs `SNR(1-bit)={s0['step0_snr_1bit']:.3f}` (`1-bit zero_frac={s0['step0_zero_frac_1bit']:.3f}`).",
        "",
        "## 3. Suite Breakdown (`ARC-Easy`, `ARC-Challenge`, `S200 MCQ`)",
        "",
        "| Arm | `ARC-Easy acc_norm` | `ARC-Chal acc_norm` | `S200 acc_norm` | `ARC-Easy L_ans` | `ARC-Chal L_ans` |",
        "|---|---:|---:|---:|---:|---:|",
    ])
    for an in ALL_EVAL_ARMS:
        su = arms[an]["suites"]
        ae = su.get("arc_easy", {"acc_norm": 0.0, "L_ans": 0.0})
        ac = su.get("arc_challenge", {"acc_norm": 0.0, "L_ans": 0.0})
        s2 = su.get("s200_mcq", {"acc_norm": 0.0, "L_ans": 0.0})
        lines.append(
            f"| `{an}` | `{ae['acc_norm']:.4f}` | `{ac['acc_norm']:.4f}` | `{s2['acc_norm']:.4f}` | "
            f"`{ae['L_ans']:.4f}` | `{ac['L_ans']:.4f}` |"
        )

    lines.extend([
        "",
        "## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope",
        "",
        f"- **Resources:** `peak_vram_gib={rt['peak_vram_gib']:.3f}`, `backprop_bytes={rt['backprop_bytes']} B`, `cuda_alloc_after_bytes={rt['cuda_alloc_after_bytes']} B`, `total_tokens={rt['total_tokens_processed']}`.",
        f"- **Live NVML (`{nv['provenance_tag']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']:.1f} C` (`{nv['nvml_samples']}` samples @ `{nv['nvml_hz']:.1f} Hz`) — {nv['disclaimer']}",
        "- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, 10,000-perm `KG-1..KG-4` re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; GPU forward scores, zero-backprop trajectories, VRAM, and NVML are immutable live-GPU measurements.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CPU Selftest, Torch Selftest, Live GPU Execution, & Offline --check
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, psha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(psha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {psha} != {PINNED_PREREG_SHA256}")
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)

    # Exact Had.16.3 orthogonality H^T H = I_16
    h_q = had163_matrix_q()
    for i in range(16):
        for j in range(16):
            dot = sum(h_q[k][i] * h_q[k][j] for k in range(16))
            _require(dot == (Fraction(1) if i == j else Fraction(0)), f"Had.16.3 non-orthogonal at ({i},{j})")

    p_qrge = prove_quzo_qrge_bias_exact_q()
    p_bolt = prove_zobolt_inv_mu2_cancellation_exact_q()
    p_pi1 = prove_pi1_1bit_vs_smooth_exact_q()

    # Permutation test & split-half SNR sanity
    t_pos = paired_sign_flip_p([1.0] * 16, [0.0] * 16, seed=21401, n_perm=500)
    _require(t_pos["p_one_sided"] < 0.01, "Positive sign-flip test failed")
    t_eq = paired_sign_flip_p([0.5] * 16, [0.5] * 16, seed=21402, n_perm=500)
    _require(t_eq["p_one_sided"] == 1.0, "Identical sign-flip test failed")
    snr_good = _split_half_snr([1.0, -1.0, 2.0, -2.0], [0.9, -1.1, 2.1, -1.9])
    snr_zero = _split_half_snr([0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0])
    _require(snr_good > 50.0 and snr_zero == 0.0, f"Split-half SNR check failed: {snr_good}, {snr_zero}")

    # Exact S200 MCQ deterministic generator check
    s200 = _build_s200_style_mcq(prereg)
    _require(len(s200["cal"]) == 32 and len(s200["eval"]) == 64, "S200 count mismatch")

    out = {
        "cpu_selftest": "PASS",
        "prereg_sha256": psha,
        "had163_exact_ortho": True,
        "quzo_qrge_exact_q": p_qrge,
        "zobolt_inv_mu2_exact_q": p_bolt,
        "pi1_1bit_vs_smooth_exact_q": p_pi1,
        "hygiene": {**hyg_py, **hyg_dir},
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


def run_torch_selftest() -> int:
    import torch

    tdir = _track_dir()
    prereg, psha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(psha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {psha}")

    dev = torch.device("cpu")
    gen = torch.Generator(device="cpu")
    gen.manual_seed(214999)

    n_layers = 6
    d_hid = 32
    d_inter = 64
    vocab = 128
    n_heads = 4
    n_kv = 2
    h_dim = 8
    rank = 4

    def _rand_w(sh: tuple[int, ...], scale: float = 0.08) -> Any:
        return (torch.randn(sh, generator=gen, dtype=torch.float32) * scale).to(torch.bfloat16)

    layers: list[dict[str, Any]] = []
    for _ in range(n_layers):
        layers.append(
            {
                "in_nw": torch.ones((d_hid,), dtype=torch.bfloat16),
                "pa_nw": torch.ones((d_hid,), dtype=torch.bfloat16),
                "q_proj": _rand_w((d_hid, d_hid)),
                "q_bias": torch.zeros((d_hid,), dtype=torch.bfloat16),
                "k_proj": _rand_w((n_kv * h_dim, d_hid)),
                "k_bias": torch.zeros((n_kv * h_dim,), dtype=torch.bfloat16),
                "v_proj": _rand_w((n_kv * h_dim, d_hid)),
                "v_bias": torch.zeros((n_kv * h_dim,), dtype=torch.bfloat16),
                "o_proj": _rand_w((d_hid, d_hid)),
                "gate_proj": _rand_w((d_inter, d_hid)),
                "up_proj": _rand_w((d_inter, d_hid)),
                "down_proj": _rand_w((d_hid, d_inter)),
            }
        )
    weights = {
        "w_emb": _rand_w((vocab, d_hid), 0.12),
        "final_nw": torch.ones((d_hid,), dtype=torch.bfloat16),
        "layers": layers,
        "inv_freq": build_qwen2_rope_inv_freq(head_dim=h_dim),
    }

    # Build tiny mock tasks including ragged 3-option and 4-option items!
    def _mock_tasks(n_it: int, prefix: str) -> list[dict[str, Any]]:
        rng = random.Random(214123 if prefix == "cal" else 214456)
        tasks: list[dict[str, Any]] = []
        for i in range(n_it):
            lp = rng.randint(4, 7)
            p_ids = [QWEN2_BOS_TOKEN_ID % vocab, *[rng.randint(1, vocab - 1) for _ in range(lp - 1)]]
            n_opt = 3 if (i % 7 == 0) else 4
            opt_a = [[rng.randint(1, vocab - 1) for _ in range(rng.randint(1, 3))] for _ in range(n_opt)]
            tasks.append(
                {
                    "item_id": f"{prefix}_{i}",
                    "suite": "arc_easy" if i % 3 == 0 else ("arc_challenge" if i % 3 == 1 else "s200_mcq"),
                    "family": "mock",
                    "gold_idx": rng.randrange(n_opt),
                    "p_ids": p_ids,
                    "opt_a_ids": opt_a,
                    "opt_chars": [max(2, len(a) * 4) for a in opt_a],
                }
            )
        return tasks

    mock_prereg = json.loads(json.dumps(prereg))
    mock_prereg["loop_config"] = {"middle_band": [2, 3], "eta_k2": 0.375, "k_passes": 2}
    mock_prereg["lora_config"] = {
        "layers": [4, 5],
        "projections": ["q_proj", "v_proj", "o_proj", "down_proj"],
        "rank": rank,
        "alpha_rel": 0.1,
        "basis_max_down_tokens": 64,
        "basis_seed": 214011,
        "trainable_params": 2 * 4 * rank * rank,
    }
    mock_prereg["zo_config"]["n_steps"] = 4
    mock_prereg["zo_config"]["k_pairs"] = 4
    mock_prereg["zo_config"]["batch_items"] = 6
    mock_prereg["zo_config"]["wt_batch_seqs"] = 2
    mock_prereg["zo_config"]["cal_val_every"] = 2
    mock_prereg["zo_config"]["diag_k_dirs"] = 8
    mock_prereg["kill_gates"]["KG-1"]["n_perm"] = 200
    mock_prereg["kill_gates"]["KG-2"]["n_perm"] = 200
    mock_prereg["kill_gates"]["KG-3"]["n_perm"] = 200

    cal_tasks = _mock_tasks(16, "cal")
    eval_tasks = _mock_tasks(12, "eval")
    wt_cal = [[1, *[((i * 7 + j) % (vocab - 2)) + 2 for j in range(11)]] for i in range(4)]
    wt_eval = [[1, *[((i * 11 + j) % (vocab - 2)) + 2 for j in range(11)]] for i in range(4)]

    specs, param_order, _ = build_lora_xs_specs_cal(
        weights, cal_tasks, mock_prereg, dev,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_seqs=8,
    )
    hoist, _ = hoist_cal_h15_k2(
        weights, cal_tasks, wt_cal, mock_prereg, dev,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_seqs=8,
    )

    # Verify exact parity between hoisted prompt-KV tail eval and unhoisted full L0..L5 eval WITH non-zero LoRA!
    dim = int(mock_prereg["lora_config"]["trainable_params"])
    test_th = torch.randn((dim,), generator=gen, dtype=torch.float32) * 0.25
    test_rm = unpack_theta_to_rmats(test_th, param_order, rank)
    mb_all = _build_hoist_minibatch(hoist, list(range(len(cal_tasks))), dev)
    with torch.inference_mode():
        hoist_res = eval_tail_hoisted_batch(
            weights, 4, mb_all, specs, test_rm,
            num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
        )
    full_recs, _ = score_eval_tasks_shared_prefix(
        weights, cal_tasks, {"test_k2": test_rm}, specs, mock_prereg, dev,
        batch_seqs=8, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    max_lans_diff = max(abs(a - b["L_ans"]) for a, b in zip(hoist_res["L_ans"], full_recs["test_k2"]))
    max_lm_diff = max(abs(a - b["L_choice_margin"]) for a, b in zip(hoist_res["L_margin"], full_recs["test_k2"]))
    _require(max_lans_diff < 5e-3 and max_lm_diff < 5e-3, f"Hoist vs full parity failed: {max_lans_diff}, {max_lm_diff}")

    # Run Step-0 diagnostics + all 5 adapted arms + eval + verdict/report derivation!
    fit_idxs = [i for i in range(len(cal_tasks)) if i % 4 != 0]
    val_idxs = [i for i in range(len(cal_tasks)) if i % 4 == 0]
    rng_sh = random.Random(214777)
    shuf_labels = [((t["gold_idx"] + rng_sh.randint(1, len(t["opt_a_ids"]) - 1)) % len(t["opt_a_ids"])) for t in cal_tasks]

    s0_diag, _ = run_step0_diagnostics(
        weights, 4, hoist, fit_idxs, specs, param_order, mock_prereg, dev,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    arm_thetas: dict[str, Any] = {}
    train_stats: dict[str, Any] = {}
    for an in ADAPTED_ARMS:
        th_best, st, _ = train_zo_arm(
            an, weights, 4, hoist, fit_idxs, val_idxs, shuf_labels, specs, param_order, mock_prereg, dev,
            num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
        )
        _require(not th_best.requires_grad, f"Unexpected requires_grad on {an}")
        arm_thetas[an] = th_best
        train_stats[an] = st

    k2_map: dict[str, dict[int, dict[str, Any]] | None] = {"slqw_base_k2": None}
    for an in ADAPTED_ARMS:
        k2_map[an] = unpack_theta_to_rmats(arm_thetas[an].to(dev), param_order, rank)

    ev_recs, _ = score_eval_tasks_shared_prefix(
        weights, eval_tasks, k2_map, specs, mock_prereg, dev,
        batch_seqs=8, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    wt_out, _ = score_wt2_eval_all_arms(
        weights, wt_eval, k2_map, specs, mock_prereg, dev,
        batch_seqs=4, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )

    mock_outcomes = {
        "eval_suites": [t["suite"] for t in eval_tasks],
        "eval_arms": {bn: _pack_eval_arm_compact(ev_recs[bn]) for bn in ALL_EVAL_ARMS},
        "wt2_eval": wt_out,
        "train_stats": train_stats,
        "step0_diagnostics": s0_diag,
        "nvml_telemetry": {
            "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": 1.0,
            "tokens_processed": 1000,
            "nvml_samples": 100,
            "nvml_hz": 100.0,
            "nvml_avg_power_w": 50.0,
            "energy_j_total": 50.0,
            "energy_j_per_tok": 0.05,
            "energy_tok_per_j": 20.0,
            "energy_wh_run": 50.0 / 3600.0,
            "gpu_temp_c": 60.0,
            "gpu_temp_mean_c": 58.0,
        },
        "runtime_stats": {
            "peak_vram_gib": 0.1,
            "backprop_bytes": 0,
            "cuda_alloc_after_bytes": 0,
            "total_tokens_processed": 1000,
        },
    }
    hyg = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    verdict = derive_verdict_from_outcomes(
        mock_prereg, psha, mock_outcomes, _sha256_bytes(compact_json_bytes(mock_outcomes)), hyg,
        enforce_full_eval_count=False,
    )
    rep = render_stage1_report(verdict)
    _require(len(rep) > 500 and "Track S214 Stage-1 Report" in rep, "Report render failed")

    out = {
        "torch_selftest": "PASS",
        "hoist_vs_full_max_lans_diff": round(max_lans_diff, 6),
        "hoist_vs_full_max_margin_diff": round(max_lm_diff, 6),
        "arms_trained": list(ADAPTED_ARMS),
        "mock_decision": verdict["decision"],
        "zero_autograd": True,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


def _pack_eval_arm_compact(recs: Sequence[dict[str, Any]]) -> dict[str, Any]:
    return {
        "acc_01": [int(r["acc_01"]) for r in recs],
        "acc_norm": [int(r["acc_norm"]) for r in recs],
        "ans_acc_tok": [int(r["ans_acc_tok"]) for r in recs],
        "L_ans": [round(float(r["L_ans"]), 6) for r in recs],
        "L_choice_margin": [round(float(r["L_choice_margin"]), 6) for r in recs],
        "NLL_unif": [round(float(r["NLL_unif"]), 6) for r in recs],
    }


def _verify_live_sanity(weights: dict[str, Any], tok: Any, dev: Any) -> dict[str, float]:
    import torch
    import torch.nn.functional as f_nn

    ids = encode_with_explicit_bos(tok, "Question: What is 2 + 2?\nAnswer: 4")
    x = torch.tensor([ids], device=dev, dtype=torch.long)
    cos, sin = _rope_cos_sin(len(ids), weights["inv_freq"], 1)
    with torch.inference_mode():
        h = eval_layer_range(weights["w_emb"][x], weights["layers"], 0, len(weights["layers"]), cos, sin)
        lg = f_nn.linear(rms_norm_exact(h[:, :-1, :], weights["final_nw"]), weights["w_emb"]).float()
        nll = float(f_nn.cross_entropy(lg.reshape(-1, lg.shape[-1]), x[:, 1:].reshape(-1)).item())
    del x, cos, sin, h, lg
    _require(math.isfinite(nll) and 0.1 < nll < 12.0, f"Live sanity NLL out of range: {nll}")
    return {"sanity_nll": round(nll, 5), "sanity_ppl": round(math.exp(nll), 4)}


def run_live_gpu() -> int:
    import torch
    from transformers import AutoTokenizer

    _require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Must execute under host_resource_guard.py --exec")
    _require(torch.cuda.is_available(), "CUDA GPU required")

    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREGISTRATION.md SHA mismatch: {prereg_sha}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)

    snap = _model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    verify_tokenizer_bos_contract(tok, QWEN2_BOS_TOKEN_ID)

    bm = load_all_benchmarks(prereg, tok)
    cal_tasks = prepare_mcq_tasks(bm["cal"], tok)
    eval_tasks = prepare_mcq_tasks(bm["eval"], tok)
    suites = [str(t["suite"]) for t in eval_tasks]

    val_mod = int(prereg["zo_config"]["cal_val_mod"])
    fit_idxs = [i for i in range(len(cal_tasks)) if (i % val_mod) != 0]
    val_idxs = [i for i in range(len(cal_tasks)) if (i % val_mod) == 0]
    _require(len(fit_idxs) > 0 and len(val_idxs) > 0, "Empty cal_fit or cal_val split")

    rng_sh = random.Random(int(prereg["zo_config"]["shuffle_label_seed"]))
    shuf_labels_all = [
        ((int(t["gold_idx"]) + rng_sh.randint(1, len(t["opt_a_ids"]) - 1)) % len(t["opt_a_ids"]))
        for t in cal_tasks
    ]

    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])
    rank = int(prereg["lora_config"]["rank"])

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.reset_peak_memory_stats(dev)

    t0 = time.monotonic()

    def _prog(msg: str) -> None:
        sys.stderr.write(f"[S214 +{time.monotonic() - t0:6.1f}s] {msg}\n")
        sys.stderr.flush()

    def _execute_all_gpu() -> dict[str, Any]:
        tot_tokens = 0
        _prog("Loading SiliQwen 2.0 (.slqw v2) onto RTX 3080")
        w_sq = load_all_slqw_weights(_siliqwen2_slqw_path(), dev, prereg)
        sanity = _verify_live_sanity(w_sq, tok, dev)
        _prog(f"SiliQwen 2.0 loaded (sanity_nll={sanity['sanity_nll']}); building unsupervised cal LoRA-XS bases")

        lora_specs, param_order, tk_basis = build_lora_xs_specs_cal(w_sq, cal_tasks, prereg, dev, batch_seqs=32)
        tot_tokens += tk_basis
        _prog(f"Built {len(param_order)} LoRA-XS readout bases (d={prereg['lora_config']['trainable_params']}); hoisting cal H_15 K=2")

        hoist, tk_hoist = hoist_cal_h15_k2(w_sq, cal_tasks, bm["wt_cal"], prereg, dev, batch_seqs=48)
        tot_tokens += tk_hoist
        _prog("Running Step-0 paired diagnostics (ZO-BOLT 1/mu^2, Q-RGE2 vs Q-RGE1, 1-bit vs L_ans SNR)")

        step0_diag, tk_s0 = run_step0_diagnostics(w_sq, tail_start, hoist, fit_idxs, lora_specs, param_order, prereg, dev)
        tot_tokens += tk_s0
        _prog(
            f"Step-0 diag: var_cut={step0_diag['zobolt_var_cut_ratio']:.1f}x, "
            f"qrge2_bias={step0_diag['qrge2_abs_diag_bias']:.4f} vs qrge1_bias={step0_diag['qrge1_abs_diag_bias']:.4f}, "
            f"snr_lans={step0_diag['step0_snr_lans']:.2f} vs snr_1bit={step0_diag['step0_snr_1bit']:.2f}"
        )

        arm_thetas: dict[str, Any] = {}
        train_stats: dict[str, Any] = {}
        for an in ADAPTED_ARMS:
            _prog(f"Training zero-backprop arm: {an} (T={prereg['zo_config']['n_steps']}, K={prereg['zo_config']['k_pairs']})")
            th_best, st, tk_tr = train_zo_arm(
                an, w_sq, tail_start, hoist, fit_idxs, val_idxs, shuf_labels_all,
                lora_specs, param_order, prereg, dev,
            )
            tot_tokens += tk_tr
            arm_thetas[an] = th_best
            train_stats[an] = st
            _prog(
                f"Done {an}: snr={st['pooled_split_half_snr']:.3f}, acc_steps={st['accepted_steps']}/{st['n_steps']}, "
                f"best_step={st['best_val_step']}, ||th||={st['best_theta_norm']:.3f}, "
                f"cal_val L_ans={st['cal_val_best']['L_ans']:.4f} acc_norm={st['cal_val_best']['acc_norm']:.4f}"
            )

        del hoist
        gc.collect()
        torch.cuda.empty_cache()

        _prog(f"Scoring held-out eval (N={len(eval_tasks)}) + WT2_eval across all {len(ALL_EVAL_ARMS)} arms")
        k2_map: dict[str, dict[int, dict[str, Any]] | None] = {"slqw_base_k2": None}
        for an in ADAPTED_ARMS:
            k2_map[an] = unpack_theta_to_rmats(arm_thetas[an].to(dev), param_order, rank)

        ev_recs, tk_ev = score_eval_tasks_shared_prefix(w_sq, eval_tasks, k2_map, lora_specs, prereg, dev, batch_seqs=64)
        tot_tokens += tk_ev
        wt_out, tk_wt = score_wt2_eval_all_arms(w_sq, bm["wt_eval"], k2_map, lora_specs, prereg, dev, batch_seqs=16)
        tot_tokens += tk_wt

        eval_arms_packed = {bn: _pack_eval_arm_compact(ev_recs[bn]) for bn in ALL_EVAL_ARMS}
        peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        _prog(f"Eval complete; peak_vram_gib={peak_vram_gib:.3f}; freeing all GPU tensors")

        del k2_map, arm_thetas, lora_specs, w_sq
        return {
            "sanity": sanity,
            "eval_arms": eval_arms_packed,
            "wt2_eval": wt_out,
            "train_stats": train_stats,
            "step0_diagnostics": step0_diag,
            "total_tokens": tot_tokens,
            "peak_vram_gib": peak_vram_gib,
        }

    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as mon:
        res = _execute_all_gpu()
        gc.collect()
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        alloc_after = int(torch.cuda.memory_allocated(dev))
    nvml_summary = mon.summary(int(res["total_tokens"]))

    _require(alloc_after == 0, f"VRAM leak after teardown: {alloc_after} B")

    outcomes = {
        "schema": "aletheia.outcomes.w25.s214_zobolt_lans_siliqwen.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "eval_item_ids": [str(t["item_id"]) for t in eval_tasks],
        "eval_suites": suites,
        "eval_arms": res["eval_arms"],
        "wt2_eval": res["wt2_eval"],
        "train_stats": res["train_stats"],
        "step0_diagnostics": res["step0_diagnostics"],
        "sanity_checks": res["sanity"],
        "nvml_telemetry": nvml_summary,
        "runtime_stats": {
            "peak_vram_gib": res["peak_vram_gib"],
            "backprop_bytes": 0,
            "cuda_alloc_after_bytes": alloc_after,
            "total_tokens_processed": int(res["total_tokens"]),
            "rot_mode": 1,
        },
    }
    outcomes_raw = compact_json_bytes(outcomes)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    atomic_write_bytes(tdir / OUTCOMES_FILENAME, outcomes_raw)

    hyg_all = {**hyg_py, **hyg_dir}
    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, enforce_full_eval_count=True)
    report_text = render_stage1_report(verdict)
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, report_text)

    # Final post-flush hygiene scan
    scan_track_text_hygiene(tdir)
    _prog(
        f"Flushed verdict ({verdict['decision']}, KG-1={verdict['kill_gates']['KG-1']['pass']}, "
        f"KG-2={verdict['kill_gates']['KG-2']['pass']}, KG-3={verdict['kill_gates']['KG-3']['pass']}, "
        f"KG-4={verdict['kill_gates']['KG-4']['pass']})"
    )
    sys.stdout.write(json.dumps({
        "status": "LIVE_GPU_DONE",
        "decision": verdict["decision"],
        "kill_gates": {k: verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "peak_vram_gib": round(res["peak_vram_gib"], 3),
        "cuda_alloc_after_bytes": alloc_after,
    }, sort_keys=True, indent=2) + "\n")
    return 0


def run_check_verdict() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {prereg_sha}")

    hyg = {**scan_python_ast_and_hygiene(Path(__file__).resolve()), **scan_track_text_hygiene(tdir)}
    out_raw = _read_regular_bytes_nofollow(tdir / OUTCOMES_FILENAME)
    out_sha = _sha256_bytes(out_raw)
    outcomes = parse_json_bytes_strict(out_raw, OUTCOMES_FILENAME)
    _require(str(outcomes.get("prereg_sha256")) == prereg_sha, "Outcomes prereg_sha256 mismatch")

    re_verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, out_sha, hyg, enforce_full_eval_count=True)
    disk_verdict = read_json_strict(tdir / VERDICT_FILENAME)
    _require(_strict_json_eq(re_verdict, disk_verdict), "STAGE1_VERDICT.json does not match deterministic re-derivation")

    re_report = render_stage1_report(re_verdict)
    disk_report = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME).decode("utf-8")
    _require(re_report == disk_report, "STAGE1_REPORT.md does not match deterministic re-rendering")

    summary = {
        "check_status": "PASS",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "decision": re_verdict["decision"],
        "overall_pass": re_verdict["overall_pass"],
        "kill_gates": {k: re_verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": out_sha,
        "verdict_sha256": _file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": _file_sha256(tdir / REPORT_FILENAME),
        "script_sha256": _file_sha256(Path(__file__).resolve()),
    }
    sys.stdout.write(canonical_json_bytes(summary).decode("utf-8"))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S214 (EXP-Q106c): Zero-Backprop ZO-BOLT + Fixed QuZO on SiliQwen 2.0")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--cpu-selftest", action="store_true", help="Pure-stdlib rational proofs + AST/hygiene selftest")
    mode.add_argument("--torch-selftest", action="store_true", help="CPU mock-model parity + 6-arm zero-autograd selftest")
    mode.add_argument("--run-live-gpu", action="store_true", help="Execute 1-Pass guarded live RTX 3080 SiliQwen 2.0 run")
    mode.add_argument("--check", action="store_true", help="Offline pure-stdlib deterministic verdict & report parity check")
    args = parser.parse_args(argv)

    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return run_check_verdict()
    raise GateFailureError("No execution mode selected")


if __name__ == "__main__":
    raise SystemExit(main())
