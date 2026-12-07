#!/usr/bin/env python3
"""Track S217 (EXP-Q107b): Confirmatory 3-Seed Replication & Mechanism Ablation
of S215's Zero-Backprop ZO-BOLT (L_ans) [L16-26 + lm_head] Breakthrough on
SiliQwen 2.0 vs Matched lm_head-Equipped 1-Bit & Shuffled-L_ans R5 Controls.

Zero backprop (torch.inference_mode() throughout, 0 B autograd).
Four CLI modes:
  --cpu-selftest   Pure-stdlib rational/analytical proofs + permutation + AST/hygiene checks.
  --torch-selftest Tiny CPU mock Qwen2 verifying LoopQuant + K1/K2/H_final hoist parity + 3 seeds + all arms + 0 autograd.
  --run-live-gpu   1-Pass guarded RTX 3080 live run under host_resource_guard.py --exec.
  --check          Offline pure-stdlib deterministic re-derivation of STAGE1_VERDICT.json & STAGE1_REPORT.md.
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

# ---------------------------------------------------------------------------
# Constants & Pinned Contract
# ---------------------------------------------------------------------------

TRACK_NAME = "S217"
EXPERIMENT_ID = "EXP-Q107b"
PREREG_FILENAME = "PREREGISTRATION.md"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
OUTCOMES_FILENAME = "paired_outcomes.json"
PINNED_PREREG_SHA256 = "03e0ed5a139fd3fec72ec051ca2a2905310b8c9700188ad73c8070bc517328d8"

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

LINEAR_NAMES = (
    "q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj",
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
MAX_SAFETENSORS_HDR_BYTES = 64 * 1024 * 1024

PRIMARY_3SEED_ARMS = (
    "arm1_lans_k2_s101",
    "arm1_lans_k2_s202",
    "arm1_lans_k2_s303",
)
ADAPTED_ARMS = (
    "arm1_lans_k2_s101",
    "arm1_lans_k2_s202",
    "arm1_lans_k2_s303",
    "arm2_lans_k1_s101",
    "arm3_lans_lmhead_only_s101",
    "arm4_lq_lans_k2_s101",
    "arm5_r5_1bit_acc01_s101",
    "arm6_r5_shuffled_lans_s101",
)
ALL_EVAL_ARMS = (
    "slqw_base_k1",
    "slqw_base_k2",
    "slqw_loopquant_k2",
    *ADAPTED_ARMS,
)

ARM_CONFIGS: dict[str, dict[str, Any]] = {
    "arm1_lans_k2_s101": {"seed_id": 101, "h15_src": "base_k2", "mode": "lans", "scope": "full", "shuffled": False},
    "arm1_lans_k2_s202": {"seed_id": 202, "h15_src": "base_k2", "mode": "lans", "scope": "full", "shuffled": False},
    "arm1_lans_k2_s303": {"seed_id": 303, "h15_src": "base_k2", "mode": "lans", "scope": "full", "shuffled": False},
    "arm2_lans_k1_s101": {"seed_id": 101, "h15_src": "base_k1", "mode": "lans", "scope": "full", "shuffled": False},
    "arm3_lans_lmhead_only_s101": {"seed_id": 101, "h15_src": "base_k2", "mode": "lans", "scope": "lm_head_only", "shuffled": False},
    "arm4_lq_lans_k2_s101": {"seed_id": 101, "h15_src": "lq_k2", "mode": "lans", "scope": "full", "shuffled": False},
    "arm5_r5_1bit_acc01_s101": {"seed_id": 101, "h15_src": "base_k2", "mode": "1bit", "scope": "full", "shuffled": False},
    "arm6_r5_shuffled_lans_s101": {"seed_id": 101, "h15_src": "base_k2", "mode": "lans", "scope": "full", "shuffled": True},
}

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
    obj = parse_json_bytes_strict(m.group(1).encode("utf-8"), md_path.name)
    _require(isinstance(obj, dict), "PREREG JSON root must be object")
    return obj, sha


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


# ---------------------------------------------------------------------------
# AST & Track Hygiene Scanners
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
# Pure-Stdlib Contrastive L_margin & Rational/Exact CPU Selftest Proofs
# ---------------------------------------------------------------------------

def _logsumexp_list(vals: Sequence[float]) -> float:
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def compute_contrastive_lmargin(norm_scores: Sequence[float], gold_idx: int, tau: float = 1.0) -> float:
    """Smooth contrastive decision margin: s_g - tau * logsumexp_{j != g}(s_j / tau)."""
    _require(len(norm_scores) >= 2 and 0 <= gold_idx < len(norm_scores), "Need >=2 options for L_margin")
    _require(tau > 0.0 and math.isfinite(tau), f"Invalid margin tau: {tau}")
    distractors = [float(norm_scores[j]) / tau for j in range(len(norm_scores)) if j != gold_idx]
    lse_wrong = tau * _logsumexp_list(distractors)
    return _require_finite(float(norm_scores[gold_idx]) - lse_wrong, "L_margin")


def compute_choice_margin_all(norm_scores: Sequence[float], gold_idx: int) -> float:
    """S210/S214 softmax choice log-prob: s_g - logsumexp_{all j}(s_j)."""
    _require(len(norm_scores) >= 2 and 0 <= gold_idx < len(norm_scores), "Need >=2 options for L_choice_margin")
    return _require_finite(float(norm_scores[gold_idx]) - _logsumexp_list(norm_scores), "L_choice_margin")


def had163_matrix_q() -> list[list[Fraction]]:
    scale = Fraction(1, 4)
    return [[(-scale if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else scale) for c in range(16)] for r in range(16)]


def _sr_outcomes_q(val: Fraction, delta: Fraction, qmax: int) -> list[tuple[Fraction, Fraction]]:
    q_f = val / delta
    lo_int = math.floor(q_f)
    hi_int = lo_int + 1
    p_hi = q_f - Fraction(lo_int)
    p_lo = Fraction(1) - p_hi
    lo_c = max(-qmax, min(qmax, lo_int))
    hi_c = max(-qmax, min(qmax, hi_int))
    if lo_c == hi_c:
        return [(Fraction(lo_c) * delta, Fraction(1))]
    out: list[tuple[Fraction, Fraction]] = []
    if p_lo > 0:
        out.append((Fraction(lo_c) * delta, p_lo))
    if p_hi > 0:
        out.append((Fraction(hi_c) * delta, p_hi))
    return out


def prove_lmargin_vs_lans_and_1bit_exact() -> dict[str, Any]:
    """Exact verification of L_margin shift invariance, zero-sum contrastive gradient, and 1-bit blindness."""
    base_s = [-0.52, -0.58, -0.71, -0.84]
    gold = 0
    tau = 1.0
    m0 = compute_contrastive_lmargin(base_s, gold, tau=tau)

    # 1) Uniform common-mode shift (+c on all options): L_ans rises by +c, L_margin changes by EXACTLY 0!
    shift_c = 0.25
    shifted_s = [v + shift_c for v in base_s]
    m_shift = compute_contrastive_lmargin(shifted_s, gold, tau=tau)
    common_mode_lmargin_diff = abs(m_shift - m0)
    _require(common_mode_lmargin_diff < 1e-14, f"L_margin not shift-invariant: {common_mode_lmargin_diff}")

    # 2) Contrastive perturbation (+eps on gold, -eps/3 on distractors):
    #    L_margin FD = +4/3, L_ans FD = +1, while 1-bit acc_01 FD = 0 on interior!
    eps = 1e-4
    sp = [base_s[0] + eps, base_s[1] - eps / 3.0, base_s[2] - eps / 3.0, base_s[3] - eps / 3.0]
    sm = [base_s[0] - eps, base_s[1] + eps / 3.0, base_s[2] + eps / 3.0, base_s[3] + eps / 3.0]
    fd_lmargin_contrast = (compute_contrastive_lmargin(sp, gold, tau=tau) - compute_contrastive_lmargin(sm, gold, tau=tau)) / (2.0 * eps)
    fd_1bit_contrast = ((1.0 if max(range(4), key=lambda k: sp[k]) == gold else 0.0) - (1.0 if max(range(4), key=lambda k: sm[k]) == gold else 0.0)) / (2.0 * eps)
    _require(abs(fd_lmargin_contrast - (4.0 / 3.0)) < 1e-7, f"Contrastive L_margin FD mismatch: {fd_lmargin_contrast}")
    _require(fd_1bit_contrast == 0.0, f"1-bit should be flat on interior: {fd_1bit_contrast}")

    # 3) Exact log-odds identity at tau=1.0: L_margin = log(p_g / (1 - p_g)) where p_g = exp(L_choice_margin)
    p_g = math.exp(compute_choice_margin_all(base_s, gold))
    log_odds = math.log(p_g / (1.0 - p_g))
    _require(abs(m0 - log_odds) < 1e-14, f"Log-odds identity failed: {m0} vs {log_odds}")

    # 4) Exact Q-arithmetic proof that common-mode perturbation shifts L_ans by +1 while leaving pairwise margins 0
    s_q = [Fraction(-52, 100), Fraction(-58, 100), Fraction(-71, 100), Fraction(-84, 100)]
    c_q = Fraction(1, 4)
    d_lans_q = (s_q[0] + c_q) - s_q[0]
    d_pair_margin_q = ((s_q[0] + c_q) - (s_q[1] + c_q)) - (s_q[0] - s_q[1])
    _require(d_lans_q == c_q and d_pair_margin_q == Fraction(0), "Exact Q shift invariance check failed")

    return {
        "common_mode_lmargin_diff": common_mode_lmargin_diff,
        "contrastive_lmargin_fd": round(fd_lmargin_contrast, 8),
        "contrastive_1bit_fd": fd_1bit_contrast,
        "log_odds_identity_err": abs(m0 - log_odds),
        "exact_q_common_shift_lans": str(d_lans_q),
        "exact_q_common_shift_margin": str(d_pair_margin_q),
    }


def prove_quzo_qrge_bias_exact_q() -> dict[str, Any]:
    """Exact Q proof: independent-seed Q-RGE2 is unbiased while same-seed Q-RGE1 has +2/9 bias."""
    delta = Fraction(1, 3)
    qmax = 7
    u_vec = [Fraction(1, 2), Fraction(-1, 2)]
    u_sq = [x * x for x in u_vec]
    e_u1u2 = []
    e_u1u1 = []
    for x in u_vec:
        outs = _sr_outcomes_q(x, delta, qmax)
        e1 = sum(v * p for v, p in outs)
        e2 = sum(v * v * p for v, p in outs)
        e_u1u2.append(e1 * e1)
        e_u1u1.append(e2)
    b_qrge2 = [a - b for a, b in zip(e_u1u2, u_sq)]
    b_qrge1 = [a - b for a, b in zip(e_u1u1, u_sq)]
    _require(all(x == Fraction(0) for x in b_qrge2), f"Q-RGE2 not unbiased: {b_qrge2}")
    _require(all(x == Fraction(1, 36) for x in b_qrge1), f"Q-RGE1 expected +1/36 bias, got {b_qrge1}")
    # Also verify Had.16.3 exact orthogonality: R R^T = I_16
    r_q = had163_matrix_q()
    for i in range(16):
        for j in range(16):
            dot = sum(r_q[i][k] * r_q[j][k] for k in range(16))
            _require(dot == (Fraction(1) if i == j else Fraction(0)), "Had.16.3 orthogonality failed")
    return {
        "qrge2_bias_q": [str(x) for x in b_qrge2],
        "qrge1_bias_q": [str(x) for x in b_qrge1],
        "had163_ortho_exact_q": True,
    }


def prove_zobolt_inv_mu2_cancellation_exact_q() -> dict[str, Any]:
    """Exact Q proof: matched-minibatch FD cancels 1/mu^2 baseline noise identically."""
    g_true = Fraction(3, 5)
    mu = Fraction(1, 50)
    b_a = Fraction(7, 10)
    b_b = Fraction(-9, 10)
    f_plus_a = b_a + g_true * mu
    f_minus_a = b_a - g_true * mu
    f_minus_b = b_b - g_true * mu
    fd_match = (f_plus_a - f_minus_a) / (2 * mu)
    fd_mism = (f_plus_a - f_minus_b) / (2 * mu)
    err_match = abs(fd_match - g_true)
    err_mism = abs(fd_mism - g_true)
    _require(err_match == Fraction(0), f"Matched FD should have 0 error, got {err_match}")
    _require(err_mism == Fraction(40, 1), f"Mismatched FD expected 40, got {err_mism}")
    return {
        "matched_fd_err_q": str(err_match),
        "mismatched_fd_err_q": str(err_mism),
    }


# ---------------------------------------------------------------------------
# SafeTensors Reader, Sloane Had.16.3, & .slqw v2 Exact Dequant
# ---------------------------------------------------------------------------

class SafeTensorsPreReader:
    """Zero-load pread safetensors reader resolving HF snapshot->blob safely."""

    def __init__(self, sf_path: Path) -> None:
        self.path = _resolve_hf_blob_regular(sf_path)
        self.fd = _open_regular_nofollow(self.path, os.O_RDONLY)
        try:
            hdr_len_b = os.pread(self.fd, 8, 0)
            _require(len(hdr_len_b) == 8, "Truncated safetensors header length", GateFailureError)
            self.hlen = int(struct.unpack("<Q", hdr_len_b)[0])
            _require(0 < self.hlen <= MAX_SAFETENSORS_HDR_BYTES, "Invalid safetensors header size", GateFailureError)
            self.hbytes = os.pread(self.fd, self.hlen, 8)
            _require(len(self.hbytes) == self.hlen, "Truncated safetensors header JSON", GateFailureError)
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


# ---------------------------------------------------------------------------
# Live NVML Energy Telemetry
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
# Benchmarks (Exact S206/S210/S214 ARC-Easy/Challenge + S200 MCQ + WT2 Split)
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


def build_cal_token_sequences(cal_tasks: Sequence[dict[str, Any]], wt_cal: Sequence[list[int]]) -> list[list[int]]:
    """Combine cal MCQ gold sequences + WT2 cal sequences (exact S210 LoopQuant cal set)."""
    seqs: list[list[int]] = []
    for t in cal_tasks:
        g_i = int(t["gold_idx"])
        seqs.append([*t["p_ids"], *t["opt_a_ids"][g_i]])
    for ws in wt_cal:
        seqs.append(list(ws))
    return seqs


# ---------------------------------------------------------------------------
# Qwen2 Forward, LCTC, LoRA-XS (L16-26 + lm_head) & S210 LoopQuant (L12-15)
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
# Exact H_final Hoisting for Arm 3 (lm_head ONLY: L16..L27 100% Frozen!)
# ---------------------------------------------------------------------------

def hoist_cal_hfinal_from_h15(
    weights: dict[str, Any],
    tail_start: int,
    hoist: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
    batch_items: int = 32,
) -> tuple[dict[str, Any], int]:
    """Run frozen L16..L27 + final_nw ONCE on cal + wt_cal for exact lm_head-only ZO evaluation."""
    import torch

    layers = weights["layers"]
    final_nw = weights["final_nw"]
    inv_freq = weights["inv_freq"]
    n_layers = len(layers)
    n_items = int(hoist["n_items"])
    total_opts, la_max, d_hid = hoist["h15_suf"].shape

    h_fin_last = torch.zeros((n_items, d_hid), device="cpu", dtype=torch.bfloat16)
    h_fin_suf = torch.zeros((total_opts, max(la_max - 1, 1), d_hid), device="cpu", dtype=torch.bfloat16)
    tot_tokens = 0

    with torch.inference_mode():
        for i0 in range(0, n_items, batch_items):
            chunk = list(range(i0, min(n_items, i0 + batch_items)))
            mb = _build_hoist_minibatch(hoist, chunk, dev)
            bsz = int(mb["n_items"])
            lp_m = int(mb["lp_max"])
            la_m = int(mb["la_max"])
            opt_counts_t = mb["opt_counts_t"]

            cos_p, sin_p = _rope_cos_sin(lp_m, inv_freq, bsz)
            h_p = mb["h_p"]
            kv_list: list[tuple[Any, Any]] = []
            for l_idx in range(tail_start, n_layers):
                h_p, kv_l = eval_qwen2_layer_lora(
                    h_p, layers[l_idx], cos_p, sin_p,
                    num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    attn_mask=mb["mask_p"], return_kv=True,
                )
                _require(kv_l is not None, "Missing prompt KV in H_final hoist")
                kv_list.append(kv_l)
            h_last_n = rms_norm_exact(h_p[torch.arange(bsz, device=dev), mb["last_pos_t"], :], final_nw)
            h_fin_last[chunk] = h_last_n.detach().to(device="cpu", dtype=torch.bfloat16)
            del h_p, h_last_n

            if la_m > 1:
                emb_s = mb["pos_s"].unsqueeze(-1) * inv_freq.float().view(1, 1, -1)
                cos_s = emb_s.cos().repeat(1, 1, 2)
                sin_s = emb_s.sin().repeat(1, 1, 2)
                h_s = mb["h_s"]
                for pos_i, l_idx in enumerate(range(tail_start, n_layers)):
                    kp, vp = kv_list[pos_i]
                    past_rep = (kp.repeat_interleave(opt_counts_t, dim=0), vp.repeat_interleave(opt_counts_t, dim=0))
                    h_s, _ = eval_qwen2_layer_lora(
                        h_s, layers[l_idx], cos_s, sin_s,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                        attn_mask=mb["mask_s"], past_kv=past_rep,
                    )
                h_suf_n = rms_norm_exact(h_s[:, :-1, :], final_nw).detach().to(device="cpu", dtype=torch.bfloat16)
                og_t = torch.tensor(mb["opt_glob_idxs"], dtype=torch.long)
                h_fin_suf[og_t, : la_m - 1, :] = h_suf_n
                del emb_s, cos_s, sin_s, h_s, h_suf_n
            tot_tokens += int(mb["tokens_est"])
            del kv_list, cos_p, sin_p, mb

        h15_wt = hoist["h15_wt"]
        n_wt, wt_len, _ = h15_wt.shape
        h_fin_wt = torch.zeros((n_wt, wt_len - 1, d_hid), device="cpu", dtype=torch.bfloat16)
        for b0 in range(0, n_wt, 16):
            b1 = min(n_wt, b0 + 16)
            bsz = b1 - b0
            cos, sin = _rope_cos_sin(wt_len, inv_freq, bsz)
            h_w = eval_layer_range(
                h15_wt[b0:b1].to(dev), layers, tail_start, n_layers, cos, sin,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            h_fin_wt[b0:b1] = rms_norm_exact(h_w[:, :-1, :], final_nw).detach().to(device="cpu", dtype=torch.bfloat16)
            tot_tokens += bsz * wt_len
            del cos, sin, h_w

    return {
        "n_items": n_items,
        "item_opt_offsets": hoist["item_opt_offsets"],
        "lp_list": hoist["lp_list"],
        "gold_idx": hoist["gold_idx"],
        "opt_chars": hoist["opt_chars"],
        "opt_tok_lens": hoist["opt_tok_lens"],
        "s_valid": hoist["s_valid"],
        "s_ids": hoist["s_ids"],
        "wt_ids": hoist["wt_ids"],
        "h_fin_last": h_fin_last,
        "h_fin_suf": h_fin_suf,
        "h_fin_wt": h_fin_wt,
    }, tot_tokens


def _build_head_hoist_minibatch(hfin: dict[str, Any], item_idxs: Sequence[int], dev: Any) -> dict[str, Any]:
    import torch

    idx_list = [int(i) for i in item_idxs]
    opt_counts: list[int] = []
    opt_glob_idxs: list[int] = []
    suf_lens: list[int] = []
    opt_chars_flat: list[float] = []
    opt_toks_flat: list[float] = []
    gold_local: list[int] = []
    item_offsets: list[tuple[int, int]] = []
    cur = 0
    for i in idx_list:
        s0, s1 = hfin["item_opt_offsets"][i]
        cnt = s1 - s0
        opt_counts.append(cnt)
        opt_glob_idxs.extend(range(s0, s1))
        tok_lens = hfin["opt_tok_lens"][i]
        suf_lens.extend(int(x) for x in tok_lens)
        opt_toks_flat.extend(float(x) for x in tok_lens)
        opt_chars_flat.extend(float(x) for x in hfin["opt_chars"][i])
        gold_local.append(int(hfin["gold_idx"][i]))
        item_offsets.append((cur, cur + cnt))
        cur += cnt

    la_max = max(suf_lens)
    it_t = torch.tensor(idx_list, dtype=torch.long)
    og_t = torch.tensor(opt_glob_idxs, dtype=torch.long)
    h_last = hfin["h_fin_last"].index_select(0, it_t).to(dev)
    s_val = hfin["s_valid"].index_select(0, og_t)[:, :la_max].to(dev)
    s_ids = hfin["s_ids"].index_select(0, og_t)[:, :la_max].to(dev)
    h_suf = hfin["h_fin_suf"].index_select(0, og_t)[:, : max(la_max - 1, 1), :].to(dev)
    opt_counts_t = torch.tensor(opt_counts, device=dev, dtype=torch.long)

    return {
        "n_items": len(idx_list),
        "la_max": la_max,
        "opt_counts_t": opt_counts_t,
        "item_offsets": item_offsets,
        "gold_idx": gold_local,
        "opt_chars_flat": opt_chars_flat,
        "opt_toks_flat": opt_toks_flat,
        "h_last": h_last,
        "h_suf": h_suf,
        "s_val": s_val,
        "s_ids": s_ids,
        "tokens_est": int(len(idx_list) + sum(suf_lens)),
    }


def eval_head_hoisted_batch(
    weights: dict[str, Any],
    mb_h: dict[str, Any],
    head_spec: dict[str, Any],
    head_rmat: Any | None,
    *,
    margin_tau: float = 1.0,
    labels_override: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Exact lm_head-only evaluation on pre-hoisted H_final representations (zero autograd)."""
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    dev = w_emb.device
    s_ids = mb_h["s_ids"]
    la_max = int(mb_h["la_max"])

    lg_last = _eval_lm_head_logits(mb_h["h_last"], w_emb, head_spec, head_rmat)
    logp_last = torch.log_softmax(lg_last, dim=-1)
    logp_last_rep = logp_last.repeat_interleave(mb_h["opt_counts_t"], dim=0)
    tok0_ll = torch.gather(logp_last_rep, 1, s_ids[:, 0:1]).squeeze(1)
    del lg_last, logp_last, logp_last_rep

    total_opts = int(s_ids.shape[0])
    opt_ll = tok0_ll.clone()
    if la_max > 1:
        next_mask = mb_h["s_val"][:, 1:]
        h_val = mb_h["h_suf"][:, : la_max - 1, :][next_mask]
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

    opt_ll_cpu = opt_ll.detach().cpu().tolist()
    labels = labels_override if labels_override is not None else mb_h["gold_idx"]
    l_ans_vec: list[float] = []
    l_margin_vec: list[float] = []
    l_choice_vec: list[float] = []
    acc_01_vec: list[float] = []
    acc_norm_vec: list[float] = []

    for i_idx, (s0, s1) in enumerate(mb_h["item_offsets"]):
        lls = opt_ll_cpu[s0:s1]
        chars = mb_h["opt_chars_flat"][s0:s1]
        toks = mb_h["opt_toks_flat"][s0:s1]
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


def eval_wt2_head_hoisted_slice(
    weights: dict[str, Any],
    h_fin_wt_gpu: Any,
    wt_ids_gpu: Any,
    head_spec: dict[str, Any],
    head_rmat: Any | None,
) -> tuple[float, int]:
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    bsz, t_m1, d_hid = h_fin_wt_gpu.shape
    h_fin = h_fin_wt_gpu.reshape(-1, d_hid)
    tgt = wt_ids_gpu[:, 1:].reshape(-1)
    n_tok = int(tgt.numel())
    nll_sum = 0.0
    for c0 in range(0, n_tok, 512):
        c1 = min(n_tok, c0 + 512)
        lg = _eval_lm_head_logits(h_fin[c0:c1], w_emb, head_spec, head_rmat)
        nll_sum += float(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="sum").item())
        del lg
    return nll_sum / float(n_tok), int(n_tok)


def eval_wt2_head_hoisted_per_seq(
    weights: dict[str, Any],
    h_fin_wt_gpu: Any,
    wt_ids_gpu: Any,
) -> tuple[list[float], int]:
    import torch
    import torch.nn.functional as f_nn

    w_emb = weights["w_emb"]
    n_wt, t_m1, d_hid = h_fin_wt_gpu.shape
    h_fin = h_fin_wt_gpu.reshape(-1, d_hid)
    tgt = wt_ids_gpu[:, 1:].reshape(-1)
    n_tok = int(tgt.numel())
    nll_parts: list[Any] = []
    for c0 in range(0, n_tok, 512):
        c1 = min(n_tok, c0 + 512)
        lg = _eval_lm_head_logits(h_fin[c0:c1], w_emb, None, None)
        nll_parts.append(f_nn.cross_entropy(lg, tgt[c0:c1], reduction="none"))
        del lg
    per_seq = torch.cat(nll_parts, dim=0).view(n_wt, t_m1).mean(dim=1).cpu().tolist()
    return [float(x) for x in per_seq], int(n_tok)


# ---------------------------------------------------------------------------
# ZO-BOLT + Fixed-QuZO (Q-RGE2) Engine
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


def run_step0_diagnostics(
    weights: dict[str, Any],
    tail_start: int,
    hoist: dict[str, Any],
    fit_idxs: Sequence[int],
    lora_specs: dict[str, Any],
    param_order: Sequence[tuple[Any, str, int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[dict[str, Any], int]:
    """Step-0 paired probe on Base K=2: ZO-BOLT 1/mu^2 var cut, Q-RGE2 vs Q-RGE1 bias, and SNR."""
    import torch

    zcfg = prereg["zo_config"]
    dim = sum(r * r for _, _, r in param_order)
    block_sizes = [r * r for _, _, r in param_order]
    n_blocks = len(block_sizes)
    k_diag = int(zcfg["diag_k_dirs"])
    mu = float(zcfg["fd_mu"])
    tau = float(zcfg["margin_tau"])
    q_bits = int(zcfg["quzo_bits"])
    q_off = int(zcfg["quzo_seed_offset"])
    seed0 = int(zcfg["seed_base_offset"]) + 5000

    fit_shuf = list(fit_idxs)
    random.Random(seed0 + 19).shuffle(fit_shuf)
    b_sz = max(4, min(int(zcfg["batch_items"]), len(fit_shuf) // 2))
    n_mb = max(2, len(fit_shuf) // b_sz)
    mb_pool = [_build_hoist_minibatch(hoist, fit_shuf[m * b_sz : (m + 1) * b_sz], dev) for m in range(n_mb)]
    tot_tokens = 0

    aniso_scales = torch.tensor(
        [0.6 + 0.8 * ((i % 4) / 3.0) for i in range(n_blocks)],
        device=dev, dtype=torch.float32,
    )
    aniso_scales = aniso_scales / torch.sqrt((aniso_scales ** 2).mean())
    dirs = sample_zo_directions(
        dim, k_diag, seed0, dev, orthogonal=True, block_scales=aniso_scales, block_sizes=block_sizes,
    )

    u1_u1_norm: list[float] = []
    u1_u2_norm: list[float] = []
    d_match_la: list[float] = []
    d_mism_la: list[float] = []
    da_1bit: list[float] = []
    db_1bit: list[float] = []
    da_lans: list[float] = []
    db_lans: list[float] = []
    da_lm: list[float] = []
    db_lm: list[float] = []

    with torch.inference_mode():
        for k_i in range(k_diag):
            u = dirs[:, k_i]
            s1 = seed0 + k_i * 31 + 7
            u1 = stochastic_round_quzo_torch(u, q_bits, s1)
            u2 = stochastic_round_quzo_torch(u, q_bits, s1 + q_off)
            u1_u1_norm.append(float((u1 * u1).mean().item()))
            u1_u2_norm.append(float((u1 * u2).mean().item()))

            mb_p = mb_pool[k_i % n_mb]
            mb_m = mb_pool[(k_i + 1) % n_mb]
            ad_p = unpack_theta_to_adapters(mu * u1, param_order)
            ad_m = unpack_theta_to_adapters(-mu * u1, param_order)
            res_ap = eval_tail_hoisted_batch(
                weights, tail_start, mb_p, lora_specs, ad_p, margin_tau=tau,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            res_am = eval_tail_hoisted_batch(
                weights, tail_start, mb_p, lora_specs, ad_m, margin_tau=tau,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += 2 * int(mb_p["tokens_est"])

            la_ap = sum(res_ap["L_ans"]) / float(len(res_ap["L_ans"]))
            la_am = sum(res_am["L_ans"]) / float(len(res_am["L_ans"]))
            d_match_la.append((la_ap - la_am) / (2.0 * mu))

            res_bm = eval_tail_hoisted_batch(
                weights, tail_start, mb_m, lora_specs, ad_m, margin_tau=tau,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
            tot_tokens += int(mb_m["tokens_est"])
            la_bm = sum(res_bm["L_ans"]) / float(len(res_bm["L_ans"]))
            d_mism_la.append((la_ap - la_bm) / (2.0 * mu))

            n_m = len(res_ap["L_ans"])
            ev_n = float((n_m + 1) // 2)
            od_n = float(max(n_m // 2, 1))
            for key_m, da_l, db_l in (
                ("acc_01", da_1bit, db_1bit),
                ("L_ans", da_lans, db_lans),
                ("L_margin", da_lm, db_lm),
            ):
                ep = sum(res_ap[key_m][i] for i in range(0, n_m, 2)) / ev_n
                em = sum(res_am[key_m][i] for i in range(0, n_m, 2)) / ev_n
                op = sum(res_ap[key_m][i] for i in range(1, n_m, 2)) / od_n
                om = sum(res_am[key_m][i] for i in range(1, n_m, 2)) / od_n
                da_l.append((ep - em) / (2.0 * mu))
                db_l.append((op - om) / (2.0 * mu))

    def _var_list(xs: Sequence[float]) -> float:
        m = sum(xs) / float(len(xs))
        return sum((x - m) ** 2 for x in xs) / float(max(len(xs), 1))

    mean_u1u1 = sum(u1_u1_norm) / float(len(u1_u1_norm))
    mean_u1u2 = sum(u1_u2_norm) / float(len(u1_u2_norm))
    var_match = _var_list(d_match_la)
    var_mism = _var_list(d_mism_la)

    del mb_pool, dirs, aniso_scales
    return {
        "k_diag": k_diag,
        "qrge1_mean_u1u1_over_d": _require_finite(mean_u1u1, "qrge1_u1u1"),
        "qrge2_mean_u1u2_over_d": _require_finite(mean_u1u2, "qrge2_u1u2"),
        "qrge1_abs_diag_bias": _require_finite(abs(mean_u1u1 - 1.0), "qrge1_bias"),
        "qrge2_abs_diag_bias": _require_finite(abs(mean_u1u2 - 1.0), "qrge2_bias"),
        "zobolt_lans_matched_fd_var": _require_finite(var_match, "var_match"),
        "zobolt_lans_mismatched_fd_var": _require_finite(var_mism, "var_mism"),
        "zobolt_lans_var_cut_ratio": _require_finite(var_mism / max(var_match, 1e-12), "var_cut"),
        "step0_snr_1bit": _require_finite(_split_half_snr(da_1bit, db_1bit), "s0_snr_1bit"),
        "step0_snr_lans": _require_finite(_split_half_snr(da_lans, db_lans), "s0_snr_lans"),
        "step0_snr_lmargin": _require_finite(_split_half_snr(da_lm, db_lm), "s0_snr_lmargin"),
        "step0_zero_frac_1bit": sum(1 for a, b in zip(da_1bit, db_1bit) if a == 0.0 and b == 0.0) / float(k_diag),
    }, tot_tokens


def train_zo_arm(
    arm_name: str,
    weights: dict[str, Any],
    tail_start: int,
    hoist: dict[str, Any],
    fit_idxs: Sequence[int],
    val_idxs: Sequence[int],
    shuffled_labels_all: Sequence[int],
    lora_specs: dict[str, Any],
    param_order: Sequence[tuple[Any, str, int]],
    prereg: dict[str, Any],
    dev: Any,
    *,
    seed_id: int,
    arm_mode: str,
    use_shuffled: bool = False,
    head_hoist: dict[str, Any] | None = None,
    num_attn_heads: int = QWEN2_NUM_ATTN_HEADS,
    num_kv_heads: int = QWEN2_NUM_KV_HEADS,
    head_dim: int = QWEN2_HEAD_DIM,
) -> tuple[Any, dict[str, Any], int]:
    """Train one zero-backprop ZO-BOLT + Fixed-QuZO arm strictly on cal_fit with cal_val checkpointing."""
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
    r5_req_nz = bool(zcfg["r5_require_nonzero_step"])
    run_seed_base = int(zcfg["seed_base_offset"]) + int(seed_id) * int(zcfg["seed_base_stride"])

    is_1bit = (arm_mode == "1bit")
    is_head_only = (head_hoist is not None)
    head_spec = lora_specs["lm_head"]

    val_labels = [int(shuffled_labels_all[i]) for i in val_idxs] if use_shuffled else None
    if is_head_only:
        _require(head_hoist is not None, "head_hoist missing")
        val_mb = _build_head_hoist_minibatch(head_hoist, val_idxs, dev)
        wt_all_h = head_hoist["h_fin_wt"].to(dev)
        wt_all_ids = head_hoist["wt_ids"].to(dev)
    else:
        val_mb = _build_hoist_minibatch(hoist, val_idxs, dev)
        wt_all_h = hoist["h15_wt"].to(dev)
        wt_all_ids = hoist["wt_ids"].to(dev)
    n_wt = int(wt_all_ids.shape[0])

    tot_tokens = 0
    theta = torch.zeros((dim,), device=dev, dtype=torch.float32)
    mom = torch.zeros((dim,), device=dev, dtype=torch.float32)
    block_v = torch.ones((n_blocks,), device=dev, dtype=torch.float32)

    with torch.inference_mode():
        if is_head_only:
            wt_base_per_seq, tk_wb = eval_wt2_head_hoisted_per_seq(weights, wt_all_h, wt_all_ids)
        else:
            wt_base_per_seq, tk_wb = eval_wt2_hoisted_per_seq(
                weights, tail_start, wt_all_h, wt_all_ids,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
        tot_tokens += tk_wb
        wt_nll_base_full = sum(wt_base_per_seq) / float(len(wt_base_per_seq))
        wt_ppl_base_cal = math.exp(wt_nll_base_full)

        fit_labels_all = [int(shuffled_labels_all[i]) for i in fit_idxs] if use_shuffled else None
        if is_head_only:
            fit_mb_all = _build_head_hoist_minibatch(head_hoist, fit_idxs, dev)
            base_fit_res = eval_head_hoisted_batch(
                weights, fit_mb_all, head_spec, None, margin_tau=tau, labels_override=fit_labels_all,
            )
        else:
            fit_mb_all = _build_hoist_minibatch(hoist, fit_idxs, dev)
            base_fit_res = eval_tail_hoisted_batch(
                weights, tail_start, fit_mb_all, lora_specs, None,
                margin_tau=tau, labels_override=fit_labels_all,
                num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
            )
        tot_tokens += int(fit_mb_all["tokens_est"])
        del fit_mb_all

        bolt_w_by_item: dict[int, float] = {}
        if is_1bit:
            for idx_item in fit_idxs:
                bolt_w_by_item[int(idx_item)] = 1.0
        else:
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
            if is_head_only:
                vres = eval_head_hoisted_batch(
                    weights, val_mb, head_spec, ad["lm_head"], margin_tau=tau, labels_override=val_labels,
                )
                tot_tokens += int(val_mb["tokens_est"])
                wnll, tk_w = eval_wt2_head_hoisted_slice(weights, wt_all_h, wt_all_ids, head_spec, ad["lm_head"])
                tot_tokens += tk_w
            else:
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
            m_lm = sum(vres["L_margin"]) / float(len(vres["L_margin"]))
            m_lc = sum(vres["L_choice_margin"]) / float(len(vres["L_choice_margin"]))
            m_a01 = sum(vres["acc_01"]) / float(len(vres["acc_01"]))
            m_an = sum(vres["acc_norm"]) / float(len(vres["acc_norm"]))
            sel_score = (m_a01 + 1e-4 * m_lm) if is_1bit else m_la
            return {
                "L_ans": m_la,
                "L_margin": m_lm,
                "L_choice_margin": m_lc,
                "acc_01": m_a01,
                "acc_norm": m_an,
                "wt_cal_ppl": wppl,
                "sel_score": sel_score,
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

            mb = _build_head_hoist_minibatch(head_hoist, b_idxs, dev) if is_head_only else _build_hoist_minibatch(hoist, b_idxs, dev)
            b_labels = [int(shuffled_labels_all[i]) for i in b_idxs] if use_shuffled else None
            b_weights = [bolt_w_by_item[int(i)] for i in b_idxs]

            w0 = (step_i * wt_batch_seqs) % n_wt
            w_list = [(w0 + j) % n_wt for j in range(wt_batch_seqs)]
            w_idx_t = torch.tensor(w_list, device=dev, dtype=torch.long)
            wt_sub_h = wt_all_h.index_select(0, w_idx_t)
            wt_sub_ids = wt_all_ids.index_select(0, w_idx_t)
            wt_base_sub = (
                sum(wt_base_per_seq[j] for j in w_list) / float(len(w_list))
                if not is_1bit
                else wt_nll_base_full
            )

            def _eval_obj_both_halves(th_vec: Any) -> tuple[float, float, float]:
                nonlocal tot_tokens
                ad = unpack_theta_to_adapters(th_vec, param_order)
                if is_head_only:
                    res_m = eval_head_hoisted_batch(
                        weights, mb, head_spec, ad["lm_head"], margin_tau=tau, labels_override=b_labels,
                    )
                    tot_tokens += int(mb["tokens_est"])
                    if not is_1bit:
                        wnll, tk_ws = eval_wt2_head_hoisted_slice(weights, wt_sub_h, wt_sub_ids, head_spec, ad["lm_head"])
                        tot_tokens += tk_ws
                    else:
                        wnll = wt_base_sub
                else:
                    res_m = eval_tail_hoisted_batch(
                        weights, tail_start, mb, lora_specs, ad,
                        margin_tau=tau, labels_override=b_labels,
                        num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                    )
                    tot_tokens += int(mb["tokens_est"])
                    if not is_1bit:
                        wnll, tk_ws = eval_wt2_hoisted_slice(
                            weights, tail_start, wt_sub_h, wt_sub_ids, lora_specs, ad,
                            num_attn_heads=num_attn_heads, num_kv_heads=num_kv_heads, head_dim=head_dim,
                        )
                        tot_tokens += tk_ws
                    else:
                        wnll = wt_base_sub
                tn2 = float(th_vec.pow(2).sum().item())
                j_all = _compute_scalar_objective(arm_mode, res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=None)
                j_a = _compute_scalar_objective(arm_mode, res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=0)
                j_b = _compute_scalar_objective(arm_mode, res_m, b_weights, wnll, wt_base_sub, tn2, dim, zcfg, subset_parity=1)
                return j_all, j_a, j_b

            j_cur, _, _ = _eval_obj_both_halves(theta)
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

                jp_all, jp_a, jp_b = _eval_obj_both_halves(theta + mu * u1)
                jm_all, jm_a, jm_b = _eval_obj_both_halves(theta - mu * u1)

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

        if use_shuffled and r5_req_nz and best_step == 0:
            if best_nz_theta is not None and best_nz_val is not None:
                best_theta = best_nz_theta
                best_val = best_nz_val
                best_step = best_nz_step
            elif float(theta.norm().item()) > 1e-6:
                best_theta = theta.clone()
                best_val = _eval_cal_val(theta)
                best_step = n_steps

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
    head_s0, head_s1 = block_slices[-1]
    best_head_norm = float(best_theta[head_s0:head_s1].norm().item())
    best_tail_norm = float(best_theta[:head_s0].norm().item()) if head_s0 > 0 else 0.0

    del val_mb, wt_all_h, wt_all_ids, mom, block_v, theta
    stats = {
        "arm_name": arm_name,
        "seed_id": int(seed_id),
        "run_seed_base": int(run_seed_base),
        "arm_mode": arm_mode,
        "scope": "lm_head_only" if is_head_only else "full",
        "use_shuffled": bool(use_shuffled),
        "trainable_params": int(dim),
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
        "best_lm_head_norm": _require_finite(best_head_norm, f"{arm_name}.best_lm_head_norm"),
        "best_tail_norm": _require_finite(best_tail_norm, f"{arm_name}.best_tail_norm"),
        "final_theta_norm": _require_finite(final_norm, f"{arm_name}.final_theta_norm"),
        "cal_val_step0": val0,
        "cal_val_best": best_val,
        "wt_cal_cap_ppl": _require_finite(wt_cap, f"{arm_name}.wt_cap"),
        "cal_obj_start": _require_finite(step_obj_series[0], f"{arm_name}.obj_start"),
        "cal_obj_end": _require_finite(step_obj_series[-1], f"{arm_name}.obj_end"),
    }
    return best_theta.detach().cpu(), stats, tot_tokens


# ---------------------------------------------------------------------------
# Shared-Prefix Held-Out Evaluation (N=1,164 ARC+S200 & WT2_eval)
# ---------------------------------------------------------------------------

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


def _summarize_arm_eval_vecs(arm_d: dict[str, Any]) -> dict[str, float]:
    n = len(arm_d["acc_norm"])
    _require(n >= 4, "Empty eval arm vectors")
    out = {
        "n": float(n),
        "acc_norm": sum(float(x) for x in arm_d["acc_norm"]) / float(n),
        "acc_01": sum(float(x) for x in arm_d["acc_01"]) / float(n),
        "ans_acc_tok": sum(float(x) for x in arm_d["ans_acc_tok"]) / float(n),
        "L_ans": sum(float(x) for x in arm_d["L_ans"]) / float(n),
        "L_margin": sum(float(x) for x in arm_d["L_margin"]) / float(n),
        "L_choice_margin": sum(float(x) for x in arm_d["L_choice_margin"]) / float(n),
        "hard_margin": sum(float(x) for x in arm_d["hard_margin"]) / float(n),
        "NLL_unif": sum(float(x) for x in arm_d["NLL_unif"]) / float(n),
    }
    return {k: _require_finite(v, f"sum.{k}") for k, v in out.items()}


def _suite_breakdown(arm_d: dict[str, Any], suites: Sequence[str]) -> dict[str, dict[str, float]]:
    by_s: dict[str, list[int]] = {}
    for idx, s in enumerate(suites):
        by_s.setdefault(str(s), []).append(idx)
    res: dict[str, dict[str, float]] = {}
    for s_name in sorted(by_s.keys()):
        idxs = by_s[s_name]
        m = float(len(idxs))
        res[s_name] = {
            "n": m,
            "acc_norm": sum(float(arm_d["acc_norm"][i]) for i in idxs) / m,
            "acc_01": sum(float(arm_d["acc_01"][i]) for i in idxs) / m,
            "L_margin": sum(float(arm_d["L_margin"][i]) for i in idxs) / m,
            "L_ans": sum(float(arm_d["L_ans"][i]) for i in idxs) / m,
        }
    return res


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
    *,
    enforce_full_eval_count: bool = True,
) -> dict[str, Any]:
    """Pure-stdlib deterministic re-derivation of Track S217 STAGE1_VERDICT.json."""
    eval_arms = outcomes["eval_arms"]
    wt2_eval = outcomes["wt2_eval"]
    train_stats = outcomes["train_stats"]
    suites = outcomes["eval_suites"]
    lq_diag = outcomes["loopquant_diagnostics"]
    step0_diag = outcomes["step0_diagnostics"]
    nvml = outcomes["nvml_telemetry"]
    rt = outcomes["runtime_stats"]

    for an in ALL_EVAL_ARMS:
        _require(an in eval_arms, f"Missing eval arm in outcomes: {an}")
        _require(an in wt2_eval, f"Missing wt2_eval arm in outcomes: {an}")
    for an in ADAPTED_ARMS:
        _require(an in train_stats, f"Missing train_stats arm in outcomes: {an}")

    n_eval = len(eval_arms["slqw_base_k2"]["acc_norm"])
    if enforce_full_eval_count:
        min_n = int(prereg["kill_gates"]["KG-1"]["min_eval_items"])
        _require(n_eval == min_n, f"Eval count mismatch: {n_eval} != {min_n}")
    for an in ALL_EVAL_ARMS:
        _require(len(eval_arms[an]["acc_norm"]) == n_eval, f"Length mismatch for {an}")

    arm_summaries: dict[str, Any] = {}
    for an in ALL_EVAL_ARMS:
        summ = _summarize_arm_eval_vecs(eval_arms[an])
        summ["wt2_nll"] = _require_finite(float(wt2_eval[an]["wt2_nll"]), f"wt2_nll.{an}")
        summ["wt2_ppl"] = _require_finite(float(wt2_eval[an]["wt2_ppl"]), f"wt2_ppl.{an}")
        summ["suites"] = _suite_breakdown(eval_arms[an], suites)
        if an in train_stats:
            st = train_stats[an]
            summ["seed_id"] = int(st["seed_id"])
            summ["scope"] = str(st["scope"])
            summ["trainable_params"] = int(st["trainable_params"])
            summ["pooled_split_half_snr"] = _require_finite(float(st["pooled_split_half_snr"]), f"snr.{an}")
            summ["best_theta_norm"] = _require_finite(float(st["best_theta_norm"]), f"norm.{an}")
            summ["best_lm_head_norm"] = _require_finite(float(st["best_lm_head_norm"]), f"hnorm.{an}")
            summ["best_tail_norm"] = _require_finite(float(st["best_tail_norm"]), f"tnorm.{an}")
            summ["best_val_step"] = int(st["best_val_step"])
            summ["accepted_steps"] = int(st["accepted_steps"])
            summ["zero_grad_frac"] = _require_finite(float(st["zero_grad_frac"]), f"zgf.{an}")
        arm_summaries[an] = summ

    # Item-level 3-seed mean vectors for Primary Arm 1 (exact N=1,164 independence!)
    n_seeds = float(len(PRIMARY_3SEED_ARMS))
    p3_mean_vecs: dict[str, list[float]] = {}
    for metric in ("acc_norm", "acc_01", "ans_acc_tok", "L_ans", "L_margin", "L_choice_margin", "hard_margin", "NLL_unif"):
        p3_mean_vecs[metric] = [
            sum(float(eval_arms[a][metric][i]) for a in PRIMARY_3SEED_ARMS) / n_seeds
            for i in range(n_eval)
        ]

    primary_3seed_summary = {
        "seeds": [int(ARM_CONFIGS[a]["seed_id"]) for a in PRIMARY_3SEED_ARMS],
        "arms": list(PRIMARY_3SEED_ARMS),
        "acc_norm": _mean_std([arm_summaries[a]["acc_norm"] for a in PRIMARY_3SEED_ARMS]),
        "acc_01": _mean_std([arm_summaries[a]["acc_01"] for a in PRIMARY_3SEED_ARMS]),
        "L_ans": _mean_std([arm_summaries[a]["L_ans"] for a in PRIMARY_3SEED_ARMS]),
        "L_margin": _mean_std([arm_summaries[a]["L_margin"] for a in PRIMARY_3SEED_ARMS]),
        "L_choice_margin": _mean_std([arm_summaries[a]["L_choice_margin"] for a in PRIMARY_3SEED_ARMS]),
        "wt2_ppl": _mean_std([arm_summaries[a]["wt2_ppl"] for a in PRIMARY_3SEED_ARMS]),
        "pooled_split_half_snr": _mean_std([arm_summaries[a]["pooled_split_half_snr"] for a in PRIMARY_3SEED_ARMS]),
        "best_theta_norm": _mean_std([arm_summaries[a]["best_theta_norm"] for a in PRIMARY_3SEED_ARMS]),
        "best_lm_head_norm": _mean_std([arm_summaries[a]["best_lm_head_norm"] for a in PRIMARY_3SEED_ARMS]),
        "suites": _suite_breakdown(p3_mean_vecs, suites),
    }

    kg1_cfg = prereg["kill_gates"]["KG-1"]
    kg2_cfg = prereg["kill_gates"]["KG-2"]
    kg3_cfg = prereg["kill_gates"]["KG-3"]
    kg4_cfg = prereg["kill_gates"]["KG-4"]
    imm = prereg["immutable_anchors"]

    n_perm1 = int(kg1_cfg["n_perm"])
    sb1 = int(kg1_cfg["perm_seed_base"])
    n_perm2 = int(kg2_cfg["n_perm"])
    sb2 = int(kg2_cfg["perm_seed_base"])
    n_perm3 = int(kg3_cfg["n_perm"])
    sb3 = int(kg3_cfg["perm_seed_base"])

    # --- KG-1: Multi-Seed Confirmatory Replication ---
    per_seed_kg1: dict[str, Any] = {}
    for idx_s, an in enumerate(PRIMARY_3SEED_ARMS):
        off = idx_s * 10
        v_k1 = paired_sign_flip_p(eval_arms[an]["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=sb1 + off + 1, n_perm=n_perm1)
        v_k2_acc = paired_sign_flip_p(eval_arms[an]["acc_norm"], eval_arms["slqw_base_k2"]["acc_norm"], seed=sb1 + off + 2, n_perm=n_perm1)
        v_k2_la = paired_sign_flip_p(eval_arms[an]["L_ans"], eval_arms["slqw_base_k2"]["L_ans"], seed=sb1 + off + 3, n_perm=n_perm1)
        v_k2_lm = paired_sign_flip_p(eval_arms[an]["L_margin"], eval_arms["slqw_base_k2"]["L_margin"], seed=sb1 + off + 4, n_perm=n_perm1)
        per_seed_kg1[an] = {
            "seed_id": int(ARM_CONFIGS[an]["seed_id"]),
            "acc_vs_base_k1": v_k1,
            "acc_vs_base_k2": v_k2_acc,
            "lans_vs_base_k2": v_k2_la,
            "lmargin_vs_base_k2": v_k2_lm,
        }

    t_mean_vs_k1_acc = paired_sign_flip_p(p3_mean_vecs["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=sb1 + 51, n_perm=n_perm1)
    t_mean_vs_k2_acc = paired_sign_flip_p(p3_mean_vecs["acc_norm"], eval_arms["slqw_base_k2"]["acc_norm"], seed=sb1 + 52, n_perm=n_perm1)
    t_mean_vs_k2_la = paired_sign_flip_p(p3_mean_vecs["L_ans"], eval_arms["slqw_base_k2"]["L_ans"], seed=sb1 + 53, n_perm=n_perm1)
    t_mean_vs_k2_lm = paired_sign_flip_p(p3_mean_vecs["L_margin"], eval_arms["slqw_base_k2"]["L_margin"], seed=sb1 + 54, n_perm=n_perm1)

    min_k1_pp = float(kg1_cfg["min_acc_gain_vs_base_k1_pp"])
    min_k2_pp = float(kg1_cfg["min_acc_gain_vs_base_k2_pp"])
    p_mean_th = float(kg1_cfg["p_3seed_mean_threshold"])
    p_ind_th = float(kg1_cfg["p_indiv_threshold"])
    min_ind_sig = int(kg1_cfg["min_indiv_seeds_sig"])
    min_la_gain = float(kg1_cfg["min_lans_gain_vs_base_k2"])
    p_la_th = float(kg1_cfg["p_lans_threshold"])

    seeds_clear_k1_pp = sum(1 for a in PRIMARY_3SEED_ARMS if per_seed_kg1[a]["acc_vs_base_k1"]["mean_delta"] * 100.0 >= min_k1_pp)
    seeds_clear_k2_pp = sum(1 for a in PRIMARY_3SEED_ARMS if per_seed_kg1[a]["acc_vs_base_k2"]["mean_delta"] * 100.0 >= min_k2_pp)
    seeds_sig_k1 = sum(1 for a in PRIMARY_3SEED_ARMS if per_seed_kg1[a]["acc_vs_base_k1"]["p_one_sided"] < p_ind_th)
    seeds_sig_k2 = sum(1 for a in PRIMARY_3SEED_ARMS if per_seed_kg1[a]["acc_vs_base_k2"]["p_one_sided"] < p_ind_th)
    seeds_lans_ok = sum(
        1 for a in PRIMARY_3SEED_ARMS
        if (per_seed_kg1[a]["lans_vs_base_k2"]["mean_delta"] >= min_la_gain)
        and (per_seed_kg1[a]["lans_vs_base_k2"]["p_one_sided"] <= p_la_th)
    )
    mean_k1_ok = (t_mean_vs_k1_acc["mean_delta"] * 100.0 >= min_k1_pp) and (t_mean_vs_k1_acc["p_one_sided"] < p_mean_th)
    mean_k2_ok = (t_mean_vs_k2_acc["mean_delta"] * 100.0 >= min_k2_pp) and (t_mean_vs_k2_acc["p_one_sided"] < p_mean_th)
    mean_lans_ok = (t_mean_vs_k2_la["mean_delta"] >= min_la_gain) and (t_mean_vs_k2_la["p_one_sided"] <= p_la_th)
    all3_lans_ok = (seeds_lans_ok == len(PRIMARY_3SEED_ARMS)) and mean_lans_ok

    kg1_pass = bool(
        (seeds_clear_k1_pp == len(PRIMARY_3SEED_ARMS))
        and (seeds_clear_k2_pp == len(PRIMARY_3SEED_ARMS))
        and mean_k1_ok
        and mean_k2_ok
        and (seeds_sig_k1 >= min_ind_sig)
        and (seeds_sig_k2 >= min_ind_sig)
        and all3_lans_ok
    )

    # --- KG-2: Beats Matched lm_head Controls (1Bit & Shuffled-L_ans) ---
    a_1bit = "arm5_r5_1bit_acc01_s101"
    a_shuf = "arm6_r5_shuffled_lans_s101"
    a_s101 = "arm1_lans_k2_s101"

    t_m_vs_1b_acc = paired_sign_flip_p(p3_mean_vecs["acc_norm"], eval_arms[a_1bit]["acc_norm"], seed=sb2 + 1, n_perm=n_perm2)
    t_m_vs_1b_la = paired_sign_flip_p(p3_mean_vecs["L_ans"], eval_arms[a_1bit]["L_ans"], seed=sb2 + 2, n_perm=n_perm2)
    t_m_vs_sh_acc = paired_sign_flip_p(p3_mean_vecs["acc_norm"], eval_arms[a_shuf]["acc_norm"], seed=sb2 + 3, n_perm=n_perm2)
    t_m_vs_sh_la = paired_sign_flip_p(p3_mean_vecs["L_ans"], eval_arms[a_shuf]["L_ans"], seed=sb2 + 4, n_perm=n_perm2)

    t_s_vs_1b_acc = paired_sign_flip_p(eval_arms[a_s101]["acc_norm"], eval_arms[a_1bit]["acc_norm"], seed=sb2 + 5, n_perm=n_perm2)
    t_s_vs_1b_la = paired_sign_flip_p(eval_arms[a_s101]["L_ans"], eval_arms[a_1bit]["L_ans"], seed=sb2 + 6, n_perm=n_perm2)
    t_s_vs_sh_acc = paired_sign_flip_p(eval_arms[a_s101]["acc_norm"], eval_arms[a_shuf]["acc_norm"], seed=sb2 + 7, n_perm=n_perm2)
    t_s_vs_sh_la = paired_sign_flip_p(eval_arms[a_s101]["L_ans"], eval_arms[a_shuf]["L_ans"], seed=sb2 + 8, n_perm=n_perm2)

    t_sh_vs_k2_acc = paired_sign_flip_p(eval_arms[a_shuf]["acc_norm"], eval_arms["slqw_base_k2"]["acc_norm"], seed=sb2 + 9, n_perm=n_perm2)
    t_sh_vs_k2_la = paired_sign_flip_p(eval_arms[a_shuf]["L_ans"], eval_arms["slqw_base_k2"]["L_ans"], seed=sb2 + 10, n_perm=n_perm2)

    min_c_pp = float(kg2_cfg["min_acc_gain_vs_controls_pp"])
    p_c_acc = float(kg2_cfg["p_acc_threshold"])
    p_c_la = float(kg2_cfg["p_lans_threshold"])
    r5_shuf_nz_ok = (
        float(train_stats[a_shuf]["best_theta_norm"]) >= float(kg2_cfg["min_r5_shuf_theta_norm"])
        and float(train_stats[a_shuf]["best_lm_head_norm"]) >= float(kg2_cfg["min_r5_shuf_lmhead_norm"])
    )

    def _beats_ctrl(t_acc: dict[str, Any], t_la: dict[str, Any]) -> bool:
        return bool(
            (t_acc["mean_delta"] * 100.0 >= min_c_pp)
            and (t_acc["p_one_sided"] < p_c_acc)
            and (t_la["mean_delta"] > 0.0)
            and (t_la["p_one_sided"] <= p_c_la)
        )

    mean_vs_1b_ok = _beats_ctrl(t_m_vs_1b_acc, t_m_vs_1b_la)
    mean_vs_sh_ok = _beats_ctrl(t_m_vs_sh_acc, t_m_vs_sh_la)
    s101_vs_1b_ok = _beats_ctrl(t_s_vs_1b_acc, t_s_vs_1b_la)
    s101_vs_sh_ok = _beats_ctrl(t_s_vs_sh_acc, t_s_vs_sh_la)
    kg2_pass = bool(mean_vs_1b_ok and mean_vs_sh_ok and s101_vs_1b_ok and s101_vs_sh_ok and r5_shuf_nz_ok)

    # --- KG-3: WT2 Preservation & Mechanism Attribution (K=2 vs K=1, lm_head-only, LoopQuant) ---
    base_k2_wt2 = float(wt2_eval["slqw_base_k2"]["wt2_ppl"])
    wt2_deltas_3seed = {a: _require_finite(float(wt2_eval[a]["wt2_ppl"]) - base_k2_wt2, f"wt2_d.{a}") for a in PRIMARY_3SEED_ARMS}
    max_wt2_delta = max(wt2_deltas_3seed.values())
    mean_wt2_delta = sum(wt2_deltas_3seed.values()) / float(len(wt2_deltas_3seed))
    wt2_ok = max_wt2_delta <= float(kg3_cfg["max_wt2_ppl_delta_vs_base_k2"])

    a_k1 = "arm2_lans_k1_s101"
    a_head = "arm3_lans_lmhead_only_s101"
    a_lq = "arm4_lq_lans_k2_s101"

    # 1) K=2 vs K=1 attribution + 2x2 Loop x Adaptation interaction
    t_k2_vs_k1_s101_acc = paired_sign_flip_p(eval_arms[a_s101]["acc_norm"], eval_arms[a_k1]["acc_norm"], seed=sb3 + 1, n_perm=n_perm3)
    t_k2_vs_k1_s101_la = paired_sign_flip_p(eval_arms[a_s101]["L_ans"], eval_arms[a_k1]["L_ans"], seed=sb3 + 2, n_perm=n_perm3)
    t_k2_vs_k1_mean_acc = paired_sign_flip_p(p3_mean_vecs["acc_norm"], eval_arms[a_k1]["acc_norm"], seed=sb3 + 3, n_perm=n_perm3)
    t_k2_vs_k1_mean_la = paired_sign_flip_p(p3_mean_vecs["L_ans"], eval_arms[a_k1]["L_ans"], seed=sb3 + 4, n_perm=n_perm3)
    t_arm2_vs_bk1_acc = paired_sign_flip_p(eval_arms[a_k1]["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=sb3 + 5, n_perm=n_perm3)
    t_arm2_vs_bk1_la = paired_sign_flip_p(eval_arms[a_k1]["L_ans"], eval_arms["slqw_base_k1"]["L_ans"], seed=sb3 + 6, n_perm=n_perm3)
    loop_adapt_inter_acc = [
        (float(eval_arms[a_s101]["acc_norm"][i]) - float(eval_arms["slqw_base_k2"]["acc_norm"][i]))
        - (float(eval_arms[a_k1]["acc_norm"][i]) - float(eval_arms["slqw_base_k1"]["acc_norm"][i]))
        for i in range(n_eval)
    ]
    loop_adapt_inter_la = [
        (float(eval_arms[a_s101]["L_ans"][i]) - float(eval_arms["slqw_base_k2"]["L_ans"][i]))
        - (float(eval_arms[a_k1]["L_ans"][i]) - float(eval_arms["slqw_base_k1"]["L_ans"][i]))
        for i in range(n_eval)
    ]
    t_loop_inter_acc = paired_sign_flip_diffs_p(loop_adapt_inter_acc, seed=sb3 + 7, n_perm=n_perm3)
    t_loop_inter_la = paired_sign_flip_diffs_p(loop_adapt_inter_la, seed=sb3 + 8, n_perm=n_perm3)

    # 2) L16-26 + lm_head vs lm_head ONLY attribution
    t_full_vs_head_s101_acc = paired_sign_flip_p(eval_arms[a_s101]["acc_norm"], eval_arms[a_head]["acc_norm"], seed=sb3 + 11, n_perm=n_perm3)
    t_full_vs_head_s101_la = paired_sign_flip_p(eval_arms[a_s101]["L_ans"], eval_arms[a_head]["L_ans"], seed=sb3 + 12, n_perm=n_perm3)
    t_full_vs_head_mean_acc = paired_sign_flip_p(p3_mean_vecs["acc_norm"], eval_arms[a_head]["acc_norm"], seed=sb3 + 13, n_perm=n_perm3)
    t_head_vs_bk2_acc = paired_sign_flip_p(eval_arms[a_head]["acc_norm"], eval_arms["slqw_base_k2"]["acc_norm"], seed=sb3 + 14, n_perm=n_perm3)
    t_head_vs_bk2_la = paired_sign_flip_p(eval_arms[a_head]["L_ans"], eval_arms["slqw_base_k2"]["L_ans"], seed=sb3 + 15, n_perm=n_perm3)
    t_head_vs_bk1_acc = paired_sign_flip_p(eval_arms[a_head]["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=sb3 + 16, n_perm=n_perm3)

    # 3) LoopQuant L12-15 + L_ans composition attribution + 2x2 synergy
    t_lq_vs_base_s101_acc = paired_sign_flip_p(eval_arms[a_lq]["acc_norm"], eval_arms[a_s101]["acc_norm"], seed=sb3 + 21, n_perm=n_perm3)
    t_lq_vs_base_s101_la = paired_sign_flip_p(eval_arms[a_lq]["L_ans"], eval_arms[a_s101]["L_ans"], seed=sb3 + 22, n_perm=n_perm3)
    t_lq_vs_lqk2_acc = paired_sign_flip_p(eval_arms[a_lq]["acc_norm"], eval_arms["slqw_loopquant_k2"]["acc_norm"], seed=sb3 + 23, n_perm=n_perm3)
    t_lq_vs_lqk2_la = paired_sign_flip_p(eval_arms[a_lq]["L_ans"], eval_arms["slqw_loopquant_k2"]["L_ans"], seed=sb3 + 24, n_perm=n_perm3)
    t_lq_vs_bk1_acc = paired_sign_flip_p(eval_arms[a_lq]["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=sb3 + 25, n_perm=n_perm3)
    lq_syn_acc = [
        (float(eval_arms[a_lq]["acc_norm"][i]) - float(eval_arms["slqw_base_k2"]["acc_norm"][i]))
        - (
            (float(eval_arms["slqw_loopquant_k2"]["acc_norm"][i]) - float(eval_arms["slqw_base_k2"]["acc_norm"][i]))
            + (float(eval_arms[a_s101]["acc_norm"][i]) - float(eval_arms["slqw_base_k2"]["acc_norm"][i]))
        )
        for i in range(n_eval)
    ]
    lq_syn_la = [
        (float(eval_arms[a_lq]["L_ans"][i]) - float(eval_arms["slqw_base_k2"]["L_ans"][i]))
        - (
            (float(eval_arms["slqw_loopquant_k2"]["L_ans"][i]) - float(eval_arms["slqw_base_k2"]["L_ans"][i]))
            + (float(eval_arms[a_s101]["L_ans"][i]) - float(eval_arms["slqw_base_k2"]["L_ans"][i]))
        )
        for i in range(n_eval)
    ]
    t_lq_syn_acc = paired_sign_flip_diffs_p(lq_syn_acc, seed=sb3 + 26, n_perm=n_perm3)
    t_lq_syn_la = paired_sign_flip_diffs_p(lq_syn_la, seed=sb3 + 27, n_perm=n_perm3)
    t_base_k2_vs_k1_acc = paired_sign_flip_p(eval_arms["slqw_base_k2"]["acc_norm"], eval_arms["slqw_base_k1"]["acc_norm"], seed=sb3 + 28, n_perm=n_perm3)

    kg3_pass = bool(wt2_ok)

    # --- KG-4: 0-Backprop VRAM / NVML / Clean Teardown ---
    vram_ok = float(rt["peak_vram_gib"]) < float(kg4_cfg["max_vram_gib"])
    zero_bp_ok = int(rt["backprop_bytes"]) == 0
    zero_alloc_ok = int(rt["cuda_alloc_after_bytes"]) == 0
    nvml_ok = (
        str(nvml.get("provenance_tag")) == str(imm["energy_power_status"])
        and str(nvml.get("disclaimer")) == NVML_DISCLAIMER
        and int(nvml.get("nvml_samples", 0)) >= int(imm["nvml_min_samples"])
        and float(nvml.get("nvml_hz", 0.0)) >= float(imm["nvml_min_hz"])
        and float(nvml.get("nvml_avg_power_w", 0.0)) > 0.0
        and float(nvml.get("energy_j_per_tok", 0.0)) > 0.0
        and float(nvml.get("energy_tok_per_j", 0.0)) > 0.0
        and float(nvml.get("energy_wh_run", 0.0)) > 0.0
    )
    hyg_ok = bool(
        hygiene.get("py_ast_clean")
        and int(hygiene.get("ast_dup_def_count", 1)) == 0
        and hygiene.get("zero_bare_asserts")
        and hygiene.get("zero_backprop_calls")
        and hygiene.get("zero_home_leaks_py")
        and hygiene.get("zero_home_leaks_dir")
        and hygiene.get("zero_crlf_py")
        and hygiene.get("zero_crlf_dir")
    )
    kg4_pass = bool(vram_ok and zero_bp_ok and zero_alloc_ok and nvml_ok and hyg_ok)

    # --- Decision Rule ---
    if kg1_pass and kg2_pass and kg3_pass and kg4_pass:
        decision = "PROMOTE_TO_STAGE2"
        overall_pass = True
    elif (
        kg4_pass
        and kg3_pass
        and all3_lans_ok
        and (t_mean_vs_k1_acc["mean_delta"] > 0.0 and t_mean_vs_k1_acc["p_one_sided"] < 0.05)
        and (t_mean_vs_k2_acc["mean_delta"] > 0.0 and t_mean_vs_k2_acc["p_one_sided"] < 0.05)
        and (t_m_vs_1b_acc["mean_delta"] > 0.0 and t_m_vs_1b_acc["p_one_sided"] < 0.05)
        and (t_m_vs_sh_acc["mean_delta"] > 0.0 and t_m_vs_sh_acc["p_one_sided"] < 0.05)
    ):
        decision = "PARTIAL_UNLOCK"
        overall_pass = False
    else:
        decision = "FALSIFIED"
        overall_pass = False

    bf16_k1_acc = float(imm["s210_bf16_k1_acc_norm"])
    bf16_k2_acc = float(imm["s210_bf16_k2_acc_norm"])
    bf16_gain = max(bf16_k2_acc - bf16_k1_acc, 1e-9)
    p3_gain_vs_k1 = primary_3seed_summary["acc_norm"]["mean"] - arm_summaries["slqw_base_k1"]["acc_norm"]

    return {
        "schema": "aletheia.verdict.w26.s217_zobolt_lmhead_confirm.v1",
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
        "gate_verification_scope": {
            "offline_deterministic_check": [
                "PREREGISTRATION.md SHA-256 & locked JSON schema",
                "paired_outcomes.json SHA-256 & 11-arm completeness",
                "10,000-perm paired sign-flip p-values for KG-1 (3-seed + mean), KG-2 (matched lm_head controls), & KG-3 (K2-vs-K1, lm_head-only, LoopQuant attribution)",
                "KG-4 NVML/VRAM/0-backprop schema checks & STAGE1_REPORT.md exact parity",
                "AST_DUP_DEF, zero bare asserts, zero backprop calls, zero home leaks/CRLF",
            ],
            "immutable_live_gpu_measurements": [
                "Phase 0 BF16 L0..L15 cal trajectories & S210 LoopQuant L12..L15 U1_G32 + LCTC calibration",
                "Unsupervised cal LoRA-XS bases (K2, native K1, LoopQuant) & 0-backprop ZO-BOLT trajectories across 3 unseen seeds + ablations + matched R5 controls",
                "Held-out N=1,164 ARC+S200 & WT2_eval forward scores, peak VRAM, 0 B teardown, and live NVML telemetry",
            ],
        },
        "reference_anchors": {
            "s210_bf16_k1_acc_norm": bf16_k1_acc,
            "s210_bf16_k2_acc_norm": bf16_k2_acc,
            "s210_bf16_k2_minus_k1_pp": (bf16_k2_acc - bf16_k1_acc) * 100.0,
            "s210_bf16_k1_l_ans": float(imm["s210_bf16_k1_l_ans"]),
            "s210_bf16_k2_l_ans": float(imm["s210_bf16_k2_l_ans"]),
            "s210_bf16_k1_wt2_ppl": float(imm["s210_bf16_k1_wt2_ppl"]),
            "s210_bf16_k2_wt2_ppl": float(imm["s210_bf16_k2_wt2_ppl"]),
            "s210_verdict_sha256": str(imm["s210_verdict_sha256"]),
            "s215_posthoc_lans_acc_norm": float(imm["s215_posthoc_lans_acc_norm"]),
            "s215_posthoc_lans_l_ans": float(imm["s215_posthoc_lans_l_ans"]),
            "s215_posthoc_lans_wt2_ppl": float(imm["s215_posthoc_lans_wt2_ppl"]),
            "s215_verdict_sha256": str(imm["s215_verdict_sha256"]),
        },
        "arm_summaries": arm_summaries,
        "primary_3seed_summary": primary_3seed_summary,
        "diagnostics": {
            "base_k2_vs_k1_acc": t_base_k2_vs_k1_acc,
            "primary_3seed_bf16_gap_recovery_ratio": _require_finite(p3_gain_vs_k1 / bf16_gain, "bf16_gap_ratio"),
            "r5_shuffled_vs_base_k2_acc": t_sh_vs_k2_acc,
            "r5_shuffled_vs_base_k2_lans": t_sh_vs_k2_la,
        },
        "kill_gates": {
            "KG-1": {
                "pass": kg1_pass,
                "seeds_clear_k1_pp": seeds_clear_k1_pp,
                "seeds_clear_k2_pp": seeds_clear_k2_pp,
                "seeds_sig_k1": seeds_sig_k1,
                "seeds_sig_k2": seeds_sig_k2,
                "seeds_lans_ok": seeds_lans_ok,
                "mean_k1_ok": mean_k1_ok,
                "mean_k2_ok": mean_k2_ok,
                "all3_lans_ok": all3_lans_ok,
                "per_seed": per_seed_kg1,
                "mean_3seed_acc_vs_base_k1": t_mean_vs_k1_acc,
                "mean_3seed_acc_vs_base_k2": t_mean_vs_k2_acc,
                "mean_3seed_lans_vs_base_k2": t_mean_vs_k2_la,
                "mean_3seed_lmargin_vs_base_k2": t_mean_vs_k2_lm,
            },
            "KG-2": {
                "pass": kg2_pass,
                "mean_vs_1bit_ok": mean_vs_1b_ok,
                "mean_vs_shuf_ok": mean_vs_sh_ok,
                "s101_vs_1bit_ok": s101_vs_1b_ok,
                "s101_vs_shuf_ok": s101_vs_sh_ok,
                "r5_shuffled_nonzero_ok": r5_shuf_nz_ok,
                "r5_shuffled_theta_norm": float(train_stats[a_shuf]["best_theta_norm"]),
                "r5_shuffled_lm_head_norm": float(train_stats[a_shuf]["best_lm_head_norm"]),
                "mean_3seed_vs_1bit_acc": t_m_vs_1b_acc,
                "mean_3seed_vs_1bit_lans": t_m_vs_1b_la,
                "mean_3seed_vs_shuf_acc": t_m_vs_sh_acc,
                "mean_3seed_vs_shuf_lans": t_m_vs_sh_la,
                "s101_vs_1bit_acc": t_s_vs_1b_acc,
                "s101_vs_1bit_lans": t_s_vs_1b_la,
                "s101_vs_shuf_acc": t_s_vs_sh_acc,
                "s101_vs_shuf_lans": t_s_vs_sh_la,
            },
            "KG-3": {
                "pass": kg3_pass,
                "wt2_ok": wt2_ok,
                "wt2_deltas_vs_base_k2_3seed": wt2_deltas_3seed,
                "wt2_mean_delta_vs_base_k2": _require_finite(mean_wt2_delta, "mean_wt2_d"),
                "wt2_max_delta_vs_base_k2": _require_finite(max_wt2_delta, "max_wt2_d"),
                "k2_vs_k1_attribution": {
                    "arm1_s101_minus_arm2_k1_acc": t_k2_vs_k1_s101_acc,
                    "arm1_s101_minus_arm2_k1_lans": t_k2_vs_k1_s101_la,
                    "arm1_3seed_mean_minus_arm2_k1_acc": t_k2_vs_k1_mean_acc,
                    "arm1_3seed_mean_minus_arm2_k1_lans": t_k2_vs_k1_mean_la,
                    "arm2_k1_minus_base_k1_acc": t_arm2_vs_bk1_acc,
                    "arm2_k1_minus_base_k1_lans": t_arm2_vs_bk1_la,
                    "loop_x_adapt_2x2_acc": t_loop_inter_acc,
                    "loop_x_adapt_2x2_lans": t_loop_inter_la,
                },
                "lmhead_only_attribution": {
                    "arm1_s101_minus_arm3_head_acc": t_full_vs_head_s101_acc,
                    "arm1_s101_minus_arm3_head_lans": t_full_vs_head_s101_la,
                    "arm1_3seed_mean_minus_arm3_head_acc": t_full_vs_head_mean_acc,
                    "arm3_head_minus_base_k2_acc": t_head_vs_bk2_acc,
                    "arm3_head_minus_base_k2_lans": t_head_vs_bk2_la,
                    "arm3_head_minus_base_k1_acc": t_head_vs_bk1_acc,
                },
                "loopquant_composition_attribution": {
                    "arm4_lq_minus_arm1_s101_acc": t_lq_vs_base_s101_acc,
                    "arm4_lq_minus_arm1_s101_lans": t_lq_vs_base_s101_la,
                    "arm4_lq_minus_lqk2_acc": t_lq_vs_lqk2_acc,
                    "arm4_lq_minus_lqk2_lans": t_lq_vs_lqk2_la,
                    "arm4_lq_minus_base_k1_acc": t_lq_vs_bk1_acc,
                    "lq_x_lans_2x2_synergy_acc": t_lq_syn_acc,
                    "lq_x_lans_2x2_synergy_lans": t_lq_syn_la,
                },
            },
            "KG-4": {
                "pass": kg4_pass,
                "vram_ok": vram_ok,
                "zero_backprop_ok": zero_bp_ok,
                "zero_alloc_teardown_ok": zero_alloc_ok,
                "nvml_ok": nvml_ok,
                "hygiene_ok": hyg_ok,
            },
        },
        "loopquant_diagnostics": lq_diag,
        "step0_diagnostics": step0_diag,
        "train_stats": train_stats,
        "nvml_telemetry": nvml,
        "runtime_stats": rt,
        "hygiene": hygiene,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Render deterministic concise Markdown report matching STAGE1_VERDICT.json exactly."""
    arms = verdict["arm_summaries"]
    p3 = verdict["primary_3seed_summary"]
    kg1 = verdict["kill_gates"]["KG-1"]
    kg2 = verdict["kill_gates"]["KG-2"]
    kg3 = verdict["kill_gates"]["KG-3"]
    kg4 = verdict["kill_gates"]["KG-4"]
    ref = verdict["reference_anchors"]
    lq = verdict["loopquant_diagnostics"]
    s0 = verdict["step0_diagnostics"]
    nv = verdict["nvml_telemetry"]
    rt = verdict["runtime_stats"]
    diag = verdict["diagnostics"]

    lines: list[str] = [
        f"# Track {TRACK_NAME} Stage-1 Report (`{EXPERIMENT_ID}`: Confirmatory 3-Seed Replication & Mechanism Ablation of `ZO-BOLT (L_ans)` on `L16-26 + lm_head`)",
        "",
        f"- **Model:** `SiliQwen 2.0` (`{verdict['siliqwen2_slqw_filename']}`, `rot_mode=1`, `4.7304 bpw`, SHA-256 `{verdict['siliqwen2_slqw_sha256'][:16]}...`) | `S210` BF16 Anchor: `{ref['s210_verdict_sha256'][:16]}...` | `S215` Post-Hoc Anchor: `{ref['s215_verdict_sha256'][:16]}...`",
        f"- **PREREGISTRATION.md SHA-256:** `{verdict['prereg_sha256']}` | **Paired Outcomes SHA-256:** `{verdict['paired_outcomes_sha256']}`",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg1['pass']}`, `KG-2={kg2['pass']}`, `KG-3={kg3['pass']}`, `KG-4={kg4['pass']}`",
        f"- **3-Seed Primary Arm 1 (`101/202/303`):** `acc_norm={p3['acc_norm']['mean']:.4f} +/- {p3['acc_norm']['std']:.4f}`, `L_ans={p3['L_ans']['mean']:.4f} +/- {p3['L_ans']['std']:.4f}`, `WT2 PPL={p3['wt2_ppl']['mean']:.3f} +/- {p3['wt2_ppl']['std']:.3f}` (BF16 gap recovery `{diag['primary_3seed_bf16_gap_recovery_ratio']:.3f}x`).",
        f"- **Budget:** Readout `L16..L26 (o, down, r=6) + lm_head (r=8)` (`d=856`, `+0.000009 bpw`, `backprop_bytes=0 B`); `lm_head`-only (`d=64`); `LoopQuant L12..L15` (`+{lq['overhead_bpw']:.5f} bpw`, MSE cut `{lq['min_func_mse_cut_pct']:.1f}-{lq['max_func_mse_cut_pct']:.1f}%`, cal `H15` drift cut `{lq['cal_h15_drift_cut_pct']:+.2f}%`).",
        "",
        "## 1. Held-Out Eval Summary (`N_eval=1164`: ARC-Easy `800` + ARC-Challenge `300` + S200 `64` + WT2 `32x128`)",
        "",
        "| Arm | `acc_norm` | `acc_01` | `L_ans` | `L_margin` | `WT2 PPL` | `Pooled SNR` | `||theta||_2` | `||head||_2` | `Best Step` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| `bf16_k1 (S210 ref)` | `{ref['s210_bf16_k1_acc_norm']:.4f}` | `—` | `{ref['s210_bf16_k1_l_ans']:.4f}` | `—` | `{ref['s210_bf16_k1_wt2_ppl']:.3f}` | `—` | `—` | `—` | `—` |",
        f"| `bf16_k2 (S210 ref)` | `{ref['s210_bf16_k2_acc_norm']:.4f}` | `—` | `{ref['s210_bf16_k2_l_ans']:.4f}` | `—` | `{ref['s210_bf16_k2_wt2_ppl']:.3f}` | `—` | `—` | `—` | `—` |",
        f"| `s215_zo_bolt_lans (post-hoc)` | `{ref['s215_posthoc_lans_acc_norm']:.4f}` | `—` | `{ref['s215_posthoc_lans_l_ans']:.4f}` | `—` | `{ref['s215_posthoc_lans_wt2_ppl']:.3f}` | `—` | `—` | `—` | `—` |",
    ]
    for an in ALL_EVAL_ARMS:
        s = arms[an]
        snr_s = f"{s['pooled_split_half_snr']:.3f}" if "pooled_split_half_snr" in s else "—"
        th_s = f"{s['best_theta_norm']:.3f}" if "best_theta_norm" in s else "—"
        hn_s = f"{s['best_lm_head_norm']:.3f}" if "best_lm_head_norm" in s else "—"
        bs_s = f"{s['best_val_step']}" if "best_val_step" in s else "—"
        tag = f"**{an}**" if an in PRIMARY_3SEED_ARMS else an
        lines.append(
            f"| `{tag}` | `{s['acc_norm']:.4f}` | `{s['acc_01']:.4f}` | `{s['L_ans']:.4f}` | `{s['L_margin']:.4f}` | "
            f"`{s['wt2_ppl']:.3f}` | `{snr_s}` | `{th_s}` | `{hn_s}` | `{bs_s}` |"
        )
    lines.append(
        f"| `**arm1_3seed_mean (101/202/303)**` | `{p3['acc_norm']['mean']:.4f}` | `{p3['acc_01']['mean']:.4f}` | "
        f"`{p3['L_ans']['mean']:.4f}` | `{p3['L_margin']['mean']:.4f}` | `{p3['wt2_ppl']['mean']:.3f}` | "
        f"`{p3['pooled_split_half_snr']['mean']:.3f}` | `{p3['best_theta_norm']['mean']:.3f}` | `{p3['best_lm_head_norm']['mean']:.3f}` | `—` |"
    )

    k2k1 = kg3["k2_vs_k1_attribution"]
    lmh = kg3["lmhead_only_attribution"]
    lqc = kg3["loopquant_composition_attribution"]
    lines.extend([
        "",
        "## 2. Kill-Gate Statistical Verification (`10,000` Paired Sign-Flip Permutations)",
        "",
        f"- **`KG-1` (`{kg1['pass']}`, 3-Seed Confirmatory Replication — `101, 202, 303`):**",
        f"  - 3-seed mean vs `Base K=1`: `{kg1['mean_3seed_acc_vs_base_k1']['mean_delta']*100.0:+.2f} pp` (`p={kg1['mean_3seed_acc_vs_base_k1']['p_one_sided']:.5f}`); vs `Base K=2`: `{kg1['mean_3seed_acc_vs_base_k2']['mean_delta']*100.0:+.2f} pp` (`p={kg1['mean_3seed_acc_vs_base_k2']['p_one_sided']:.5f}`); `L_ans`: `{kg1['mean_3seed_lans_vs_base_k2']['mean_delta']:+.4f}` (`p={kg1['mean_3seed_lans_vs_base_k2']['p_one_sided']:.5f}`).",
    ])
    for an in PRIMARY_3SEED_ARMS:
        ps = kg1["per_seed"][an]
        lines.append(
            f"  - Seed `{ps['seed_id']}` (`{an}`): vs `Base K=1` `{ps['acc_vs_base_k1']['mean_delta']*100.0:+.2f} pp` (`p={ps['acc_vs_base_k1']['p_one_sided']:.5f}`), "
            f"vs `Base K=2` `{ps['acc_vs_base_k2']['mean_delta']*100.0:+.2f} pp` (`p={ps['acc_vs_base_k2']['p_one_sided']:.5f}`), "
            f"`d_L_ans={ps['lans_vs_base_k2']['mean_delta']:+.4f}` (`p={ps['lans_vs_base_k2']['p_one_sided']:.5f}`)."
        )
    lines.extend([
        f"- **`KG-2` (`{kg2['pass']}`, Beats Matched `lm_head` Controls — Anti-Artifact Gate):**",
        f"  - 3-seed mean vs `R5-1Bit`: `{kg2['mean_3seed_vs_1bit_acc']['mean_delta']*100.0:+.2f} pp` (`p={kg2['mean_3seed_vs_1bit_acc']['p_one_sided']:.5f}`), `d_L_ans={kg2['mean_3seed_vs_1bit_lans']['mean_delta']:+.4f}` (`p={kg2['mean_3seed_vs_1bit_lans']['p_one_sided']:.5f}`).",
        f"  - 3-seed mean vs `R5-Shuffled-L_ans`: `{kg2['mean_3seed_vs_shuf_acc']['mean_delta']*100.0:+.2f} pp` (`p={kg2['mean_3seed_vs_shuf_acc']['p_one_sided']:.5f}`), `d_L_ans={kg2['mean_3seed_vs_shuf_lans']['mean_delta']:+.4f}` (`p={kg2['mean_3seed_vs_shuf_lans']['p_one_sided']:.5f}`).",
        f"  - Matched `s101` vs `R5-1Bit`: `{kg2['s101_vs_1bit_acc']['mean_delta']*100.0:+.2f} pp` (`p={kg2['s101_vs_1bit_acc']['p_one_sided']:.5f}`); vs `R5-Shuffled-L_ans`: `{kg2['s101_vs_shuf_acc']['mean_delta']*100.0:+.2f} pp` (`p={kg2['s101_vs_shuf_acc']['p_one_sided']:.5f}`); `R5-Shuffled` `||theta||={kg2['r5_shuffled_theta_norm']:.3f}` (`||head||={kg2['r5_shuffled_lm_head_norm']:.3f}`, vs `Base K=2`: `{diag['r5_shuffled_vs_base_k2_acc']['mean_delta']*100.0:+.2f} pp`, `d_L_ans={diag['r5_shuffled_vs_base_k2_lans']['mean_delta']:+.4f}`).",
        f"- **`KG-3` (`{kg3['pass']}`, WT2 Preservation & Mechanism Decomposition):**",
        f"  - `WT2 dPPL vs Base K=2` (`101/202/303`): `{kg3['wt2_deltas_vs_base_k2_3seed']['arm1_lans_k2_s101']:+.3f}` / `{kg3['wt2_deltas_vs_base_k2_3seed']['arm1_lans_k2_s202']:+.3f}` / `{kg3['wt2_deltas_vs_base_k2_3seed']['arm1_lans_k2_s303']:+.3f}` (mean `{kg3['wt2_mean_delta_vs_base_k2']:+.3f}`, max `{kg3['wt2_max_delta_vs_base_k2']:+.3f}` <= `+0.500`).",
        f"  - **`K=2` vs `K=1` Adapted (`Arm 1 - Arm 2`):** matched `s101` `{k2k1['arm1_s101_minus_arm2_k1_acc']['mean_delta']*100.0:+.2f} pp` (`p={k2k1['arm1_s101_minus_arm2_k1_acc']['p_one_sided']:.5f}`, `d_L_ans={k2k1['arm1_s101_minus_arm2_k1_lans']['mean_delta']:+.4f}`); 3-seed mean vs `Arm 2`: `{k2k1['arm1_3seed_mean_minus_arm2_k1_acc']['mean_delta']*100.0:+.2f} pp` (`p={k2k1['arm1_3seed_mean_minus_arm2_k1_acc']['p_one_sided']:.5f}`); `Arm 2 (K=1) - Base K=1`: `{k2k1['arm2_k1_minus_base_k1_acc']['mean_delta']*100.0:+.2f} pp` (`p={k2k1['arm2_k1_minus_base_k1_acc']['p_one_sided']:.5f}`); 2x2 Loop x Adapt interaction: `{k2k1['loop_x_adapt_2x2_acc']['mean_delta']*100.0:+.2f} pp` (`p={k2k1['loop_x_adapt_2x2_acc']['p_one_sided']:.5f}`).",
        f"  - **`L16-26 + lm_head` vs `lm_head ONLY` (`Arm 1 - Arm 3`):** matched `s101` `{lmh['arm1_s101_minus_arm3_head_acc']['mean_delta']*100.0:+.2f} pp` (`p={lmh['arm1_s101_minus_arm3_head_acc']['p_one_sided']:.5f}`, `d_L_ans={lmh['arm1_s101_minus_arm3_head_lans']['mean_delta']:+.4f}`); `Arm 3 (lm_head ONLY) - Base K=2`: `{lmh['arm3_head_minus_base_k2_acc']['mean_delta']*100.0:+.2f} pp` (`p={lmh['arm3_head_minus_base_k2_acc']['p_one_sided']:.5f}`, `d_L_ans={lmh['arm3_head_minus_base_k2_lans']['mean_delta']:+.4f}`).",
        f"  - **`LoopQuant L12-15 + L_ans` (`Arm 4 - Arm 1`):** `{lqc['arm4_lq_minus_arm1_s101_acc']['mean_delta']*100.0:+.2f} pp` (`p={lqc['arm4_lq_minus_arm1_s101_acc']['p_one_sided']:.5f}`, `d_L_ans={lqc['arm4_lq_minus_arm1_s101_lans']['mean_delta']:+.4f}`); `Arm 4 - Base K=1`: `{lqc['arm4_lq_minus_base_k1_acc']['mean_delta']*100.0:+.2f} pp` (`p={lqc['arm4_lq_minus_base_k1_acc']['p_one_sided']:.5f}`); 2x2 LQ x `L_ans` synergy: `{lqc['lq_x_lans_2x2_synergy_acc']['mean_delta']*100.0:+.2f} pp` (`p={lqc['lq_x_lans_2x2_synergy_acc']['p_one_sided']:.5f}`).",
        f"  - Step-0 Probe (`K={s0['k_diag']}`): `ZO-BOLT L_ans` var cut `{s0['zobolt_lans_var_cut_ratio']:.1f}x`, `Q-RGE2` bias `{s0['qrge2_abs_diag_bias']:.4f}` vs `Q-RGE1` `{s0['qrge1_abs_diag_bias']:.4f}`, SNR `L_ans={s0['step0_snr_lans']:.3f}` / `L_margin={s0['step0_snr_lmargin']:.3f}` / `1-bit={s0['step0_snr_1bit']:.3f}`.",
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
    su3 = p3["suites"]
    ae3 = su3.get("arc_easy", {"acc_norm": 0.0, "L_ans": 0.0})
    ac3 = su3.get("arc_challenge", {"acc_norm": 0.0, "L_ans": 0.0})
    s23 = su3.get("s200_mcq", {"acc_norm": 0.0, "L_ans": 0.0})
    lines.append(
        f"| `**arm1_3seed_mean**` | `{ae3['acc_norm']:.4f}` | `{ac3['acc_norm']:.4f}` | `{s23['acc_norm']:.4f}` | "
        f"`{ae3['L_ans']:.4f}` | `{ac3['L_ans']:.4f}` |"
    )

    lines.extend([
        "",
        "## 4. Hardware Resources, Live NVML Telemetry (`KG-4`), & Scope",
        "",
        f"- **Resources:** `peak_vram_gib={rt['peak_vram_gib']:.3f}`, `backprop_bytes={rt['backprop_bytes']} B`, `cuda_alloc_after_bytes={rt['cuda_alloc_after_bytes']} B`, `total_tokens={rt['total_tokens_processed']}`.",
        f"- **Live NVML (`{nv['provenance_tag']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']:.1f} C` (`{nv['nvml_samples']}` samples @ `{nv['nvml_hz']:.1f} Hz`) — {nv['disclaimer']}",
        "- **Verification Scope:** `--check` verifies `PREREGISTRATION.md` SHA-256, `paired_outcomes.json` SHA-256, 10,000-perm `KG-1..KG-4` & mechanism attribution re-derivation, `STAGE1_REPORT.md` exact parity, and AST/text hygiene offline in pure stdlib; live GPU scores, LoopQuant calibration, 0-backprop trajectories, VRAM, and NVML are immutable live-GPU measurements.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI Entrypoints: --cpu-selftest, --torch-selftest, --run-live-gpu, --check
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, psha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(psha == PINNED_PREREG_SHA256, f"PREREG SHA mismatch: {psha} != {PINNED_PREREG_SHA256}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    p_lm = prove_lmargin_vs_lans_and_1bit_exact()
    p_qrge = prove_quzo_qrge_bias_exact_q()
    p_bolt = prove_zobolt_inv_mu2_cancellation_exact_q()

    # Verify disjointness of the 3 unseen S217 seed ranges from each other and S215
    zcfg = prereg["zo_config"]
    seed_bases = [int(zcfg["seed_base_offset"]) + int(s) * int(zcfg["seed_base_stride"]) for s in zcfg["seeds"]]
    for i in range(len(seed_bases)):
        _require(seed_bases[i] + 2_000_000 < 0x7FFFFFFF, f"Seed base overflow risk: {seed_bases[i]}")
        _require(abs(seed_bases[i] - 215100) > 10_000_000, f"Seed too close to S215: {seed_bases[i]}")
        for j in range(i + 1, len(seed_bases)):
            _require(abs(seed_bases[i] - seed_bases[j]) > 10_000_000, f"Seed overlap: {seed_bases[i]} vs {seed_bases[j]}")

    a_hi = [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0]
    b_lo = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    p_ext1 = paired_sign_flip_p(a_hi, b_lo, seed=21701, n_perm=1000)
    p_ext2 = paired_sign_flip_p(a_hi, b_lo, seed=21701, n_perm=1000)
    p_eq = paired_sign_flip_p(a_hi, a_hi, seed=21701, n_perm=1000)
    _require(_strict_json_eq(p_ext1, p_ext2), "Permutation test non-deterministic")
    _require(p_ext1["p_one_sided"] < 0.005 and p_eq["p_one_sided"] == 1.0, f"Bad perm p-vals: {p_ext1}, {p_eq}")

    out = {
        "cpu_selftest": "PASS",
        "track": TRACK_NAME,
        "prereg_sha256": psha,
        "seed_bases_disjoint": seed_bases,
        "lmargin_vs_lans_1bit_exact": p_lm,
        "quzo_qrge_exact_q": p_qrge,
        "zobolt_inv_mu2_exact_q": p_bolt,
        "perm_test_extreme_p": p_ext1["p_one_sided"],
        "perm_test_null_p": p_eq["p_one_sided"],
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
    gen.manual_seed(217999)

    n_layers = 6
    d_hid = 32
    d_inter = 64
    vocab = 128
    n_heads = 4
    n_kv = 2
    h_dim = 8
    rank = 4
    r_head = 4

    def _rand_w(sh: tuple[int, ...], scale: float = 0.08) -> Any:
        return (torch.randn(sh, generator=gen, dtype=torch.float32) * scale).to(torch.bfloat16)

    bf_layers: list[dict[str, Any]] = []
    sq_layers: list[dict[str, Any]] = []
    for _ in range(n_layers):
        lw_bf = {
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
        bf_layers.append(lw_bf)
        lw_sq = {}
        for k, v in lw_bf.items():
            if k.endswith("_proj"):
                lw_sq[k] = (v.float() + torch.randn(v.shape, generator=gen) * 0.015).to(torch.bfloat16)
            else:
                lw_sq[k] = v.clone()
        sq_layers.append(lw_sq)

    w_emb_m = _rand_w((vocab, d_hid), 0.12)
    inv_f_m = build_qwen2_rope_inv_freq(head_dim=h_dim)
    bf_prefix = {"w_emb": w_emb_m, "layers": bf_layers[:4], "inv_freq": inv_f_m}
    weights = {
        "w_emb": w_emb_m.clone(),
        "final_nw": torch.ones((d_hid,), dtype=torch.bfloat16),
        "layers": sq_layers,
        "inv_freq": inv_f_m,
    }

    def _mock_tasks(n_it: int, prefix: str) -> list[dict[str, Any]]:
        rng = random.Random(217123 if prefix == "cal" else 217456)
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
    mock_prereg["loop_config"] = {"middle_band": [2, 3], "eta_k2": 0.375, "eta_bf16_cal": 0.5, "k_passes": 2}
    mock_prereg["loopquant_config"]["lctc_rank_grid"] = [0, 4]
    mock_prereg["loopquant_config"]["lctc_ridge_grid"] = [1.0, 10.0]
    mock_prereg["lora_config"] = {
        "layers": [4, 5],
        "projections": ["o_proj", "down_proj"],
        "rank": rank,
        "alpha_rel": 0.15,
        "lm_head_rank": r_head,
        "lm_head_alpha": 0.12,
        "lm_head_only_params": r_head * r_head,
        "basis_delta_weight": 2.0,
        "basis_opt_center_weight": 1.0,
        "basis_max_down_tokens": 64,
        "basis_seed": 217011,
        "trainable_params": 2 * 2 * rank * rank + r_head * r_head,
    }
    mock_prereg["zo_config"]["n_steps"] = 4
    mock_prereg["zo_config"]["k_pairs"] = 4
    mock_prereg["zo_config"]["batch_items"] = 6
    mock_prereg["zo_config"]["wt_batch_seqs"] = 2
    mock_prereg["zo_config"]["cal_val_every"] = 2
    mock_prereg["zo_config"]["diag_k_dirs"] = 6
    mock_prereg["kill_gates"]["KG-1"]["n_perm"] = 200
    mock_prereg["kill_gates"]["KG-2"]["n_perm"] = 200
    mock_prereg["kill_gates"]["KG-3"]["n_perm"] = 200

    cal_tasks = _mock_tasks(16, "cal")
    eval_tasks = _mock_tasks(12, "eval")
    wt_cal = [[((i * 17 + j * 3) % (vocab - 1)) + 1 for j in range(16)] for i in range(6)]
    wt_eval = [[((i * 23 + j * 5) % (vocab - 1)) + 1 for j in range(16)] for i in range(6)]
    cal_seqs = build_cal_token_sequences(cal_tasks, wt_cal)

    # 1) LoopQuant U1_G32 + LCTC calibration
    bf_refs = capture_bf16_cal_trajectories(
        bf_prefix, cal_seqs, mock_prereg, dev, eta_cal=0.5, batch_seqs=8,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    bf_mid_cpu = {li: {k: v.detach().cpu() for k, v in bf_layers[li].items()} for li in (2, 3)}
    lq_bundle = calibrate_loopquant_l12_15(
        weights, bf_mid_cpu, cal_seqs, bf_refs, mock_prereg, dev, eta_cal=0.5, batch_seqs=8,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    _require(lq_bundle["diagnostics"]["min_func_mse_cut_pct"] > 0.0, "Mock LoopQuant did not reduce MSE")

    # 2) Build readout bases (K2 + native K1 + LQ) & hoist H15 (K2, K1, LQ) + H_final (Base K2)
    specs_base_k2, param_order, _, specs_base_k1 = build_readout_lora_specs_cal(
        weights, cal_tasks, mock_prereg, dev, also_build_k1=True,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_items=4,
    )
    _require(specs_base_k1 is not None, "Missing native K1 readout specs")
    specs_lq, p_ord_lq, _, _ = build_readout_lora_specs_cal(
        weights, cal_tasks, mock_prereg, dev,
        mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
        also_build_k1=False, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_items=4,
    )
    _require(param_order == p_ord_lq, "Param order mismatch")
    specs_head_only = {"layers": {}, "lm_head": specs_base_k2["lm_head"]}
    param_order_head = [("lm_head", "lm_head", r_head)]

    hoist_base_k2, _ = hoist_cal_h15(
        weights, cal_tasks, wt_cal, mock_prereg, dev, k_passes=2,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_seqs=8,
    )
    hoist_base_k1, _ = hoist_cal_h15(
        weights, cal_tasks, wt_cal, mock_prereg, dev, k_passes=1,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_seqs=8,
    )
    hoist_lq_k2, _ = hoist_cal_h15(
        weights, cal_tasks, wt_cal, mock_prereg, dev, k_passes=2,
        mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_seqs=8,
    )
    hoist_hfin_k2, _ = hoist_cal_hfinal_from_h15(
        weights, 4, hoist_base_k2, dev,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim, batch_items=8,
    )

    # 3) Verify exact Hoist vs Full forward parity for LQ K=2, Base K=1, AND H_final lm_head_only!
    test_th = torch.randn((mock_prereg["lora_config"]["trainable_params"],), generator=gen) * 0.25
    test_ad = unpack_theta_to_adapters(test_th, param_order)
    test_head_th = torch.randn((r_head * r_head,), generator=gen) * 0.25
    test_head_ad = unpack_theta_to_adapters(test_head_th, param_order_head)

    all_idxs = list(range(len(cal_tasks)))
    mb_lq = _build_hoist_minibatch(hoist_lq_k2, all_idxs, dev)
    mb_k1 = _build_hoist_minibatch(hoist_base_k1, all_idxs, dev)
    mb_hf = _build_head_hoist_minibatch(hoist_hfin_k2, all_idxs, dev)
    with torch.inference_mode():
        res_h_lq = eval_tail_hoisted_batch(weights, 4, mb_lq, specs_lq, test_ad, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim)
        res_h_k1 = eval_tail_hoisted_batch(weights, 4, mb_k1, specs_base_k1, test_ad, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim)
        res_h_hf = eval_head_hoisted_batch(weights, mb_hf, specs_head_only["lm_head"], test_head_ad["lm_head"])
        wt_h_hf, _ = eval_wt2_head_hoisted_slice(weights, hoist_hfin_k2["h_fin_wt"], hoist_hfin_k2["wt_ids"], specs_head_only["lm_head"], test_head_ad["lm_head"])
        wt_h_full, _ = eval_wt2_hoisted_slice(weights, 4, hoist_base_k2["h15_wt"], hoist_base_k2["wt_ids"], specs_head_only, test_head_ad, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim)
    full_recs, _ = score_eval_tasks_shared_prefix(
        weights, cal_tasks,
        [
            {"name": "test_lq_ad", "h15_src": "lq_k2", "lora_specs": specs_lq, "adapters": test_ad},
            {"name": "test_k1_ad", "h15_src": "base_k1", "lora_specs": specs_base_k1, "adapters": test_ad},
            {"name": "slqw_base_k2", "h15_src": "base_k2", "lora_specs": None, "adapters": None},
            {"name": "test_head_ad", "h15_src": "base_k2", "lora_specs": specs_head_only, "adapters": test_head_ad},
        ],
        mock_prereg, dev,
        lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"],
        batch_seqs=8, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    diff_lq = max(abs(a - b["L_ans"]) for a, b in zip(res_h_lq["L_ans"], full_recs["test_lq_ad"]))
    diff_k1 = max(abs(a - b["L_ans"]) for a, b in zip(res_h_k1["L_ans"], full_recs["test_k1_ad"]))
    diff_hf = max(abs(a - b["L_ans"]) for a, b in zip(res_h_hf["L_ans"], full_recs["test_head_ad"]))
    diff_wt_hf = abs(wt_h_hf - wt_h_full)
    _require(diff_lq < 5e-3 and diff_k1 < 5e-3 and diff_hf < 5e-3 and diff_wt_hf < 5e-3,
             f"Hoist parity failed: lq={diff_lq}, k1={diff_k1}, hf={diff_hf}, wt_hf={diff_wt_hf}")

    # 4) Step-0 diag + train ALL 8 adapted arms (incl. 3 unseen seeds, K1, lm_head_only, LQ, 1Bit, Shuf) + eval all 11 arms
    fit_idxs = [i for i in range(len(cal_tasks)) if i % 4 != 0]
    val_idxs = [i for i in range(len(cal_tasks)) if i % 4 == 0]
    rng_sh = random.Random(217777)
    shuf_labels = [((t["gold_idx"] + rng_sh.randint(1, len(t["opt_a_ids"]) - 1)) % len(t["opt_a_ids"])) for t in cal_tasks]

    s0_diag, _ = run_step0_diagnostics(
        weights, 4, hoist_base_k2, fit_idxs, specs_base_k2, param_order, mock_prereg, dev,
        num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )

    hoist_by_src = {"base_k1": hoist_base_k1, "base_k2": hoist_base_k2, "lq_k2": hoist_lq_k2}
    specs_by_src = {"base_k1": specs_base_k1, "base_k2": specs_base_k2, "lq_k2": specs_lq}

    arm_thetas: dict[str, Any] = {}
    train_stats: dict[str, Any] = {}
    for an in ADAPTED_ARMS:
        ac = ARM_CONFIGS[an]
        is_ho = (ac["scope"] == "lm_head_only")
        th_best, st, _ = train_zo_arm(
            an, weights, 4, hoist_by_src[ac["h15_src"]],
            fit_idxs, val_idxs, shuf_labels,
            specs_head_only if is_ho else specs_by_src[ac["h15_src"]],
            param_order_head if is_ho else param_order,
            mock_prereg, dev,
            seed_id=int(ac["seed_id"]),
            arm_mode=str(ac["mode"]),
            use_shuffled=bool(ac["shuffled"]),
            head_hoist=hoist_hfin_k2 if is_ho else None,
            num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
        )
        _require(not th_best.requires_grad, f"Unexpected requires_grad on {an}")
        arm_thetas[an] = th_best
        train_stats[an] = st

    eval_specs = [
        {"name": "slqw_base_k1", "h15_src": "base_k1", "lora_specs": None, "adapters": None},
        {"name": "slqw_base_k2", "h15_src": "base_k2", "lora_specs": None, "adapters": None},
        {"name": "slqw_loopquant_k2", "h15_src": "lq_k2", "lora_specs": None, "adapters": None},
    ]
    for an in ADAPTED_ARMS:
        ac = ARM_CONFIGS[an]
        is_ho = (ac["scope"] == "lm_head_only")
        eval_specs.append({
            "name": an,
            "h15_src": str(ac["h15_src"]),
            "lora_specs": specs_head_only if is_ho else specs_by_src[ac["h15_src"]],
            "adapters": unpack_theta_to_adapters(arm_thetas[an].to(dev), param_order_head if is_ho else param_order),
        })

    ev_recs, _ = score_eval_tasks_shared_prefix(
        weights, eval_tasks, eval_specs, mock_prereg, dev,
        lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"],
        batch_seqs=8, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )
    wt_out, _ = score_wt2_eval_all_arms(
        weights, wt_eval, eval_specs, mock_prereg, dev,
        lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"],
        batch_seqs=4, num_attn_heads=n_heads, num_kv_heads=n_kv, head_dim=h_dim,
    )

    mock_outcomes = {
        "eval_suites": [t["suite"] for t in eval_tasks],
        "eval_arms": {bn: _pack_eval_arm_compact(ev_recs[bn]) for bn in ALL_EVAL_ARMS},
        "wt2_eval": wt_out,
        "train_stats": train_stats,
        "step0_diagnostics": s0_diag,
        "loopquant_diagnostics": lq_bundle["diagnostics"],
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
    _require(len(rep) > 500 and "Track S217 Stage-1 Report" in rep, "Report render failed")

    # Verify zero CUDA allocation if CUDA is visible (never touched during CPU mock)
    cuda_alloc = int(torch.cuda.memory_allocated()) if torch.cuda.is_available() else 0
    _require(cuda_alloc == 0, f"Unexpected CUDA alloc in mock selftest: {cuda_alloc}")

    out = {
        "torch_selftest": "PASS",
        "hoist_parity_max_diff": {
            "lq_k2": round(diff_lq, 6),
            "base_k1": round(diff_k1, 6),
            "hfinal_lmhead_only": round(diff_hf, 6),
            "wt2_hfinal_lmhead_only": round(diff_wt_hf, 6),
        },
        "lq_mock_mse_cut_mean_pct": lq_bundle["diagnostics"]["mean_func_mse_cut_pct"],
        "arms_trained": list(ADAPTED_ARMS),
        "arms_evaluated": list(ALL_EVAL_ARMS),
        "mock_decision": verdict["decision"],
        "zero_autograd": True,
        "cuda_alloc_after_bytes": cuda_alloc,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


def _pack_eval_arm_compact(recs: Sequence[dict[str, Any]]) -> dict[str, list[Any]]:
    return {
        "acc_01": [int(r["acc_01"]) for r in recs],
        "acc_norm": [int(r["acc_norm"]) for r in recs],
        "ans_acc_tok": [int(r["ans_acc_tok"]) for r in recs],
        "L_ans": [float(r["L_ans"]) for r in recs],
        "L_margin": [float(r["L_margin"]) for r in recs],
        "L_choice_margin": [float(r["L_choice_margin"]) for r in recs],
        "hard_margin": [float(r["hard_margin"]) for r in recs],
        "NLL_unif": [float(r["NLL_unif"]) for r in recs],
    }


def _verify_live_sanity(weights: dict[str, Any], tok: Any, dev: Any) -> dict[str, float]:
    import torch
    import torch.nn.functional as f_nn

    ids = encode_with_explicit_bos(tok, "The capital of France is Paris.")
    in_t = torch.tensor([ids], device=dev, dtype=torch.long)
    cos, sin = _rope_cos_sin(len(ids), weights["inv_freq"], 1)
    with torch.inference_mode():
        h = eval_layer_range(weights["w_emb"][in_t], weights["layers"], 0, len(weights["layers"]), cos, sin)
        h_n = rms_norm_exact(h[:, :-1, :], weights["final_nw"]).reshape(-1, int(weights["w_emb"].shape[1]))
        lg = f_nn.linear(h_n, weights["w_emb"]).float()
        nll = float(f_nn.cross_entropy(lg, in_t[:, 1:].reshape(-1), reduction="mean").item())
    _require(math.isfinite(nll) and 0.1 < nll < 8.0, f"SiliQwen 2.0 sanity NLL out of range: {nll}")
    return {"sanity_nll": round(nll, 4)}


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
    cal_seqs = build_cal_token_sequences(cal_tasks, bm["wt_cal"])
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

    mid_band = [int(x) for x in prereg["loop_config"]["middle_band"]]
    tail_start = min(int(x) for x in prereg["lora_config"]["layers"])
    r_head = int(prereg["lora_config"]["lm_head_rank"])
    eta_bf_cal = float(prereg["loop_config"]["eta_bf16_cal"])

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.reset_peak_memory_stats(dev)

    t0 = time.monotonic()

    def _prog(msg: str) -> None:
        sys.stderr.write(f"[S217 +{time.monotonic() - t0:6.1f}s] {msg}\n")
        sys.stderr.flush()

    def _execute_all_gpu() -> dict[str, Any]:
        tot_tokens = 0

        # Phase 0: Load ONLY BF16 w_emb + L0..L15 (~1.8 GiB) for LoopQuant cal refs, then FREE GPU!
        def _phase0_bf16_prefix() -> tuple[dict[str, Any], dict[int, dict[str, Any]], int]:
            _prog("Phase 0: loading BF16 prefix L0..L15 (~1.8 GiB) for S210 LoopQuant cal refs")
            bf_pre = load_bf16_prefix_weights(snap / "model.safetensors", dev, prereg, tail_start)
            bf_refs = capture_bf16_cal_trajectories(bf_pre, cal_seqs, prereg, dev, eta_cal=eta_bf_cal, batch_seqs=32)
            bf_mid_cpu = {li: {k: v.detach().cpu() for k, v in bf_pre["layers"][li].items()} for li in mid_band}
            tk0 = int(bf_refs["tokens_processed"])
            del bf_pre
            return bf_refs, bf_mid_cpu, tk0

        bf_cal_refs, bf_mid_cpu, tk0 = _phase0_bf16_prefix()
        tot_tokens += tk0
        gc.collect()
        torch.cuda.empty_cache()
        _prog(f"Phase 0 complete ({tk0} toks); BF16 GPU freed (alloc={torch.cuda.memory_allocated(dev)} B)")

        # Phase 1: Single SiliQwen 2.0 load + S210 LoopQuant (L12..L15) calibration strictly on cal
        _prog("Phase 1: loading SiliQwen 2.0 (.slqw v2) onto RTX 3080")
        w_sq = load_all_slqw_weights(_siliqwen2_slqw_path(), dev, prereg)
        sanity = _verify_live_sanity(w_sq, tok, dev)
        _prog(f"SiliQwen 2.0 loaded (sanity_nll={sanity['sanity_nll']}); calibrating S210 LoopQuant L12..L15 on cal")

        lq_bundle = calibrate_loopquant_l12_15(w_sq, bf_mid_cpu, cal_seqs, bf_cal_refs, prereg, dev, eta_cal=eta_bf_cal, batch_seqs=32)
        tot_tokens += int(lq_bundle["tokens_processed"])
        lq_diag = lq_bundle["diagnostics"]
        del bf_cal_refs, bf_mid_cpu
        gc.collect()
        torch.cuda.empty_cache()
        _prog(
            f"LoopQuant L12..L15 done: MSE cut {lq_diag['min_func_mse_cut_pct']:.1f}-{lq_diag['max_func_mse_cut_pct']:.1f}%, "
            f"cal H15 drift cut {lq_diag['cal_h15_drift_cut_pct']:+.2f}%, overhead +{lq_diag['overhead_bpw']:.5f} bpw"
        )

        # Phase 2: Build unlabeled cal readout LoRA-XS bases (Base K2 + native Base K1 + LoopQuant K2) & hoist H15 + H_final
        _prog("Phase 2: building unlabeled cal readout bases (K2, native K1, LQ K2) & hoisting H15 + H_final")
        specs_base_k2, param_order, tk_b1, specs_base_k1 = build_readout_lora_specs_cal(
            w_sq, cal_tasks, prereg, dev, also_build_k1=True, batch_items=8,
        )
        _require(specs_base_k1 is not None, "Missing native K1 specs")
        specs_lq_k2, param_order_lq, tk_b2, _ = build_readout_lora_specs_cal(
            w_sq, cal_tasks, prereg, dev,
            mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"],
            also_build_k1=False, batch_items=8,
        )
        _require(param_order == param_order_lq, "Base vs LQ param_order mismatch")
        specs_head_only = {"layers": {}, "lm_head": specs_base_k2["lm_head"]}
        param_order_head = [("lm_head", "lm_head", r_head)]

        hoist_base_k2, tk_h2 = hoist_cal_h15(w_sq, cal_tasks, bm["wt_cal"], prereg, dev, k_passes=2, batch_seqs=48)
        hoist_base_k1, tk_h1 = hoist_cal_h15(w_sq, cal_tasks, bm["wt_cal"], prereg, dev, k_passes=1, batch_seqs=48)
        hoist_lq_k2, tk_hl = hoist_cal_h15(
            w_sq, cal_tasks, bm["wt_cal"], prereg, dev, k_passes=2,
            mid_overrides=lq_bundle["lq_mid_layers"], lctc=lq_bundle["lq_lctc"], batch_seqs=48,
        )
        hoist_hfin_k2, tk_hf = hoist_cal_hfinal_from_h15(w_sq, tail_start, hoist_base_k2, dev, batch_items=32)
        tot_tokens += tk_b1 + tk_b2 + tk_h2 + tk_h1 + tk_hl + tk_hf

        # Phase 3: Step-0 paired diagnostics on Base K=2 hoist
        _prog("Phase 3: running Step-0 paired diagnostics on Base K=2 hoist")
        step0_diag, tk_s0 = run_step0_diagnostics(w_sq, tail_start, hoist_base_k2, fit_idxs, specs_base_k2, param_order, prereg, dev)
        tot_tokens += tk_s0
        _prog(
            f"Step-0 diag: L_ans var_cut={step0_diag['zobolt_lans_var_cut_ratio']:.1f}x, "
            f"qrge2={step0_diag['qrge2_abs_diag_bias']:.4f} vs qrge1={step0_diag['qrge1_abs_diag_bias']:.4f}, "
            f"SNR(la={step0_diag['step0_snr_lans']:.2f}, lm={step0_diag['step0_snr_lmargin']:.2f}, 1b={step0_diag['step0_snr_1bit']:.2f})"
        )

        # Phase 4: Train all 8 zero-backprop arms strictly on cal
        hoist_by_src = {"base_k1": hoist_base_k1, "base_k2": hoist_base_k2, "lq_k2": hoist_lq_k2}
        specs_by_src = {"base_k1": specs_base_k1, "base_k2": specs_base_k2, "lq_k2": specs_lq_k2}
        arm_thetas: dict[str, Any] = {}
        train_stats: dict[str, Any] = {}
        for an in ADAPTED_ARMS:
            ac = ARM_CONFIGS[an]
            is_ho = (ac["scope"] == "lm_head_only")
            _prog(
                f"Phase 4: training {an} (seed={ac['seed_id']}, src={ac['h15_src']}, "
                f"mode={ac['mode']}, scope={ac['scope']}, shuf={ac['shuffled']})"
            )
            th_best, st, tk_tr = train_zo_arm(
                an, w_sq, tail_start, hoist_by_src[ac["h15_src"]],
                fit_idxs, val_idxs, shuf_labels_all,
                specs_head_only if is_ho else specs_by_src[ac["h15_src"]],
                param_order_head if is_ho else param_order,
                prereg, dev,
                seed_id=int(ac["seed_id"]),
                arm_mode=str(ac["mode"]),
                use_shuffled=bool(ac["shuffled"]),
                head_hoist=hoist_hfin_k2 if is_ho else None,
            )
            tot_tokens += tk_tr
            arm_thetas[an] = th_best
            train_stats[an] = st
            _prog(
                f"Done {an}: snr={st['pooled_split_half_snr']:.3f}, acc_steps={st['accepted_steps']}/{st['n_steps']}, "
                f"best_step={st['best_val_step']}, ||th||={st['best_theta_norm']:.3f} (head={st['best_lm_head_norm']:.3f}), "
                f"cal_val L_ans={st['cal_val_best']['L_ans']:.4f} (s0={st['cal_val_step0']['L_ans']:.4f}) acc={st['cal_val_best']['acc_norm']:.4f}"
            )

        del hoist_base_k2, hoist_base_k1, hoist_lq_k2, hoist_hfin_k2, hoist_by_src
        gc.collect()
        torch.cuda.empty_cache()

        # Phase 5: Shared-prefix held-out eval (N=1,164 + WT2_eval) across all 11 arms
        _prog(f"Phase 5: scoring held-out eval (N={len(eval_tasks)}) + WT2_eval across {len(ALL_EVAL_ARMS)} arms")
        eval_specs = [
            {"name": "slqw_base_k1", "h15_src": "base_k1", "lora_specs": None, "adapters": None},
            {"name": "slqw_base_k2", "h15_src": "base_k2", "lora_specs": None, "adapters": None},
            {"name": "slqw_loopquant_k2", "h15_src": "lq_k2", "lora_specs": None, "adapters": None},
        ]
        for an in ADAPTED_ARMS:
            ac = ARM_CONFIGS[an]
            is_ho = (ac["scope"] == "lm_head_only")
            eval_specs.append({
                "name": an,
                "h15_src": str(ac["h15_src"]),
                "lora_specs": specs_head_only if is_ho else specs_by_src[ac["h15_src"]],
                "adapters": unpack_theta_to_adapters(arm_thetas[an].to(dev), param_order_head if is_ho else param_order),
            })

        ev_recs, tk_ev = score_eval_tasks_shared_prefix(
            w_sq, eval_tasks, eval_specs, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], batch_seqs=64,
        )
        tot_tokens += tk_ev
        wt_out, tk_wt = score_wt2_eval_all_arms(
            w_sq, bm["wt_eval"], eval_specs, prereg, dev,
            lq_mid_layers=lq_bundle["lq_mid_layers"], lq_lctc=lq_bundle["lq_lctc"], batch_seqs=16,
        )
        tot_tokens += tk_wt

        eval_arms_packed = {bn: _pack_eval_arm_compact(ev_recs[bn]) for bn in ALL_EVAL_ARMS}
        peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        _prog(f"Eval complete; peak_vram_gib={peak_vram_gib:.3f}; freeing all GPU tensors")

        del eval_specs, arm_thetas, specs_base_k2, specs_base_k1, specs_lq_k2, specs_head_only, specs_by_src, lq_bundle, w_sq
        return {
            "sanity": sanity,
            "eval_arms": eval_arms_packed,
            "wt2_eval": wt_out,
            "train_stats": train_stats,
            "step0_diagnostics": step0_diag,
            "loopquant_diagnostics": lq_diag,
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
        "schema": "aletheia.outcomes.w26.s217_zobolt_lmhead_confirm.v1",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "prereg_sha256": prereg_sha,
        "eval_item_ids": [str(t["item_id"]) for t in eval_tasks],
        "eval_suites": suites,
        "eval_arms": res["eval_arms"],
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

    scan_track_text_hygiene(tdir)
    _prog(
        f"Flushed verdict ({verdict['decision']}, "
        f"KG-1={verdict['kill_gates']['KG-1']['pass']}, KG-2={verdict['kill_gates']['KG-2']['pass']}, "
        f"KG-3={verdict['kill_gates']['KG-3']['pass']}, KG-4={verdict['kill_gates']['KG-4']['pass']})"
    )
    sys.stdout.write(json.dumps({
        "status": "LIVE_GPU_DONE",
        "decision": verdict["decision"],
        "kill_gates": {k: verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "primary_3seed_acc_norm_mean": round(verdict["primary_3seed_summary"]["acc_norm"]["mean"], 4),
        "peak_vram_gib": round(res["peak_vram_gib"], 3),
        "cuda_alloc_after_bytes": alloc_after,
    }, sort_keys=True, indent=2) + "\n")
    return 0


def run_check_verdict() -> int:
    """Offline pure-stdlib deterministic re-derivation & parity check (zero GPU/PyTorch)."""
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_from_markdown(tdir / PREREG_FILENAME)
    _require(prereg_sha == PINNED_PREREG_SHA256, f"PREREGISTRATION.md SHA mismatch: {prereg_sha}")

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    hyg_all = {**hyg_py, **hyg_dir}

    outcomes_raw = _read_regular_bytes_nofollow(tdir / OUTCOMES_FILENAME)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    outcomes = parse_json_bytes_strict(outcomes_raw, OUTCOMES_FILENAME)
    _require(outcomes.get("prereg_sha256") == prereg_sha, "paired_outcomes prereg_sha256 mismatch")

    expected_verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, enforce_full_eval_count=True)
    expected_report = render_stage1_report(expected_verdict)

    disk_verdict = read_json_strict(tdir / VERDICT_FILENAME)
    disk_report = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME).decode("utf-8")

    _require(_strict_json_eq(expected_verdict, disk_verdict), "STAGE1_VERDICT.json mismatch vs deterministic re-derivation")
    _require(expected_report == disk_report, "STAGE1_REPORT.md mismatch vs deterministic rendering")

    payload = {
        "check_status": "PASS",
        "track": TRACK_NAME,
        "experiment": EXPERIMENT_ID,
        "decision": expected_verdict["decision"],
        "overall_pass": expected_verdict["overall_pass"],
        "prereg_sha256": prereg_sha,
        "paired_outcomes_sha256": outcomes_sha,
        "verdict_sha256": _file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": _file_sha256(tdir / REPORT_FILENAME),
        "kill_gates": {k: expected_verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "hygiene": hyg_all,
    }
    sys.stdout.write(canonical_json_bytes(payload).decode("utf-8"))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track S217 (EXP-Q107b): Confirmatory 3-Seed Replication & Ablation of ZO-BOLT (L_ans) on L16-26 + lm_head in SiliQwen 2.0")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cpu-selftest", action="store_true", help="Run pure-stdlib exact rational/statistical/AST self-tests.")
    group.add_argument("--torch-selftest", action="store_true", help="Run tiny CPU mock PyTorch end-to-end self-test.")
    group.add_argument("--run-live-gpu", action="store_true", help="Execute 1-pass guarded live RTX 3080 GPU experiment.")
    group.add_argument("--check", action="store_true", help="Offline pure-stdlib deterministic parity check.")
    args = parser.parse_args()

    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return run_check_verdict()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
