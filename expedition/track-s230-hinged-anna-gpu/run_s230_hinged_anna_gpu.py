#!/usr/bin/env python3
"""Track S230 (EXP-Q111c): Law-2 Steelman of Track S229 — Hinged Spectral-Floor ANNA on Live RTX 3080 GPU.

Replaces unconstrained isotropic EpiJEPA (-lam * S_epi) with the hinged intrinsic-dimension spectral floor:
  L_hinge(Z) = lam_epi * (1/L) sum_l max(0, H_min(r_floor, eta) - S_epi(Z_l))^2
  S_epi(Z)   = 0.5 * log2 det(I_d + eta * (1/n) Z^T Z),  H_min(r_floor, eta) = 0.5 * r_floor * log2(1 + eta / r_floor)

Evaluates across 3 preregistered seeds (101, 202, 303) on the exact Track S229 tasks and splits:
  - Probe 0 (R5_RANK1_COLLAPSE_INJECT): Direct 256x32 & 2-layer MLP Rank-1 antipodal collapse dynamics.
  - Task 1: Modular addition grokking ((a + b) mod 97, 50/50 split seed 42, 3-block Pre-LN MLP, wd=1.0).
  - Task 2: Continuous multi-scale Torus/Sphere asymmetric manifold autoencoding (MSE vs Dirichlet E_Dir).

CLI Modes:
  --cpu-selftest    Pure-stdlib exact-Q proofs + 80 R5 closure probes + AST/hygiene + report parity smoke.
  --torch-selftest  CPU PyTorch operator/batch parity, zero-grad dead-zone, Rank-1 escape & arm smoke.
  --run-live-gpu    Guarded 1-Pass RTX 3080 live execution with 100 Hz NVML telemetry & 0 B teardown.
  --check           Pure-stdlib offline deterministic re-derivation of verdict & report parity.
"""

from __future__ import annotations

import argparse
import ast
import ctypes
import gc
import hashlib
import json
import math
import os
import stat
import tempfile
import threading
import time
from fractions import Fraction
from pathlib import Path
from typing import Any


# ---------------------------------------------------------------------------
# Pinned Constants & Error Discipline (Zero Bare Asserts)
# ---------------------------------------------------------------------------

PREREG_FILENAME = "PREREG.json"
SCRIPT_FILENAME = "run_s230_hinged_anna_gpu.py"
OUTCOMES_FILENAME = "outcomes.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"

PINNED_PREREG_SHA256 = "8705ba42dcec0b104d07e9139305958d367e332a465cc533a2d4d194ac899380"

MAX_JSON_BYTES = 32 * 1024 * 1024
MAX_INT_DIGITS = 64
EXPECTED_R5_PROBE_COUNT = 80

NVML_KNOWN_THROTTLE_MASK = 0x7FF
NVML_MAX_PLAUSIBLE_POWER_W = 250.0
NVML_MAX_PLAUSIBLE_TEMP_C = 115.0
PROBE0_MLP_LR_S229_INHERITED = 0.01
NVML_PROVENANCE_TAG = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable "
    "variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

EXPECTED_FULL_FILES = frozenset({
    PREREG_FILENAME,
    SCRIPT_FILENAME,
    OUTCOMES_FILENAME,
    VERDICT_FILENAME,
    REPORT_FILENAME,
})
EXPECTED_PREGPU_FILES = frozenset({
    PREREG_FILENAME,
    SCRIPT_FILENAME,
})

FORBIDDEN_HOME_NEEDLES = (
    ("/ho" + "me/").encode("ascii"),
    ("/Us" + "ers/").encode("ascii"),
)

EXACT_Q_FUNC_NAMES = frozenset({
    "_q_div",
    "_q_int_pow",
    "_q_ln_ratio_bounds",
    "_exact_det_q",
    "prove_anna_chordal_dirichlet_exact_q",
    "prove_anna_rank1_antipodal_collapse_exact_q",
    "prove_hinged_spectral_floor_exact_q",
    "prove_hinged_bifurcation_supercritical_exact_q",
    "prove_topk_schedule_bounds_exact_q",
})


class GateFailureError(RuntimeError):
    """Explicit verification/gate error carrying a machine-readable semantic code."""

    def __init__(self, message: str, code: str = "GATE_FAILURE") -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.raw_message = message


def _require(cond: bool, msg: str, code: str = "GATE_FAILURE") -> None:
    if not cond:
        raise GateFailureError(msg, code=code)


def _script_path() -> Path:
    return Path(__file__).resolve()


def _track_dir() -> Path:
    return _script_path().parent


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Symlink-Safe, Ancestor-Checked File I/O (O_DIRECTORY | O_NOFOLLOW)
# ---------------------------------------------------------------------------

def _open_dir_nofollow(dir_path: Path) -> int:
    _require(dir_path.is_absolute(), f"Path must be absolute: {dir_path}", code="IO_NON_ABS")
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = os.open("/", flags)
    try:
        for part in dir_path.parts[1:]:
            _require(part not in ("", ".", ".."), f"Illegal path segment: {part!r}", code="IO_BAD_SEG")
            nxt = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = nxt
        return fd
    except BaseException:
        os.close(fd)
        raise


def _read_regular_bytes_nofollow(file_path: Path, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    dir_fd = _open_dir_nofollow(file_path.parent)
    try:
        fd = os.open(file_path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=dir_fd)
    except OSError as exc:
        os.close(dir_fd)
        raise GateFailureError(f"Unable to open regular file {file_path.name}: {exc}", code="IO_OPEN_ERROR") from exc
    os.close(dir_fd)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Non-regular file rejected: {file_path.name}", code="IO_NON_REGULAR")
        _require(st.st_size <= max_bytes, f"File exceeds max_bytes ({st.st_size} > {max_bytes})", code="IO_TOO_LARGE")
        chunks: list[bytes] = []
        total = 0
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            total += len(blk)
            _require(total <= max_bytes, f"Stream exceeded max_bytes ({total} > {max_bytes})", code="IO_TOO_LARGE")
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _write_bytes_atomic_nofollow(file_path: Path, data: bytes) -> None:
    _require(b"\r" not in data, f"CR byte forbidden in output {file_path.name}", code="CRLF_FORBIDDEN")
    dir_fd = _open_dir_nofollow(file_path.parent)
    tmp_name = f".{file_path.name}.tmp.{os.getpid()}.{time.monotonic_ns()}"
    tmp_fd = -1
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        tmp_fd = os.open(tmp_name, flags, 0o644, dir_fd=dir_fd)
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(tmp_fd, view[written:])
            _require(n > 0, f"Short write to {tmp_name}", code="IO_SHORT_WRITE")
            written += n
        os.fsync(tmp_fd)
        os.close(tmp_fd)
        tmp_fd = -1
        os.replace(tmp_name, file_path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        os.fsync(dir_fd)
    except BaseException:
        if tmp_fd >= 0:
            try:
                os.close(tmp_fd)
            except OSError:
                pass
        try:
            os.unlink(tmp_name, dir_fd=dir_fd)
        except OSError:
            pass
        raise
    finally:
        os.close(dir_fd)


# ---------------------------------------------------------------------------
# Strict JSON Parsing, Canonical Serialization & Type-Strict Equality
# ---------------------------------------------------------------------------

def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b):
            return False
        for k, va in a.items():
            if k not in b or not _strict_json_eq(va, b[k]):
                return False
        return True
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if math.isnan(a) or math.isnan(b):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    return bool(a == b)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(type(k) is str, "Non-string JSON object key", code="JSON_KEY_TYPE")
        _require(k not in out, f"Duplicate JSON key rejected: {k!r}", code="JSON_DUP_KEY")
        out[k] = v
    return out


def _parse_int_bounded(tok: str) -> int:
    digits = tok[1:] if tok.startswith("-") else tok
    _require(len(digits) <= MAX_INT_DIGITS, f"Integer token exceeds {MAX_INT_DIGITS} digits", code="JSON_INT_OVERFLOW")
    return int(tok)


def _reject_nonfinite_const(tok: str) -> Any:
    raise GateFailureError(f"Non-finite JSON constant rejected: {tok!r}", code="JSON_NONFINITE")


def _parse_float_finite(tok: str) -> float:
    val = float(tok)
    _require(math.isfinite(val), f"Non-finite float overflow rejected: {tok!r}", code="JSON_NONFINITE_FLOAT")
    mant = tok.split("e", 1)[0].split("E", 1)[0]
    if val == 0.0 and any(ch in "123456789" for ch in mant):
        raise GateFailureError(f"Float underflow to 0.0 rejected: {tok!r}", code="JSON_FLOAT_UNDERFLOW")
    return val


def _parse_fraction_tok(tok: str) -> Fraction:
    _require(len(tok) <= MAX_INT_DIGITS * 2, f"Numeric token exceeds length bound: {len(tok)}", code="JSON_NUM_OVERFLOW")
    low = tok.strip().lower()
    if "e" in low:
        parts = low.split("e")
        if len(parts) != 2:
            raise GateFailureError(f"Invalid exact-Q numeric token {tok!r}", code="JSON_EXACT_Q_ERROR")
        exp_str = parts[1].strip()
        exp_digits = exp_str[1:] if exp_str[:1] in ("+", "-") else exp_str
        if not (exp_digits.isascii() and exp_digits.isdigit()):
            raise GateFailureError(f"Invalid exact-Q numeric exponent in {tok!r}", code="JSON_EXACT_Q_ERROR")
        exp_val = int(exp_str)
        _require(
            abs(exp_val) <= MAX_INT_DIGITS,
            f"Exact-Q scientific exponent exceeds {MAX_INT_DIGITS} bound: {exp_val}",
            code="JSON_EXACT_Q_EXP_OVERFLOW",
        )
    try:
        return Fraction(tok)
    except (ValueError, ArithmeticError) as exc:
        raise GateFailureError(f"Invalid exact-Q numeric token {tok!r}: {exc}", code="JSON_EXACT_Q_ERROR") from exc


def _parse_int_fraction(tok: str) -> Fraction:
    return Fraction(_parse_int_bounded(tok), 1)


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"CR byte forbidden in {label}", code="CRLF_FORBIDDEN")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateFailureError(f"Invalid UTF-8 in {label}: {exc}", code="JSON_UTF8_ERROR") from exc
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
            parse_int=_parse_int_bounded,
            parse_float=_parse_float_finite,
        )
    except GateFailureError:
        raise
    except (ValueError, TypeError, RecursionError) as exc:
        raise GateFailureError(f"Strict JSON parse failure in {label}: {exc}", code="JSON_PARSE_ERROR") from exc


def parse_json_bytes_exact_q(raw: bytes, label: str) -> Any:
    """Parse JSON numbers directly as exact rational Fractions without any float intermediate."""
    _require(b"\r" not in raw, f"CR byte forbidden in {label}", code="CRLF_FORBIDDEN")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateFailureError(f"Invalid UTF-8 in {label}: {exc}", code="JSON_UTF8_ERROR") from exc
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite_const,
            parse_int=_parse_int_fraction,
            parse_float=_parse_fraction_tok,
        )
    except GateFailureError:
        raise
    except (ValueError, TypeError, RecursionError) as exc:
        raise GateFailureError(f"Exact-Q JSON parse failure in {label}: {exc}", code="JSON_PARSE_ERROR") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        s = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)
    except (ValueError, TypeError) as exc:
        raise GateFailureError(f"Canonical JSON serialization failed: {exc}", code="JSON_SER_ERROR") from exc
    return (s + "\n").encode("utf-8")


def pretty_json_bytes(obj: Any) -> bytes:
    try:
        s = json.dumps(obj, sort_keys=True, indent=2, allow_nan=False, ensure_ascii=True)
    except (ValueError, TypeError) as exc:
        raise GateFailureError(f"Pretty JSON serialization failed: {exc}", code="JSON_SER_ERROR") from exc
    return (s + "\n").encode("utf-8")


def _req_dict(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> dict[str, Any]:
    _require(type(obj) is dict, f"{ctx} must be dict, got {type(obj).__name__}", code=code)
    return obj


def _req_list(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> list[Any]:
    _require(type(obj) is list, f"{ctx} must be list, got {type(obj).__name__}", code=code)
    return obj


def _req_str(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> str:
    _require(type(obj) is str, f"{ctx} must be str, got {type(obj).__name__}", code=code)
    return obj


def _req_bool(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> bool:
    _require(type(obj) is bool, f"{ctx} must be bool, got {type(obj).__name__}", code=code)
    return obj


def _req_int(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> int:
    _require(type(obj) is int, f"{ctx} must be exact int (not bool/float), got {type(obj).__name__}", code=code)
    return obj


def _req_num(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> float:
    _require(type(obj) in (int, float), f"{ctx} must be int/float (not bool), got {type(obj).__name__}", code=code)
    val = float(obj)
    _require(math.isfinite(val), f"{ctx} must be finite", code="SCHEMA_NONFINITE")
    return val


def _req_fraction(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> Fraction:
    _require(type(obj) is Fraction, f"{ctx} must be exact Fraction, got {type(obj).__name__}", code=code)
    return obj


def _get_key(d: dict[str, Any], key: str, ctx: str, code: str = "MISSING_KEY") -> Any:
    _require(key in d, f"Missing required key {key!r} in {ctx}", code=code)
    return d[key]


# ---------------------------------------------------------------------------
# Pure-Q Exact Symbolic Proofs (Zero Float / Zero AnnAssign / Zero ast.Div)
# ---------------------------------------------------------------------------

def _q_div(a: Fraction, b: Fraction) -> Fraction:
    _require(type(a) is Fraction and type(b) is Fraction, "Non-Fraction in _q_div", code="EXACT_Q_TYPE")
    _require(b != Fraction(0, 1), "Zero division in _q_div", code="EXACT_Q_ZERO_DIV")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _q_int_pow(base: int, exp: int) -> int:
    _require(type(base) is int and type(exp) is int and exp >= 0, "Invalid int pow args", code="EXACT_Q_POW")
    res = 1
    b = base
    e = exp
    while e > 0:
        if (e & 1) != 0:
            res = res * b
        e = e >> 1
        if e > 0:
            b = b * b
    return res


def _q_ln_ratio_bounds(y: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Exact-Q rational enclosure [lo, hi] for ln((1+y)/(1-y)) via atanh series + geometric remainder."""
    _require(type(y) is Fraction and Fraction(0, 1) < y < Fraction(1, 1), "Invalid atanh argument", code="EXACT_Q_LN")
    _require(type(terms) is int and terms >= 1, "Invalid atanh term count", code="EXACT_Q_LN")
    lo = Fraction(0, 1)
    y_pow = y
    y2 = y * y
    for k in range(terms):
        lo = lo + Fraction(2, 2 * k + 1) * y_pow
        y_pow = y_pow * y2
    rem = _q_div(Fraction(2, 2 * terms + 1) * y_pow, Fraction(1, 1) - y2)
    return lo, lo + rem


def _exact_det_q(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    _require(n >= 1, "Empty matrix in _exact_det_q", code="EXACT_Q_EMPTY")
    for row in mat:
        _require(len(row) == n, "Non-square matrix in _exact_det_q", code="EXACT_Q_NONSQUARE")
    a = [[Fraction(v) for v in row] for row in mat]
    sign = Fraction(1, 1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return Fraction(0, 1)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = _q_div(a[r][col], pv)
                for c in range(col, n):
                    a[r][c] = a[r][c] - fac * a[col][c]
    det = sign
    for i in range(n):
        det = det * a[i][i]
    return det


def prove_anna_chordal_dirichlet_exact_q() -> dict[str, Any]:
    """Exact-Q proof: on unit sphere S^3, ||z_a - z_b||_2^2 == 2 - 2<z_a, z_b> identically."""
    pts = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(3, 5), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(5, 13), Fraction(12, 13)],
        [Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2)],
    ]
    checked = 0
    for i in range(len(pts)):
        norm_sq = sum(v * v for v in pts[i])
        _require(norm_sq == Fraction(1, 1), "Non-unit vector in chordal proof", code="EXACT_Q_NORM")
        for j in range(len(pts)):
            diff_sq = sum((pts[i][k] - pts[j][k]) * (pts[i][k] - pts[j][k]) for k in range(4))
            dot_ij = sum(pts[i][k] * pts[j][k] for k in range(4))
            rhs = Fraction(2, 1) - Fraction(2, 1) * dot_ij
            _require(diff_sq == rhs, "Chordal Dirichlet identity mismatch", code="EXACT_Q_CHORDAL")
            checked = checked + 1
    return {"passed": True, "pairs_checked": checked}


def prove_anna_rank1_antipodal_collapse_exact_q() -> dict[str, Any]:
    """Exact-Q proof: Rank-1 antipodal matrix H = u s^T + 1 m^T yields L_ANNA == 0 identically."""
    u = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1),
         Fraction(-1, 1), Fraction(-1, 1), Fraction(-1, 1), Fraction(-1, 1)]
    s = [Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(-1, 1)]
    m = [Fraction(3, 7), Fraction(-5, 11), Fraction(2, 3), Fraction(13, 5)]
    n = len(u)
    d = len(s)
    h = [[u[i] * s[j] + m[j] for j in range(d)] for i in range(n)]
    col_means = [_q_div(sum(h[i][j] for i in range(n)), Fraction(n, 1)) for j in range(d)]
    for j in range(d):
        _require(col_means[j] == m[j], "Rank-1 column mean mismatch", code="EXACT_Q_MEAN")
    # Variance of each column is exactly 1 (since u_i * s_j in {-1, +1})
    z_col = [[h[i][j] - col_means[j] for j in range(d)] for i in range(n)]
    for j in range(d):
        var_j = _q_div(sum(z_col[i][j] * z_col[i][j] for i in range(n)), Fraction(n, 1))
        _require(var_j == Fraction(1, 1), "Rank-1 column variance mismatch", code="EXACT_Q_VAR")
    # Unit-sphere normalization: ||z_col[i]||^2 == d == 4, so sqrt(4) == 2 exact in Q
    z_hat = [[_q_div(z_col[i][j], Fraction(2, 1)) for j in range(d)] for i in range(n)]
    for i in range(n):
        _require(sum(v * v for v in z_hat[i]) == Fraction(1, 1), "Unit norm mismatch", code="EXACT_Q_UNIT")
    # For k = 3 <= 4 - 1 = 3, every point's top-3 neighbors share its exact cluster -> distance 0
    total_loss = Fraction(0, 1)
    for i in range(n):
        dists = []
        for j in range(n):
            if i != j:
                d2 = sum((z_hat[i][c] - z_hat[j][c]) * (z_hat[i][c] - z_hat[j][c]) for c in range(d))
                dists.append(d2)
        dists.sort()
        total_loss = total_loss + sum(dists[:3])
    _require(total_loss == Fraction(0, 1), "Rank-1 ANNA loss nonzero", code="EXACT_Q_RANK1_LOSS")
    return {"passed": True, "rank1_anna_loss_exact": "0/1"}


def prove_hinged_spectral_floor_exact_q() -> dict[str, Any]:
    """Exact-Q proof of Gram determinants, r in {2,3} strict counterexamples, r=4 boundary, phi''(t)>0 on (0,1], and r in {6,10} guarantees."""
    eta = Fraction(10, 1)
    # Rank-1 unit-row matrix in d=4: Sigma = (1/4) ones(4,4) -> eigenvalues {1, 0, 0, 0} -> det(I + 10 Sigma) == 11
    mat_r1 = [
        [(Fraction(1, 1) if i == j else Fraction(0, 1)) + eta * Fraction(1, 4) for j in range(4)]
        for i in range(4)
    ]
    det_r1 = _exact_det_q(mat_r1)
    _require(det_r1 == Fraction(11, 1), "Exact Rank-1 det mismatch", code="EXACT_Q_DET_R1")

    # Isotropic rank-6 covariance in d=6: Sigma = (1/6) I_6 -> det(I_6 + 10 Sigma) == (8/3)^6 == 262144/729
    mat_r6 = [
        [Fraction(1, 1) + eta * Fraction(1, 6) if i == j else Fraction(0, 1) for j in range(6)]
        for i in range(6)
    ]
    det_r6 = _exact_det_q(mat_r6)
    exp_r6 = Fraction(8, 3) ** 6
    _require(det_r6 == exp_r6 and det_r6 == Fraction(262144, 729), "Exact rank-6 det mismatch", code="EXACT_Q_DET_R6")

    # Isotropic rank-10 covariance in d=10: Sigma = (1/10) I_10 -> det(I_10 + 10 Sigma) == 2^10 == 1024 -> H_min(10) == 5 bits EXACT
    mat_r10 = [
        [Fraction(1, 1) + eta * Fraction(1, 10) if i == j else Fraction(0, 1) for j in range(10)]
        for i in range(10)
    ]
    det_r10 = _exact_det_q(mat_r10)
    _require(det_r10 == Fraction(1024, 1), "Exact rank-10 det mismatch", code="EXACT_Q_DET_R10")

    # Strict ordering: Rank-1 (11) < Rank-6 (262144/729) < Rank-10 (1024)
    _require(det_r1 < det_r6 and det_r6 < det_r10, "Determinant ordering failed", code="EXACT_Q_DET_ORDER")

    # Exact rational lower bound on Rank-1 deficit at r_floor=6: det_r6 / det_r1 == 262144 / 8019 > 32 == 2^5
    # Since S_epi = 0.5 * log2(det), S_epi(r6) - S_epi(r1) = 0.5 * log2(det_r6 / det_r1) > 0.5 * 5 == 5/2 bits EXACT!
    ratio_r6_r1 = _q_div(det_r6, det_r1)
    _require(ratio_r6_r1 == Fraction(262144, 8019), "Exact ratio mismatch", code="EXACT_Q_RATIO")
    _require(ratio_r6_r1 > Fraction(32, 1), "Rank-1 deficit lower bound failed", code="EXACT_Q_DEFICIT")

    # Exact dead-zone above floor: isotropic rank-12 has (1 + 10/12)^12 = (11/6)^12 > 1024 == det_r10 > det_r6
    det_r12 = Fraction(11, 6) ** 12
    _require(det_r12 > det_r10 and det_r12 > det_r6, "Dead-zone monotonicity failed", code="EXACT_Q_DEADZONE")

    # Wrong-sign inversion: for any positive deficit d_r1 > 5/2 > 0 == d_r6, -d_r1^2 < -25/4 < 0 == -d_r6^2
    ws_r1_upper = -Fraction(25, 4)
    ws_r6_exact = Fraction(0, 1)
    _require(ws_r1_upper < ws_r6_exact, "Wrong-sign inversion failed", code="EXACT_Q_WRONG_SIGN")

    # Exact-Q r_floor=2 strict counterexample witness: d=3, p=(7/9, 1/9, 1/9), D=9
    # r_eff(p)^9 = 9^9 / 7^7 < 2^9 iff 9^9 < 2^9 * 7^7; det(I + 10 diag(p)) = 28519/729 > 36 = (1 + 10/2)^2
    _require((9 ** 9) < (2 ** 9) * (7 ** 7), "Exact r2 witness entropy bound failed", code="EXACT_Q_R2_ENT")
    det_r2_iso = (Fraction(1, 1) + eta * Fraction(1, 2)) ** 2
    det_r2_witness = (Fraction(1, 1) + eta * Fraction(7, 9)) * ((Fraction(1, 1) + eta * Fraction(1, 9)) ** 2)
    _require(det_r2_iso == Fraction(36, 1) and det_r2_witness == Fraction(28519, 729), "Exact r2 det mismatch", code="EXACT_Q_R2_DET")
    _require(det_r2_witness > det_r2_iso, "Exact r2 counterexample witness failed", code="EXACT_Q_R2_WITNESS")

    # Exact-Q r_floor=3 strict counterexample witness: d=4, p=(5/8, 1/8, 1/8, 1/8), D=8
    # r_eff(p)^8 = 8^8 / 5^5 < 3^8 iff 8^8 < 3^8 * 5^5; det(I + 10 diag(p)) = 21141/256 > 2197/27 = (1 + 10/3)^3
    _require((8 ** 8) < (3 ** 8) * (5 ** 5), "Exact r3 witness entropy bound failed", code="EXACT_Q_R3_ENT")
    det_r3_iso = (Fraction(1, 1) + eta * Fraction(1, 3)) ** 3
    det_r3_witness = (Fraction(1, 1) + eta * Fraction(5, 8)) * ((Fraction(1, 1) + eta * Fraction(1, 8)) ** 3)
    _require(det_r3_iso == Fraction(2197, 27) and det_r3_witness == Fraction(21141, 256), "Exact r3 det mismatch", code="EXACT_Q_R3_DET")
    _require(det_r3_witness > det_r3_iso, "Exact r3 counterexample witness failed", code="EXACT_Q_R3_WITNESS")

    # Exact-Q r_floor=4 equality non-concavity boundary witness (d=5, p=(1/2, 1/8, 1/8, 1/8, 1/8) has H = 2 bits => r_eff == 4)
    _require((8 ** 8) == (4 ** 8) * (4 ** 4), "Exact r4 witness integer entropy identity failed", code="EXACT_Q_R4_ENT")
    r4_ent_bits = Fraction(1, 2) * Fraction(1, 1) + Fraction(4, 1) * Fraction(1, 8) * Fraction(3, 1)
    _require(r4_ent_bits == Fraction(2, 1), "Exact r4 skewed entropy mismatch", code="EXACT_Q_R4_ENT")
    det_r4_iso = (Fraction(1, 1) + eta * Fraction(1, 4)) ** 4
    det_r4_skewed = (Fraction(1, 1) + eta * Fraction(1, 2)) * ((Fraction(1, 1) + eta * Fraction(1, 8)) ** 4)
    _require(det_r4_iso == Fraction(19208, 128) and det_r4_skewed == Fraction(19683, 128), "Exact r4 det mismatch", code="EXACT_Q_R4_DET")
    _require(det_r4_skewed > det_r4_iso, "Exact r4 non-concavity boundary witness failed", code="EXACT_Q_R4_WITNESS")

    # Exact-Q rational interval proof of phi''(t) > 0 on (0, 1], inflection root t* > 1, and unconditional r in {6,10} guarantees
    ln2_lo, ln2_hi = _q_ln_ratio_bounds(Fraction(1, 3), 10)
    ln3_2_lo, ln3_2_hi = _q_ln_ratio_bounds(Fraction(1, 5), 8)
    ln3_lo = ln2_lo + ln3_2_lo
    ln3_hi = ln2_hi + ln3_2_hi
    ln5_4_lo, ln5_4_hi = _q_ln_ratio_bounds(Fraction(1, 9), 7)
    ln5_lo = 2 * ln2_lo + ln5_4_lo
    ln5_hi = 2 * ln2_hi + ln5_4_hi
    ln7_5_lo, ln7_5_hi = _q_ln_ratio_bounds(Fraction(1, 6), 8)
    ln10_lo = ln2_lo + ln5_lo
    ln10_hi = ln2_hi + ln5_hi
    ln11_10_lo, ln11_10_hi = _q_ln_ratio_bounds(Fraction(1, 21), 6)
    ln11_hi = ln10_hi + ln11_10_hi
    ln6_lo = ln2_lo + ln3_lo
    ln6_hi = ln2_hi + ln3_hi
    ln8_3_lo = 3 * ln2_lo - ln3_hi
    ln8_3_hi = 3 * ln2_hi - ln3_lo
    ln20_7_lo = 2 * ln2_lo - ln7_5_hi
    ln9_2_hi = 2 * ln3_hi - ln2_lo

    # Exact-Q proof that phi''(t) > 0 everywhere on t in (0, 1] and inflection root t* lies in (1531/1000, 1532/1000) > 1:
    # For phi(t) = (e^t / (2 ln 2)) * ln(1 + 10 e^{-t}) with u = 10 e^{-t}, phi''(t) = (e^t / (2 ln 2)) * psi(u),
    # where psi(u) = ln(1+u) - u(1+2u)/(1+u)^2 and psi'(u) = u(u-1)/(1+u)^3 > 0 on (1, inf) (< 0 on (0, 1), psi(0)=0).
    # Since ln(3) > 1 => e < 3, every t in (0, 1] gives u = 10 e^{-t} > 10/3 > 3 > 1, so psi(u) > psi(10/3) > psi(3) > 0,
    # hence phi''(t) > psi(10/3)/(2 ln 2) > 1/14 > 0 on ALL of (0, 1].
    _require(ln3_lo > Fraction(1, 1), "Exact-Q ln(3) > 1 (e < 3) failed", code="EXACT_Q_PHI_E_BOUND")
    ln13_12_lo, _ln13_12_hi = _q_ln_ratio_bounds(Fraction(1, 25), 5)
    ln13_3_lo = 2 * ln2_lo + ln13_12_lo
    psi_10_3_lo = ln13_3_lo - Fraction(230, 169)
    psi_3_lo = 2 * ln2_lo - Fraction(21, 16)
    _require(psi_3_lo > Fraction(1, 15), "Exact-Q psi(3) > 1/15 failed", code="EXACT_Q_PHI_PP_POS")
    _require(psi_10_3_lo > Fraction(1, 10), "Exact-Q psi(10/3) > 1/10 failed", code="EXACT_Q_PHI_PP_POS")
    phi_pp_0_1_lb = _q_div(psi_10_3_lo, 2 * ln2_hi)
    _require(phi_pp_0_1_lb > Fraction(1, 14), "Exact-Q phi''(t) > 1/14 on (0, 1] failed", code="EXACT_Q_PHI_PP_POS")

    # Bracket unique root u* of psi(u) = 0 on (1, inf) inside (1081/500, 2163/1000) => r* in (10000/2163, 5000/1081), t* in (1531/1000, 1532/1000)
    u_star_lo = Fraction(1081, 500)
    _ln527_lo, ln527_500_hi = _q_ln_ratio_bounds(Fraction(27, 1027), 5)
    psi_u_lo_hi = (ln3_hi + ln527_500_hi) - _q_div(
        u_star_lo * (Fraction(1, 1) + 2 * u_star_lo),
        (Fraction(1, 1) + u_star_lo) ** 2,
    )
    _require(psi_u_lo_hi < Fraction(0, 1), "Exact-Q psi(1081/500) < 0 failed", code="EXACT_Q_PHI_ROOT")

    u_star_hi = Fraction(2163, 1000)
    ln3163_3000_lo, _ln3163_hi = _q_ln_ratio_bounds(Fraction(163, 6163), 5)
    psi_u_hi_lo = (ln3_lo + ln3163_3000_lo) - _q_div(
        u_star_hi * (Fraction(1, 1) + 2 * u_star_hi),
        (Fraction(1, 1) + u_star_hi) ** 2,
    )
    _require(psi_u_hi_lo > Fraction(0, 1), "Exact-Q psi(2163/1000) > 0 failed", code="EXACT_Q_PHI_ROOT")

    ln1081_1000_lo, _ln1081_hi = _q_ln_ratio_bounds(Fraction(81, 2081), 5)
    _ln2163_lo, ln2163_2000_hi = _q_ln_ratio_bounds(Fraction(163, 4163), 5)
    t_star_lo = ln10_lo - (ln2_hi + ln2163_2000_hi)
    t_star_hi = ln10_hi - (ln2_lo + ln1081_1000_lo)
    _require(t_star_lo > Fraction(1531, 1000) and t_star_hi < Fraction(1532, 1000), "Exact-Q t* bracket failed", code="EXACT_Q_PHI_ROOT")
    _require(t_star_lo > Fraction(1, 1), "Exact-Q t* > 1 failed", code="EXACT_Q_PHI_ROOT")
    r_star_lo = _q_div(Fraction(10, 1), u_star_hi)
    r_star_hi = _q_div(Fraction(10, 1), u_star_lo)
    _require(r_star_lo == Fraction(10000, 2163) and r_star_hi == Fraction(5000, 1081), "Exact-Q r* bracket mismatch", code="EXACT_Q_PHI_ROOT")

    # r_floor=10: h10(p) = -g10(p) = c1_10*p - c2_10*p*ln(p) - ln(1+10*p) >= 0 on all p in (0, 1];
    # Q10(p) = p(1+10p)^2 h10''(p) = 100p - c2_10(1+10p)^2 changes sign on (0, 1] (testing g10''(p), NOT phi''(t))
    c2_10_lo = 10 * ln2_lo - Fraction(5, 1)
    c2_10_hi = 10 * ln2_hi - Fraction(5, 1)
    c1_10_lo = 10 * ln2_lo - c2_10_hi * ln10_hi
    c1_10_hi = 10 * ln2_hi - c2_10_lo * ln10_lo
    q10_01_lo = Fraction(30, 1) - 40 * ln2_hi
    q10_720_hi = Fraction(35, 1) - Fraction(81, 4) * c2_10_lo
    q10_1_hi = Fraction(100, 1) - 121 * c2_10_lo
    h10_1_lo = c1_10_lo - ln11_hi
    h10_720_lo = Fraction(7, 20) * c1_10_lo + Fraction(7, 20) * c2_10_lo * ln20_7_lo - ln9_2_hi
    _require(c2_10_lo > Fraction(19, 10), "Exact-Q r10 c2 > 0 failed", code="EXACT_Q_R10_C2")
    _require(q10_01_lo > Fraction(0, 1), "Exact-Q r10 Q(1/10) > 0 failed", code="EXACT_Q_R10_INFLECT")
    _require(q10_720_hi < Fraction(0, 1) and q10_1_hi < Fraction(0, 1), "Exact-Q r10 Q(7/20,1) < 0 failed", code="EXACT_Q_R10_INFLECT")
    _require(h10_1_lo > Fraction(1, 12) and h10_720_lo > Fraction(0, 1), "Exact-Q r10 boundary positivity failed", code="EXACT_Q_R10_MARGIN")

    # r_floor=6: two-branch exact-Q analytical proof (Branch A: all p_i <= 7/20; Branch B: max p_i > 7/20), testing g6''(p)
    c2_6_lo = 6 * ln8_3_lo - Fraction(15, 4)
    c2_6_hi = 6 * ln8_3_hi - Fraction(15, 4)
    c1_6_lo = 6 * ln8_3_lo - c2_6_hi * ln6_hi
    q6_16_lo = Fraction(50, 3) - Fraction(64, 9) * c2_6_hi
    q6_720_hi = Fraction(35, 1) - Fraction(81, 4) * c2_6_lo
    h6_720_lo = Fraction(7, 20) * c1_6_lo + Fraction(7, 20) * c2_6_lo * ln20_7_lo - ln9_2_hi
    k6_hi = c1_10_hi + c2_10_hi * ln6_hi - 6 * ln8_3_lo
    caseb_720_hi = k6_hi - h10_720_lo
    caseb_1_hi = k6_hi - h10_1_lo
    _require(c2_6_lo > Fraction(21, 10), "Exact-Q r6 c2 > 0 failed", code="EXACT_Q_R6_C2")
    _require(q6_16_lo > Fraction(0, 1) and q6_720_hi < Fraction(0, 1), "Exact-Q r6 inflection failed", code="EXACT_Q_R6_INFLECT")
    _require(h6_720_lo > Fraction(0, 1), "Exact-Q r6 Branch A cutoff failed", code="EXACT_Q_R6_BRANCH_A")
    _require(caseb_720_hi < Fraction(-1, 70) and caseb_1_hi < Fraction(-1, 70), "Exact-Q r6 Branch B failed", code="EXACT_Q_R6_BRANCH_B")

    # Explicit exact-Q constrained 2-level spectral sweep for r_floor=6 (k in 1..5, d in {7,8,9,10,12,16}, D in {12,24,30,36})
    sweep_checked = 0
    sweep_feasible = 0
    sweep_ce = 0
    for denom in (12, 24, 30, 36):
        d_pow_d = _q_int_pow(denom, denom)
        r6_pow_d = _q_int_pow(6, denom)
        for dim in (7, 8, 9, 10, 12, 16):
            if denom < dim:
                continue
            for k in (1, 2, 3, 4, 5):
                if k >= dim:
                    continue
                m = dim - k
                max_a2 = denom // dim
                for a2 in range(1, max_a2 + 1):
                    rem = denom - m * a2
                    if rem <= 0 or (rem % k) != 0:
                        continue
                    a1 = rem // k
                    if a1 <= a2:
                        continue
                    sweep_checked = sweep_checked + 1
                    rhs = r6_pow_d * _q_int_pow(a1, k * a1) * _q_int_pow(a2, m * a2)
                    if d_pow_d <= rhs:
                        sweep_feasible = sweep_feasible + 1
                        f1 = Fraction(1, 1) + eta * Fraction(a1, denom)
                        f2 = Fraction(1, 1) + eta * Fraction(a2, denom)
                        det_p = Fraction(1, 1)
                        for _ in range(k):
                            det_p = det_p * f1
                        for _ in range(m):
                            det_p = det_p * f2
                        if det_p > det_r6:
                            sweep_ce = sweep_ce + 1
    _require(sweep_checked > 0 and sweep_feasible > 0 and sweep_ce == 0, "Exact-Q r6 sweep found counterexample", code="EXACT_Q_R6_SWEEP")

    return {
        "passed": True,
        "det_r1_exact": str(det_r1),
        "det_r6_exact": str(det_r6),
        "det_r10_exact": str(det_r10),
        "h_min_r10_bits_exact": "5/1",
        "det_ratio_r6_over_r1": str(ratio_r6_r1),
        "rank1_deficit_strictly_gt_bits": "5/2",
        "r2_witness_spectrum": "d=3, p=(7/9, 1/9, 1/9)",
        "r2_iso_det_exact": str(det_r2_iso),
        "r2_witness_det_exact": str(det_r2_witness),
        "r3_witness_spectrum": "d=4, p=(5/8, 1/8, 1/8, 1/8)",
        "r3_iso_det_exact": str(det_r3_iso),
        "r3_witness_det_exact": str(det_r3_witness),
        "r4_witness_spectrum": "d=5, p=(1/2, 1/8, 1/8, 1/8, 1/8)",
        "r4_exact_boundary_r_eff": "4",
        "r4_iso_det_exact": str(det_r4_iso),
        "r4_skewed_boundary_det_exact": str(det_r4_skewed),
        "phi_pp_positive_on_0_1_proved": True,
        "phi_pp_0_1_lb": "1/14",
        "phi_pp_psi_10_3_lb": "1/10",
        "phi_pp_inflection_t_bracket": "1531/1000 < t* < 1532/1000",
        "phi_pp_inflection_r_bracket": "10000/2163 < r* < 5000/1081",
        "g_r_second_deriv_inflection_verified": True,
        "r6_analytical_proved": True,
        "r6_branch_cutoff_q": "7/20",
        "r6_case_b_margin_ub": "-1/70",
        "r6_sweep_checked": sweep_checked,
        "r6_sweep_feasible": sweep_feasible,
        "r6_sweep_counterexamples": sweep_ce,
        "r10_analytical_proved": True,
        "r10_h1_margin_lb": "1/12",
        "counterexample_floors_exact_q": [2, 3],
        "equality_boundary_floors_exact_q": [4],
    }


def prove_hinged_bifurcation_supercritical_exact_q(
    lam_anna_p0: Fraction,
    lam_hinge_p0: Fraction,
    lam_anna_t1: Fraction,
    lam_hinge_t1: Fraction,
    lam_anna_t2: Fraction,
    lam_hinge_t2: Fraction,
) -> dict[str, Any]:
    """Exact-Q proof: all 3 preregistered tasks satisfy supercritical Rank-1 escape 2*lam_hinge*Delta_0*eta/lam_anna > 14/5 > 4 ln 2."""
    eta = Fraction(10, 1)
    delta0_lb = Fraction(5, 2)  # Proven exact in prove_hinged_spectral_floor_exact_q
    _, ln2_hi = _q_ln_ratio_bounds(Fraction(1, 3), 10)
    four_ln2_exact_ub = Fraction(4, 1) * ln2_hi
    four_ln2_ub = Fraction(14, 5)  # 4 * ln(2) = 2.772588... < 2.8 = 14/5
    _require(four_ln2_exact_ub < four_ln2_ub, "Exact-Q 4*ln(2) < 14/5 bound failed", code="EXACT_Q_BIF_LN2")
    lhs_p0 = _q_div(Fraction(2, 1) * lam_hinge_p0 * delta0_lb * eta, lam_anna_p0)
    lhs_t1 = _q_div(Fraction(2, 1) * lam_hinge_t1 * delta0_lb * eta, lam_anna_t1)
    lhs_t2 = _q_div(Fraction(2, 1) * lam_hinge_t2 * delta0_lb * eta, lam_anna_t2)
    _require(lhs_p0 > four_ln2_ub, "Probe 0 not supercritical", code="EXACT_Q_BIF_P0")
    _require(lhs_t1 > four_ln2_ub, "Task 1 not supercritical", code="EXACT_Q_BIF_T1")
    _require(lhs_t2 > four_ln2_ub, "Task 2 not supercritical", code="EXACT_Q_BIF_T2")
    return {
        "passed": True,
        "four_ln2_lt_14_5_proved": True,
        "supercritical_rhs_ub": str(four_ln2_ub),
        "probe0_lhs_lb": str(lhs_p0),
        "task1_lhs_lb": str(lhs_t1),
        "task2_lhs_lb": str(lhs_t2),
    }


def prove_topk_schedule_bounds_exact_q(
    ks_t1: list[int],
    ks_t2: list[int],
    batch_size_t1: int,
    batch_size_t2: int,
    expected_len_t1: int,
    expected_len_t2: int,
) -> dict[str, Any]:
    """Exact-Q verification of strictly decreasing ANNA k-NN schedules within [1, batch_size - 1]."""
    _require(
        expected_len_t1 >= 1 and expected_len_t2 >= 1 and len(ks_t1) == expected_len_t1 and len(ks_t2) == expected_len_t2,
        "Unexpected k-NN schedule lengths",
        code="EXACT_Q_KS_LEN",
    )
    for sched, bs in ((ks_t1, batch_size_t1), (ks_t2, batch_size_t2)):
        for i in range(len(sched)):
            k = Fraction(sched[i], 1)
            _require(k >= Fraction(1, 1) and k < Fraction(bs, 1), "k out of bounds", code="EXACT_Q_KS_BND")
            if i > 0:
                _require(k < Fraction(sched[i - 1], 1), "k not strictly decreasing", code="EXACT_Q_KS_MONO")
    return {"passed": True, "task1_ks": list(ks_t1), "task2_ks": list(ks_t2)}


def _exact_q_coeff_from_prereg(
    q_sec: dict[str, Any],
    f_sec: dict[str, Any],
    key: str,
    ctx: str,
) -> Fraction:
    f_val = _req_num(_get_key(f_sec, key, ctx), f"{ctx}.{key}")
    q_val = _req_fraction(_get_key(q_sec, key, f"{ctx}_Q"), f"{ctx}_Q.{key}")
    _require(float(q_val) == f_val, f"Exact-Q/float mismatch for {ctx}.{key}", code="EXACT_Q_PREREG_MISMATCH")
    return q_val


def run_all_exact_q_proofs(prereg: dict[str, Any], prereg_raw: bytes | None = None) -> dict[str, Any]:
    _require(prereg_raw is not None, "Raw PREREG bytes required for exact-Q proofs", code="PREREG_RAW_REQUIRED")
    p0 = _req_dict(_get_key(prereg, "probe0_rank1_collapse", "prereg"), "probe0")
    t1 = _req_dict(_get_key(prereg, "task1_grokking", "prereg"), "task1")
    t2 = _req_dict(_get_key(prereg, "task2_manifold_ae", "prereg"), "task2")
    ks_t1 = [_req_int(x, "task1.anna_ks[]") for x in _req_list(_get_key(t1, "anna_ks", "task1"), "task1.anna_ks")]
    ks_t2 = [_req_int(x, "task2.anna_ks[]") for x in _req_list(_get_key(t2, "anna_ks", "task2"), "task2.anna_ks")]
    bs_t1 = _req_int(_get_key(t1, "batch_size", "task1"), "task1.batch_size")
    bs_t2 = _req_int(_get_key(t2, "batch_size", "task2"), "task2.batch_size")
    len_t1 = _req_int(_get_key(t1, "n_layers", "task1"), "task1.n_layers")
    len_t2 = len(_req_list(_get_key(t2, "encoder_dims", "task2"), "task2.encoder_dims"))

    q_prereg = _req_dict(parse_json_bytes_exact_q(prereg_raw, PREREG_FILENAME), "PREREG_Q")
    q_ops = _req_dict(_get_key(q_prereg, "operators", "PREREG_Q"), "q_ops")
    _require(
        _req_fraction(_get_key(q_ops, "epijepa_eta", "q_ops"), "q_ops.eta") == Fraction(10, 1)
        and _req_fraction(_get_key(q_ops, "r_floor_primary", "q_ops"), "q_ops.r_floor_primary") == Fraction(6, 1)
        and _req_fraction(_get_key(q_ops, "r_floor_mod", "q_ops"), "q_ops.r_floor_mod") == Fraction(10, 1)
        and _req_fraction(_get_key(q_ops, "h_min_mod_bits", "q_ops"), "q_ops.h_min_mod_bits") == Fraction(5, 1),
        "Exact-Q operator anchor mismatch against PREREG",
        code="EXACT_Q_PREREG_MISMATCH",
    )
    q_p0 = _req_dict(_get_key(q_prereg, "probe0_rank1_collapse", "PREREG_Q"), "q_p0")
    q_t1 = _req_dict(_get_key(q_prereg, "task1_grokking", "PREREG_Q"), "q_t1")
    q_t2 = _req_dict(_get_key(q_prereg, "task2_manifold_ae", "PREREG_Q"), "q_t2")

    la_p0 = _exact_q_coeff_from_prereg(q_p0, p0, "lam_anna", "p0")
    lh_p0 = _exact_q_coeff_from_prereg(q_p0, p0, "lam_hinge", "p0")
    la_t1 = _exact_q_coeff_from_prereg(q_t1, t1, "lam_anna", "t1")
    lh_t1 = _exact_q_coeff_from_prereg(q_t1, t1, "lam_hinge", "t1")
    la_t2 = _exact_q_coeff_from_prereg(q_t2, t2, "lam_anna", "t2")
    lh_t2 = _exact_q_coeff_from_prereg(q_t2, t2, "lam_hinge", "t2")

    res = {
        "chordal_dirichlet": prove_anna_chordal_dirichlet_exact_q(),
        "rank1_antipodal_collapse": prove_anna_rank1_antipodal_collapse_exact_q(),
        "hinged_spectral_floor": prove_hinged_spectral_floor_exact_q(),
        "hinged_bifurcation_supercritical": prove_hinged_bifurcation_supercritical_exact_q(
            la_p0, lh_p0, la_t1, lh_t1, la_t2, lh_t2
        ),
        "topk_schedule_bounds": prove_topk_schedule_bounds_exact_q(ks_t1, ks_t2, bs_t1, bs_t2, len_t1, len_t2),
    }
    res["all_passed"] = all(bool(v["passed"]) for v in res.values() if isinstance(v, dict))
    return res


# ---------------------------------------------------------------------------
# Full AST & Recursive No-Follow Directory Hygiene Verification
# ---------------------------------------------------------------------------

def _collect_target_names(target: ast.AST, out: list[str]) -> None:
    if isinstance(target, ast.Name):
        out.append(target.id)
    elif isinstance(target, (ast.Tuple, ast.List)):
        for elt in target.elts:
            _collect_target_names(elt, out)
    elif isinstance(target, ast.Starred):
        _collect_target_names(target.value, out)


def _collect_pattern_names(pat: ast.AST, out: list[str]) -> None:
    if isinstance(pat, ast.MatchAs):
        if pat.name is not None:
            out.append(pat.name)
        if pat.pattern is not None:
            _collect_pattern_names(pat.pattern, out)
    elif isinstance(pat, ast.MatchStar):
        if pat.name is not None:
            out.append(pat.name)
    elif isinstance(pat, ast.MatchMapping):
        for p in pat.patterns:
            _collect_pattern_names(p, out)
        if pat.rest is not None:
            out.append(pat.rest)
    elif isinstance(pat, ast.MatchSequence):
        for p in pat.patterns:
            _collect_pattern_names(p, out)
    elif isinstance(pat, ast.MatchOr):
        for p in pat.patterns:
            _collect_pattern_names(p, out)
    elif isinstance(pat, ast.MatchClass):
        for p in pat.patterns:
            _collect_pattern_names(p, out)
        for p in pat.kwd_patterns:
            _collect_pattern_names(p, out)


def _collect_expr_walrus_names(expr: ast.AST | None, out: list[str]) -> None:
    if expr is None:
        return
    stack: list[ast.AST] = [expr]
    while stack:
        cur = stack.pop()
        if isinstance(cur, ast.Lambda):
            # Default expressions evaluate in the enclosing scope when the lambda is created.
            for d_expr in cur.args.defaults:
                stack.append(d_expr)
            for kd_expr in cur.args.kw_defaults:
                if kd_expr is not None:
                    stack.append(kd_expr)
            continue
        if isinstance(cur, ast.NamedExpr) and isinstance(cur.target, ast.Name):
            out.append(cur.target.id)
        for ch in ast.iter_child_nodes(cur):
            stack.append(ch)


def _collect_block_dup_defs(
    stmts: list[ast.stmt],
    dup_names: list[str],
    initial_vars: set[str] | None = None,
    outer_defs: set[str] | None = None,
    outer_vars: set[str] | None = None,
) -> None:
    defs: set[str] = set()
    vars_bound: set[str] = set(initial_vars) if initial_vars else set()
    ann_bound: set[str] = set()
    ext_defs = outer_defs if outer_defs is not None else set()
    ext_vars = outer_vars if outer_vars is not None else set()

    for node in stmts:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            dec_walrus: list[str] = []
            for dec in node.decorator_list:
                _collect_expr_walrus_names(dec, dec_walrus)
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for d_expr in node.args.defaults:
                    _collect_expr_walrus_names(d_expr, dec_walrus)
                for kd_expr in node.args.kw_defaults:
                    _collect_expr_walrus_names(kd_expr, dec_walrus)
            else:
                for base_expr in node.bases:
                    _collect_expr_walrus_names(base_expr, dec_walrus)
                for kw in node.keywords:
                    _collect_expr_walrus_names(kw.value, dec_walrus)
            for wname in dec_walrus:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            if node.name in defs or node.name in vars_bound or node.name in ext_defs or node.name in ext_vars:
                dup_names.append(node.name)
            defs.add(node.name)
            param_names: set[str] = set()
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                args = node.args
                for arg in list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs):
                    param_names.add(arg.arg)
                if args.vararg is not None:
                    param_names.add(args.vararg.arg)
                if args.kwarg is not None:
                    param_names.add(args.kwarg.arg)
            _collect_block_dup_defs(node.body, dup_names, initial_vars=param_names)
        elif type(node).__name__ == "TypeAlias":
            ta_expr = node.name if isinstance(node, ast.TypeAlias) else None
            ta_name = ta_expr.id if isinstance(ta_expr, ast.Name) else ""
            if ta_name:
                if ta_name in defs or ta_name in vars_bound or ta_name in ext_defs or ta_name in ext_vars:
                    dup_names.append(ta_name)
                defs.add(ta_name)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                bound = alias.asname if alias.asname is not None else alias.name.split(".")[0]
                if bound in defs or bound in vars_bound or bound in ext_defs or bound in ext_vars:
                    dup_names.append(bound)
                defs.add(bound)
        elif isinstance(node, ast.Assign):
            walrus_names: list[str] = []
            _collect_expr_walrus_names(node.value, walrus_names)
            for tgt in node.targets:
                _collect_expr_walrus_names(tgt, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            t_names: list[str] = []
            for tgt in node.targets:
                _collect_target_names(tgt, t_names)
            for tname in t_names:
                if tname in defs or tname in ext_defs:
                    dup_names.append(tname)
                vars_bound.add(tname)
        elif isinstance(node, ast.AugAssign):
            walrus_names = []
            _collect_expr_walrus_names(node.value, walrus_names)
            _collect_expr_walrus_names(node.target, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            t_names = []
            _collect_target_names(node.target, t_names)
            for tname in t_names:
                if tname in defs or tname in ext_defs:
                    dup_names.append(tname)
                vars_bound.add(tname)
        elif isinstance(node, ast.AnnAssign):
            walrus_names = []
            _collect_expr_walrus_names(node.annotation, walrus_names)
            _collect_expr_walrus_names(node.value, walrus_names)
            _collect_expr_walrus_names(node.target, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            t_names = []
            _collect_target_names(node.target, t_names)
            for tname in t_names:
                if tname in defs or tname in ext_defs or tname in ann_bound:
                    dup_names.append(tname)
                vars_bound.add(tname)
                ann_bound.add(tname)
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            for gname in node.names:
                if gname in defs or gname in vars_bound or gname in ext_defs or gname in ext_vars:
                    dup_names.append(gname)
                vars_bound.add(gname)
        elif isinstance(node, ast.Raise):
            walrus_names = []
            _collect_expr_walrus_names(node.exc, walrus_names)
            _collect_expr_walrus_names(node.cause, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
        elif isinstance(node, ast.Assert):
            walrus_names = []
            _collect_expr_walrus_names(node.test, walrus_names)
            _collect_expr_walrus_names(node.msg, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
        elif isinstance(node, ast.Delete):
            walrus_names = []
            for tgt in node.targets:
                _collect_expr_walrus_names(tgt, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
        elif isinstance(node, ast.Expr):
            walrus_names = []
            _collect_expr_walrus_names(node.value, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
        elif isinstance(node, ast.Return):
            walrus_names = []
            _collect_expr_walrus_names(node.value, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
        elif isinstance(node, ast.If):
            walrus_names = []
            _collect_expr_walrus_names(node.test, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            sub_defs = ext_defs | defs
            sub_vars = ext_vars | vars_bound
            _collect_block_dup_defs(node.body, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
            _collect_block_dup_defs(node.orelse, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            walrus_names = []
            _collect_expr_walrus_names(node.iter, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            t_names = []
            _collect_target_names(node.target, t_names)
            for tname in t_names:
                if tname in defs or tname in ext_defs:
                    dup_names.append(tname)
                vars_bound.add(tname)
            sub_defs = ext_defs | defs
            sub_vars = ext_vars | vars_bound
            _collect_block_dup_defs(node.body, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
            _collect_block_dup_defs(node.orelse, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
        elif isinstance(node, ast.While):
            walrus_names = []
            _collect_expr_walrus_names(node.test, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            sub_defs = ext_defs | defs
            sub_vars = ext_vars | vars_bound
            _collect_block_dup_defs(node.body, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
            _collect_block_dup_defs(node.orelse, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                walrus_names = []
                _collect_expr_walrus_names(item.context_expr, walrus_names)
                for wname in walrus_names:
                    if wname in defs or wname in ext_defs:
                        dup_names.append(wname)
                    vars_bound.add(wname)
                if item.optional_vars is not None:
                    t_names = []
                    _collect_target_names(item.optional_vars, t_names)
                    for tname in t_names:
                        if tname in defs or tname in ext_defs:
                            dup_names.append(tname)
                        vars_bound.add(tname)
            sub_defs = ext_defs | defs
            sub_vars = ext_vars | vars_bound
            _collect_block_dup_defs(node.body, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
        elif isinstance(node, (ast.Try, ast.TryStar)):
            sub_defs = ext_defs | defs
            sub_vars = ext_vars | vars_bound
            _collect_block_dup_defs(node.body, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
            for h in node.handlers:
                h_vars = set(sub_vars)
                if h.name is not None:
                    if h.name in sub_defs:
                        dup_names.append(h.name)
                    h_vars.add(h.name)
                _collect_block_dup_defs(h.body, dup_names, outer_defs=sub_defs, outer_vars=h_vars)
            _collect_block_dup_defs(node.orelse, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
            _collect_block_dup_defs(node.finalbody, dup_names, outer_defs=sub_defs, outer_vars=sub_vars)
        elif isinstance(node, ast.Match):
            walrus_names = []
            _collect_expr_walrus_names(node.subject, walrus_names)
            for wname in walrus_names:
                if wname in defs or wname in ext_defs:
                    dup_names.append(wname)
                vars_bound.add(wname)
            sub_defs = ext_defs | defs
            sub_vars = ext_vars | vars_bound
            for c in node.cases:
                p_names: list[str] = []
                _collect_pattern_names(c.pattern, p_names)
                c_vars = set(sub_vars)
                for pname in p_names:
                    if pname in sub_defs:
                        dup_names.append(pname)
                    c_vars.add(pname)
                g_walrus: list[str] = []
                _collect_expr_walrus_names(c.guard, g_walrus)
                for wname in g_walrus:
                    if wname in sub_defs:
                        dup_names.append(wname)
                    c_vars.add(wname)
                _collect_block_dup_defs(c.body, dup_names, outer_defs=sub_defs, outer_vars=c_vars)


def scan_python_ast_and_hygiene(script_path: Path) -> dict[str, Any]:
    raw = _read_regular_bytes_nofollow(script_path, max_bytes=4 * 1024 * 1024)
    _require(b"\r" not in raw, f"CR byte found in {script_path.name}", code="CRLF_FORBIDDEN")
    for needle in FORBIDDEN_HOME_NEEDLES:
        _require(needle not in raw, f"Home path leak found in {script_path.name}", code="HOME_PATH_LEAK")
    src = raw.decode("utf-8")
    tree = ast.parse(src, filename=script_path.name)

    assert_count = 0
    forbidden_calls: list[str] = []
    forbidden_imports: list[str] = []
    forbidden_attrs: list[str] = []
    exact_q_violations: list[str] = []
    dup_defs: list[str] = []
    _collect_block_dup_defs(tree.body, dup_defs)

    spawn_exec_names = {
        "posix_spawn", "posix_spawnp", "fork", "forkpty", "vfork",
        "spawnl", "spawnle", "spawnlp", "spawnlpe", "spawnv", "spawnve", "spawnvp", "spawnvpe",
        "execl", "execle", "execlp", "execlpe", "execv", "execve", "execvp", "execvpe",
        "_execvpe", "_spawnvef",
    }
    subproc_exec_names = {
        "Popen", "run", "call", "check_call", "check_output", "getoutput", "getstatusoutput",
    }
    introspect_exec_attrs = {
        "__loader__", "__spec__", "__code__", "__closure__", "cell_contents",
        "gi_frame", "gi_code", "cr_frame", "ag_frame",
        "f_globals", "f_locals", "f_builtins", "f_back", "tb_frame",
        "__func__", "__self__", "__wrapped__", "co_consts",
        "load_module", "exec_module",
    }
    debug_hook_call_names = {
        "breakpoint", "set_trace", "post_mortem", "pm",
        "breakpointhook", "settrace", "setprofile", "addaudithook",
    }
    debug_hook_mod_names = {"pdb", "bdb"}
    dunder_introspect_attrs = {
        "__class__", "__base__", "__bases__", "__mro__", "__dict__",
        "__subclasses__", "__globals__", "__builtins__", "__getattribute__", "__reduce__", "__new__",
    } | introspect_exec_attrs
    bad_file_write_names = {
        "write_text", "read_text", "write_bytes", "read_bytes",
        "rename", "chmod", "symlink_to", "hardlink_to", "touch",
    }
    bad_disallowed_mod_names = {
        "pickle", "marshal", "importlib", "operator", "builtins", "sys", "subprocess", "io",
        "runpy", "socket", "shutil", "multiprocessing", "concurrent",
        "pty", "webbrowser", "urllib", "http", "pathlib",
    } | debug_hook_mod_names
    bad_disallowed_exec_names = {
        "run_path", "run_module", "rmtree", "Process",
        "urlopen", "urlretrieve", "InteractiveConsole", "InteractiveInterpreter", "compile_command", "interact",
    }
    bad_call_names = (
        {
            "eval", "exec", "compile", "__import__", "getattr", "setattr", "delattr",
            "globals", "locals", "vars", "builtins", "system", "popen", "open",
            "cdll", "pydll", "windll", "oledll", "PyDLL", "WinDLL", "OleDLL",
            "LibraryLoader", "LoadLibrary", "CFUNCTYPE", "WINFUNCTYPE",
            "string_at", "wstring_at", "memmove", "memset", "cast", "addressof", "get_errno",
        }
        | spawn_exec_names
        | subproc_exec_names
        | {"load_module", "exec_module"}
        | debug_hook_call_names
        | bad_file_write_names
        | bad_disallowed_exec_names
    )
    bad_bare_names = (
        {
            "__builtins__", "__import__", "builtins", "subprocess", "CDLL", "sys", "io", "open",
            "eval", "exec", "compile", "getattr", "setattr", "delattr", "globals", "locals", "vars",
        }
        | spawn_exec_names
        | subproc_exec_names
        | introspect_exec_attrs
        | (bad_disallowed_mod_names - {"io", "sys", "builtins", "subprocess"})
        | debug_hook_mod_names
        | (debug_hook_call_names - {"pm"})
        | bad_file_write_names
        | bad_disallowed_exec_names
    )
    bad_mod_names = bad_disallowed_mod_names | {"code"}
    bad_global_attrs = (
        dunder_introspect_attrs
        | spawn_exec_names
        | subproc_exec_names
        | bad_disallowed_mod_names
        | debug_hook_call_names
        | bad_file_write_names
        | bad_disallowed_exec_names
        | {
            "__import__", "modules", "attrgetter", "system", "popen", "sys", "io",
            "getattr", "setattr", "delattr", "exec", "compile", "globals", "locals", "vars",
            "cdll", "pydll", "windll", "oledll", "PyDLL", "WinDLL", "OleDLL",
            "LibraryLoader", "LoadLibrary", "CFUNCTYPE", "WINFUNCTYPE", "pythonapi",
            "string_at", "wstring_at", "memmove", "memset", "cast", "addressof", "get_errno",
        }
    )

    # Structural global import allowlist (S230-R6-M2): ONLY the exact stdlib/torch imports used by this script.
    allowed_top_modules = {
        "__future__", "argparse", "ast", "ctypes", "fractions", "gc",
        "hashlib", "json", "math", "os", "pathlib", "stat",
        "tempfile", "threading", "time", "torch", "typing",
    }
    allowed_direct_imports = {
        ("argparse", None),
        ("ast", None),
        ("ctypes", None),
        ("gc", None),
        ("hashlib", None),
        ("json", None),
        ("math", None),
        ("os", None),
        ("stat", None),
        ("tempfile", None),
        ("threading", None),
        ("time", None),
        ("torch", None),
        ("torch.nn", "nn"),
        ("torch.nn.functional", "F"),
    }
    allowed_from_imports = {
        ("__future__", "annotations", None),
        ("fractions", "Fraction", None),
        ("pathlib", "Path", None),
        ("typing", "Any", None),
    }

    # Explicitly scoped global helpers for OS file/dir ops, Path(), tempfile, and ctypes NVML.
    scoped_os_ops = {
        "open": (["_open_dir_nofollow"], ["_read_regular_bytes_nofollow"], ["_write_bytes_atomic_nofollow"]),
        "replace": (["_write_bytes_atomic_nofollow"],),
        "unlink": (["_write_bytes_atomic_nofollow"], ["run_r5_closure_probes"]),
        "mkdir": (["run_r5_closure_probes"],),
        "rmdir": (["run_r5_closure_probes"],),
        "write": (["_write_bytes_atomic_nofollow"], ["_execute_gpu_suite"]),
    }
    allowed_os_attrs = {
        "O_CLOEXEC", "O_CREAT", "O_DIRECTORY", "O_EXCL", "O_NOFOLLOW", "O_RDONLY", "O_WRONLY",
        "close", "fstat", "fsync", "getpid", "read", "walk",
    } | set(scoped_os_ops)
    allowed_path_fns = (["_script_path"], ["scan_track_text_hygiene"], ["run_r5_closure_probes"])
    allowed_tempfile_fns = (["run_r5_closure_probes"],)
    allowed_ctypes_attrs = {"CDLL", "POINTER", "byref", "c_int", "c_uint", "c_ulonglong", "c_void_p"}
    allowed_torch_attrs = {
        "Generator", "arange", "bmm", "bool", "cat", "cdist", "cos", "cuda", "device",
        "empty", "exp", "eye", "float64", "gather", "linalg", "manual_seed", "no_grad",
        "ones", "optim", "rand", "randint", "randn", "randperm", "sin", "sqrt", "stack", "where",
    }
    stdlib_attr_only_mods = {
        "argparse", "ast", "ctypes", "gc", "hashlib", "json", "math", "os", "stat", "tempfile", "threading", "time",
    }

    fraction_aliased = False

    def _visit_ast(
        node: ast.AST,
        cls_stack: list[str],
        fn_stack: list[str],
        parent: ast.AST | None,
        in_fn_annotation: bool = False,
    ) -> None:
        nonlocal assert_count, fraction_aliased
        in_exact_q = (len(cls_stack) == 0 and len(fn_stack) > 0 and fn_stack[0] in EXACT_Q_FUNC_NAMES)
        if isinstance(node, ast.Assert):
            assert_count += 1
        elif isinstance(node, ast.Call):
            if in_fn_annotation:
                forbidden_calls.append("annotation_call")
            elif isinstance(node.func, ast.Name):
                if node.func.id in bad_call_names or node.func.id == "CDLL":
                    forbidden_calls.append(node.func.id)
                elif node.func.id in scoped_os_ops:
                    forbidden_calls.append(node.func.id)
                elif node.func.id == "Path" and not in_exact_q:
                    if not (len(cls_stack) == 0 and fn_stack in allowed_path_fns):
                        forbidden_calls.append("Path")
            elif isinstance(node.func, ast.Attribute):
                attr = node.func.attr
                val = node.func.value
                if attr in (bad_call_names - {"eval", "open"}):
                    forbidden_calls.append(attr)
                elif attr in scoped_os_ops:
                    is_valid_os_op = (
                        len(cls_stack) == 0
                        and fn_stack in scoped_os_ops[attr]
                        and isinstance(val, ast.Name)
                        and val.id == "os"
                        and not isinstance(parent, ast.Attribute)
                    )
                    if not is_valid_os_op:
                        forbidden_calls.append(attr)
                elif isinstance(val, ast.Name) and val.id == "os":
                    if attr not in allowed_os_attrs:
                        forbidden_calls.append(f"os.{attr}")
                elif isinstance(val, ast.Name) and val.id == "torch":
                    if attr not in allowed_torch_attrs:
                        forbidden_calls.append(f"torch.{attr}")
                elif isinstance(val, ast.Name) and val.id == "tempfile":
                    if not in_exact_q:
                        is_valid_tmp = (
                            attr == "TemporaryDirectory"
                            and len(cls_stack) == 0
                            and fn_stack in allowed_tempfile_fns
                            and not isinstance(parent, ast.Attribute)
                        )
                        if not is_valid_tmp:
                            forbidden_calls.append(f"tempfile.{attr}")
                elif attr == "CDLL":
                    is_valid_nvml_cdll = (
                        cls_stack == ["NvmlEnergyMonitor"]
                        and fn_stack == ["__enter__"]
                        and isinstance(val, ast.Name)
                        and val.id == "ctypes"
                        and len(node.args) == 1
                        and len(node.keywords) == 0
                        and isinstance(node.args[0], ast.Constant)
                        and node.args[0].value in ("libnvidia-ml.so.1", "/usr/lib/libnvidia-ml.so.1")
                        and not isinstance(parent, ast.Attribute)
                    )
                    if not is_valid_nvml_cdll:
                        forbidden_calls.append("CDLL")
                elif attr == "eval":
                    # Only nn.Module zero-arg model.eval() is legitimate; block builtins.eval(...) and all other .eval(...)
                    is_model_eval = (
                        isinstance(val, ast.Name)
                        and val.id == "model"
                        and len(node.args) == 0
                        and len(node.keywords) == 0
                    )
                    if not is_model_eval:
                        forbidden_calls.append(attr)
                elif attr == "Path" and not in_exact_q:
                    forbidden_calls.append("Path")
        elif isinstance(node, ast.Name):
            if node.id in bad_bare_names or node.id in scoped_os_ops:
                forbidden_calls.append(node.id)
            elif node.id == "Path" and not in_exact_q:
                is_valid_path_name = (
                    isinstance(node.ctx, ast.Load)
                    and (
                        in_fn_annotation
                        or (
                            isinstance(parent, ast.Call)
                            and parent.func is node
                            and len(cls_stack) == 0
                            and fn_stack in allowed_path_fns
                        )
                    )
                )
                if not is_valid_path_name:
                    forbidden_calls.append("Path")
            elif node.id in stdlib_attr_only_mods and not in_exact_q:
                if not (isinstance(node.ctx, ast.Load) and isinstance(parent, ast.Attribute) and parent.value is node):
                    forbidden_calls.append(node.id)
        elif isinstance(node, ast.Attribute):
            if node.attr in bad_global_attrs:
                forbidden_attrs.append(node.attr)
            if node.attr in scoped_os_ops:
                is_valid_os_op_attr = (
                    len(cls_stack) == 0
                    and fn_stack in scoped_os_ops[node.attr]
                    and isinstance(node.value, ast.Name)
                    and node.value.id == "os"
                    and isinstance(parent, ast.Call)
                    and parent.func is node
                )
                if not is_valid_os_op_attr and not (isinstance(parent, ast.Call) and parent.func is node):
                    forbidden_attrs.append(node.attr)
            if node.attr == "Path" and not in_exact_q and not (isinstance(parent, ast.Call) and parent.func is node):
                forbidden_attrs.append("Path")
            if isinstance(node.value, ast.Name) and node.value.id == "os":
                if node.attr not in allowed_os_attrs and not (isinstance(parent, ast.Call) and parent.func is node):
                    forbidden_attrs.append(f"os.{node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id == "torch":
                if node.attr not in allowed_torch_attrs and not (isinstance(parent, ast.Call) and parent.func is node):
                    forbidden_attrs.append(f"torch.{node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id == "tempfile" and not in_exact_q:
                is_valid_tmp_attr = (
                    node.attr == "TemporaryDirectory"
                    and len(cls_stack) == 0
                    and fn_stack in allowed_tempfile_fns
                    and isinstance(parent, ast.Call)
                    and parent.func is node
                )
                if not is_valid_tmp_attr and not (isinstance(parent, ast.Call) and parent.func is node):
                    forbidden_attrs.append(f"tempfile.{node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id == "ctypes":
                if node.attr not in allowed_ctypes_attrs:
                    forbidden_attrs.append(f"ctypes.{node.attr}")
                elif node.attr == "CDLL" and not (isinstance(parent, ast.Call) and parent.func is node):
                    forbidden_attrs.append("ctypes.CDLL")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if (alias.name == "fractions" or alias.name.startswith("fractions.")) and alias.asname is not None:
                    fraction_aliased = True
                top_mod = alias.name.split(".")[0]
                if top_mod not in allowed_top_modules or (alias.name, alias.asname) not in allowed_direct_imports:
                    forbidden_imports.append(alias.name)
                elif top_mod == "torch" and not (len(cls_stack) == 0 and fn_stack == ["_torch_modules"]):
                    forbidden_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.level > 0:
                forbidden_imports.append(f"relative:{'.' * node.level}{node.module or ''}")
            mod_name = node.module or ""
            top_mod = mod_name.split(".")[0] if mod_name else ""
            for alias in node.names:
                if mod_name == "fractions" and alias.name == "Fraction" and alias.asname is not None:
                    fraction_aliased = True
                if alias.name == "*":
                    forbidden_imports.append(f"{mod_name or '.'}.*")
                elif top_mod not in allowed_top_modules or (mod_name, alias.name, alias.asname) not in allowed_from_imports:
                    forbidden_imports.append(f"{mod_name or '.'}.{alias.name}")

        next_cls = cls_stack + [node.name] if isinstance(node, ast.ClassDef) else cls_stack
        next_fn = fn_stack + [node.name] if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) else fn_stack
        for child in ast.iter_child_nodes(node):
            child_ann = in_fn_annotation
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                child_ann = (child is node.returns)
            elif isinstance(node, ast.arg):
                child_ann = (child is node.annotation)
            _visit_ast(child, next_cls, next_fn, node, child_ann)

    _visit_ast(tree, [], [], None)

    # Structural exact-Q allowlist (S230-R6-M1): reject every Call/Attribute/Name outside the exact rational set.
    q_allowed_builtins = {
        "int", "Fraction", "bool", "str", "len", "range", "enumerate", "zip",
        "sum", "min", "max", "abs", "all", "any", "sorted", "list", "tuple",
        "dict", "set", "frozenset", "isinstance", "repr",
        "ValueError", "TypeError", "ZeroDivisionError", "RuntimeError", "ArithmeticError",
        "type",
    }
    q_allowed_name_calls = EXACT_Q_FUNC_NAMES | {"_require"} | q_allowed_builtins
    q_allowed_math_funcs = {"gcd", "isqrt", "lcm", "comb", "factorial"}
    q_allowed_attr_calls = {
        "append", "extend", "get", "items", "keys", "values", "update", "add",
        "copy", "strip", "split", "startswith", "endswith", "join", "lower", "upper", "sort",
    }
    q_allowed_prop_attrs = {"numerator", "denominator"}
    q_allowed_annotation_names = {
        "Any", "Fraction", "int", "bool", "str", "list", "tuple", "dict", "set", "frozenset",
    }
    q_allowed_free_names = q_allowed_name_calls
    q_reserved_names = q_allowed_free_names | {"math", "Any"}
    q_module_unshadowable = q_allowed_builtins | {"math", "Any", "Path"}
    q_forbidden_subnodes = (
        ast.AnnAssign, ast.NamedExpr, ast.Import, ast.ImportFrom,
        ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda,
        ast.Global, ast.Nonlocal, ast.Yield, ast.YieldFrom, ast.Await,
        ast.Delete, ast.With, ast.AsyncWith, ast.AsyncFor,
    )

    for top_stmt in tree.body:
        if isinstance(top_stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if top_stmt.name in q_module_unshadowable:
                exact_q_violations.append(f"module_shadow:{top_stmt.name}")
        elif isinstance(top_stmt, ast.Assign):
            for tgt in top_stmt.targets:
                t_names_mod: list[str] = []
                _collect_target_names(tgt, t_names_mod)
                for tn in t_names_mod:
                    if tn in q_module_unshadowable:
                        exact_q_violations.append(f"module_shadow:{tn}")
        elif isinstance(top_stmt, (ast.AugAssign, ast.AnnAssign)):
            t_names_mod = []
            _collect_target_names(top_stmt.target, t_names_mod)
            for tn in t_names_mod:
                if tn in q_module_unshadowable:
                    exact_q_violations.append(f"module_shadow:{tn}")

    found_q_funcs: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in EXACT_Q_FUNC_NAMES:
            found_q_funcs.add(node.name)
            if len(node.decorator_list) > 0:
                exact_q_violations.append(f"{node.name}:decorator")
            if "type_params" in node._fields and node.type_params:
                exact_q_violations.append(f"{node.name}:type_params")

            ann_node_ids: set[int] = set()
            ann_roots: list[ast.AST] = []
            all_args = (
                list(node.args.posonlyargs)
                + list(node.args.args)
                + list(node.args.kwonlyargs)
                + ([node.args.vararg] if node.args.vararg is not None else [])
                + ([node.args.kwarg] if node.args.kwarg is not None else [])
            )
            for arg_node in all_args:
                if arg_node.annotation is not None:
                    ann_roots.append(arg_node.annotation)
            if node.returns is not None:
                ann_roots.append(node.returns)
            for ann_root in ann_roots:
                for ann_sub in ast.walk(ann_root):
                    ann_node_ids.add(id(ann_sub))
                    if isinstance(ann_sub, ast.Call):
                        exact_q_violations.append(f"{node.name}:ann_call")
                    elif isinstance(ann_sub, ast.Attribute):
                        exact_q_violations.append(f"{node.name}:ann_attr")
                    elif isinstance(ann_sub, ast.Name) and ann_sub.id not in q_allowed_annotation_names:
                        exact_q_violations.append(f"{node.name}:ann_name_{ann_sub.id}")

            local_bound_names: set[str] = {a.arg for a in all_args}
            for sub in ast.walk(node):
                if sub is node or id(sub) in ann_node_ids:
                    continue
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                    local_bound_names.add(sub.id)
                elif isinstance(sub, ast.ExceptHandler) and sub.name is not None:
                    local_bound_names.add(sub.name)
                elif isinstance(sub, ast.Match):
                    pat_names_q: list[str] = []
                    for mc in sub.cases:
                        _collect_pattern_names(mc.pattern, pat_names_q)
                    local_bound_names.update(pat_names_q)
            for shadowed in sorted(local_bound_names & q_reserved_names):
                exact_q_violations.append(f"{node.name}:shadow_{shadowed}")

            allowed_call_attr_ids: set[int] = set()
            allowed_math_name_ids: set[int] = set()
            for sub in ast.walk(node):
                if sub is node or id(sub) in ann_node_ids:
                    continue
                if isinstance(sub, ast.Call):
                    if isinstance(sub.func, ast.Name):
                        if sub.func.id not in q_allowed_name_calls:
                            exact_q_violations.append(f"{node.name}:call_{sub.func.id}")
                        elif sub.func.id == "type" and (len(sub.args) != 1 or len(sub.keywords) != 0):
                            exact_q_violations.append(f"{node.name}:call_type_arity")
                    elif isinstance(sub.func, ast.Attribute):
                        if isinstance(sub.func.value, ast.Name) and sub.func.value.id == "math":
                            if sub.func.attr in q_allowed_math_funcs:
                                allowed_call_attr_ids.add(id(sub.func))
                                allowed_math_name_ids.add(id(sub.func.value))
                            else:
                                exact_q_violations.append(f"{node.name}:attr_call_math.{sub.func.attr}")
                        elif sub.func.attr in q_allowed_attr_calls:
                            allowed_call_attr_ids.add(id(sub.func))
                        else:
                            exact_q_violations.append(f"{node.name}:attr_call_{sub.func.attr}")
                    else:
                        exact_q_violations.append(f"{node.name}:call_{type(sub.func).__name__}")

            for sub in ast.walk(node):
                if sub is node or id(sub) in ann_node_ids:
                    continue
                if isinstance(sub, q_forbidden_subnodes) or type(sub).__name__ == "TypeAlias":
                    exact_q_violations.append(f"{node.name}:{type(sub).__name__}")
                elif isinstance(sub, ast.Constant) and isinstance(sub.value, (float, complex)):
                    exact_q_violations.append(f"{node.name}:const_{type(sub.value).__name__}")
                elif isinstance(sub, ast.Attribute):
                    is_allowed_prop = (
                        sub.attr in q_allowed_prop_attrs
                        and isinstance(sub.ctx, ast.Load)
                        and not (isinstance(sub.value, ast.Name) and sub.value.id == "math")
                    )
                    if id(sub) not in allowed_call_attr_ids and not is_allowed_prop:
                        exact_q_violations.append(f"{node.name}:attr_{sub.attr}")
                elif isinstance(sub, ast.Name):
                    if isinstance(sub.ctx, ast.Load):
                        if (
                            sub.id not in local_bound_names
                            and sub.id not in q_allowed_free_names
                            and id(sub) not in allowed_math_name_ids
                        ):
                            exact_q_violations.append(f"{node.name}:name_{sub.id}")
                    elif isinstance(sub.ctx, ast.Del):
                        exact_q_violations.append(f"{node.name}:del_{sub.id}")
                elif isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Div):
                    exact_q_violations.append(f"{node.name}:ast_Div")
                elif isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Pow):
                    # Require literal non-negative int exponent only (blocks Fraction**Fraction and negative powers)
                    if not (isinstance(sub.right, ast.Constant) and type(sub.right.value) is int and sub.right.value >= 0):
                        exact_q_violations.append(f"{node.name}:non_nat_pow")
                elif isinstance(sub, ast.AugAssign) and isinstance(sub.op, (ast.Div, ast.Pow)):
                    exact_q_violations.append(f"{node.name}:aug_{type(sub.op).__name__}")

    _require(not fraction_aliased, "Aliased Fraction import forbidden", code="AST_ALIASED_FRACTION")
    _require(found_q_funcs == EXACT_Q_FUNC_NAMES, "Missing exact-Q functions in AST", code="AST_MISSING_Q_FUNC")
    _require(assert_count == 0, f"Bare assert count={assert_count}", code="AST_BARE_ASSERT")
    _require(len(dup_defs) == 0, f"Duplicate defs: {dup_defs}", code="AST_DUP_DEF")
    _require(len(forbidden_calls) == 0, f"Forbidden calls: {forbidden_calls}", code="AST_FORBIDDEN_CALL")
    _require(len(forbidden_imports) == 0, f"Forbidden imports: {forbidden_imports}", code="AST_FORBIDDEN_IMPORT")
    _require(len(forbidden_attrs) == 0, f"Forbidden attrs: {forbidden_attrs}", code="AST_FORBIDDEN_ATTR")
    _require(len(exact_q_violations) == 0, f"Exact-Q AST violations: {exact_q_violations}", code="AST_EXACT_Q_VIOLATION")

    return {
        "ast_clean": True,
        "assert_count": assert_count,
        "dup_def_count": len(dup_defs),
        "forbidden_call_count": len(forbidden_calls),
        "forbidden_attr_count": len(forbidden_attrs),
        "exact_q_functions_verified": len(found_q_funcs),
    }


def scan_track_text_hygiene(
    track_dir: Path,
    allowed_files: frozenset[str],
    extra_check: tuple[str, bytes] | None = None,
    require_all: bool = True,
) -> dict[str, Any]:
    """Recursive nofollow walk enforcing zero symlinks, pycache, ELF, CRLF, path leaks, and unlisted files."""
    if extra_check is not None:
        ename, ebytes = extra_check
        _require(ename in allowed_files, f"Unlisted file: {ename}", code="UNLISTED_FILE")
        _require(not ebytes.startswith(b"\x7fELF"), f"ELF binary forbidden: {ename}", code="ELF_FORBIDDEN")
        _require(b"\r" not in ebytes, f"CR byte in {ename}", code="CRLF_FORBIDDEN")
        for needle in FORBIDDEN_HOME_NEEDLES:
            _require(needle not in ebytes, f"Home path leak in {ename}", code="HOME_PATH_LEAK")
        return {"extra_check_clean": True}

    bad_exts = (".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pickle")
    files_scanned = 0
    for root, dirs, files in os.walk(track_dir, followlinks=False):
        root_p = Path(root)
        for d in dirs:
            dp = root_p / d
            _require(not dp.is_symlink(), f"Symlink dir forbidden: {d}", code="SYMLINK_FORBIDDEN")
            _require(d != "__pycache__", "__pycache__ forbidden", code="PYCACHE_FORBIDDEN")
            _require(False, f"Unexpected subdirectory: {d}", code="UNLISTED_DIR")
        for fname in files:
            fp = root_p / fname
            _require(not fp.is_symlink(), f"Symlink file forbidden: {fname}", code="SYMLINK_FORBIDDEN")
            low = fname.lower()
            _require(not any(low.endswith(ext) for ext in bad_exts), f"Forbidden binary ext: {fname}", code="BINARY_ARTIFACT_FORBIDDEN")
            _require(fname in allowed_files, f"Unlisted file in track dir: {fname}", code="UNLISTED_FILE")
            raw = _read_regular_bytes_nofollow(fp, max_bytes=MAX_JSON_BYTES)
            _require(not raw.startswith(b"\x7fELF"), f"ELF binary forbidden: {fname}", code="ELF_FORBIDDEN")
            _require(b"\r" not in raw, f"CR byte found in {fname}", code="CRLF_FORBIDDEN")
            for needle in FORBIDDEN_HOME_NEEDLES:
                _require(needle not in raw, f"Home path leak found in {fname}", code="HOME_PATH_LEAK")
            files_scanned += 1
    if require_all:
        _require(files_scanned == len(allowed_files), f"Expected {len(allowed_files)} files, found {files_scanned}", code="FILE_COUNT_MISMATCH")
    return {
        "dir_hygiene_clean": True,
        "files_scanned": files_scanned,
        "symlink_count": 0,
        "pycache_count": 0,
        "crlf_count": 0,
        "home_leak_count": 0,
    }


# ---------------------------------------------------------------------------
# Pure-Stdlib Statistics (Exact Student-t df=2 CDF for 3-Seed Paired Tests)
# ---------------------------------------------------------------------------

def _mean(xs: list[float]) -> float:
    _require(len(xs) > 0, "Empty list in _mean", code="STAT_EMPTY")
    return sum(xs) / float(len(xs))


def _sample_std(xs: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    m = _mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / float(n - 1))


def _t_cdf_df2(t_val: float) -> float:
    """Exact closed-form CDF of Student's t distribution with df = 2: F(t) = 0.5 * (1 + t / sqrt(2 + t^2))."""
    return 0.5 * (1.0 + t_val / math.sqrt(2.0 + t_val * t_val))


def paired_one_sided_t_test_gt(cand_vals: list[float], base_vals: list[float]) -> dict[str, Any]:
    """One-sided paired t-test for H1: mean(cand - base) > 0 (exact df=2 for 3 seeds)."""
    _require(len(cand_vals) == len(base_vals) and len(cand_vals) == 3, "Expected 3 paired seeds", code="STAT_LEN")
    diffs = [c - b for c, b in zip(cand_vals, base_vals)]
    m = _mean(diffs)
    s = _sample_std(diffs)
    zero_var = (s == 0.0)
    t_stat: float | None
    if zero_var:
        # Student-t is undefined when sample std == 0; fail closed (p=1.0) on nonzero identical diffs without magic +/-1e9 sentinels.
        if m == 0.0:
            t_stat = 0.0
            p_val = 0.5
        else:
            t_stat = None
            p_val = 1.0
    else:
        se = s / math.sqrt(3.0)
        t_stat = m / se
        p_val = max(0.0, min(1.0, 1.0 - _t_cdf_df2(t_stat)))
    return {
        "mean_diff": m,
        "std_diff": s,
        "t_stat": t_stat,
        "p_value": p_val,
        "df": 2,
        "zero_variance": zero_var,
    }


def paired_one_sided_t_test_lt(cand_vals: list[float], base_vals: list[float]) -> dict[str, Any]:
    """One-sided paired t-test for H1: mean(cand - base) < 0 (exact df=2 for 3 seeds)."""
    res = paired_one_sided_t_test_gt(base_vals, cand_vals)
    md = res["mean_diff"]
    t_val = res["t_stat"]
    return {
        "mean_diff": 0.0 if md == 0.0 else -md,
        "std_diff": res["std_diff"],
        "t_stat": None if t_val is None else (0.0 if t_val == 0.0 else -t_val),
        "p_value": res["p_value"],
        "df": 2,
        "zero_variance": res["zero_variance"],
    }


# ---------------------------------------------------------------------------
# Strict PREREG Loader & NVML Telemetry Verifier
# ---------------------------------------------------------------------------

def load_prereg_strict_with_raw(
    path: Path,
    expected_sha: str | None = PINNED_PREREG_SHA256,
) -> tuple[dict[str, Any], str, bytes]:
    raw = _read_regular_bytes_nofollow(path, max_bytes=2 * 1024 * 1024)
    sha = _sha256_bytes(raw)
    if expected_sha is not None:
        _require(sha == expected_sha, f"PREREG.json SHA mismatch: got={sha} exp={expected_sha}", code="PREREG_SHA_MISMATCH")
    obj = _req_dict(parse_json_bytes_strict(raw, PREREG_FILENAME), "PREREG")
    _require(_req_str(_get_key(obj, "schema", "PREREG"), "schema") == "aletheia.track_s230.prereg.v1", "Bad PREREG schema", code="PREREG_BAD_SCHEMA")
    _require(_req_str(_get_key(obj, "track_id", "PREREG"), "track_id") == "S230", "Bad track_id", code="PREREG_BAD_TRACK")
    _require(len(_req_str(_get_key(obj, "experiment_id", "PREREG"), "experiment_id")) > 0, "Empty experiment_id", code="PREREG_BAD_EXP")
    seeds = [_req_int(s, "seeds[]") for s in _req_list(_get_key(obj, "seeds", "PREREG"), "seeds")]
    _require(seeds == [101, 202, 303], f"Unexpected seeds: {seeds}", code="PREREG_BAD_SEEDS")

    dev_pol = _req_dict(_get_key(obj, "device_policy", "PREREG"), "device_policy", code="PREREG_BAD_DEVPOL")
    _require(_req_num(_get_key(dev_pol, "peak_vram_max_gib", "device_policy"), "peak_vram_max_gib") > 0.0, "Non-positive peak_vram_max_gib", code="PREREG_BAD_DEVPOL")
    _require(_req_int(_get_key(dev_pol, "cuda_alloc_after_bytes_required", "device_policy"), "cuda_alloc_after_bytes_required") >= 0, "Negative cuda_alloc_after_bytes_required", code="PREREG_BAD_DEVPOL")
    _require(_req_num(_get_key(dev_pol, "nvml_min_hz", "device_policy"), "nvml_min_hz") > 0.0, "Non-positive nvml_min_hz", code="PREREG_BAD_DEVPOL")
    _require(_req_int(_get_key(dev_pol, "nvml_min_samples", "device_policy"), "nvml_min_samples") >= 1, "Invalid nvml_min_samples", code="PREREG_BAD_DEVPOL")
    mask_hex = _req_str(_get_key(dev_pol, "nvml_known_throttle_mask_hex", "device_policy"), "nvml_known_throttle_mask_hex")
    try:
        parsed_mask = int(mask_hex, 16)
    except ValueError as exc:
        raise GateFailureError(f"Invalid nvml_known_throttle_mask_hex: {mask_hex!r}", code="PREREG_BAD_DEVPOL") from exc
    _require(parsed_mask == NVML_KNOWN_THROTTLE_MASK, f"Throttle mask mismatch: {hex(parsed_mask)}", code="PREREG_BAD_DEVPOL")
    _require(len(_req_str(_get_key(dev_pol, "nvml_provenance_tag", "device_policy"), "nvml_provenance_tag")) > 0, "Empty nvml_provenance_tag", code="PREREG_BAD_DEVPOL")
    _require(len(_req_str(_get_key(dev_pol, "nvml_disclaimer", "device_policy"), "nvml_disclaimer")) > 0, "Empty nvml_disclaimer", code="PREREG_BAD_DEVPOL")

    ops = _req_dict(_get_key(obj, "operators", "PREREG"), "operators")
    eta = _req_num(_get_key(ops, "epijepa_eta", "operators"), "epijepa_eta")
    _require(eta > 0.0, f"epijepa_eta must be > 0, got {eta}", code="PREREG_BAD_ETA")
    r_pri = _req_int(_get_key(ops, "r_floor_primary", "operators"), "r_floor_primary")
    r_mod = _req_int(_get_key(ops, "r_floor_mod", "operators"), "r_floor_mod")
    _require(r_pri >= 1 and r_mod >= 1, f"r_floor must be >= 1: {r_pri}, {r_mod}", code="PREREG_BAD_RFLOOR")
    col_bn_eps = _req_num(_get_key(ops, "col_bn_eps", "operators"), "col_bn_eps")
    sphere_eps = _req_num(_get_key(ops, "sphere_norm_eps", "operators"), "sphere_norm_eps")
    _require(0.0 < col_bn_eps < 1.0 and 0.0 < sphere_eps < 1.0, "Operator epsilons must be in (0, 1)", code="PREREG_BAD_EPS")
    collapse_thr = _req_num(_get_key(ops, "antipodal_collapse_threshold_abs_cos", "operators"), "antipodal_collapse_threshold_abs_cos")
    _require(0.0 < collapse_thr < 1.0, f"Collapse threshold must be in (0, 1), got {collapse_thr}", code="PREREG_BAD_COLLAPSE_THR")
    rank1_sepi = _req_num(_get_key(ops, "rank1_sepi_bits", "operators"), "rank1_sepi_bits")
    _require(rank1_sepi > 0.0 and abs(rank1_sepi - 0.5 * math.log2(1.0 + eta)) < 1e-12, "PREREG rank1_sepi_bits formula mismatch", code="PREREG_BAD_RANK1_SEPI")
    h_pri = _req_num(_get_key(ops, "h_min_primary_bits", "operators"), "h_min_primary_bits")
    h_mod = _req_num(_get_key(ops, "h_min_mod_bits", "operators"), "h_min_mod_bits")
    _require(abs(h_pri - 0.5 * float(r_pri) * math.log2(1.0 + eta / float(r_pri))) < 1e-12, "PREREG h_min_primary formula mismatch", code="PREREG_BAD_HMIN")
    _require(abs(h_mod - 0.5 * float(r_mod) * math.log2(1.0 + eta / float(r_mod))) < 1e-12, "PREREG h_min_mod formula mismatch", code="PREREG_BAD_HMIN")

    p0_cfg = _req_dict(_get_key(obj, "probe0_rank1_collapse", "PREREG"), "probe0")
    _require(_req_int(_get_key(p0_cfg, "n_samples", "p0"), "p0.n_samples") >= 2, "p0.n_samples < 2", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(p0_cfg, "dim", "p0"), "p0.dim") >= 1, "p0.dim < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(p0_cfg, "k_neighbors", "p0"), "p0.k_neighbors") >= 1, "p0.k_neighbors < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(p0_cfg, "steps", "p0"), "p0.steps") >= 1, "p0.steps < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_num(_get_key(p0_cfg, "lr", "p0"), "p0.lr") > 0.0, "p0.lr <= 0", code="PREREG_BAD_TASK_CFG")

    t1_cfg = _req_dict(_get_key(obj, "task1_grokking", "PREREG"), "task1")
    t1_mod = _req_int(_get_key(t1_cfg, "modulus", "t1"), "t1.modulus")
    t1_ntr = _req_int(_get_key(t1_cfg, "n_train", "t1"), "t1.n_train")
    t1_nva = _req_int(_get_key(t1_cfg, "n_val", "t1"), "t1.n_val")
    t1_tf = _req_num(_get_key(t1_cfg, "train_fraction", "t1"), "t1.train_fraction")
    _require(t1_mod >= 2 and t1_ntr >= 1 and t1_nva >= 1 and (t1_ntr + t1_nva == t1_mod * t1_mod), "Invalid task1 split", code="PREREG_BAD_TASK_CFG")
    _require(0.0 < t1_tf < 1.0, "Invalid task1 train_fraction", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t1_cfg, "batch_size", "t1"), "t1.batch_size") >= 2, "t1.batch_size < 2", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t1_cfg, "max_steps", "t1"), "t1.max_steps") >= 1, "t1.max_steps < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t1_cfg, "eval_every_steps", "t1"), "t1.eval_every_steps") >= 1, "t1.eval_every_steps < 1", code="PREREG_BAD_TASK_CFG")
    _require(0.0 < _req_num(_get_key(t1_cfg, "grok_acc_threshold", "t1"), "t1.grok_acc_threshold") <= 1.0, "Invalid grok_acc_threshold", code="PREREG_BAD_TASK_CFG")
    _require(
        0.0 < _req_num(_get_key(t1_cfg, "s229_ref_acc_threshold", "t1"), "t1.s229_ref_acc_threshold")
        <= float(t1_cfg["grok_acc_threshold"]),
        "Invalid s229_ref_acc_threshold",
        code="PREREG_BAD_TASK_CFG",
    )

    t2_cfg = _req_dict(_get_key(obj, "task2_manifold_ae", "PREREG"), "task2")
    _require(_req_int(_get_key(t2_cfg, "ambient_dim", "t2"), "t2.ambient_dim") >= 1, "t2.ambient_dim < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t2_cfg, "n_train", "t2"), "t2.n_train") >= 1 and _req_int(_get_key(t2_cfg, "n_val", "t2"), "t2.n_val") >= 1, "Invalid t2 counts", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t2_cfg, "sym_probe_n", "t2"), "t2.sym_probe_n") >= 1, "t2.sym_probe_n < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t2_cfg, "intrinsic_knn_k", "t2"), "t2.intrinsic_knn_k") >= 1, "t2.intrinsic_knn_k < 1", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t2_cfg, "batch_size", "t2"), "t2.batch_size") >= 2, "t2.batch_size < 2", code="PREREG_BAD_TASK_CFG")
    _require(_req_int(_get_key(t2_cfg, "max_steps", "t2"), "t2.max_steps") >= 1, "t2.max_steps < 1", code="PREREG_BAD_TASK_CFG")

    kgs = _req_dict(_get_key(obj, "kill_gates", "PREREG"), "kill_gates")
    for kg in ("KG-1", "KG-2", "KG-3", "KG-4"):
        _req_dict(_get_key(kgs, kg, "kill_gates"), f"kill_gates.{kg}")

    gvs = _req_dict(_get_key(obj, "gate_verification_scope", "PREREG", code="PREREG_BAD_SCOPE"), "gate_verification_scope", code="PREREG_BAD_SCOPE")
    in_sc = [_req_str(x, "gate_verification_scope.in_script[]", code="PREREG_BAD_SCOPE") for x in _req_list(_get_key(gvs, "in_script", "gate_verification_scope", code="PREREG_BAD_SCOPE"), "in_script", code="PREREG_BAD_SCOPE")]
    ext_sc = [_req_str(x, "gate_verification_scope.external_cli_gates_required[]", code="PREREG_BAD_SCOPE") for x in _req_list(_get_key(gvs, "external_cli_gates_required", "gate_verification_scope", code="PREREG_BAD_SCOPE"), "external_cli_gates_required", code="PREREG_BAD_SCOPE")]
    _require(len(in_sc) > 0 and len(ext_sc) > 0, "Empty gate_verification_scope lists", code="PREREG_BAD_SCOPE")

    req_r5 = [_req_str(x, "required_r5_controls[]") for x in _req_list(_get_key(obj, "required_r5_controls", "PREREG"), "required_r5_controls")]
    _require(
        set(req_r5) == {"R5_RANK1_COLLAPSE_INJECT", "R5_WRONG_SIGN_HINGE", "R5_SHUFFLED_LABELS"},
        f"Incomplete required_r5_controls: {req_r5}",
        code="PREREG_BAD_R5",
    )
    return obj, sha, raw


def load_prereg_strict(path: Path, expected_sha: str | None = PINNED_PREREG_SHA256) -> tuple[dict[str, Any], str]:
    obj, sha, _raw = load_prereg_strict_with_raw(path, expected_sha=expected_sha)
    return obj, sha


def _expected_suite_totals(prereg: dict[str, Any]) -> tuple[int, int]:
    n_seeds = len(_req_list(_get_key(prereg, "seeds", "prereg"), "seeds"))
    p0 = _req_dict(_get_key(prereg, "probe0_rank1_collapse", "prereg"), "probe0")
    t1 = _req_dict(_get_key(prereg, "task1_grokking", "prereg"), "task1")
    t2 = _req_dict(_get_key(prereg, "task2_manifold_ae", "prereg"), "task2")
    s0 = n_seeds * len(_req_list(_get_key(p0, "arms", "p0"), "p0.arms")) * 2 * _req_int(_get_key(p0, "steps", "p0"), "p0.steps")
    e0 = s0 * _req_int(_get_key(p0, "n_samples", "p0"), "p0.n_samples")
    s1 = n_seeds * len(_req_list(_get_key(t1, "arms", "t1"), "t1.arms")) * _req_int(_get_key(t1, "max_steps", "t1"), "t1.max_steps")
    e1 = s1 * _req_int(_get_key(t1, "batch_size", "t1"), "t1.batch_size")
    s2 = n_seeds * len(_req_list(_get_key(t2, "arms", "t2"), "t2.arms")) * _req_int(_get_key(t2, "max_steps", "t2"), "t2.max_steps")
    e2 = s2 * _req_int(_get_key(t2, "batch_size", "t2"), "t2.batch_size")
    return (s0 + s1 + s2), (e0 + e1 + e2)


def verify_nvml_telemetry(nvml: dict[str, Any], prereg: dict[str, Any]) -> dict[str, Any]:
    dev_pol = _req_dict(_get_key(prereg, "device_policy", "prereg"), "device_policy")
    min_hz = _req_num(_get_key(dev_pol, "nvml_min_hz", "device_policy"), "nvml_min_hz")
    min_samp = _req_int(_get_key(dev_pol, "nvml_min_samples", "device_policy"), "nvml_min_samples")
    exp_tag = _req_str(_get_key(dev_pol, "nvml_provenance_tag", "device_policy"), "nvml_provenance_tag")
    exp_disc = _req_str(_get_key(dev_pol, "nvml_disclaimer", "device_policy"), "nvml_disclaimer")
    known_mask_hex = _req_str(_get_key(dev_pol, "nvml_known_throttle_mask_hex", "device_policy"), "nvml_known_throttle_mask_hex")
    known_mask = int(known_mask_hex, 16)
    exp_steps, exp_toks = _expected_suite_totals(prereg)

    tag = _req_str(_get_key(nvml, "provenance_tag", "nvml"), "nvml.provenance_tag")
    disc = _req_str(_get_key(nvml, "disclaimer", "nvml"), "nvml.disclaimer")
    dur = _req_num(_get_key(nvml, "duration_s", "nvml"), "nvml.duration_s")
    steps = _req_int(_get_key(nvml, "total_steps", "nvml"), "nvml.total_steps")
    toks = _req_int(_get_key(nvml, "tokens_processed", "nvml"), "nvml.tokens_processed")
    n_samp = _req_int(_get_key(nvml, "nvml_samples", "nvml"), "nvml.nvml_samples")
    hz = _req_num(_get_key(nvml, "nvml_hz", "nvml"), "nvml.nvml_hz")
    avg_w = _req_num(_get_key(nvml, "nvml_avg_power_w", "nvml"), "nvml.nvml_avg_power_w")
    e_j = _req_num(_get_key(nvml, "energy_j_total", "nvml"), "nvml.energy_j_total")
    e_j_step = _req_num(_get_key(nvml, "energy_j_per_step", "nvml"), "nvml.energy_j_per_step")
    e_j_sample = _req_num(_get_key(nvml, "energy_j_per_sample", "nvml"), "nvml.energy_j_per_sample")
    e_j_tok = _req_num(_get_key(nvml, "energy_j_per_tok", "nvml"), "nvml.energy_j_per_tok")
    e_tok_j = _req_num(_get_key(nvml, "energy_tok_per_j", "nvml"), "nvml.energy_tok_per_j")
    e_wh = _req_num(_get_key(nvml, "energy_wh_run", "nvml"), "nvml.energy_wh_run")
    peak_t = _req_num(_get_key(nvml, "peak_temp_c", "nvml"), "nvml.peak_temp_c")
    mean_t = _req_num(_get_key(nvml, "mean_temp_c", "nvml"), "nvml.mean_temp_c")
    th_mask = _req_int(_get_key(nvml, "throttle_or_mask", "nvml"), "nvml.throttle_or_mask")
    unk_bits = _req_int(_get_key(nvml, "unknown_throttle_bits", "nvml"), "nvml.unknown_throttle_bits")
    p_fails = _req_int(_get_key(nvml, "power_getter_fails", "nvml"), "nvml.power_getter_fails")
    t_fails = _req_int(_get_key(nvml, "temp_getter_fails", "nvml"), "nvml.temp_getter_fails")
    th_fails = _req_int(_get_key(nvml, "throttle_getter_fails", "nvml"), "nvml.throttle_getter_fails")
    claimed_complete = _req_bool(_get_key(nvml, "telemetry_complete", "nvml"), "nvml.telemetry_complete")

    recomputed_unk = int(th_mask & (~known_mask))
    disc_ok = (tag == exp_tag) and (disc == exp_disc)
    exp_e_j = avg_w * dur
    exp_e_wh = exp_e_j / 3600.0
    exp_j_step = exp_e_j / float(max(1, steps))
    exp_j_sample = exp_e_j / float(max(1, toks))
    exp_tok_j = float(max(1, toks)) / max(1e-12, exp_e_j)
    exp_hz = float(n_samp) / max(1e-6, dur)

    has_examples_processed = "examples_processed" in nvml
    has_energy_samples_per_j = "energy_samples_per_j" in nvml
    ex_proc_ok = True
    if has_examples_processed:
        ex_proc = _req_int(nvml["examples_processed"], "nvml.examples_processed")
        ex_proc_ok = (ex_proc == toks)
    samples_per_j_ok = True
    if has_energy_samples_per_j:
        es_j = _req_num(nvml["energy_samples_per_j"], "nvml.energy_samples_per_j")
        samples_per_j_ok = abs(es_j - exp_tok_j) <= 1e-3 * exp_tok_j

    math_ok = (
        exp_e_j > 0.0
        and exp_j_step > 0.0
        and exp_j_sample > 0.0
        and abs(e_j - exp_e_j) <= 1e-3 * exp_e_j
        and abs(e_wh - exp_e_wh) <= 1e-6 * exp_e_wh
        and abs(e_j_step - exp_j_step) <= 1e-4 * exp_j_step
        and abs(e_j_sample - exp_j_sample) <= 1e-4 * exp_j_sample
        and abs(e_j_tok - exp_j_sample) <= 1e-9 * exp_j_sample
        and abs(e_tok_j - exp_tok_j) <= 1e-3 * exp_tok_j
        and abs(hz - exp_hz) <= 1e-3 * max(1.0, exp_hz)
        and ex_proc_ok
        and samples_per_j_ok
    )
    plausible_hw = (
        0.0 < avg_w <= NVML_MAX_PLAUSIBLE_POWER_W
        and 0.0 < mean_t <= peak_t <= NVML_MAX_PLAUSIBLE_TEMP_C
    )
    rederived_complete = (
        disc_ok
        and math_ok
        and plausible_hw
        and dur > 0.0
        and steps == exp_steps
        and toks == exp_toks
        and n_samp >= min_samp
        and hz >= min_hz
        and avg_w > 0.0
        and e_j > 0.0
        and p_fails == 0
        and t_fails == 0
        and th_fails == 0
        and unk_bits == 0
        and recomputed_unk == 0
        and claimed_complete
    )
    return {
        "verified_complete": rederived_complete,
        "disclaimer_ok": disc_ok,
        "math_consistent": math_ok,
        "recomputed_unknown_throttle_bits": recomputed_unk,
        "nvml_avg_power_w": avg_w,
        "energy_j_total": e_j,
        "energy_j_per_step": e_j_step,
        "examples_processed": toks,
        "energy_j_per_sample": e_j_sample,
        "energy_samples_per_j": exp_tok_j,
        "energy_j_per_tok": e_j_tok,
        "energy_tok_per_j": e_tok_j,
        "raw_examples_fields_present": bool(has_examples_processed and has_energy_samples_per_j),
        "sample_unit_note": (
            f"Suite counts batch examples ({toks}); energy_j_per_tok and energy_tok_per_j are "
            "retained as legacy schema aliases equal to per-sample energy metrics, while "
            "examples_processed and energy_samples_per_j are validated when present and "
            "deterministically derived when omitted from pinned legacy outcomes.json."
        ),
        "energy_wh_run": e_wh,
        "nvml_samples": n_samp,
        "nvml_hz": hz,
        "peak_temp_c": peak_t,
        "mean_temp_c": mean_t,
        "throttle_or_mask_hex": hex(th_mask),
        "unknown_throttle_bits_hex": hex(recomputed_unk),
        "provenance_tag": tag,
        "disclaimer": disc,
    }


# ---------------------------------------------------------------------------
# Pure-Stdlib Verdict Re-Derivation & Report Rendering (R4 Parity)
# ---------------------------------------------------------------------------

def _validate_seed_map(
    arm_map: dict[str, Any],
    arm_name: str,
    seed_strs: list[str],
    required_fields: tuple[str, ...],
    ctx: str,
) -> dict[str, dict[str, Any]]:
    raw_arm = _req_dict(_get_key(arm_map, arm_name, ctx), f"{ctx}.{arm_name}")
    _require(set(raw_arm.keys()) == set(seed_strs), f"Seed set mismatch in {ctx}.{arm_name}", code="SEED_SET_MISMATCH")
    out: dict[str, dict[str, Any]] = {}
    for s in seed_strs:
        rec = _req_dict(raw_arm[s], f"{ctx}.{arm_name}.{s}")
        _require(_req_int(_get_key(rec, "seed", f"{ctx}.{arm_name}.{s}"), "seed") == int(s), "Seed mismatch", code="SEED_ID_MISMATCH")
        for fld in required_fields:
            _get_key(rec, fld, f"{ctx}.{arm_name}.{s}")
        out[s] = rec
    return out


def _req_prob(obj: Any, ctx: str, code: str) -> float:
    val = _req_num(obj, ctx)
    _require(0.0 <= val <= 1.0, f"{ctx} out of [0.0, 1.0]: {val}", code=code)
    return val


def _req_rank(obj: Any, ctx: str, code: str) -> float:
    val = _req_num(obj, ctx)
    _require(val >= 1.0, f"{ctx} must be >= 1.0: {val}", code=code)
    return val


def _req_nonneg(obj: Any, ctx: str, code: str) -> float:
    val = _req_num(obj, ctx)
    _require(val >= 0.0, f"{ctx} must be >= 0.0: {val}", code=code)
    return val


def _req_cos(obj: Any, ctx: str, code: str) -> float:
    val = _req_num(obj, ctx)
    _require(-1.0 <= val <= 1.0, f"{ctx} out of [-1.0, 1.0]: {val}", code=code)
    return val


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
    r5_probes: dict[str, Any],
    prereg_raw: bytes | None = None,
) -> dict[str, Any]:
    out = _req_dict(outcomes, "outcomes")
    _require(_req_str(_get_key(out, "schema", "outcomes"), "outcomes.schema") == "aletheia.track_s230.outcomes.v1", "Bad outcomes schema", code="OUTCOMES_BAD_SCHEMA")
    _require(_req_str(_get_key(out, "prereg_sha256", "outcomes"), "outcomes.prereg_sha256") == prereg_sha, "outcomes.prereg_sha256 mismatch", code="OUTCOMES_PREREG_MISMATCH")

    track_id = _req_str(_get_key(prereg, "track_id", "prereg"), "prereg.track_id")
    experiment_id = _req_str(_get_key(prereg, "experiment_id", "prereg"), "prereg.experiment_id")
    seeds = [_req_int(s, "seeds[]") for s in _req_list(_get_key(prereg, "seeds", "prereg"), "seeds")]
    seed_strs = [str(s) for s in seeds]
    ops = _req_dict(_get_key(prereg, "operators", "prereg"), "operators")
    r_floor_pri = _req_int(_get_key(ops, "r_floor_primary", "operators"), "r_floor_primary")
    r_floor_mod = _req_int(_get_key(ops, "r_floor_mod", "operators"), "r_floor_mod")
    h_pri_prereg = _req_num(_get_key(ops, "h_min_primary_bits", "operators"), "h_min_primary_bits")
    h_mod_prereg = _req_num(_get_key(ops, "h_min_mod_bits", "operators"), "h_min_mod_bits")
    rank1_sepi_prereg = _req_num(_get_key(ops, "rank1_sepi_bits", "operators"), "rank1_sepi_bits")

    gvs_raw = _req_dict(_get_key(prereg, "gate_verification_scope", "prereg", code="PREREG_BAD_SCOPE"), "gate_verification_scope", code="PREREG_BAD_SCOPE")
    in_sc = [_req_str(x, "in_script[]", code="PREREG_BAD_SCOPE") for x in _req_list(_get_key(gvs_raw, "in_script", "gate_verification_scope", code="PREREG_BAD_SCOPE"), "in_script", code="PREREG_BAD_SCOPE")]
    ext_sc = [_req_str(x, "external_cli_gates_required[]", code="PREREG_BAD_SCOPE") for x in _req_list(_get_key(gvs_raw, "external_cli_gates_required", "gate_verification_scope", code="PREREG_BAD_SCOPE"), "external_cli_gates_required", code="PREREG_BAD_SCOPE")]
    _require(len(in_sc) > 0 and len(ext_sc) > 0, "Empty gate_verification_scope", code="PREREG_BAD_SCOPE")
    gate_scope = {"in_script": in_sc, "external_cli_gates_required": ext_sc}

    exact_q = run_all_exact_q_proofs(prereg, prereg_raw=prereg_raw)

    # --- Probe 0 (R5_RANK1_COLLAPSE_INJECT) ---
    p0_cfg = _req_dict(_get_key(prereg, "probe0_rank1_collapse", "prereg"), "probe0")
    p0_n_samples = _req_int(_get_key(p0_cfg, "n_samples", "p0"), "p0.n_samples")
    p0_dim = _req_int(_get_key(p0_cfg, "dim", "p0"), "p0.dim")
    p0_direct_lr = _req_num(_get_key(p0_cfg, "lr", "p0"), "p0.lr")
    p0_arms = [_req_str(a, "p0.arms[]") for a in _req_list(_get_key(p0_cfg, "arms", "p0"), "p0.arms")]
    p0_raw = _req_dict(_get_key(out, "probe0_rank1_collapse", "outcomes"), "outcomes.probe0")
    p0_static = _req_dict(_get_key(p0_raw, "static_exact_rank1_check", "probe0"), "probe0.static")
    static_anna = _req_nonneg(_get_key(p0_static, "anna_loss_at_eps0", "p0.static"), "anna_loss_at_eps0", "P0_STATIC_ANCHOR_INVALID")
    static_sepi = _req_nonneg(_get_key(p0_static, "sepi_cov_bits_at_eps0", "p0.static"), "sepi_cov_bits_at_eps0", "P0_STATIC_ANCHOR_INVALID")
    static_def = _req_nonneg(_get_key(p0_static, "hinge_deficit_primary_at_eps0", "p0.static"), "hinge_deficit_primary_at_eps0", "P0_STATIC_ANCHOR_INVALID")
    static_rank = _req_rank(_get_key(p0_static, "effective_rank_at_eps0", "p0.static"), "effective_rank_at_eps0", "P0_STATIC_ANCHOR_INVALID")
    static_cf = _req_prob(_get_key(p0_static, "antipodal_collapse_frac_at_eps0", "p0.static"), "antipodal_collapse_frac_at_eps0", "P0_STATIC_ANCHOR_INVALID")
    _require(static_anna <= 1e-6, f"Static Rank-1 ANNA loss > 1e-6: {static_anna}", code="P0_STATIC_ANCHOR_INVALID")
    _require(abs(static_sepi - rank1_sepi_prereg) <= 1e-5, f"Static Rank-1 S_epi mismatch: {static_sepi} vs {rank1_sepi_prereg}", code="P0_STATIC_ANCHOR_INVALID")
    _require(
        abs(static_def - max(0.0, h_pri_prereg - static_sepi)) <= 1e-5
        and abs(static_def - max(0.0, h_pri_prereg - rank1_sepi_prereg)) <= 1e-5,
        f"Static Rank-1 deficit mismatch: {static_def}",
        code="P0_STATIC_ANCHOR_INVALID",
    )
    _require(abs(static_rank - 1.0) <= 1e-5, f"Static Rank-1 rank mismatch: {static_rank}", code="P0_STATIC_ANCHOR_INVALID")
    _require(static_cf == 1.0, f"Static Rank-1 collapse frac mismatch: {static_cf}", code="P0_STATIC_ANCHOR_INVALID")

    p0_dir_raw = _req_dict(_get_key(p0_raw, "direct_dynamics", "probe0"), "probe0.direct_dynamics")
    p0_mlp_raw = _req_dict(_get_key(p0_raw, "mlp_dynamics", "probe0"), "probe0.mlp_dynamics")
    p0_dir_fields = (
        "final_effective_rank",
        "final_antipodal_collapse_frac",
        "final_nn_max_abs_cos_gt99_frac",
        "final_anna_loss",
        "final_sepi_cov_bits",
        "final_log2_det_bits",
        "delta_sepi_from_init",
    )
    p0_mlp_fields = (
        "final_effective_rank",
        "final_antipodal_collapse_frac",
        "final_sepi_cov_bits",
        "final_log2_det_bits",
    )
    p0_summary: dict[str, Any] = {
        "static_exact_rank1_check": {
            "anna_loss_at_eps0": static_anna,
            "sepi_cov_bits_at_eps0": static_sepi,
            "hinge_deficit_primary_at_eps0": static_def,
            "effective_rank_at_eps0": static_rank,
            "antipodal_collapse_frac_at_eps0": static_cf,
            "static_anchor_verified": True,
        },
        "protocol_notes": {
            "direct_lr_preregistered": p0_direct_lr,
            "mlp_lr_s229_inherited": PROBE0_MLP_LR_S229_INHERITED,
            "note": (
                f"Direct dynamics use PREREG.json probe0_rank1_collapse.lr={p0_direct_lr}; "
                f"Sub-probe 0b 2-layer MLP uses inherited Track S229 constant mlp_lr={PROBE0_MLP_LR_S229_INHERITED} "
                f"(omitted from locked PREREG.json)."
            ),
        },
        "direct_arms": {},
        "mlp_arms": {},
    }

    p0_dir_ranks: dict[str, list[float]] = {}
    p0_dir_cfs: dict[str, list[float]] = {}
    for arm in p0_arms:
        dmap = _validate_seed_map(p0_dir_raw, arm, seed_strs, p0_dir_fields, "probe0.direct")
        ranks = [_req_rank(dmap[s]["final_effective_rank"], f"p0.dir.{arm}.{s}.rank", "P0_RANK_RANGE") for s in seed_strs]
        cfs = [_req_prob(dmap[s]["final_antipodal_collapse_frac"], f"p0.dir.{arm}.{s}.cf", "P0_FRAC_RANGE") for s in seed_strs]
        nn99 = [_req_prob(dmap[s]["final_nn_max_abs_cos_gt99_frac"], f"p0.dir.{arm}.{s}.nn99", "P0_FRAC_RANGE") for s in seed_strs]
        aloss = [_req_nonneg(dmap[s]["final_anna_loss"], f"p0.dir.{arm}.{s}.aloss", "P0_LOSS_RANGE") for s in seed_strs]
        sepis = [_req_nonneg(dmap[s]["final_sepi_cov_bits"], f"p0.dir.{arm}.{s}.sepi", "P0_BITS_RANGE") for s in seed_strs]
        ldets = [_req_nonneg(dmap[s]["final_log2_det_bits"], f"p0.dir.{arm}.{s}.ldet", "P0_BITS_RANGE") for s in seed_strs]
        dsepis = [_req_num(dmap[s]["delta_sepi_from_init"], f"p0.dir.{arm}.{s}.dsepi") for s in seed_strs]
        p0_dir_ranks[arm] = ranks
        p0_dir_cfs[arm] = cfs
        p0_summary["direct_arms"][arm] = {
            "effective_rank_mean": _mean(ranks),
            "effective_rank_std": _sample_std(ranks),
            "effective_rank_min": min(ranks),
            "effective_rank_per_seed": ranks,
            "collapse_frac_mean": _mean(cfs),
            "collapse_frac_max": max(cfs),
            "collapse_frac_min": min(cfs),
            "nn99_mean": _mean(nn99),
            "anna_loss_mean": _mean(aloss),
            "sepi_cov_bits_mean": _mean(sepis),
            "log2_det_bits_mean": _mean(ldets),
            "delta_sepi_mean": _mean(dsepis),
        }

        mmap = _validate_seed_map(p0_mlp_raw, arm, seed_strs, p0_mlp_fields, "probe0.mlp")
        mranks = [_req_rank(mmap[s]["final_effective_rank"], f"p0.mlp.{arm}.{s}.rank", "P0_RANK_RANGE") for s in seed_strs]
        mcfs = [_req_prob(mmap[s]["final_antipodal_collapse_frac"], f"p0.mlp.{arm}.{s}.cf", "P0_FRAC_RANGE") for s in seed_strs]
        msepis = [_req_nonneg(mmap[s]["final_sepi_cov_bits"], f"p0.mlp.{arm}.{s}.sepi", "P0_BITS_RANGE") for s in seed_strs]
        mldets = [_req_nonneg(mmap[s]["final_log2_det_bits"], f"p0.mlp.{arm}.{s}.ldet", "P0_BITS_RANGE") for s in seed_strs]
        p0_summary["mlp_arms"][arm] = {
            "effective_rank_mean": _mean(mranks),
            "effective_rank_std": _sample_std(mranks),
            "collapse_frac_mean": _mean(mcfs),
            "sepi_cov_bits_mean": _mean(msepis),
            "log2_det_bits_mean": _mean(mldets),
        }

    # --- Task 1 (Modular Addition Grokking (a + b) mod p) ---
    t1_cfg = _req_dict(_get_key(prereg, "task1_grokking", "prereg"), "task1")
    t1_modulus = _req_int(_get_key(t1_cfg, "modulus", "t1"), "t1.modulus")
    t1_train_frac = _req_num(_get_key(t1_cfg, "train_fraction", "t1"), "t1.train_fraction")
    t1_arms = [_req_str(a, "t1.arms[]") for a in _req_list(_get_key(t1_cfg, "arms", "t1"), "t1.arms")]
    t1_max_steps = _req_int(_get_key(t1_cfg, "max_steps", "t1"), "t1.max_steps")
    t1_eval_every = _req_int(_get_key(t1_cfg, "eval_every_steps", "t1"), "t1.eval_every_steps")
    _require(t1_eval_every >= 1, "t1.eval_every_steps < 1", code="PREREG_BAD_TASK_CFG")
    t1_raw = _req_dict(_get_key(out, "task1_grokking", "outcomes"), "outcomes.task1")
    t1_fields = (
        "steps_to_grok",
        "steps_to_grok_99",
        "final_val_acc",
        "final_train_acc",
        "final_effective_rank",
        "final_antipodal_collapse_frac",
        "final_sepi_cov_bits",
        "final_log2_det_bits",
    )
    t1_summary: dict[str, Any] = {"arms": {}}
    t1_eff_steps: dict[str, list[float]] = {}
    t1_final_acc: dict[str, list[float]] = {}
    t1_grok_count: dict[str, int] = {}
    t1_ranks: dict[str, list[float]] = {}

    for arm in t1_arms:
        amap = _validate_seed_map(t1_raw, arm, seed_strs, t1_fields, "task1")
        raw_steps: list[int | None] = []
        raw_steps_99: list[int | None] = []
        eff_steps: list[float] = []
        vaccs: list[float] = []
        taccs: list[float] = []
        ranks: list[float] = []
        cfs: list[float] = []
        sepis: list[float] = []
        ldets: list[float] = []
        for s in seed_strs:
            rec = amap[s]
            st = rec["steps_to_grok"]
            if st is None:
                raw_steps.append(None)
                eff_steps.append(float(t1_max_steps))
            else:
                st_i = _req_int(st, f"t1.{arm}.{s}.steps_to_grok")
                _require(1 <= st_i <= t1_max_steps, f"steps_to_grok out of range: {st_i}", code="T1_STEPS_RANGE")
                _require(
                    (st_i % t1_eval_every == 0) or (st_i == t1_max_steps),
                    f"steps_to_grok {st_i} not aligned with eval_every_steps={t1_eval_every} or max_steps={t1_max_steps}",
                    code="T1_STEPS_CADENCE",
                )
                raw_steps.append(st_i)
                eff_steps.append(float(st_i))
            st99 = rec["steps_to_grok_99"]
            if st99 is None:
                raw_steps_99.append(None)
                _require(st is None, f"steps_to_grok={st} requires non-None steps_to_grok_99", code="T1_STEPS_ORDER")
            else:
                st99_i = _req_int(st99, f"t1.{arm}.{s}.steps_to_grok_99")
                _require(1 <= st99_i <= t1_max_steps, f"steps_to_grok_99 out of range: {st99_i}", code="T1_STEPS_RANGE")
                _require(
                    (st99_i % t1_eval_every == 0) or (st99_i == t1_max_steps),
                    f"steps_to_grok_99 {st99_i} not aligned with eval_every_steps={t1_eval_every} or max_steps={t1_max_steps}",
                    code="T1_STEPS_CADENCE",
                )
                if st is not None:
                    _require(st99_i <= int(st), f"Inconsistent grok steps: 99%={st99_i} > 99.5%={st}", code="T1_STEPS_ORDER")
                raw_steps_99.append(st99_i)
            va = _req_num(rec["final_val_acc"], f"t1.{arm}.{s}.val_acc")
            ta = _req_num(rec["final_train_acc"], f"t1.{arm}.{s}.train_acc")
            _require(0.0 <= va <= 1.0 and 0.0 <= ta <= 1.0, "Acc out of [0,1]", code="T1_ACC_RANGE")
            vaccs.append(va)
            taccs.append(ta)
            ranks.append(_req_rank(rec["final_effective_rank"], f"t1.{arm}.{s}.rank", "T1_RANK_RANGE"))
            cfs.append(_req_prob(rec["final_antipodal_collapse_frac"], f"t1.{arm}.{s}.cf", "T1_FRAC_RANGE"))
            sepis.append(_req_nonneg(rec["final_sepi_cov_bits"], f"t1.{arm}.{s}.sepi", "T1_BITS_RANGE"))
            ldets.append(_req_nonneg(rec["final_log2_det_bits"], f"t1.{arm}.{s}.ldet", "T1_BITS_RANGE"))

        gc_cnt = sum(1 for x in raw_steps if x is not None)
        t1_eff_steps[arm] = eff_steps
        t1_final_acc[arm] = vaccs
        t1_grok_count[arm] = gc_cnt
        t1_ranks[arm] = ranks
        t1_summary["arms"][arm] = {
            "grokked_count": gc_cnt,
            "steps_to_grok_per_seed": raw_steps,
            "steps_to_grok_99_per_seed": raw_steps_99,
            "effective_steps_mean": _mean(eff_steps),
            "effective_steps_std": _sample_std(eff_steps),
            "final_val_acc_mean": _mean(vaccs),
            "final_val_acc_std": _sample_std(vaccs),
            "final_val_acc_min": min(vaccs),
            "final_val_acc_max": max(vaccs),
            "final_val_acc_per_seed": vaccs,
            "final_train_acc_mean": _mean(taccs),
            "effective_rank_mean": _mean(ranks),
            "effective_rank_std": _sample_std(ranks),
            "collapse_frac_mean": _mean(cfs),
            "sepi_cov_bits_mean": _mean(sepis),
            "log2_det_bits_mean": _mean(ldets),
        }

    # --- Task 2 (Continuous Torus/Sphere Manifold AE) ---
    t2_cfg = _req_dict(_get_key(prereg, "task2_manifold_ae", "prereg"), "task2")
    t2_unit_grad = _req_bool(_get_key(t2_cfg, "anna_unit_grad", "t2"), "t2.anna_unit_grad")
    t2_r_start = _req_int(_get_key(t2_cfg, "reg_ramp_start", "t2"), "t2.reg_ramp_start")
    t2_max_steps = _req_int(_get_key(t2_cfg, "max_steps", "t2"), "t2.max_steps")
    t2_arms = [_req_str(a, "t2.arms[]") for a in _req_list(_get_key(t2_cfg, "arms", "t2"), "t2.arms")]
    t2_raw = _req_dict(_get_key(out, "task2_manifold_ae", "outcomes"), "outcomes.task2")
    t2_fields = (
        "val_mse",
        "val_manifold_dirichlet",
        "val_anna_dirichlet",
        "val_reflection_symmetry",
        "val_effective_rank",
        "val_bottleneck_effective_rank",
        "val_antipodal_collapse_frac",
        "val_sepi_cov_bits",
        "val_log2_det_bits",
    )
    t2_summary: dict[str, Any] = {
        "protocol_notes": {
            "anna_unit_grad": t2_unit_grad,
            "reg_ramp_start": t2_r_start,
            "max_steps": t2_max_steps,
            "note": (
                f"anna_unit_grad={t2_unit_grad} normalizes gradients globally on steps 1..{t2_max_steps} "
                f"for all regularized arms (including pre-ramp steps 1..{t2_r_start - 1}), matching upstream "
                "anna/train.py and accounting for the ~0.0025 regularized MSE floor vs BASELINE_STD."
            ),
        },
        "arms": {},
    }
    t2_mse: dict[str, list[float]] = {}
    t2_dir: dict[str, list[float]] = {}
    t2_ranks: dict[str, list[float]] = {}
    t2_b_ranks: dict[str, list[float]] = {}
    t2_cfs: dict[str, list[float]] = {}

    for arm in t2_arms:
        amap = _validate_seed_map(t2_raw, arm, seed_strs, t2_fields, "task2")
        mses = [_req_nonneg(amap[s]["val_mse"], f"t2.{arm}.{s}.mse", "T2_NEG_MSE") for s in seed_strs]
        dirs = [_req_nonneg(amap[s]["val_manifold_dirichlet"], f"t2.{arm}.{s}.mdir", "T2_DIRICHLET_RANGE") for s in seed_strs]
        adirs = [_req_nonneg(amap[s]["val_anna_dirichlet"], f"t2.{arm}.{s}.adir", "T2_DIRICHLET_RANGE") for s in seed_strs]
        syms = [_req_cos(amap[s]["val_reflection_symmetry"], f"t2.{arm}.{s}.sym", "T2_SYMMETRY_RANGE") for s in seed_strs]
        ranks = [_req_rank(amap[s]["val_effective_rank"], f"t2.{arm}.{s}.rank", "T2_RANK_RANGE") for s in seed_strs]
        branks = [_req_rank(amap[s]["val_bottleneck_effective_rank"], f"t2.{arm}.{s}.brank", "T2_RANK_RANGE") for s in seed_strs]
        cfs = [_req_prob(amap[s]["val_antipodal_collapse_frac"], f"t2.{arm}.{s}.cf", "T2_FRAC_RANGE") for s in seed_strs]
        sepis = [_req_nonneg(amap[s]["val_sepi_cov_bits"], f"t2.{arm}.{s}.sepi", "T2_BITS_RANGE") for s in seed_strs]
        ldets = [_req_nonneg(amap[s]["val_log2_det_bits"], f"t2.{arm}.{s}.ldet", "T2_BITS_RANGE") for s in seed_strs]
        t2_mse[arm] = mses
        t2_dir[arm] = dirs
        t2_ranks[arm] = ranks
        t2_b_ranks[arm] = branks
        t2_cfs[arm] = cfs
        t2_summary["arms"][arm] = {
            "val_mse_mean": _mean(mses),
            "val_mse_std": _sample_std(mses),
            "val_mse_per_seed": mses,
            "manifold_dirichlet_mean": _mean(dirs),
            "manifold_dirichlet_std": _sample_std(dirs),
            "manifold_dirichlet_per_seed": dirs,
            "anna_dirichlet_mean": _mean(adirs),
            "reflection_symmetry_mean": _mean(syms),
            "effective_rank_mean": _mean(ranks),
            "effective_rank_std": _sample_std(ranks),
            "effective_rank_per_seed": ranks,
            "bottleneck_effective_rank_mean": _mean(branks),
            "collapse_frac_mean": _mean(cfs),
            "sepi_cov_bits_mean": _mean(sepis),
            "log2_det_bits_mean": _mean(ldets),
        }

    # --- Hardware & NVML Verification ---
    hw_raw = _req_dict(_get_key(out, "hardware", "outcomes"), "outcomes.hardware")
    gpu_name = _req_str(_get_key(hw_raw, "cuda_device_name", "hardware"), "hardware.cuda_device_name")
    peak_vram_bytes = _req_int(_get_key(hw_raw, "peak_vram_bytes", "hardware"), "hardware.peak_vram_bytes")
    peak_vram_gib = _req_num(_get_key(hw_raw, "peak_vram_gib", "hardware"), "hardware.peak_vram_gib")
    cuda_alloc_after = _req_int(_get_key(hw_raw, "cuda_alloc_after_bytes", "hardware"), "hardware.cuda_alloc_after_bytes")
    _require(peak_vram_bytes >= 0 and peak_vram_gib >= 0.0 and cuda_alloc_after >= 0, "Negative hardware metric", code="HW_RANGE")
    _require(abs(peak_vram_gib - float(peak_vram_bytes) / float(1024 ** 3)) < 1e-6, "VRAM bytes/GiB mismatch", code="HW_VRAM_MISMATCH")

    nvml_raw = _req_dict(_get_key(out, "nvml_telemetry", "outcomes"), "outcomes.nvml_telemetry")
    nvml_ver = verify_nvml_telemetry(nvml_raw, prereg)

    # --- Kill Gates (Exact PREREG Binding) ---
    kgs = _req_dict(_get_key(prereg, "kill_gates", "prereg"), "kill_gates")
    kg1_cfg = _req_dict(_get_key(kgs, "KG-1", "kill_gates"), "KG-1")
    kg2_cfg = _req_dict(_get_key(kgs, "KG-2", "kill_gates"), "KG-2")
    kg3_cfg = _req_dict(_get_key(kgs, "KG-3", "kill_gates"), "KG-3")
    kg4_cfg = _req_dict(_get_key(kgs, "KG-4", "kill_gates"), "KG-4")

    # KG-1: Rank-1 Collapse Immunity Without Ambient Over-Inflation (strictly aligned with locked PREREG.json)
    cand = "ANNA_HINGED_FLOOR"
    uncon = "ANNA_EPI_UNCONSTRAINED"
    anna = "ANNA_ORIG"
    base = "BASELINE_STD"
    ws_arm = "R5_WRONG_SIGN_HINGE"
    shuf_arm = "R5_SHUFFLED_LABELS"

    p0_cand_cf_max = max(p0_dir_cfs[cand])
    p0_cand_rank_min = min(p0_dir_ranks[cand])
    p0_min_rank_req = float(r_floor_pri) * _req_num(_get_key(kg1_cfg, "cand_min_rank_floor_ratio", "KG-1"), "KG-1.rank_ratio")
    p0_anna_cf_min = min(p0_dir_cfs[anna])
    p0_anna_rank_max = max(p0_dir_ranks[anna])
    p0_ws_cf_min = min(p0_dir_cfs[ws_arm])
    p0_ws_rank_mean = _mean(p0_dir_ranks[ws_arm])
    max_rank_ratio = _req_num(_get_key(kg1_cfg, "task2_max_rank_ratio_vs_unconstrained", "KG-1"), "KG-1.task2_ratio")
    kg1_alpha = _req_num(_get_key(kg1_cfg, "task2_rank_ratio_alpha", "KG-1"), "KG-1.alpha")

    t2_rank_ratio = _mean(t2_ranks[cand]) / max(1e-12, _mean(t2_ranks[uncon]))
    t2_scaled_uncon = [max_rank_ratio * u for u in t2_ranks[uncon]]
    t2_rank_margin_t = {
        **paired_one_sided_t_test_lt(t2_ranks[cand], t2_scaled_uncon),
        "hypothesis": f"mean(r_hinged - {max_rank_ratio} * r_unconstrained) < 0",
    }
    t2_rank_raw_t = {
        **paired_one_sided_t_test_lt(t2_ranks[cand], t2_ranks[uncon]),
        "hypothesis": "mean(r_hinged - r_unconstrained) < 0",
    }
    t2_per_seed_ratios = [c / max(1e-12, u) for c, u in zip(t2_ranks[cand], t2_ranks[uncon])]

    kg1_p0_cand_cf_ok = p0_cand_cf_max <= _req_num(_get_key(kg1_cfg, "cand_max_collapse_frac", "KG-1"), "KG-1.cand_cf")
    kg1_p0_cand_rank_ok = p0_cand_rank_min >= p0_min_rank_req
    kg1_p0_anna_ok = p0_anna_cf_min >= _req_num(_get_key(kg1_cfg, "anna_r5_min_collapse_frac", "KG-1"), "KG-1.anna_cf")
    kg1_p0_ws_ok = p0_ws_cf_min > _req_num(_get_key(kg1_cfg, "wrong_sign_r5_min_collapse_frac", "KG-1"), "KG-1.ws_cf")
    kg1_t2_anti_inflate_ok = (
        (t2_rank_ratio < max_rank_ratio)
        and (t2_rank_margin_t["p_value"] < kg1_alpha)
        and (not t2_rank_margin_t["zero_variance"])
    )
    kg1_pass = bool(
        kg1_p0_cand_cf_ok
        and kg1_p0_cand_rank_ok
        and kg1_p0_anna_ok
        and kg1_p0_ws_ok
        and kg1_t2_anti_inflate_ok
    )

    # KG-2: Task 1 Grokking Restored & Beats Baseline
    min_val_acc_req = _req_num(_get_key(kg2_cfg, "min_final_val_acc", "KG-2"), "KG-2.min_final_val_acc")
    shuf_max_req = _req_num(_get_key(kg2_cfg, "max_shuffled_label_val_acc", "KG-2"), "KG-2.max_shuf")
    t1_cand_steps_mean = _mean(t1_eff_steps[cand])
    t1_base_steps_mean = _mean(t1_eff_steps[base])
    t1_anna_steps_mean = _mean(t1_eff_steps[anna])
    t1_cand_acc_min = min(t1_final_acc[cand])
    t1_shuf_acc_max = max(t1_final_acc[shuf_arm])
    t1_steps_vs_base_t = paired_one_sided_t_test_lt(t1_eff_steps[cand], t1_eff_steps[base])

    n_seeds = len(seeds)
    kg2_grok_3of3 = (t1_grok_count[cand] == n_seeds)
    kg2_acc_all_seeds = (t1_cand_acc_min >= min_val_acc_req)
    kg2_faster_base = (t1_cand_steps_mean < t1_base_steps_mean)
    kg2_shuf_chance = (t1_shuf_acc_max < shuf_max_req and t1_grok_count[shuf_arm] == 0)
    kg2_pass = bool(kg2_grok_3of3 and kg2_acc_all_seeds and kg2_faster_base and kg2_shuf_chance)

    # KG-3: Task 2 Pareto Win Over BOTH ANNA_ORIG AND ANNA_EPI_UNCONSTRAINED
    min_mse_red_uncon = _req_num(_get_key(kg3_cfg, "min_mse_reduction_vs_unconstrained", "KG-3"), "KG-3.mse_uncon")
    min_dir_red_uncon = _req_num(_get_key(kg3_cfg, "min_edir_reduction_vs_unconstrained", "KG-3"), "KG-3.dir_uncon")
    min_mse_red_anna = _req_num(_get_key(kg3_cfg, "min_mse_reduction_vs_anna", "KG-3"), "KG-3.mse_anna")

    mse_cand_mean = _mean(t2_mse[cand])
    mse_uncon_mean = _mean(t2_mse[uncon])
    mse_anna_mean = _mean(t2_mse[anna])
    mse_base_mean = _mean(t2_mse[base])
    mse_ws_mean = _mean(t2_mse[ws_arm])

    dir_cand_mean = _mean(t2_dir[cand])
    dir_uncon_mean = _mean(t2_dir[uncon])
    dir_anna_mean = _mean(t2_dir[anna])
    dir_base_mean = _mean(t2_dir[base])

    mse_red_vs_uncon = (mse_uncon_mean - mse_cand_mean) / max(1e-12, mse_uncon_mean)
    dir_red_vs_uncon = (dir_uncon_mean - dir_cand_mean) / max(1e-12, dir_uncon_mean)
    mse_red_vs_anna = (mse_anna_mean - mse_cand_mean) / max(1e-12, mse_anna_mean)

    t2_mse_vs_uncon_t = paired_one_sided_t_test_lt(t2_mse[cand], t2_mse[uncon])
    t2_dir_vs_uncon_t = paired_one_sided_t_test_lt(t2_dir[cand], t2_dir[uncon])
    t2_mse_vs_anna_t = paired_one_sided_t_test_lt(t2_mse[cand], t2_mse[anna])
    t2_dir_vs_base_t = paired_one_sided_t_test_lt(t2_dir[cand], t2_dir[base])

    kg3_beats_uncon_mse = (
        mse_red_vs_uncon >= min_mse_red_uncon
        and all(c < u for c, u in zip(t2_mse[cand], t2_mse[uncon]))
    )
    kg3_beats_uncon_dir = (
        dir_red_vs_uncon >= min_dir_red_uncon
        and all(c < u for c, u in zip(t2_dir[cand], t2_dir[uncon]))
    )
    kg3_beats_anna_mse = (
        mse_red_vs_anna >= min_mse_red_anna
        and all(c < a for c, a in zip(t2_mse[cand], t2_mse[anna]))
    )
    kg3_beats_base_dir = (
        dir_cand_mean < dir_base_mean
        and all(c < b for c, b in zip(t2_dir[cand], t2_dir[base]))
    )
    kg3_ws_fails = (mse_ws_mean > mse_cand_mean) and (_mean(t2_cfs[ws_arm]) > _mean(t2_cfs[cand]))
    kg3_pass = bool(
        kg3_beats_uncon_mse
        and kg3_beats_uncon_dir
        and kg3_beats_anna_mse
        and kg3_beats_base_dir
        and kg3_ws_fails
    )

    # KG-4: Hardware, NVML & Hygiene
    max_vram = _req_num(_get_key(kg4_cfg, "peak_vram_max_gib", "KG-4"), "KG-4.peak_vram_max_gib")
    req_alloc = _req_int(_get_key(kg4_cfg, "cuda_alloc_after_bytes_required", "KG-4"), "KG-4.cuda_alloc_after")
    min_r5 = _req_int(_get_key(kg4_cfg, "min_r5_closure_probes", "KG-4"), "KG-4.min_r5_closure_probes")
    hyg_ok = bool(hygiene.get("ast_clean") is True and hygiene.get("dir_hygiene_clean") is True)
    r5_ok = bool(r5_probes.get("all_passed") is True and int(r5_probes.get("passed_count", 0)) >= min_r5)
    kg4_vram_ok = (0.0 < peak_vram_gib <= max_vram)
    kg4_teardown_ok = (cuda_alloc_after == req_alloc)
    kg4_nvml_ok = bool(nvml_ver["verified_complete"] is True)
    kg4_exact_q_ok = bool(exact_q["all_passed"] is True)
    kg4_pass = bool(kg4_vram_ok and kg4_teardown_ok and kg4_nvml_ok and kg4_exact_q_ok and r5_ok and hyg_ok)

    overall_pass = bool(kg1_pass and kg2_pass and kg3_pass and kg4_pass)
    decision = "PROMOTE_TO_STAGE2" if overall_pass else "FALSIFIED"

    # Secondary spec (ANNA_HINGED_MOD, r_floor_mod) diagnostic summary
    mod_arm = "ANNA_HINGED_MOD"
    mod_diag = {
        "r_floor": r_floor_mod,
        "probe0_rank_mean": _mean(p0_dir_ranks[mod_arm]),
        "probe0_collapse_frac_max": max(p0_dir_cfs[mod_arm]),
        "task1_grokked_count": t1_grok_count[mod_arm],
        "task1_effective_steps_mean": _mean(t1_eff_steps[mod_arm]),
        "task1_final_val_acc_min": min(t1_final_acc[mod_arm]),
        "task2_mse_mean": _mean(t2_mse[mod_arm]),
        "task2_mse_reduction_vs_anna": (mse_anna_mean - _mean(t2_mse[mod_arm])) / max(1e-12, mse_anna_mean),
        "task2_dirichlet_mean": _mean(t2_dir[mod_arm]),
        "task2_effective_rank_mean": _mean(t2_ranks[mod_arm]),
        "task2_bottleneck_rank_mean": _mean(t2_b_ranks[mod_arm]),
    }

    t1_tr_pct = int(round(100.0 * t1_train_frac))
    t1_va_pct = 100 - t1_tr_pct
    h_sf = exact_q["hinged_spectral_floor"]
    ce_floors = [_req_int(x, "h_sf.ce_floors[]") for x in _req_list(_get_key(h_sf, "counterexample_floors_exact_q", "h_sf"), "counterexample_floors_exact_q")]
    bd_floors = [_req_int(x, "h_sf.bd_floors[]") for x in _req_list(_get_key(h_sf, "equality_boundary_floors_exact_q", "h_sf"), "equality_boundary_floors_exact_q")]
    gf_floors = [r_floor_pri, r_floor_mod]

    return {
        "schema": "aletheia.track_s230.stage1_verdict.v1",
        "track_id": track_id,
        "experiment_id": experiment_id,
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "decision": decision,
        "overall_pass": overall_pass,
        "prereg_context": {
            "seeds": seeds,
            "n_seeds": n_seeds,
            "r_floor_primary": r_floor_pri,
            "r_floor_mod": r_floor_mod,
            "probe0_n_samples": p0_n_samples,
            "probe0_dim": p0_dim,
            "task1_modulus": t1_modulus,
            "task1_split_label": f"{t1_tr_pct}/{t1_va_pct}",
        },
        "analytical_guarantee_scope": {
            "locked_prereg_claim_preserved_verbatim": True,
            "counterexample_floors_exact_q": ce_floors,
            "equality_boundary_floors_exact_q": bd_floors,
            "guaranteed_floors_exact_q": gf_floors,
            "hard_rank_guarantee": (
                "For unit-norm rows ||z_i||_2 = 1 (so tr(Cov(Z)) = 1, enforced via _col_bn_sphere), "
                "S_epi(Z) >= H_min(r_floor, eta) => rank(Cov(Z)) >= r_floor holds unconditionally for all "
                "r_floor >= 1 and d >= r_floor by concavity of log2(1 + eta * lambda)."
            ),
            "entropy_rank_r_eff_nonconcavity_regime": (
                f"For entropy-rank r_eff = exp(H) and phi(t) = 0.5*e^t*log2(1 + 10*e^{{-t}}) (t = -ln p in [0, inf)), "
                f"phi''(t) > 0 strictly on ALL of t in (0, 1] (verified in-script via pure-Q bound phi''(t) > {h_sf['phi_pp_0_1_lb']}); "
                f"phi''(t) changes sign on t in [0, inf) (p = e^{{-t}} in (0, 1]) only at the inflection root "
                f"t* approx 1.53128 > 1 ({h_sf['phi_pp_inflection_t_bracket']}, r* approx 4.6241, {h_sf['phi_pp_inflection_r_bracket']}), "
                f"so phi(t) is strictly convex for all r < r* (while for g_r(p) := -h_r(p) = ln(1+10p) - c1_r*p + c2_r*p*ln(p), "
                f"g_10''(p) and g_6''(p) sign changes on p in (0, 1] are what "
                f"the in-script two-branch tangent proofs verify). Consequently, global concavity breaks at small floors: "
                f"strict r_eff < r_floor counterexamples at r_floor in {{{', '.join(str(x) for x in ce_floors)}}} "
                f"[r_floor=2 ({h_sf['r2_witness_spectrum']}, r_eff<2 via 9^9<2^9*7^7, "
                f"det={h_sf['r2_witness_det_exact']}>{h_sf['r2_iso_det_exact']}); "
                f"r_floor=3 ({h_sf['r3_witness_spectrum']}, r_eff<3 via 8^8<3^8*5^5, "
                f"det={h_sf['r3_witness_det_exact']}>{h_sf['r3_iso_det_exact']})] "
                f"and exact r_eff = {h_sf['r4_exact_boundary_r_eff']} equality non-concavity boundary at "
                f"r_floor in {{{', '.join(str(x) for x in bd_floors)}}} "
                f"[r_floor=4 ({h_sf['r4_witness_spectrum']}, r_eff=4 via 8^8=4^8*4^4, "
                f"det={h_sf['r4_skewed_boundary_det_exact']}>{h_sf['r4_iso_det_exact']})]."
            ),
            "entropy_rank_preregistered_floors": (
                f"Both preregistered floors r_floor in {{{r_floor_pri}, {r_floor_mod}}} are proved unconditionally for "
                f"every d >= r_floor in-script via pure-Q atanh interval bounds and g_r''(p) inflection checks where "
                f"g_r(p) := -h_r(p) = ln(1+10p) - c1_r*p + c2_r*p*ln(p) "
                f"(g_r_second_deriv_inflection_verified={h_sf['g_r_second_deriv_inflection_verified']}): "
                f"r_floor={r_floor_mod} (H_min={h_mod_prereg:.1f} bits, r10_analytical_proved={h_sf['r10_analytical_proved']}, "
                f"h10(1)=-g10(1)>{h_sf['r10_h1_margin_lb']}) via global tangent bound ln(1+10p) <= c1_10*p - c2_10*p*ln(p); "
                f"r_floor={r_floor_pri} (H_min={h_pri_prereg:.4f} bits, r6_analytical_proved={h_sf['r6_analytical_proved']}, "
                f"cutoff={h_sf['r6_branch_cutoff_q']}, branch_B<{h_sf['r6_case_b_margin_ub']}) via two-branch exact-Q "
                f"tangent proof plus exact-Q 2-level sweep ({h_sf['r6_sweep_counterexamples']}/{h_sf['r6_sweep_feasible']} "
                f"feasible counterexamples out of {h_sf['r6_sweep_checked']} spectra, det_r6={h_sf['det_r6_exact']})."
            ),
        },
        "hardware": {
            "cuda_device_name": gpu_name,
            "peak_vram_bytes": peak_vram_bytes,
            "peak_vram_gib": peak_vram_gib,
            "cuda_alloc_after_bytes": cuda_alloc_after,
        },
        "nvml_telemetry": nvml_ver,
        "exact_q_proofs": exact_q,
        "hygiene": {
            "ast_clean": bool(hygiene.get("ast_clean") is True),
            "dir_hygiene_clean": bool(hygiene.get("dir_hygiene_clean") is True),
        },
        "r5_closure_probes": {
            "all_passed": bool(r5_probes.get("all_passed") is True),
            "passed_count": int(r5_probes.get("passed_count", 0)),
            "prereg_min_r5_closure_probes": min_r5,
            "prereg_scope_tag_note": (
                f"Locked PREREG tag r5_32_offline_closure_probes (min_r5_closure_probes={min_r5}) preserved verbatim "
                f"in gate_verification_scope; actual executed R5 probes={int(r5_probes.get('passed_count', 0))}"
            ),
            "probe_ids": list(r5_probes.get("probe_ids", [])),
        },
        "gate_verification_scope": gate_scope,
        "probe0_summary": p0_summary,
        "task1_summary": t1_summary,
        "task2_summary": t2_summary,
        "secondary_hinged_mod_summary": mod_diag,
        "kill_gates": {
            "KG-1": {
                "name": kg1_cfg["name"],
                "pass": kg1_pass,
                "probe0_cand_collapse_frac_max": p0_cand_cf_max,
                "probe0_cand_rank_min": p0_cand_rank_min,
                "probe0_cand_rank_required": p0_min_rank_req,
                "probe0_anna_collapse_frac_min": p0_anna_cf_min,
                "probe0_wrong_sign_collapse_frac_min": p0_ws_cf_min,
                "task2_max_rank_ratio_vs_unconstrained": max_rank_ratio,
                "task2_rank_ratio_of_means_hinged_over_uncon": t2_rank_ratio,
                "task2_rank_margin_vs_threshold_t_test": t2_rank_margin_t,
                "diagnostics": {
                    "non_gating_probe0_anna_rank_max": p0_anna_rank_max,
                    "non_gating_probe0_wrong_sign_rank_mean": p0_ws_rank_mean,
                    "non_gating_task2_rank_raw_t_test": t2_rank_raw_t,
                    "non_gating_task2_per_seed_rank_ratios": t2_per_seed_ratios,
                },
                "sub_checks": {
                    "probe0_cand_cf_ok": kg1_p0_cand_cf_ok,
                    "probe0_cand_rank_ok": kg1_p0_cand_rank_ok,
                    "probe0_anna_collapse_ok": kg1_p0_anna_ok,
                    "probe0_wrong_sign_collapse_ok": kg1_p0_ws_ok,
                    "task2_anti_inflation_ok": kg1_t2_anti_inflate_ok,
                },
            },
            "KG-2": {
                "name": kg2_cfg["name"],
                "pass": kg2_pass,
                "n_seeds": n_seeds,
                "min_final_val_acc": min_val_acc_req,
                "cand_grokked_count": t1_grok_count[cand],
                "base_grokked_count": t1_grok_count[base],
                "anna_grokked_count": t1_grok_count[anna],
                "cand_effective_steps_mean": t1_cand_steps_mean,
                "base_effective_steps_mean": t1_base_steps_mean,
                "anna_effective_steps_mean": t1_anna_steps_mean,
                "speedup_vs_base": t1_base_steps_mean / max(1.0, t1_cand_steps_mean),
                "step_ratio_vs_anna": t1_cand_steps_mean / max(1.0, t1_anna_steps_mean),
                "steps_vs_base_t_test": t1_steps_vs_base_t,
                "cand_final_val_acc_min": t1_cand_acc_min,
                "shuffled_labels_val_acc_max": t1_shuf_acc_max,
                "sub_checks": {
                    "grokked_3of3": kg2_grok_3of3,
                    "all_seeds_acc_ge_995": kg2_acc_all_seeds,
                    "strictly_faster_than_base": kg2_faster_base,
                    "shuffled_labels_at_chance": kg2_shuf_chance,
                },
            },
            "KG-3": {
                "name": kg3_cfg["name"],
                "pass": kg3_pass,
                "min_mse_reduction_vs_unconstrained": min_mse_red_uncon,
                "min_edir_reduction_vs_unconstrained": min_dir_red_uncon,
                "min_mse_reduction_vs_anna": min_mse_red_anna,
                "mse_cand_mean": mse_cand_mean,
                "mse_uncon_mean": mse_uncon_mean,
                "mse_anna_mean": mse_anna_mean,
                "mse_base_mean": mse_base_mean,
                "mse_reduction_vs_unconstrained": mse_red_vs_uncon,
                "edir_reduction_vs_unconstrained": dir_red_vs_uncon,
                "mse_reduction_vs_anna": mse_red_vs_anna,
                "edir_cand_mean": dir_cand_mean,
                "edir_uncon_mean": dir_uncon_mean,
                "edir_anna_mean": dir_anna_mean,
                "edir_base_mean": dir_base_mean,
                "mse_vs_uncon_t_test": t2_mse_vs_uncon_t,
                "edir_vs_uncon_t_test": t2_dir_vs_uncon_t,
                "mse_vs_anna_t_test": t2_mse_vs_anna_t,
                "edir_vs_base_t_test": t2_dir_vs_base_t,
                "sub_checks": {
                    "beats_uncon_mse_ge25pct": kg3_beats_uncon_mse,
                    "beats_uncon_edir_ge30pct": kg3_beats_uncon_dir,
                    "beats_anna_mse_ge15pct": kg3_beats_anna_mse,
                    "beats_base_edir_all_seeds": kg3_beats_base_dir,
                    "wrong_sign_fails": kg3_ws_fails,
                },
            },
            "KG-4": {
                "name": kg4_cfg["name"],
                "pass": kg4_pass,
                "peak_vram_gib": peak_vram_gib,
                "cuda_alloc_after_bytes": cuda_alloc_after,
                "r5_closure_probes_passed": int(r5_probes.get("passed_count", 0)),
                "sub_checks": {
                    "vram_within_2gib": kg4_vram_ok,
                    "zero_teardown_alloc": kg4_teardown_ok,
                    "nvml_complete_with_disclaimer": kg4_nvml_ok,
                    "exact_q_proofs_ok": kg4_exact_q_ok,
                    "r5_probes_ok": r5_ok,
                    "hygiene_ok": hyg_ok,
                },
            },
        },
    }


def _fmt_steps(lst: list[int | None]) -> str:
    return "/".join("NR" if x is None else str(x) for x in lst)


def _fmt_reduction_phrase(red: float) -> str:
    pct = 100.0 * red
    if pct >= 0.0:
        return f"`{pct:.2f}%` lower (`{pct:+.2f}%` reduction)"
    return f"`{abs(pct):.2f}%` higher (`{pct:+.2f}%` reduction)"


_CANONICAL_ARM_ORDER = (
    "BASELINE_STD",
    "ANNA_ORIG",
    "ANNA_EPI_UNCONSTRAINED",
    "ANNA_HINGED_FLOOR",
    "ANNA_HINGED_MOD",
    "R5_WRONG_SIGN_HINGE",
    "R5_SHUFFLED_LABELS",
)


def _ordered_arm_keys(d: dict[str, Any]) -> list[str]:
    rank = {name: i for i, name in enumerate(_CANONICAL_ARM_ORDER)}
    return sorted(d.keys(), key=lambda k: (rank.get(k, 999), k))


def render_stage1_report(v: dict[str, Any]) -> str:
    hw = v["hardware"]
    nv = v["nvml_telemetry"]
    kgs = v["kill_gates"]
    p0 = v["probe0_summary"]
    t1 = v["task1_summary"]["arms"]
    t2 = v["task2_summary"]["arms"]
    st = p0["static_exact_rank1_check"]
    ctx = v["prereg_context"]
    ags = v["analytical_guarantee_scope"]
    seeds_str = ", ".join(str(s) for s in ctx["seeds"])
    n_seeds = ctx["n_seeds"]
    r_pri = ctx["r_floor_primary"]
    kg1 = kgs["KG-1"]
    kg2 = kgs["KG-2"]
    kg3 = kgs["KG-3"]
    kg4 = kgs["KG-4"]
    acc_pct = 100.0 * kg2["min_final_val_acc"]

    lines: list[str] = [
        f"# Track {v['track_id']} Stage-1 Report (`{v['experiment_id']}`: Law-2 Steelman Hinged Spectral-Floor `ANNA + max(0, H_min - S_epi)^2`)",
        "",
        f"- **Track / Experiment:** `{v['track_id']}` (`{v['experiment_id']}`) | **Device:** `{hw['cuda_device_name']}`",
        f"- **PREREG.json SHA-256:** `{v['prereg_sha256']}` | **outcomes.json SHA-256:** `{v['outcomes_sha256']}`",
        f"- **Decision:** `{v['decision']}` (`overall_pass={v['overall_pass']}`)",
        (
            f"- **Kill Gates:** `KG-1={kg1['pass']}`, `KG-2={kg2['pass']}`, "
            f"`KG-3={kg3['pass']}`, `KG-4={kg4['pass']}`"
        ),
        "",
        f"## 1. Probe 0 — `R5_RANK1_COLLAPSE_INJECT` ({n_seeds} Seeds: `{seeds_str}`)",
        "",
        (
            f"- **Static Exact Rank-1 Check (`eps=0`):** `L_ANNA={st['anna_loss_at_eps0']:.2e}`, "
            f"`r_eff={st['effective_rank_at_eps0']:.4f}`, `collapse_frac={st['antipodal_collapse_frac_at_eps0']:.4f}`, "
            f"`S_epi_cov={st['sepi_cov_bits_at_eps0']:.3f} bits`, `deficit(r{r_pri})={st['hinge_deficit_primary_at_eps0']:.3f} bits`."
        ),
        f"- **Protocol Note:** {p0['protocol_notes']['note']}",
        "",
        f"| Arm (Direct `{ctx['probe0_n_samples']}x{ctx['probe0_dim']}` Dynamics) | Final `r_eff` | `Collapse Frac` | `NN |cos|>.99` | `L_ANNA` | `S_epi_cov (b)` | `log2 det (b)` | MLP `r_eff` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for arm in _ordered_arm_keys(p0["direct_arms"]):
        d = p0["direct_arms"][arm]
        m = p0["mlp_arms"][arm]
        lines.append(
            f"| `{arm}` | `{d['effective_rank_mean']:.3f} +/- {d['effective_rank_std']:.3f}` | "
            f"`{d['collapse_frac_mean']:.4f}` | `{d['nn99_mean']:.4f}` | `{d['anna_loss_mean']:.5f}` | "
            f"`{d['sepi_cov_bits_mean']:.3f}` | `{d['log2_det_bits_mean']:.3f}` | `{m['effective_rank_mean']:.3f}` |"
        )

    lines.extend([
        "",
        f"## 2. Task 1 — Modular Addition Grokking `(a + b) mod {ctx['task1_modulus']}` (`{ctx['task1_split_label']}` Split, {n_seeds} Seeds)",
        "",
        f"| Arm | Grokked (`>={acc_pct:.1f}%`) | Mean Steps (Eff) | Per-Seed (`>={acc_pct:.1f}%`) | Final Val Acc | Min Seed Acc | Final `r_eff` | `S_epi_cov (b)` | `CF` |",
        "|---|---:|---:|---|---:|---:|---:|---:|---:|",
    ])
    for arm in _ordered_arm_keys(t1):
        d = t1[arm]
        lines.append(
            f"| `{arm}` | `{d['grokked_count']}/{n_seeds}` | `{d['effective_steps_mean']:.1f} +/- {d['effective_steps_std']:.1f}` | "
            f"`{_fmt_steps(d['steps_to_grok_per_seed'])}` | `{100.0 * d['final_val_acc_mean']:.2f}% +/- {100.0 * d['final_val_acc_std']:.2f}%` | "
            f"`{100.0 * d['final_val_acc_min']:.2f}%` | `{d['effective_rank_mean']:.2f} +/- {d['effective_rank_std']:.2f}` | "
            f"`{d['sepi_cov_bits_mean']:.3f}` | `{d['collapse_frac_mean']:.4f}` |"
        )

    lines.extend([
        "",
        f"## 3. Task 2 — Continuous Torus/Sphere Multi-Scale Manifold Autoencoding ({n_seeds} Seeds)",
        "",
        f"- **Protocol Note:** {v['task2_summary']['protocol_notes']['note']}",
        "",
        "| Arm | Held-Out MSE | Intrinsic `E_Dir` | Self `ANNA E_Dir` | Refl Sym | Encoder `r_eff` | Bottleneck `r_eff` | `S_epi_cov (b)` | `CF` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for arm in _ordered_arm_keys(t2):
        d = t2[arm]
        lines.append(
            f"| `{arm}` | `{d['val_mse_mean']:.5f} +/- {d['val_mse_std']:.5f}` | "
            f"`{d['manifold_dirichlet_mean']:.4f} +/- {d['manifold_dirichlet_std']:.4f}` | "
            f"`{d['anna_dirichlet_mean']:.4f}` | `{d['reflection_symmetry_mean']:.4f}` | "
            f"`{d['effective_rank_mean']:.2f} +/- {d['effective_rank_std']:.2f}` | `{d['bottleneck_effective_rank_mean']:.2f}` | "
            f"`{d['sepi_cov_bits_mean']:.3f}` | `{d['collapse_frac_mean']:.4f}` |"
        )

    max_rr = kg1["task2_max_rank_ratio_vs_unconstrained"]
    req_mse_u = 100.0 * kg3["min_mse_reduction_vs_unconstrained"]
    req_dir_u = 100.0 * kg3["min_edir_reduction_vs_unconstrained"]
    req_mse_a = 100.0 * kg3["min_mse_reduction_vs_anna"]
    lines.extend([
        "",
        "## 4. Preregistered Kill Gates (`KG-1..KG-4`)",
        "",
        (
            f"- **`KG-1` (`{kg1['pass']}`):** Probe 0 `ANNA_HINGED_FLOOR` `cf_max={kg1['probe0_cand_collapse_frac_max']:.4f}`, "
            f"`r_min={kg1['probe0_cand_rank_min']:.3f}` (req `>={kg1['probe0_cand_rank_required']:.1f}`) vs "
            f"`ANNA_ORIG` `cf_min={kg1['probe0_anna_collapse_frac_min']:.4f}` & `R5_WRONG_SIGN_HINGE` `cf_min={kg1['probe0_wrong_sign_collapse_frac_min']:.4f}`; "
            f"Task 2 `r_hinged/r_uncon={kg1['task2_rank_ratio_of_means_hinged_over_uncon']:.3f}` "
            f"(`<{max_rr}`, margin `p={kg1['task2_rank_margin_vs_threshold_t_test']['p_value']:.5f}`)."
        ),
        (
            f"- **`KG-2` (`{kg2['pass']}`):** Grokked `{kg2['cand_grokked_count']}/{n_seeds}`, min seed val acc `{100.0 * kg2['cand_final_val_acc_min']:.2f}%` "
            f"(req `>={acc_pct:.1f}%`); steps `{kg2['cand_effective_steps_mean']:.1f}` vs `BASELINE_STD` `{kg2['base_effective_steps_mean']:.1f}` "
            f"(`{kg2['speedup_vs_base']:.3f}x`, `p={kg2['steps_vs_base_t_test']['p_value']:.5f}`) vs `ANNA_ORIG` `{kg2['anna_effective_steps_mean']:.1f}`; "
            f"`R5_SHUFFLED_LABELS` max acc `{100.0 * kg2['shuffled_labels_val_acc_max']:.2f}%`."
        ),
        (
            f"- **`KG-3` (`{kg3['pass']}`):** Task 2 vs `ANNA_EPI_UNCONSTRAINED`: MSE {_fmt_reduction_phrase(kg3['mse_reduction_vs_unconstrained'])} "
            f"(`>={req_mse_u:.0f}%`, `p={kg3['mse_vs_uncon_t_test']['p_value']:.5f}`), `E_Dir` {_fmt_reduction_phrase(kg3['edir_reduction_vs_unconstrained'])} "
            f"(`>={req_dir_u:.0f}%`, `p={kg3['edir_vs_uncon_t_test']['p_value']:.5f}`); vs `ANNA_ORIG`: MSE {_fmt_reduction_phrase(kg3['mse_reduction_vs_anna'])} "
            f"(`>={req_mse_a:.0f}%`, `p={kg3['mse_vs_anna_t_test']['p_value']:.5f}`); `E_Dir` `{kg3['edir_cand_mean']:.4f}` vs `BASELINE_STD` `{kg3['edir_base_mean']:.4f}` "
            f"(`p={kg3['edir_vs_base_t_test']['p_value']:.5f}`)."
        ),
        (
            f"- **`KG-4` (`{kg4['pass']}`):** `peak_vram_gib={kg4['peak_vram_gib']:.4f}`, "
            f"`cuda_alloc_after_bytes={kg4['cuda_alloc_after_bytes']} B`, `exact_q_ok={v['exact_q_proofs']['all_passed']}`, "
            f"`r5_closure_probes={kg4['r5_closure_probes_passed']}`, `hygiene_ok={kg4['sub_checks']['hygiene_ok']}`, "
            f"`nvml_ok={kg4['sub_checks']['nvml_complete_with_disclaimer']}`."
        ),
    ])
    ce_floors_str = ", ".join(str(x) for x in ags["counterexample_floors_exact_q"])
    bd_floors_str = ", ".join(str(x) for x in ags["equality_boundary_floors_exact_q"])
    gf_floors_str = ", ".join(str(x) for x in ags["guaranteed_floors_exact_q"])
    lines.extend([
        "",
        f"## 5. Analytical Guarantee Scope (`PREREG.json` `{v['prereg_sha256'][:8]}` Preserved Verbatim)",
        "",
        f"- **Hard Rank (`rank(Cov)`):** {ags['hard_rank_guarantee']}",
        (
            f"- **Entropy-Rank Edge Cases (Strict Counterexamples `r_floor in {{{ce_floors_str}}}`; "
            f"Exact Boundary `r_floor in {{{bd_floors_str}}}`):** {ags['entropy_rank_r_eff_nonconcavity_regime']}"
        ),
        f"- **Preregistered Floors (`r_floor in {{{gf_floors_str}}}`):** {ags['entropy_rank_preregistered_floors']}",
        "",
        "## 6. Live NVML Energy Telemetry & Verification Scope",
        "",
        (
            f"- **Live NVML (`{nv['provenance_tag']}`):** `nvml_avg_power_w={nv['nvml_avg_power_w']:.2f} W`, "
            f"`energy_j_total={nv['energy_j_total']:.2f} J`, `energy_j_per_step={nv['energy_j_per_step']:.6f} J/step`, "
            f"`energy_j_per_sample={nv['energy_j_per_sample']:.8f} J/sample`, `energy_samples_per_j={nv['energy_samples_per_j']:.2f} samples/J`, "
            f"`energy_wh_run={nv['energy_wh_run']:.6f} Wh`, `peak={nv['peak_temp_c']:.1f} C`, "
            f"`samples={nv['nvml_samples']}` @ `{nv['nvml_hz']:.1f} Hz`, `throttle_mask={nv['throttle_or_mask_hex']}`, "
            f"`unknown_bits={nv['unknown_throttle_bits_hex']}`."
        ),
        f"- **Disclaimer:** {nv['disclaimer']}",
        (
            f"- **In-Script Scope (Locked PREREG Verbatim):** `{', '.join(v['gate_verification_scope']['in_script'])}` "
            f"({v['r5_closure_probes']['prereg_scope_tag_note']})."
        ),
        f"- **External CLI Scope:** `{', '.join(v['gate_verification_scope']['external_cli_gates_required'])}`.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 80 Domain-Valid Offline R5/Closure Probes (Real Verifier Exercise)
# ---------------------------------------------------------------------------

def _make_synthetic_passing_outcomes(prereg: dict[str, Any], prereg_sha: str) -> dict[str, Any]:
    """Construct a domain-valid synthetic outcomes dict that passes KG-1..KG-4 before R5 perturbations."""
    seeds = [101, 202, 303]
    p0_dir: dict[str, Any] = {a: {} for a in prereg["probe0_rank1_collapse"]["arms"]}
    p0_mlp: dict[str, Any] = {a: {} for a in prereg["probe0_rank1_collapse"]["arms"]}
    p0_spec = {
        "ANNA_ORIG": (1.0, 1.0, 1.0, 0.0, 1.73, 4.16, 1.65),
        "ANNA_EPI_UNCONSTRAINED": (31.6, 0.0, 0.0, 1.23, 6.26, 55.15, 30.9),
        "ANNA_HINGED_FLOOR": (6.4, 0.0, 0.0, 0.35, 4.30, 18.50, 7.2),
        "ANNA_HINGED_MOD": (10.5, 0.0, 0.0, 0.52, 5.05, 26.40, 11.1),
        "R5_WRONG_SIGN_HINGE": (1.0, 1.0, 1.0, 0.0, 1.73, 4.16, 1.15),
    }
    for i, s in enumerate(seeds):
        jit = 0.05 * float(i - 1)
        for arm, (r, cf, nn99, al, sc, ld, mr) in p0_spec.items():
            p0_dir[arm][str(s)] = {
                "seed": s,
                "final_effective_rank": max(1.0, r + (0.0 if r == 1.0 else jit)),
                "final_antipodal_collapse_frac": cf,
                "final_nn_max_abs_cos_gt99_frac": nn99,
                "final_anna_loss": al,
                "final_sepi_cov_bits": sc,
                "final_log2_det_bits": ld,
                "delta_sepi_from_init": sc - 1.74,
            }
            p0_mlp[arm][str(s)] = {
                "seed": s,
                "final_effective_rank": mr,
                "final_antipodal_collapse_frac": cf,
                "final_sepi_cov_bits": sc,
                "final_log2_det_bits": ld,
            }

    t1: dict[str, Any] = {a: {} for a in prereg["task1_grokking"]["arms"]}
    t1_spec = {
        "BASELINE_STD": ([2600, 2400, 2650], [1.0, 1.0, 1.0], 18.4, 0.0, 5.80, 79.4),
        "ANNA_ORIG": ([2150, 1900, 2550], [1.0, 1.0, 0.9996], 2.9, 0.03, 3.10, 25.4),
        "ANNA_EPI_UNCONSTRAINED": ([2400, 2350, None], [0.999, 0.999, 0.962], 31.7, 0.0, 6.40, 115.1),
        "ANNA_HINGED_FLOOR": ([2150, 1950, 2450], [1.0, 1.0, 0.9994], 6.8, 0.0, 4.35, 42.0),
        "ANNA_HINGED_MOD": ([2250, 2100, 2500], [1.0, 0.9998, 0.999], 10.8, 0.0, 5.05, 58.0),
        "R5_WRONG_SIGN_HINGE": ([None, None, None], [0.02, 0.03, 0.02], 1.1, 0.95, 1.75, 8.0),
        "R5_SHUFFLED_LABELS": ([None, None, None], [0.01, 0.011, 0.009], 12.0, 0.0, 5.10, 65.0),
    }
    for i, s in enumerate(seeds):
        for arm, (st_l, va_l, r, cf, sc, ld) in t1_spec.items():
            t1[arm][str(s)] = {
                "seed": s,
                "steps_to_grok": st_l[i],
                "steps_to_grok_99": st_l[i],
                "final_val_acc": va_l[i],
                "final_train_acc": 1.0,
                "final_effective_rank": r + 0.1 * float(i),
                "final_antipodal_collapse_frac": cf,
                "final_sepi_cov_bits": sc,
                "final_log2_det_bits": ld,
            }

    t2: dict[str, Any] = {a: {} for a in prereg["task2_manifold_ae"]["arms"]}
    t2_spec = {
        "BASELINE_STD": (0.00020, 0.0905, 0.428, 0.236, 13.8, 8.1, 0.0, 5.30, 48.6),
        "ANNA_ORIG": (0.00238, 0.0493, 0.060, 0.152, 2.96, 2.55, 0.001, 3.12, 17.6),
        "ANNA_EPI_UNCONSTRAINED": (0.00393, 0.2535, 0.354, 0.185, 28.8, 31.4, 0.0, 6.35, 74.2),
        "ANNA_HINGED_FLOOR": (0.00090, 0.0680, 0.095, 0.170, 6.80, 6.20, 0.0, 4.35, 31.0),
        "ANNA_HINGED_MOD": (0.00055, 0.0810, 0.120, 0.190, 10.6, 10.1, 0.0, 5.05, 42.0),
        "R5_WRONG_SIGN_HINGE": (0.02500, 0.0200, 0.015, 0.850, 1.20, 1.05, 0.92, 1.80, 7.5),
    }
    for i, s in enumerate(seeds):
        jit = 0.02 * float(i - 1)
        for arm, (mse, mdir, adir, sym, er, br, cf, sc, ld) in t2_spec.items():
            t2[arm][str(s)] = {
                "seed": s,
                "val_mse": mse * (1.0 + 0.03 * float(i - 1)),
                "val_manifold_dirichlet": mdir * (1.0 + 0.02 * float(i - 1)),
                "val_anna_dirichlet": adir,
                "val_reflection_symmetry": sym,
                "val_effective_rank": er + 0.15 * float(i - 1),
                "val_bottleneck_effective_rank": br + jit,
                "val_antipodal_collapse_frac": cf,
                "val_sepi_cov_bits": sc,
                "val_log2_det_bits": ld,
            }

    dur = 400.0
    avg_w = 45.0
    ej = avg_w * dur
    steps, toks = _expected_suite_totals(prereg)
    return {
        "schema": "aletheia.track_s230.outcomes.v1",
        "prereg_sha256": prereg_sha,
        "probe0_rank1_collapse": {
            "static_exact_rank1_check": {
                "anna_loss_at_eps0": 0.0,
                "sepi_cov_bits_at_eps0": 1.7297158093186485,
                "hinge_deficit_primary_at_eps0": 2.515396688517883,
                "effective_rank_at_eps0": 1.0,
                "antipodal_collapse_frac_at_eps0": 1.0,
            },
            "direct_dynamics": p0_dir,
            "mlp_dynamics": p0_mlp,
        },
        "task1_grokking": t1,
        "task2_manifold_ae": t2,
        "hardware": {
            "cuda_device_name": "NVIDIA GeForce RTX 3080 Laptop GPU",
            "peak_vram_bytes": 128 * 1024 * 1024,
            "peak_vram_gib": 0.125,
            "cuda_alloc_after_bytes": 0,
        },
        "nvml_telemetry": {
            "provenance_tag": NVML_PROVENANCE_TAG,
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": dur,
            "total_steps": steps,
            "tokens_processed": toks,
            "examples_processed": toks,
            "nvml_samples": 39000,
            "nvml_hz": 39000.0 / dur,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": ej,
            "energy_j_per_step": ej / float(steps),
            "energy_j_per_sample": ej / float(toks),
            "energy_samples_per_j": float(toks) / ej,
            "energy_j_per_tok": ej / float(toks),
            "energy_tok_per_j": float(toks) / ej,
            "energy_wh_run": ej / 3600.0,
            "peak_temp_c": 69.0,
            "mean_temp_c": 64.0,
            "throttle_or_mask": 0x448,
            "unknown_throttle_bits": 0,
            "power_getter_fails": 0,
            "temp_getter_fails": 0,
            "throttle_getter_fails": 0,
            "telemetry_complete": True,
        },
    }


def _clone_json(obj: Any) -> Any:
    return json.loads(json.dumps(obj, allow_nan=False))


def _expect_gate_error(fn: Any, expected_code: str, probe_id: str) -> None:
    try:
        fn()
    except GateFailureError as exc:
        _require(
            exc.code == expected_code,
            f"{probe_id}: expected code {expected_code!r}, got {exc.code!r}",
            code="R5_WRONG_CODE",
        )
        return
    raise GateFailureError(f"{probe_id}: expected {expected_code!r} but succeeded", code="R5_NOT_REJECTED")


def _run_synthetic_ast_probe(tmp_dir: Path, fname: str, extra_body: str, expected_code: str, probe_id: str, q_override: dict[str, str] | None = None) -> None:
    q_bodies = {name: f"def {name}():\n    return 0\n" for name in sorted(EXACT_Q_FUNC_NAMES)}
    if q_override is not None:
        for k, v in q_override.items():
            q_bodies[k] = v
    src = extra_body + "\n" + "\n".join(q_bodies[k] for k in sorted(q_bodies))
    p = tmp_dir / fname
    _write_bytes_atomic_nofollow(p, src.encode("utf-8"))
    _expect_gate_error(lambda: scan_python_ast_and_hygiene(p), expected_code, probe_id)


def run_r5_closure_probes(prereg: dict[str, Any], prereg_sha: str, prereg_raw: bytes | None = None) -> dict[str, Any]:
    """Run 80 domain-valid offline R5/closure probes through the real verifiers."""
    tdir = _track_dir()
    base_out = _make_synthetic_passing_outcomes(prereg, prereg_sha)
    base_hyg = {"ast_clean": True, "dir_hygiene_clean": True}
    stub_r5 = {"all_passed": True, "passed_count": EXPECTED_R5_PROBE_COUNT, "probe_ids": []}

    v_clean = derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(v_clean["overall_pass"] is True and v_clean["decision"] == "PROMOTE_TO_STAGE2", "Clean R5 fixture failed", code="R5_FIXTURE_BROKEN")
    rep_clean = render_stage1_report(v_clean)
    _require("Track S230" in rep_clean and "PROMOTE_TO_STAGE2" in rep_clean, "Report smoke failed", code="R5_REPORT_BROKEN")

    passed_ids: list[str] = []

    # 1-7: Strict parser, type equality, and PREREG SHA pinning
    _expect_gate_error(lambda: load_prereg_strict(tdir / PREREG_FILENAME, expected_sha="f" * 64), "PREREG_SHA_MISMATCH", "R5_01_PREREG_SHA_MISMATCH")
    passed_ids.append("R5_01_PREREG_SHA_MISMATCH")

    _expect_gate_error(lambda: parse_json_bytes_strict(b'{"a": 1, "a": 2}', "r5_dup"), "JSON_DUP_KEY", "R5_02_JSON_DUP_KEY")
    passed_ids.append("R5_02_JSON_DUP_KEY")

    _expect_gate_error(lambda: parse_json_bytes_strict(b'{"x": NaN}', "r5_nan"), "JSON_NONFINITE", "R5_03_JSON_NAN_REJECT")
    passed_ids.append("R5_03_JSON_NAN_REJECT")

    _expect_gate_error(lambda: parse_json_bytes_strict(b'{"x": 1e999}', "r5_ovf"), "JSON_NONFINITE_FLOAT", "R5_04_JSON_1E999_OVERFLOW_REJECT")
    passed_ids.append("R5_04_JSON_1E999_OVERFLOW_REJECT")

    _expect_gate_error(lambda: parse_json_bytes_strict(b'{"x": ' + b"9" * 80 + b"}", "r5_int"), "JSON_INT_OVERFLOW", "R5_05_JSON_INT_OVERFLOW")
    passed_ids.append("R5_05_JSON_INT_OVERFLOW")

    _expect_gate_error(lambda: parse_json_bytes_strict(b'{"x": 1}\r', "r5_cr"), "CRLF_FORBIDDEN", "R5_06_JSON_LONE_CR_REJECT")
    passed_ids.append("R5_06_JSON_LONE_CR_REJECT")

    _require(not _strict_json_eq({"k": True}, {"k": 1}), "R5_07 bool/int fail", code="R5_FAIL")
    _require(not _strict_json_eq({"k": False}, {"k": 0}), "R5_07 false/0 fail", code="R5_FAIL")
    _require(not _strict_json_eq({"k": 1}, {"k": 1.0}), "R5_07 int/float fail", code="R5_FAIL")
    passed_ids.append("R5_07_STRICT_EQ_TYPE_GUARD")

    # 8-13: KG-1 failure modes
    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_HINGED_FLOOR"]["202"]["final_antipodal_collapse_frac"] = 0.02
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False and vm["decision"] == "FALSIFIED", "R5_08 fail", code="R5_FAIL")
    passed_ids.append("R5_08_KG1_P0_COLLAPSE_LEAK")

    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_HINGED_FLOOR"]["101"]["final_effective_rank"] = 4.9
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_09 fail", code="R5_FAIL")
    passed_ids.append("R5_09_KG1_P0_RANK_BELOW_FLOOR")

    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_ORIG"]["303"]["final_antipodal_collapse_frac"] = 0.25
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_10 fail", code="R5_FAIL")
    passed_ids.append("R5_10_KG1_ANNA_NO_COLLAPSE")

    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["R5_WRONG_SIGN_HINGE"]["101"]["final_antipodal_collapse_frac"] = 0.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_11 fail", code="R5_FAIL")
    passed_ids.append("R5_11_KG1_WRONG_SIGN_DID_NOT_COLLAPSE")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"][s]["val_effective_rank"] = 20.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_12 fail", code="R5_FAIL")
    passed_ids.append("R5_12_KG1_T2_OVERINFLATION_RATIO")

    m = _clone_json(base_out)
    m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"]["101"]["val_effective_rank"] = 17.0
    m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"]["202"]["val_effective_rank"] = 17.1
    m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"]["303"]["val_effective_rank"] = 10.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_13 fail", code="R5_FAIL")
    passed_ids.append("R5_13_KG1_T2_RANK_PVALUE_FAIL")

    # 14-18: KG-2 failure modes
    m = _clone_json(base_out)
    m["task1_grokking"]["ANNA_HINGED_FLOOR"]["303"]["final_val_acc"] = 0.992
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_14 fail", code="R5_FAIL")
    passed_ids.append("R5_14_KG2_SEED_ACC_BELOW_995")

    m = _clone_json(base_out)
    m["task1_grokking"]["ANNA_HINGED_FLOOR"]["202"]["steps_to_grok"] = None
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_15 fail", code="R5_FAIL")
    passed_ids.append("R5_15_KG2_GROK_2OF3_REJECT")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task1_grokking"]["ANNA_HINGED_FLOOR"][s]["steps_to_grok"] = 3100
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_16 fail", code="R5_FAIL")
    passed_ids.append("R5_16_KG2_SLOWER_THAN_BASELINE")

    m = _clone_json(base_out)
    m["task1_grokking"]["R5_SHUFFLED_LABELS"]["101"]["final_val_acc"] = 0.08
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_17 fail", code="R5_FAIL")
    passed_ids.append("R5_17_KG2_SHUFFLED_LABEL_LEAK")

    m = _clone_json(base_out)
    m["task1_grokking"]["R5_SHUFFLED_LABELS"]["202"]["steps_to_grok"] = 4000
    m["task1_grokking"]["R5_SHUFFLED_LABELS"]["202"]["steps_to_grok_99"] = 3800
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_18 fail", code="R5_FAIL")
    passed_ids.append("R5_18_KG2_SHUFFLED_GROK_REJECT")

    # 19-24: KG-3 failure modes
    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"][s]["val_mse"] = 0.0032
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_19 fail", code="R5_FAIL")
    passed_ids.append("R5_19_KG3_MSE_VS_UNCON_LT25")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"][s]["val_manifold_dirichlet"] = 0.20
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_20 fail", code="R5_FAIL")
    passed_ids.append("R5_20_KG3_EDIR_VS_UNCON_LT30")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"][s]["val_mse"] = 0.0022
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_21 fail", code="R5_FAIL")
    passed_ids.append("R5_21_KG3_MSE_VS_ANNA_LT15")

    m = _clone_json(base_out)
    m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"]["202"]["val_manifold_dirichlet"] = 0.095
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_22 fail", code="R5_FAIL")
    passed_ids.append("R5_22_KG3_EDIR_WORSE_THAN_BASE")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task2_manifold_ae"]["R5_WRONG_SIGN_HINGE"][s]["val_mse"] = 0.0005
        m["task2_manifold_ae"]["R5_WRONG_SIGN_HINGE"][s]["val_antipodal_collapse_frac"] = 0.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_23 fail", code="R5_FAIL")
    passed_ids.append("R5_23_KG3_WRONG_SIGN_NO_DEGRADATION")

    m = _clone_json(base_out)
    m["task2_manifold_ae"]["ANNA_HINGED_FLOOR"]["101"]["val_mse"] = -0.001
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "T2_NEG_MSE",
        "R5_24_T2_NEG_MSE_REJECT",
    )
    passed_ids.append("R5_24_T2_NEG_MSE_REJECT")

    # 25-32: KG-4 Hardware, NVML & Hygiene gates
    m = _clone_json(base_out)
    m["hardware"]["peak_vram_bytes"] = 3 * 1024 * 1024 * 1024
    m["hardware"]["peak_vram_gib"] = 3.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_25 fail", code="R5_FAIL")
    passed_ids.append("R5_25_KG4_VRAM_GT_2GIB")

    m = _clone_json(base_out)
    m["hardware"]["cuda_alloc_after_bytes"] = 4096
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_26 fail", code="R5_FAIL")
    passed_ids.append("R5_26_KG4_TEARDOWN_LEAK")

    m = _clone_json(base_out)
    m["nvml_telemetry"]["disclaimer"] = "Omitted disclaimer"
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_27 fail", code="R5_FAIL")
    passed_ids.append("R5_27_KG4_NVML_BAD_DISCLAIMER")

    m = _clone_json(base_out)
    m["nvml_telemetry"]["throttle_or_mask"] = 0x800
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_28 fail", code="R5_FAIL")
    passed_ids.append("R5_28_KG4_NVML_UNKNOWN_THROTTLE_BIT")

    m = _clone_json(base_out)
    m["nvml_telemetry"]["power_getter_fails"] = 1
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_29 fail", code="R5_FAIL")
    passed_ids.append("R5_29_KG4_NVML_GETTER_FAIL")

    m = _clone_json(base_out)
    m["nvml_telemetry"]["energy_j_per_sample"] = 999.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_30 fail", code="R5_FAIL")
    passed_ids.append("R5_30_KG4_NVML_ENERGY_MATH_MISMATCH")

    _expect_gate_error(
        lambda: scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, extra_check=("STAGE1_REPORT.md", b"path=" + FORBIDDEN_HOME_NEEDLES[0] + b"x\n")),
        "HOME_PATH_LEAK",
        "R5_31_HYGIENE_HOME_LEAK",
    )
    passed_ids.append("R5_31_HYGIENE_HOME_LEAK")

    _expect_gate_error(
        lambda: scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, extra_check=("rogue.txt", b"ok\n")),
        "UNLISTED_FILE",
        "R5_32_HYGIENE_UNLISTED_FILE",
    )
    passed_ids.append("R5_32_HYGIENE_UNLISTED_FILE")

    # 33-54: Hardened M1..M5 & L1..L8 probes
    _expect_gate_error(lambda: parse_json_bytes_strict(b'{"x": 1e-999}', "r5_unf"), "JSON_FLOAT_UNDERFLOW", "R5_33_JSON_UNDERFLOW_REJECT")
    passed_ids.append("R5_33_JSON_UNDERFLOW_REJECT")

    _require(not _strict_json_eq({"k": -0.0}, {"k": 0.0}), "R5_34 -0.0 == 0.0 fail", code="R5_FAIL")
    passed_ids.append("R5_34_STRICT_EQ_NEG_ZERO")

    q_parsed = parse_json_bytes_exact_q(b'{"x": 0.1}', "r5_q")
    _require(type(q_parsed["x"]) is Fraction and q_parsed["x"] == Fraction(1, 10), "R5_35 exact-Q JSON fraction fail", code="R5_FAIL")
    passed_ids.append("R5_35_EXACT_Q_JSON_FRACTION")

    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["static_exact_rank1_check"]["sepi_cov_bits_at_eps0"] = 99.0
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "P0_STATIC_ANCHOR_INVALID",
        "R5_36_M1_STATIC_ANCHOR_TAMPER",
    )
    passed_ids.append("R5_36_M1_STATIC_ANCHOR_TAMPER")

    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_HINGED_FLOOR"]["101"]["final_antipodal_collapse_frac"] = 999.0
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "P0_FRAC_RANGE",
        "R5_37_M2_P0_FRAC_BOUNDS",
    )
    passed_ids.append("R5_37_M2_P0_FRAC_BOUNDS")

    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_HINGED_FLOOR"]["101"]["final_effective_rank"] = -5.0
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "P0_RANK_RANGE",
        "R5_38_M2_P0_RANK_AND_T2_DIR_BOUNDS",
    )
    m2 = _clone_json(base_out)
    m2["task2_manifold_ae"]["ANNA_HINGED_FLOOR"]["101"]["val_manifold_dirichlet"] = -10.0
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m2, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "T2_DIRICHLET_RANGE",
        "R5_38_M2_P0_RANK_AND_T2_DIR_BOUNDS",
    )
    passed_ids.append("R5_38_M2_P0_RANK_AND_T2_DIR_BOUNDS")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["probe0_rank1_collapse"]["direct_dynamics"]["R5_WRONG_SIGN_HINGE"][s]["final_antipodal_collapse_frac"] = 0.60
        m["probe0_rank1_collapse"]["direct_dynamics"]["R5_WRONG_SIGN_HINGE"][s]["final_effective_rank"] = 3.10
        m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_ORIG"][s]["final_effective_rank"] = 1.15
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm["kill_gates"]["KG-1"]["pass"] is True
        and vm["kill_gates"]["KG-1"]["diagnostics"]["non_gating_probe0_wrong_sign_rank_mean"] == 3.10
        and vm["kill_gates"]["KG-1"]["diagnostics"]["non_gating_probe0_anna_rank_max"] == 1.15,
        "R5_39 PREREG KG-1 alignment fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_39_M3_WS_RANK_ALIGNED_KG1")

    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task2_manifold_ae"]["R5_WRONG_SIGN_HINGE"][s]["val_mse"] = 0.0005
        m["task2_manifold_ae"]["R5_WRONG_SIGN_HINGE"][s]["val_antipodal_collapse_frac"] = 0.01
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False and vm["kill_gates"]["KG-3"]["sub_checks"]["wrong_sign_fails"] is False, "R5_40 fail", code="R5_FAIL")
    passed_ids.append("R5_40_L8_KG3_WS_CONJUNCT")

    vm_hyg = derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, {"ast_clean": False, "dir_hygiene_clean": True}, stub_r5, prereg_raw=prereg_raw)
    _require(vm_hyg["kill_gates"]["KG-4"]["pass"] is False and vm_hyg["kill_gates"]["KG-4"]["sub_checks"]["hygiene_ok"] is False, "R5_41 fail", code="R5_FAIL")
    passed_ids.append("R5_41_M5_KG4_HYGIENE_FALSE")

    vm_r5a = derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, {"all_passed": False, "passed_count": EXPECTED_R5_PROBE_COUNT, "probe_ids": []}, prereg_raw=prereg_raw)
    vm_r5b = derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, {"all_passed": True, "passed_count": 20, "probe_ids": []}, prereg_raw=prereg_raw)
    _require(vm_r5a["kill_gates"]["KG-4"]["pass"] is False and vm_r5b["kill_gates"]["KG-4"]["pass"] is False, "R5_42 fail", code="R5_FAIL")
    passed_ids.append("R5_42_M5_KG4_R5_COUNT_OR_FLAG_FALSE")

    p_bad_q = _clone_json(prereg)
    p_bad_q["task1_grokking"]["anna_ks"] = [64, 64, 5]
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(p_bad_q, prereg_sha, base_out, "0" * 64, base_hyg, stub_r5, prereg_raw=canonical_json_bytes(p_bad_q)),
        "EXACT_Q_KS_MONO",
        "R5_43_M5_KG4_EXACT_Q_FAIL",
    )
    passed_ids.append("R5_43_M5_KG4_EXACT_Q_FAIL")

    m = _clone_json(base_out)
    m["prereg_sha256"] = "0" * 64
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "OUTCOMES_PREREG_MISMATCH",
        "R5_44_M5_OUTCOMES_PREREG_MISMATCH",
    )
    passed_ids.append("R5_44_M5_OUTCOMES_PREREG_MISMATCH")

    m = _clone_json(base_out)
    m["schema"] = "bad.schema"
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "OUTCOMES_BAD_SCHEMA",
        "R5_45_M5_OUTCOMES_BAD_SCHEMA",
    )
    passed_ids.append("R5_45_M5_OUTCOMES_BAD_SCHEMA")

    m = _clone_json(base_out)
    del m["task1_grokking"]["BASELINE_STD"]["303"]
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "SEED_SET_MISMATCH",
        "R5_46_M5_SEED_SET_MISMATCH",
    )
    passed_ids.append("R5_46_M5_SEED_SET_MISMATCH")

    m = _clone_json(base_out)
    m["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok"] = 0
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "T1_STEPS_RANGE",
        "R5_47_M5_T1_STEPS_AND_ACC_RANGE",
    )
    m2 = _clone_json(base_out)
    m2["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["final_val_acc"] = 1.05
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m2, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "T1_ACC_RANGE",
        "R5_47_M5_T1_STEPS_AND_ACC_RANGE",
    )
    passed_ids.append("R5_47_M5_T1_STEPS_AND_ACC_RANGE")

    m = _clone_json(base_out)
    m["hardware"]["peak_vram_gib"] = 1.5
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "HW_VRAM_MISMATCH",
        "R5_48_M5_HW_VRAM_MISMATCH",
    )
    passed_ids.append("R5_48_M5_HW_VRAM_MISMATCH")

    with tempfile.TemporaryDirectory() as tmp_raw:
        tmp_p = Path(tmp_raw)
        for fn in EXPECTED_FULL_FILES:
            _write_bytes_atomic_nofollow(tmp_p / fn, b"{}\n")
        clean_walk = scan_track_text_hygiene(tmp_p, EXPECTED_FULL_FILES)
        _require(clean_walk["dir_hygiene_clean"] is True and clean_walk["files_scanned"] == len(EXPECTED_FULL_FILES), "R5_49 clean walk fail", code="R5_FAIL")

        tmp_dir_fd = _open_dir_nofollow(tmp_p)
        try:
            _write_bytes_atomic_nofollow(tmp_p / "rogue.txt", b"x\n")
            _expect_gate_error(lambda: scan_track_text_hygiene(tmp_p, EXPECTED_FULL_FILES), "UNLISTED_FILE", "R5_49_REAL_DIR_UNLISTED")
            os.unlink("rogue.txt", dir_fd=tmp_dir_fd)

            _write_bytes_atomic_nofollow(tmp_p / "bad.PYC", b"x")
            _expect_gate_error(lambda: scan_track_text_hygiene(tmp_p, EXPECTED_FULL_FILES), "BINARY_ARTIFACT_FORBIDDEN", "R5_49_REAL_DIR_PYC")
            os.unlink("bad.PYC", dir_fd=tmp_dir_fd)

            os.mkdir("__pycache__", dir_fd=tmp_dir_fd)
            _expect_gate_error(lambda: scan_track_text_hygiene(tmp_p, EXPECTED_FULL_FILES), "PYCACHE_FORBIDDEN", "R5_49_REAL_DIR_PYCACHE")
            os.rmdir("__pycache__", dir_fd=tmp_dir_fd)
        finally:
            os.close(tmp_dir_fd)

        _write_bytes_atomic_nofollow(tmp_p / REPORT_FILENAME, b"\x7fELF\n")
        _expect_gate_error(lambda: scan_track_text_hygiene(tmp_p, EXPECTED_FULL_FILES), "ELF_FORBIDDEN", "R5_49_REAL_DIR_ELF")
        _write_bytes_atomic_nofollow(tmp_p / REPORT_FILENAME, b"ok\n")
    passed_ids.append("R5_49_M5_REAL_DIR_WALK_HYGIENE")

    with tempfile.TemporaryDirectory() as tmp_py_raw:
        tmp_py = Path(tmp_py_raw)
        b_mod = "built" + "ins"
        s_mod = "s" + "ys"
        ev_call = ".ev" + "al(\"1+1\")"
        gt_call = "get" + "attr(x, 'a')"
        st_call = "set" + "attr(x, 'a', 1)"

        _run_synthetic_ast_probe(tmp_py, "p50a.py", f"import {b_mod}\n", "AST_FORBIDDEN_IMPORT", "R5_50_BUILTINS_IMP")
        _run_synthetic_ast_probe(tmp_py, "p50b.py", f"x = {b_mod}{ev_call}\n", "AST_FORBIDDEN_CALL", "R5_50_BUILTINS_CALL")
        _run_synthetic_ast_probe(tmp_py, "p50c.py", f"import {s_mod}\n", "AST_FORBIDDEN_IMPORT", "R5_50_SYS_IMP")
        passed_ids.append("R5_50_M4_AST_BUILTINS_AND_SYS_IMPORT")

        _run_synthetic_ast_probe(tmp_py, "p51a.py", f"def f(x):\n    return x.{gt_call}\n", "AST_FORBIDDEN_CALL", "R5_51_ATTR_GETATTR")
        _run_synthetic_ast_probe(tmp_py, "p51b.py", f"def f(x):\n    {st_call}\n", "AST_FORBIDDEN_CALL", "R5_51_SETATTR")
        _run_synthetic_ast_probe(tmp_py, "p51c.py", f"def f(x):\n    return x{ev_call}\n", "AST_FORBIDDEN_CALL", "R5_51_ATTR_EVAL")
        passed_ids.append("R5_51_M4_AST_ATTR_CALL_AND_SETATTR")

        op_mod = "oper" + "ator"
        _run_synthetic_ast_probe(tmp_py, "p52a.py", f"from . import {op_mod}\n", "AST_FORBIDDEN_IMPORT", "R5_52_REL_IMP")
        _run_synthetic_ast_probe(tmp_py, "p52b.py", "from fractions import *\n", "AST_FORBIDDEN_IMPORT", "R5_52_STAR_IMP")
        passed_ids.append("R5_52_M4_AST_REL_AND_WILDCARD_IMPORT")

        _run_synthetic_ast_probe(tmp_py, "p53a.py", "import fractions as fr\n", "AST_ALIASED_FRACTION", "R5_53_FRAC_MOD_ALIAS")
        _run_synthetic_ast_probe(tmp_py, "p53b.py", "from fractions import Fraction as Fr\n", "AST_ALIASED_FRACTION", "R5_53_FRAC_CLS_ALIAS")
        passed_ids.append("R5_53_M4_AST_ALIASED_FRACTION_IMPORT")

        _run_synthetic_ast_probe(
            tmp_py,
            "p54a.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_54_Q_DIV",
            q_override={"_exact_det_q": "def _exact_det_q():\n    return 1 / 2\n"},
        )
        _run_synthetic_ast_probe(tmp_py, "p54b.py", "x = 1\ndef x():\n    return 2\n", "AST_DUP_DEF", "R5_54_DUP_ASSIGN")
        passed_ids.append("R5_54_M4_AST_EXACT_Q_DIV_AND_DUP_ASSIGN")

        # 55-62: R2 Closure Probes (S230-R2-M1 & R2-L1..L7)
        _expect_gate_error(
            lambda: derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, stub_r5, prereg_raw=None),
            "PREREG_RAW_REQUIRED",
            "R5_55_L5_PREREG_RAW_REQUIRED",
        )
        passed_ids.append("R5_55_L5_PREREG_RAW_REQUIRED")

        h_sf = v_clean["exact_q_proofs"]["hinged_spectral_floor"]
        ags = v_clean["analytical_guarantee_scope"]
        _require(
            h_sf["r2_witness_det_exact"] == "28519/729"
            and h_sf["r3_witness_det_exact"] == "21141/256"
            and h_sf["r4_skewed_boundary_det_exact"] == "19683/128"
            and h_sf["r4_exact_boundary_r_eff"] == "4"
            and h_sf["r6_analytical_proved"] is True
            and h_sf["r6_sweep_counterexamples"] == 0
            and h_sf["r6_sweep_feasible"] > 0
            and h_sf["r10_analytical_proved"] is True
            and h_sf["r2_witness_det_exact"] in ags["entropy_rank_r_eff_nonconcavity_regime"]
            and h_sf["r3_witness_det_exact"] in ags["entropy_rank_r_eff_nonconcavity_regime"]
            and str(h_sf["r6_sweep_feasible"]) in ags["entropy_rank_preregistered_floors"],
            "R5_56 exact-Q witness/verdict alignment fail",
            code="R5_FAIL",
        )
        passed_ids.append("R5_56_M1_ANALYTICAL_EXACT_Q_WITNESSES")

        _run_synthetic_ast_probe(
            tmp_py,
            "p57a.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_57_FLOAT_LOCAL_ALIAS",
            q_override={"_exact_det_q": "def _exact_det_q():\n    f = float\n    return f(1)\n"},
        )
        _run_synthetic_ast_probe(
            tmp_py,
            "p57b.py",
            "f = float\n",
            "AST_EXACT_Q_VIOLATION",
            "R5_57_FLOAT_MODULE_ALIAS",
            q_override={"_exact_det_q": "def _exact_det_q():\n    return f(1)\n"},
        )
        passed_ids.append("R5_57_L2_AST_FLOAT_ALIAS_EXACT_Q")

        sp_mod = "sub" + "process"
        sys_call = "sys" + "tem"
        pop_attr = "pop" + "en"
        _run_synthetic_ast_probe(tmp_py, "p58a.py", f"import {sp_mod}\n", "AST_FORBIDDEN_IMPORT", "R5_58_SUBPROCESS")
        _run_synthetic_ast_probe(tmp_py, "p58b.py", f"def f(o):\n    return o.{sys_call}('x')\n", "AST_FORBIDDEN_CALL", "R5_58_OS_SYSTEM")
        _run_synthetic_ast_probe(tmp_py, "p58c.py", f"def f(o):\n    return o.{pop_attr}\n", "AST_FORBIDDEN_ATTR", "R5_58_OS_POPEN_ATTR")
        passed_ids.append("R5_58_L2_AST_SUBPROCESS_AND_OS_SYSTEM")

        _run_synthetic_ast_probe(
            tmp_py,
            "p59.py",
            "g = lambda x=(y := 1): x\ndef y():\n    return 2\n",
            "AST_DUP_DEF",
            "R5_59_LAMBDA_DEFAULT_WALRUS",
        )
        passed_ids.append("R5_59_L3_AST_LAMBDA_DEFAULT_WALRUS")

        _run_synthetic_ast_probe(
            tmp_py,
            "p60a.py",
            "x = 0\nx += (y := 1)\ndef y():\n    return 2\n",
            "AST_DUP_DEF",
            "R5_60_AUGASSIGN_WALRUS",
        )
        _run_synthetic_ast_probe(
            tmp_py,
            "p60b.py",
            "raise (y := ValueError())\ndef y():\n    return 2\n",
            "AST_DUP_DEF",
            "R5_60_RAISE_WALRUS",
        )
        _run_synthetic_ast_probe(
            tmp_py,
            "p60c.py",
            "x = 1\ntype x = int\n",
            "AST_DUP_DEF",
            "R5_60_TYPEALIAS_DUP",
        )
        passed_ids.append("R5_60_L3_AST_AUGASSIGN_RAISE_TYPEALIAS_DUP")

        m_ord1 = _clone_json(base_out)
        m_ord1["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok"] = 2100
        m_ord1["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok_99"] = 2200
        _expect_gate_error(
            lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m_ord1, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
            "T1_STEPS_ORDER",
            "R5_61_T1_STEPS_99_GT_995",
        )
        m_ord2 = _clone_json(base_out)
        m_ord2["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok"] = 2100
        m_ord2["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok_99"] = None
        _expect_gate_error(
            lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m_ord2, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
            "T1_STEPS_ORDER",
            "R5_61_T1_STEPS_99_NONE",
        )
        passed_ids.append("R5_61_L6_T1_STEPS_ORDER")

        nv_ver = v_clean["nvml_telemetry"]
        v_rep_test = _clone_json(v_clean)
        v_rep_test["prereg_sha256"] = "abcd1234" + ("0" * 56)
        rep_test = render_stage1_report(v_rep_test)
        _require(
            nv_ver["examples_processed"] == base_out["nvml_telemetry"]["tokens_processed"]
            and nv_ver["energy_samples_per_j"] == nv_ver["energy_tok_per_j"]
            and nv_ver["energy_j_per_sample"] == nv_ver["energy_j_per_tok"]
            and "abcd1234" in rep_test
            and "8705ba42" not in rep_test,
            "R5_62 NVML/report dynamic formatting fail",
            code="R5_FAIL",
        )
        passed_ids.append("R5_62_L1_L7_REPORT_DYNAMIC_AND_NVML_ALIASES")

        # 63-67: R3 Closure Probes (S230-R3-M1 & R3-L1..L5)
        _require(
            h_sf["phi_pp_positive_on_0_1_proved"] is True
            and h_sf["phi_pp_0_1_lb"] == "1/14"
            and h_sf["phi_pp_psi_10_3_lb"] == "1/10"
            and h_sf["phi_pp_inflection_t_bracket"] == "1531/1000 < t* < 1532/1000"
            and h_sf["phi_pp_inflection_r_bracket"] == "10000/2163 < r* < 5000/1081"
            and h_sf["g_r_second_deriv_inflection_verified"] is True
            and ags["counterexample_floors_exact_q"] == [2, 3]
            and ags["equality_boundary_floors_exact_q"] == [4]
            and "phi''(t) > 0 strictly on ALL of t in (0, 1]" in ags["entropy_rank_r_eff_nonconcavity_regime"]
            and "g_10''(p) and g_6''(p)" in ags["entropy_rank_r_eff_nonconcavity_regime"]
            and "r_floor in {2, 3}" in rep_clean
            and "r_floor in {4}" in rep_clean,
            "R5_63 phi''(t) > 0 and r4 boundary label fail",
            code="R5_FAIL",
        )
        passed_ids.append("R5_63_R3_M1_L1_PHI_PP_POSITIVE_AND_R4_BOUNDARY")

        kg1_clean = v_clean["kill_gates"]["KG-1"]
        _require(
            "probe0_anna_rank_max" not in kg1_clean
            and "probe0_wrong_sign_rank_mean" not in kg1_clean
            and "task2_rank_raw_t_test" not in kg1_clean
            and "non_gating_task2_rank_raw_t_test" in kg1_clean["diagnostics"]
            and "r5_32_offline_closure_probes" in v_clean["r5_closure_probes"]["prereg_scope_tag_note"]
            and str(EXPECTED_R5_PROBE_COUNT) in v_clean["r5_closure_probes"]["prereg_scope_tag_note"]
            and "r5_32_offline_closure_probes" in rep_clean,
            "R5_64 KG-1 top-level binding or R5 scope note fail",
            code="R5_FAIL",
        )
        passed_ids.append("R5_64_R3_L2_L3_KG1_BOUND_AND_SCOPE_NOTE")

        ps_fn = "posix_" + "spawn"
        fk_fn = "fo" + "rk"
        ct_mod = "cty" + "pes"
        cdll_fn = "CD" + "LL"
        cdll_attr = "cd" + "ll"
        _run_synthetic_ast_probe(tmp_py, "p65a.py", f"def f(o):\n    return o.{ps_fn}('/bin/sh', [], {{}})\n", "AST_FORBIDDEN_CALL", "R5_65_POSIX_SPAWN")
        _run_synthetic_ast_probe(tmp_py, "p65b.py", f"def f(o):\n    return o.{fk_fn}()\n", "AST_FORBIDDEN_CALL", "R5_65_OS_FORK")
        _run_synthetic_ast_probe(tmp_py, "p65c.py", f"from os import {ps_fn}\n", "AST_FORBIDDEN_IMPORT", "R5_65_FROM_POSIX_SPAWN")
        _run_synthetic_ast_probe(tmp_py, "p65d.py", f"from os import {fk_fn}\n", "AST_FORBIDDEN_IMPORT", "R5_65_FROM_FORK")
        _run_synthetic_ast_probe(tmp_py, "p65e.py", f"import {ct_mod}\ndef f():\n    return {ct_mod}.{cdll_fn}('libc.so.6')\n", "AST_FORBIDDEN_CALL", "R5_65_CTYPES_CDLL_LIBC")
        _run_synthetic_ast_probe(tmp_py, "p65f.py", f"import {ct_mod}\ndef f():\n    return {ct_mod}.{cdll_fn}('libnvidia-ml.so.1')\n", "AST_FORBIDDEN_CALL", "R5_65_CTYPES_CDLL_OUTSIDE")
        _run_synthetic_ast_probe(tmp_py, "p65g.py", f"import {ct_mod} as ct\n", "AST_FORBIDDEN_IMPORT", "R5_65_CTYPES_ALIAS")
        _run_synthetic_ast_probe(tmp_py, "p65h.py", f"from {ct_mod} import {cdll_fn}\n", "AST_FORBIDDEN_IMPORT", "R5_65_FROM_CTYPES")
        _run_synthetic_ast_probe(tmp_py, "p65i.py", f"import {ct_mod}\ndef f():\n    return {ct_mod}.{cdll_attr}\n", "AST_FORBIDDEN_ATTR", "R5_65_CTYPES_CDLL_ATTR")
        passed_ids.append("R5_65_R3_L4_AST_SPAWN_FORK_CTYPES")

    m_tc = _clone_json(base_out)
    m_tc["nvml_telemetry"]["telemetry_complete"] = False
    vm_tc = derive_verdict_from_outcomes(prereg, prereg_sha, m_tc, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_tc["kill_gates"]["KG-4"]["pass"] is False
        and vm_tc["kill_gates"]["KG-4"]["sub_checks"]["nvml_complete_with_disclaimer"] is False
        and vm_tc["nvml_telemetry"]["verified_complete"] is False,
        "R5_66 telemetry_complete=False fail",
        code="R5_FAIL",
    )
    m_hz = _clone_json(base_out)
    dur_hz = 100.0
    n_samp_hz = 1000
    avg_w_hz = float(m_hz["nvml_telemetry"]["nvml_avg_power_w"])
    ej_hz = avg_w_hz * dur_hz
    steps_hz = int(m_hz["nvml_telemetry"]["total_steps"])
    toks_hz = int(m_hz["nvml_telemetry"]["tokens_processed"])
    m_hz["nvml_telemetry"]["duration_s"] = dur_hz
    m_hz["nvml_telemetry"]["nvml_samples"] = n_samp_hz
    m_hz["nvml_telemetry"]["nvml_hz"] = float(n_samp_hz) / dur_hz
    m_hz["nvml_telemetry"]["energy_j_total"] = ej_hz
    m_hz["nvml_telemetry"]["energy_j_per_step"] = ej_hz / float(steps_hz)
    m_hz["nvml_telemetry"]["energy_j_per_sample"] = ej_hz / float(toks_hz)
    m_hz["nvml_telemetry"]["energy_samples_per_j"] = float(toks_hz) / ej_hz
    m_hz["nvml_telemetry"]["energy_j_per_tok"] = ej_hz / float(toks_hz)
    m_hz["nvml_telemetry"]["energy_tok_per_j"] = float(toks_hz) / ej_hz
    m_hz["nvml_telemetry"]["energy_wh_run"] = ej_hz / 3600.0
    vm_hz = derive_verdict_from_outcomes(prereg, prereg_sha, m_hz, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_hz["nvml_telemetry"]["math_consistent"] is True
        and vm_hz["nvml_telemetry"]["verified_complete"] is False
        and vm_hz["kill_gates"]["KG-4"]["pass"] is False,
        "R5_66 nvml_hz < min_hz fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_66_R3_L5_NVML_COMPLETE_FALSE_AND_HZ_LOW")

    m_ns = _clone_json(base_out)
    dur_ns = 0.05
    n_samp_ns = 5
    avg_w_ns = float(m_ns["nvml_telemetry"]["nvml_avg_power_w"])
    ej_ns = avg_w_ns * dur_ns
    steps_ns = int(m_ns["nvml_telemetry"]["total_steps"])
    toks_ns = int(m_ns["nvml_telemetry"]["tokens_processed"])
    m_ns["nvml_telemetry"]["duration_s"] = dur_ns
    m_ns["nvml_telemetry"]["nvml_samples"] = n_samp_ns
    m_ns["nvml_telemetry"]["nvml_hz"] = float(n_samp_ns) / dur_ns
    m_ns["nvml_telemetry"]["energy_j_total"] = ej_ns
    m_ns["nvml_telemetry"]["energy_j_per_step"] = ej_ns / float(steps_ns)
    m_ns["nvml_telemetry"]["energy_j_per_sample"] = ej_ns / float(toks_ns)
    m_ns["nvml_telemetry"]["energy_samples_per_j"] = float(toks_ns) / ej_ns
    m_ns["nvml_telemetry"]["energy_j_per_tok"] = ej_ns / float(toks_ns)
    m_ns["nvml_telemetry"]["energy_tok_per_j"] = float(toks_ns) / ej_ns
    m_ns["nvml_telemetry"]["energy_wh_run"] = ej_ns / 3600.0
    vm_ns = derive_verdict_from_outcomes(prereg, prereg_sha, m_ns, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_ns["nvml_telemetry"]["math_consistent"] is True
        and vm_ns["nvml_telemetry"]["verified_complete"] is False
        and vm_ns["kill_gates"]["KG-4"]["pass"] is False,
        "R5_67 nvml_samples < min_samples fail",
        code="R5_FAIL",
    )
    m_v0 = _clone_json(base_out)
    m_v0["hardware"]["peak_vram_bytes"] = 0
    m_v0["hardware"]["peak_vram_gib"] = 0.0
    vm_v0 = derive_verdict_from_outcomes(prereg, prereg_sha, m_v0, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_v0["kill_gates"]["KG-4"]["pass"] is False
        and vm_v0["kill_gates"]["KG-4"]["sub_checks"]["vram_within_2gib"] is False,
        "R5_67 peak_vram_gib == 0.0 fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_67_R3_L5_NVML_SAMPLES_LOW_AND_VRAM_ZERO")

    # 68-69: R4 Blocking MED Closure Probes (S230-R4-M1 & S230-R4-M2)
    with tempfile.TemporaryDirectory() as tmp_r4_raw:
        tmp_r4 = Path(tmp_r4_raw)
        _run_synthetic_ast_probe(
            tmp_r4,
            "p68a.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_68_AUGASSIGN_DIV",
            q_override={"_exact_det_q": "def _exact_det_q():\n    q = 1\n    q /= 2\n    return q\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r4,
            "p68b.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_68_AUGASSIGN_NEG_POW",
            q_override={"_exact_det_q": "def _exact_det_q():\n    q = 2\n    q **= -1\n    return q\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r4,
            "p68c.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_68_AUGASSIGN_POS_POW",
            q_override={"_exact_det_q": "def _exact_det_q():\n    q = 2\n    q **= 2\n    return q\n"},
        )
        passed_ids.append("R5_68_R4_M1_EXACT_Q_AUGASSIGN_DIV_AND_POW")

        sp_v = "spa" + "wnv"
        ex_vp = "ex" + "ecvp"
        d_cls = "__cl" + "ass__"
        d_base = "__ba" + "se__"
        d_bases = "__bas" + "es__"
        d_mro = "__m" + "ro__"
        d_dict = "__di" + "ct__"
        _run_synthetic_ast_probe(tmp_r4, "p69a.py", f"def f(o):\n    return o.{sp_v}\n", "AST_FORBIDDEN_ATTR", "R5_69_SPAWNV_ATTR")
        _run_synthetic_ast_probe(tmp_r4, "p69b.py", f"def f(o):\n    return o.{ex_vp}\n", "AST_FORBIDDEN_ATTR", "R5_69_EXECVP_ATTR")
        _run_synthetic_ast_probe(tmp_r4, "p69c.py", f"def f(o):\n    return o.{sp_v}(0, '/bin/sh', [])\n", "AST_FORBIDDEN_CALL", "R5_69_SPAWNV_CALL")
        _run_synthetic_ast_probe(tmp_r4, "p69d.py", f"from os import {sp_v}\n", "AST_FORBIDDEN_IMPORT", "R5_69_FROM_SPAWNV")
        _run_synthetic_ast_probe(tmp_r4, "p69e.py", f"from os import {ex_vp}\n", "AST_FORBIDDEN_IMPORT", "R5_69_FROM_EXECVP")
        _run_synthetic_ast_probe(tmp_r4, "p69f.py", f"def f():\n    return {sp_v}\n", "AST_FORBIDDEN_CALL", "R5_69_SPAWNV_BARE")
        for idx_d, d_attr in enumerate((d_cls, d_base, d_bases, d_mro, d_dict)):
            _run_synthetic_ast_probe(tmp_r4, f"p69g_{idx_d}.py", f"def f(o):\n    return o.{d_attr}\n", "AST_FORBIDDEN_ATTR", f"R5_69_DUNDER_{idx_d}")
        passed_ids.append("R5_69_R4_M2_AST_SPAWN_EXEC_AND_DUNDER_ATTRS")

    # 70-72: R4 LOW Polish Closure Probes (S230-R4-L1..L8)
    m_leg = _clone_json(base_out)
    del m_leg["nvml_telemetry"]["examples_processed"]
    del m_leg["nvml_telemetry"]["energy_samples_per_j"]
    vm_leg = derive_verdict_from_outcomes(prereg, prereg_sha, m_leg, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_leg["nvml_telemetry"]["verified_complete"] is True
        and vm_leg["nvml_telemetry"]["raw_examples_fields_present"] is False
        and vm_leg["nvml_telemetry"]["examples_processed"] == base_out["nvml_telemetry"]["tokens_processed"]
        and vm_leg["nvml_telemetry"]["energy_samples_per_j"] == vm_leg["nvml_telemetry"]["energy_tok_per_j"],
        "R5_70 legacy NVML schema reconciliation fail",
        code="R5_FAIL",
    )
    m_ex = _clone_json(base_out)
    m_ex["nvml_telemetry"]["examples_processed"] = 123
    vm_ex = derive_verdict_from_outcomes(prereg, prereg_sha, m_ex, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_ex["nvml_telemetry"]["math_consistent"] is False
        and vm_ex["nvml_telemetry"]["verified_complete"] is False
        and vm_ex["kill_gates"]["KG-4"]["pass"] is False,
        "R5_70 mismatched examples_processed fail",
        code="R5_FAIL",
    )
    m_es = _clone_json(base_out)
    m_es["nvml_telemetry"]["energy_samples_per_j"] = 123.0
    vm_es = derive_verdict_from_outcomes(prereg, prereg_sha, m_es, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    _require(
        vm_es["nvml_telemetry"]["math_consistent"] is False
        and vm_es["nvml_telemetry"]["verified_complete"] is False
        and vm_es["kill_gates"]["KG-4"]["pass"] is False,
        "R5_70 mismatched energy_samples_per_j fail",
        code="R5_FAIL",
    )
    m_cad1 = _clone_json(base_out)
    m_cad1["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok"] = 2125
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m_cad1, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "T1_STEPS_CADENCE",
        "R5_70_T1_CADENCE_GROK",
    )
    m_cad2 = _clone_json(base_out)
    m_cad2["task1_grokking"]["ANNA_HINGED_FLOOR"]["101"]["steps_to_grok_99"] = 2125
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m_cad2, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw),
        "T1_STEPS_CADENCE",
        "R5_70_T1_CADENCE_GROK99",
    )
    passed_ids.append("R5_70_R4_L1_L6_NVML_ALIASES_AND_T1_CADENCE")

    m_neg_red = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m_neg_red["task2_manifold_ae"]["ANNA_HINGED_FLOOR"][s]["val_mse"] = 1.0596 * float(
            m_neg_red["task2_manifold_ae"]["ANNA_ORIG"][s]["val_mse"]
        )
    vm_neg_red = derive_verdict_from_outcomes(prereg, prereg_sha, m_neg_red, "0" * 64, base_hyg, stub_r5, prereg_raw=prereg_raw)
    rep_neg_red = render_stage1_report(vm_neg_red)
    _require(
        "higher (`-5.96%` reduction)" in rep_neg_red
        and "-5.96%` lower" not in rep_neg_red
        and "-5.96% lower" not in rep_neg_red
        and "lower (`+77." in rep_clean
        and "g_r(p) := -h_r(p) = ln(1+10p) - c1_r*p + c2_r*p*ln(p)" in ags["entropy_rank_r_eff_nonconcavity_regime"]
        and "g_r(p) := -h_r(p) = ln(1+10p) - c1_r*p + c2_r*p*ln(p)" in ags["entropy_rank_preregistered_floors"]
        and "g_r(p) := -h_r(p)" in rep_clean
        and "tr(Cov(Z)) = 1" in ags["hard_rank_guarantee"]
        and "_col_bn_sphere" in ags["hard_rank_guarantee"]
        and "tr(Cov(Z)) = 1" in rep_clean,
        "R5_71 report sign phrasing or g_r/unit-trace analytical note fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_71_R4_L2_L3_L4_REPORT_AND_ANALYTICAL_PHRASING")

    t_zv_gt = paired_one_sided_t_test_gt([2.0, 2.0, 2.0], [1.0, 1.0, 1.0])
    t_zv_lt = paired_one_sided_t_test_lt([1.0, 1.0, 1.0], [2.0, 2.0, 2.0])
    t_zv_eq = paired_one_sided_t_test_lt([1.0, 1.0, 1.0], [1.0, 1.0, 1.0])
    all_v_tests = [
        v_clean["kill_gates"]["KG-1"]["task2_rank_margin_vs_threshold_t_test"],
        v_clean["kill_gates"]["KG-1"]["diagnostics"]["non_gating_task2_rank_raw_t_test"],
        v_clean["kill_gates"]["KG-2"]["steps_vs_base_t_test"],
        v_clean["kill_gates"]["KG-3"]["mse_vs_uncon_t_test"],
        v_clean["kill_gates"]["KG-3"]["edir_vs_uncon_t_test"],
        v_clean["kill_gates"]["KG-3"]["mse_vs_anna_t_test"],
        v_clean["kill_gates"]["KG-3"]["edir_vs_base_t_test"],
    ]
    _require(
        t_zv_gt["zero_variance"] is True
        and t_zv_gt["t_stat"] is None
        and t_zv_gt["p_value"] == 1.0
        and t_zv_lt["zero_variance"] is True
        and t_zv_lt["t_stat"] is None
        and t_zv_lt["p_value"] == 1.0
        and t_zv_eq["zero_variance"] is True
        and t_zv_eq["t_stat"] == 0.0
        and t_zv_eq["p_value"] == 0.5
        and repr(t_zv_eq["mean_diff"]) == "0.0"
        and repr(t_zv_eq["t_stat"]) == "0.0"
        and all(tt["zero_variance"] is False and tt["std_diff"] > 0.0 for tt in all_v_tests)
        and v_clean["exact_q_proofs"]["hinged_bifurcation_supercritical"]["four_ln2_lt_14_5_proved"] is True
        and ags["counterexample_floors_exact_q"] == h_sf["counterexample_floors_exact_q"]
        and ags["equality_boundary_floors_exact_q"] == h_sf["equality_boundary_floors_exact_q"],
        "R5_72 t-test zero_variance, 4*ln2<14/5, or dynamic exact-Q floors fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_72_R4_L5_L7_L8_TTEST_ZEROVAR_LN2_AND_FLOORS")

    # 73-76: R5 Audit Closure Probes (S230-R5-M1, S230-R5-M2, S230-R5-L1, S230-R5-L2)
    with tempfile.TemporaryDirectory() as tmp_r5_raw:
        tmp_r5 = Path(tmp_r5_raw)
        r5_m1_calls = (
            "Po" + "pen",
            "r" + "un",
            "ca" + "ll",
            "check_" + "call",
            "check_" + "output",
            "get" + "output",
            "getstatus" + "output",
        )
        r5_m1_attrs = (
            "__load" + "er__",
            "__sp" + "ec__",
            "__co" + "de__",
            "__clos" + "ure__",
            "cell_" + "contents",
            "gi_" + "frame",
            "gi_" + "code",
            "cr_" + "frame",
            "ag_" + "frame",
            "f_glob" + "als",
            "f_loc" + "als",
            "f_built" + "ins",
            "f_ba" + "ck",
            "tb_" + "frame",
            "__fu" + "nc__",
            "__se" + "lf__",
            "__wrap" + "ped__",
            "co_" + "consts",
            "load_" + "module",
            "exec_" + "module",
        )
        for idx_c, sym in enumerate(r5_m1_calls):
            _run_synthetic_ast_probe(tmp_r5, f"p73a_{idx_c}.py", f"def f(o):\n    return o.{sym}\n", "AST_FORBIDDEN_ATTR", f"R5_73_ATTR_{idx_c}")
            _run_synthetic_ast_probe(tmp_r5, f"p73b_{idx_c}.py", f"def f():\n    return {sym}\n", "AST_FORBIDDEN_CALL", f"R5_73_BARE_{idx_c}")
            _run_synthetic_ast_probe(tmp_r5, f"p73c_{idx_c}.py", f"def f(o):\n    return o.{sym}()\n", "AST_FORBIDDEN_CALL", f"R5_73_CALL_{idx_c}")
        for idx_i, sym in enumerate(r5_m1_attrs):
            _run_synthetic_ast_probe(tmp_r5, f"p73d_{idx_i}.py", f"def f(o):\n    return o.{sym}\n", "AST_FORBIDDEN_ATTR", f"R5_73_IATTR_{idx_i}")
            _run_synthetic_ast_probe(tmp_r5, f"p73e_{idx_i}.py", f"def f():\n    return {sym}\n", "AST_FORBIDDEN_CALL", f"R5_73_IBARE_{idx_i}")
        ld_attr = "__load" + "er__"
        lm_attr = "load_" + "module"
        pp_attr = "Po" + "pen"
        _run_synthetic_ast_probe(
            tmp_r5,
            "p73f_chain.py",
            f"def f(a):\n    return type(a.{ld_attr})('x', 'y').{lm_attr}('x').{pp_attr}\n",
            "AST_FORBIDDEN_CALL",
            "R5_73_LOADER_POPEN_CHAIN",
        )
        _run_synthetic_ast_probe(
            tmp_r5,
            "p73g_bare_chain.py",
            f"def f():\n    return {ld_attr}.{lm_attr}('x').{pp_attr}(['id'])\n",
            "AST_FORBIDDEN_CALL",
            "R5_73_BARE_LOADER_POPEN",
        )
        passed_ids.append("R5_73_R5_M1_AST_SUBPROC_AND_LOADER_CODE_INTROSPECT")

        bp_fn = "break" + "point"
        pdb_m = "p" + "db"
        bdb_m = "b" + "db"
        st_fn = "set_" + "trace"
        pm_fn = "post_" + "mortem"
        pm_short = "p" + "m"
        sys_m = "s" + "ys"
        sys_hooks = ("break" + "pointhook", "set" + "trace", "set" + "profile", "addaudit" + "hook")
        _run_synthetic_ast_probe(tmp_r5, "p74a_bp_call.py", f"def f():\n    return {bp_fn}()\n", "AST_FORBIDDEN_CALL", "R5_74_BP_CALL")
        _run_synthetic_ast_probe(tmp_r5, "p74b_bp_bare.py", f"def f():\n    return {bp_fn}\n", "AST_FORBIDDEN_CALL", "R5_74_BP_BARE")
        _run_synthetic_ast_probe(tmp_r5, "p74c_pdb_imp.py", f"import {pdb_m}\n", "AST_FORBIDDEN_IMPORT", "R5_74_PDB_IMP")
        _run_synthetic_ast_probe(tmp_r5, "p74d_bdb_imp.py", f"import {bdb_m}\n", "AST_FORBIDDEN_IMPORT", "R5_74_BDB_IMP")
        _run_synthetic_ast_probe(tmp_r5, "p74e_from_pdb.py", f"from {pdb_m} import {st_fn}\n", "AST_FORBIDDEN_IMPORT", "R5_74_FROM_PDB")
        _run_synthetic_ast_probe(tmp_r5, "p74f_pdb_bare.py", f"def f():\n    return {pdb_m}\n", "AST_FORBIDDEN_CALL", "R5_74_PDB_BARE")
        _run_synthetic_ast_probe(tmp_r5, "p74g_bdb_bare.py", f"def f():\n    return {bdb_m}\n", "AST_FORBIDDEN_CALL", "R5_74_BDB_BARE")
        for idx_d, dfn in enumerate((st_fn, pm_fn, pm_short)):
            _run_synthetic_ast_probe(tmp_r5, f"p74h_{idx_d}.py", f"def f(o):\n    return o.{dfn}()\n", "AST_FORBIDDEN_CALL", f"R5_74_DBG_CALL_{idx_d}")
            _run_synthetic_ast_probe(tmp_r5, f"p74i_{idx_d}.py", f"def f(o):\n    return o.{dfn}\n", "AST_FORBIDDEN_ATTR", f"R5_74_DBG_ATTR_{idx_d}")
        _run_synthetic_ast_probe(tmp_r5, "p74j_st_bare.py", f"def f():\n    return {st_fn}\n", "AST_FORBIDDEN_CALL", "R5_74_ST_BARE")
        _run_synthetic_ast_probe(tmp_r5, "p74k_pm_bare.py", f"def f():\n    return {pm_fn}\n", "AST_FORBIDDEN_CALL", "R5_74_PM_BARE")
        _run_synthetic_ast_probe(
            tmp_r5,
            "p74l_q_pm.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_74_Q_PM_BARE",
            q_override={"_exact_det_q": f"def _exact_det_q():\n    return {pm_short}\n"},
        )
        for idx_h, hk in enumerate(sys_hooks):
            _run_synthetic_ast_probe(tmp_r5, f"p74m_{idx_h}.py", f"def f(o):\n    return o.{hk}()\n", "AST_FORBIDDEN_CALL", f"R5_74_HK_CALL_{idx_h}")
            _run_synthetic_ast_probe(tmp_r5, f"p74n_{idx_h}.py", f"def f(o):\n    return o.{hk}\n", "AST_FORBIDDEN_ATTR", f"R5_74_HK_ATTR_{idx_h}")
            _run_synthetic_ast_probe(tmp_r5, f"p74o_{idx_h}.py", f"def f():\n    return {hk}\n", "AST_FORBIDDEN_CALL", f"R5_74_HK_BARE_{idx_h}")
            _run_synthetic_ast_probe(tmp_r5, f"p74p_{idx_h}.py", f"def f():\n    return {sys_m}.{hk}\n", "AST_FORBIDDEN_CALL", f"R5_74_SYS_HK_{idx_h}")
        passed_ids.append("R5_74_R5_M2_AST_DEBUGGER_AND_SYS_HOOKS")

        op_fn = "op" + "en"
        io_m = "i" + "o"
        os_m = "o" + "s"
        pth_n = "Pa" + "th"
        _run_synthetic_ast_probe(tmp_r5, "p75a_open_call.py", f"def f(p):\n    return {op_fn}(p, 'r').read()\n", "AST_FORBIDDEN_CALL", "R5_75_OPEN_CALL")
        _run_synthetic_ast_probe(tmp_r5, "p75b_open_bare.py", f"def f():\n    return {op_fn}\n", "AST_FORBIDDEN_CALL", "R5_75_OPEN_BARE")
        _run_synthetic_ast_probe(tmp_r5, "p75c_io_imp.py", f"import {io_m}\n", "AST_FORBIDDEN_IMPORT", "R5_75_IO_IMP")
        _run_synthetic_ast_probe(tmp_r5, "p75d_from_io.py", f"from {io_m} import {op_fn}\n", "AST_FORBIDDEN_IMPORT", "R5_75_FROM_IO_OPEN")
        _run_synthetic_ast_probe(tmp_r5, "p75e_from_os.py", f"from {os_m} import {op_fn}\n", "AST_FORBIDDEN_IMPORT", "R5_75_FROM_OS_OPEN")
        _run_synthetic_ast_probe(tmp_r5, "p75f_attr_open.py", f"def f(x, p):\n    return x.{op_fn}(p)\n", "AST_FORBIDDEN_CALL", "R5_75_ATTR_OPEN_CALL")
        _run_synthetic_ast_probe(tmp_r5, "p75g_attr_open_ref.py", f"def f(x):\n    return x.{op_fn}\n", "AST_FORBIDDEN_ATTR", "R5_75_ATTR_OPEN_REF")
        _run_synthetic_ast_probe(tmp_r5, "p75h_os_open_outside.py", f"def f(p):\n    return {os_m}.{op_fn}(p, 0)\n", "AST_FORBIDDEN_CALL", "R5_75_OS_OPEN_OUTSIDE")
        _run_synthetic_ast_probe(tmp_r5, "p75i_os_open_ref.py", f"def f():\n    return {os_m}.{op_fn}\n", "AST_FORBIDDEN_ATTR", "R5_75_OS_OPEN_REF")
        _run_synthetic_ast_probe(tmp_r5, "p75j_nested_open.py", f"def _open_dir_nofollow(p):\n    return p.{op_fn}('r')\n", "AST_FORBIDDEN_CALL", "R5_75_NON_OS_OPEN_IN_HELPER")
        _run_synthetic_ast_probe(
            tmp_r5,
            "p75k_q_path_call.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_75_Q_PATH_CALL",
            q_override={"_exact_det_q": f"def _exact_det_q():\n    return {pth_n}('.')\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r5,
            "p75l_q_path_bare.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_75_Q_PATH_BARE",
            q_override={"_exact_det_q": f"def _exact_det_q():\n    return {pth_n}\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r5,
            "p75m_q_path_attr.py",
            "",
            "AST_EXACT_Q_VIOLATION",
            "R5_75_Q_PATH_ATTR",
            q_override={"_exact_det_q": f"def _exact_det_q(o):\n    return o.{pth_n}\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r5,
            "p75n_q_open.py",
            "",
            "AST_FORBIDDEN_CALL",
            "R5_75_Q_OPEN",
            q_override={"_exact_det_q": f"def _exact_det_q():\n    return {op_fn}('x')\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r5,
            "p75o_q_os_open.py",
            "",
            "AST_FORBIDDEN_CALL",
            "R5_75_Q_OS_OPEN",
            q_override={"_exact_det_q": f"def _exact_det_q():\n    return {os_m}.{op_fn}('x', 0)\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r5,
            "p75p_q_io_open.py",
            "",
            "AST_FORBIDDEN_CALL",
            "R5_75_Q_IO_OPEN",
            q_override={"_exact_det_q": f"def _exact_det_q():\n    return {io_m}.{op_fn}('x')\n"},
        )
        passed_ids.append("R5_75_R5_L1_AST_OPEN_IO_AND_EXACT_Q_PATH_OS_OPEN")

    _expect_gate_error(lambda: _parse_fraction_tok("1e9999999"), "JSON_EXACT_Q_EXP_OVERFLOW", "R5_76_EXP_POS_HUGE")
    _expect_gate_error(lambda: _parse_fraction_tok("1E-9999999"), "JSON_EXACT_Q_EXP_OVERFLOW", "R5_76_EXP_NEG_HUGE")
    _expect_gate_error(lambda: _parse_fraction_tok("1e65"), "JSON_EXACT_Q_EXP_OVERFLOW", "R5_76_EXP_GT_64")
    _expect_gate_error(lambda: _parse_fraction_tok("1e-65"), "JSON_EXACT_Q_EXP_OVERFLOW", "R5_76_EXP_LT_NEG64")
    _expect_gate_error(lambda: _parse_fraction_tok("1e1e1"), "JSON_EXACT_Q_ERROR", "R5_76_EXP_MULTI_E")
    _expect_gate_error(lambda: _parse_fraction_tok("1e1_0"), "JSON_EXACT_Q_ERROR", "R5_76_EXP_UNDERSCORE")
    _expect_gate_error(lambda: parse_json_bytes_exact_q(b'{"x": 1e9999999}', "r5_exp"), "JSON_EXACT_Q_EXP_OVERFLOW", "R5_76_JSON_EXACT_Q_EXP_HUGE")
    _expect_gate_error(lambda: parse_json_bytes_exact_q(b'{"x": 1e-9999999}', "r5_exp_neg"), "JSON_EXACT_Q_EXP_OVERFLOW", "R5_76_JSON_EXACT_Q_EXP_NEG_HUGE")
    _require(
        _parse_fraction_tok("1e-8") == Fraction(1, 100000000)
        and _parse_fraction_tok("1e64") == Fraction(10 ** 64, 1)
        and _parse_fraction_tok("1e-64") == Fraction(1, 10 ** 64)
        and parse_json_bytes_exact_q(b'{"x": 1.25e-2}', "r5_exp_ok")["x"] == Fraction(1, 80),
        "R5_76 valid scientific exponent parsing fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_76_R5_L2_EXACT_Q_EXPONENT_BOUND")

    # 77-80: R6 Structural Allowlist Closure Probes (S230-R6-M1 & S230-R6-M2)
    with tempfile.TemporaryDirectory() as tmp_r6_raw:
        tmp_r6 = Path(tmp_r6_raw)

        # R5_77: S230-R6-M1 strict exact-Q structural allowlist (negative + positive coverage)
        m_mod = "ma" + "th"
        lg2_fn = "lo" + "g2"
        sq_fn = "sq" + "rt"
        js_mod = "js" + "on"
        lds_fn = "loa" + "ds"
        tf_mod = "temp" + "file"
        ntf_fn = "Named" + "TemporaryFile"
        td_fn = "Temporary" + "Directory"
        flt_fn = "flo" + "at"
        r6_q_bad = (
            f"def _exact_det_q():\n    return {m_mod}.{lg2_fn}(2)\n",
            f"def _exact_det_q():\n    return {m_mod}.{sq_fn}(2)\n",
            f"def _exact_det_q():\n    return {m_mod}.pi\n",
            f"def _exact_det_q():\n    g = {m_mod}.gcd\n    return g(2, 4)\n",
            f"def _exact_det_q():\n    m = {m_mod}\n    return m\n",
            f"def _exact_det_q():\n    return {js_mod}.{lds_fn}('1.5')\n",
            f"def _exact_det_q():\n    return {js_mod}.get('a')\n",
            f"def _exact_det_q():\n    return {js_mod}\n",
            f"def _exact_det_q():\n    return {tf_mod}.{ntf_fn}()\n",
            f"def _exact_det_q():\n    return {tf_mod}.{td_fn}()\n",
            f"def _exact_det_q():\n    return {tf_mod}\n",
            f"def _exact_det_q():\n    return {flt_fn}(1)\n",
            "def _exact_det_q():\n    return pow(2, 3)\n",
            "def _exact_det_q():\n    return divmod(5, 2)\n",
            "def _exact_det_q():\n    return round(1)\n",
            "def _exact_det_q():\n    return Fraction.from_float(1)\n",
            "def _exact_det_q(a):\n    return a.numerator()\n",
            "def _exact_det_q(xs):\n    return xs.append\n",
            "def _exact_det_q():\n    return (lambda: 1)()\n",
            "def _exact_det_q():\n    fs = [int]\n    return fs[0]('1')\n",
            "def _exact_det_q():\n    return (1).real\n",
            "@dec\ndef _exact_det_q():\n    return 0\n",
            "def _exact_det_q():\n    def inner():\n        return 1\n    return inner()\n",
            "def _exact_det_q():\n    Fraction = int\n    return Fraction(1)\n",
            "def _exact_det_q():\n    return type('X', (), {})\n",
        )
        for idx_q, q_src in enumerate(r6_q_bad):
            _run_synthetic_ast_probe(
                tmp_r6,
                f"p77a_{idx_q}.py",
                "",
                "AST_EXACT_Q_VIOLATION",
                f"R5_77_Q_BLOCK_{idx_q}",
                q_override={"_exact_det_q": q_src},
            )
        _run_synthetic_ast_probe(
            tmp_r6,
            "p77_q_dunder_cls.py",
            "",
            "AST_FORBIDDEN_ATTR",
            "R5_77_Q_DUNDER_CLASS",
            q_override={"_exact_det_q": "def _exact_det_q():\n    return ''.__class__\n"},
        )
        _run_synthetic_ast_probe(
            tmp_r6,
            "p77_shadow_math.py",
            f"{m_mod} = 1\n",
            "AST_FORBIDDEN_CALL",
            "R5_77_Q_SHADOW_MATH",
        )
        _run_synthetic_ast_probe(
            tmp_r6,
            "p77_shadow_frac.py",
            "Fraction = int\n",
            "AST_EXACT_Q_VIOLATION",
            "R5_77_Q_SHADOW_FRAC",
        )
        q_ok_src = (
            "def _exact_det_q(a: Fraction, s: str) -> dict[str, Any]:\n"
            "    xs = list(range(len(s)))\n"
            "    xs.append(int('1'))\n"
            "    xs.extend([abs(-2), min(3, 4), max(1, 2), sum([1, 2])])\n"
            "    xs.sort()\n"
            "    ys = sorted(zip(xs, enumerate(xs)))\n"
            "    b = bool(all([True, any([False, isinstance(a, Fraction)])]))\n"
            "    d = dict(k=repr(tuple(ys)))\n"
            "    d.update({'n': a.numerator + a.denominator})\n"
            "    ks = list(d.keys())\n"
            "    vs = list(d.values())\n"
            "    its = list(d.items())\n"
            "    dc = d.copy()\n"
            "    st = set([1])\n"
            "    st.add(2)\n"
            "    fz = frozenset(st)\n"
            "    t = s.strip().lower().upper().split(',')\n"
            "    ok = s.startswith('a') or s.endswith('z')\n"
            "    j = ','.join(t)\n"
            f"    mg = {m_mod}.gcd(6, 9) + {m_mod}.isqrt(9) + {m_mod}.lcm(2, 3) + {m_mod}.comb(4, 2) + {m_mod}.factorial(3)\n"
            "    q = _q_div(Fraction(mg, 1), Fraction(1, 1))\n"
            "    _require(type(q) is Fraction and b and ok and len(fz) > 0 and len(ks) > 0 and len(vs) > 0 and len(its) > 0, 'ok')\n"
            "    return {'q': str(dc.get('n', 0)), 'j': j}\n"
        )
        q_ok_bodies = {name: f"def {name}():\n    return 0\n" for name in sorted(EXACT_Q_FUNC_NAMES)}
        q_ok_bodies["_exact_det_q"] = q_ok_src
        p77_ok = tmp_r6 / "p77_ok.py"
        _write_bytes_atomic_nofollow(p77_ok, ("\n".join(q_ok_bodies[k] for k in sorted(q_ok_bodies))).encode("utf-8"))
        res_p77_ok = scan_python_ast_and_hygiene(p77_ok)
        _require(res_p77_ok["ast_clean"] is True, "R5_77 positive exact-Q allowlist probe failed", code="R5_FAIL")
        passed_ids.append("R5_77_R6_M1_EXACT_Q_CALL_ALLOWLIST")

        # R5_78: S230-R6-M2 strict top-level module import allowlist
        bad_imps = (
            "import " + "run" + "py",
            "from " + "run" + "py import " + "run_" + "path",
            "import " + "soc" + "ket",
            "from " + "soc" + "ket import " + "soc" + "ket",
            "import " + "shu" + "til",
            "from " + "shu" + "til import " + "rm" + "tree",
            "import " + "multi" + "processing",
            "from " + "multi" + "processing import " + "Pro" + "cess",
            "import " + "url" + "lib.request",
            "import " + "ht" + "tp.client",
            "import " + "pic" + "kle",
            "import " + "p" + "ty",
            "import " + "web" + "browser",
            "import " + "co" + "de",
            "import " + "con" + "current.futures",
            "import os.path",
            f"import {js_mod} as j",
            f"import {tf_mod} as tf",
            f"from {tf_mod} import {ntf_fn}",
            "from " + "path" + "lib import " + "Pa" + "th as P",
            "from " + "path" + "lib import PurePosixPath",
            "from fractions import gcd",
            "import " + "tor" + "ch",
        )
        for idx_i, imp_line in enumerate(bad_imps):
            _run_synthetic_ast_probe(tmp_r6, f"p78i_{idx_i}.py", imp_line + "\n", "AST_FORBIDDEN_IMPORT", f"R5_78_IMP_{idx_i}")

        r6_bad_syms = (
            "run" + "py",
            "soc" + "ket",
            "shu" + "til",
            "multi" + "processing",
            "run_" + "path",
            "run_" + "module",
            "rm" + "tree",
            "Pro" + "cess",
        )
        for idx_s, bsym in enumerate(r6_bad_syms):
            _run_synthetic_ast_probe(tmp_r6, f"p78b_{idx_s}.py", f"def f():\n    return {bsym}\n", "AST_FORBIDDEN_CALL", f"R5_78_BARE_{idx_s}")
            _run_synthetic_ast_probe(tmp_r6, f"p78a_{idx_s}.py", f"def f(o):\n    return o.{bsym}\n", "AST_FORBIDDEN_ATTR", f"R5_78_ATTR_{idx_s}")
        _run_synthetic_ast_probe(tmp_r6, "p78_ntf.py", f"def f():\n    return {tf_mod}.{ntf_fn}()\n", "AST_FORBIDDEN_CALL", "R5_78_TEMPFILE_NTF")
        _run_synthetic_ast_probe(tmp_r6, "p78_td.py", f"def f():\n    return {tf_mod}.{td_fn}()\n", "AST_FORBIDDEN_CALL", "R5_78_TEMPFILE_TD_OUTSIDE")
        _run_synthetic_ast_probe(tmp_r6, "p78_os_rm.py", "def f(p):\n    return os.remove(p)\n", "AST_FORBIDDEN_CALL", "R5_78_OS_REMOVE")
        _run_synthetic_ast_probe(tmp_r6, "p78_os_env.py", "def f():\n    return os.environ\n", "AST_FORBIDDEN_ATTR", "R5_78_OS_ENVIRON")
        _run_synthetic_ast_probe(tmp_r6, "p78_os_alias.py", "def f():\n    o = os\n    return o\n", "AST_FORBIDDEN_CALL", "R5_78_OS_BARE_ALIAS")
        tr_m = "tor" + "ch"
        _run_synthetic_ast_probe(tmp_r6, "p78_torch_load.py", f"def f({tr_m}):\n    return {tr_m}.load('x')\n", "AST_FORBIDDEN_CALL", "R5_78_TORCH_LOAD")
        _run_synthetic_ast_probe(tmp_r6, "p78_torch_save.py", f"def f({tr_m}):\n    return {tr_m}.save(1, 'x')\n", "AST_FORBIDDEN_CALL", "R5_78_TORCH_SAVE")
        _run_synthetic_ast_probe(tmp_r6, "p78_torch_hub.py", f"def f({tr_m}):\n    return {tr_m}.hub\n", "AST_FORBIDDEN_ATTR", "R5_78_TORCH_HUB")
        passed_ids.append("R5_78_R6_M2_IMPORT_ALLOWLIST")

        # R5_79: S230-R6-M2 Path & write_text/read_text/write_bytes/read_bytes blocking
        pth_n = "Pa" + "th"
        wt_m = "write_" + "text"
        rt_m = "read_" + "text"
        wb_m = "write_" + "bytes"
        rb_m = "read_" + "bytes"
        for idx_rw, rw_m in enumerate((wt_m, rt_m, wb_m, rb_m)):
            arg_s = "'x'" if "write" in rw_m else ""
            _run_synthetic_ast_probe(tmp_r6, f"p79a_{idx_rw}.py", f"def f(p):\n    return p.{rw_m}({arg_s})\n", "AST_FORBIDDEN_CALL", f"R5_79_METHOD_CALL_{idx_rw}")
            _run_synthetic_ast_probe(tmp_r6, f"p79b_{idx_rw}.py", f"def f(p):\n    return p.{rw_m}\n", "AST_FORBIDDEN_ATTR", f"R5_79_METHOD_ATTR_{idx_rw}")
            _run_synthetic_ast_probe(tmp_r6, f"p79c_{idx_rw}.py", f"def f():\n    return {pth_n}('x').{rw_m}({arg_s})\n", "AST_FORBIDDEN_CALL", f"R5_79_PATH_METHOD_{idx_rw}")
            _run_synthetic_ast_probe(tmp_r6, f"p79d_{idx_rw}.py", f"def run_r5_closure_probes():\n    return {pth_n}('x').{rw_m}({arg_s})\n", "AST_FORBIDDEN_CALL", f"R5_79_PATH_IN_HELPER_{idx_rw}")
        _run_synthetic_ast_probe(tmp_r6, "p79_path_outside.py", f"def f(p):\n    return {pth_n}(p)\n", "AST_FORBIDDEN_CALL", "R5_79_PATH_OUTSIDE_HELPER")
        _run_synthetic_ast_probe(tmp_r6, "p79_path_bare.py", f"def f():\n    return {pth_n}\n", "AST_FORBIDDEN_CALL", "R5_79_PATH_BARE_VAL")
        _run_synthetic_ast_probe(tmp_r6, "p79_path_attr.py", f"def f(o):\n    return o.{pth_n}\n", "AST_FORBIDDEN_ATTR", "R5_79_PATH_ATTR")
        _run_synthetic_ast_probe(tmp_r6, "p79_ann_call.py", f"def f(x: {pth_n}('y')) -> int:\n    return 0\n", "AST_FORBIDDEN_CALL", "R5_79_ANN_CALL")
        passed_ids.append("R5_79_R6_M2_PATH_WRITE_READ_ALLOWLIST")

        # R5_80: S230-R6-M2 remaining filesystem mutation methods outside scoped helpers
        uncond_fs_ops = ("ren" + "ame", "ch" + "mod", "symlink_" + "to", "hardlink_" + "to", "tou" + "ch")
        for idx_u, fop in enumerate(uncond_fs_ops):
            _run_synthetic_ast_probe(tmp_r6, f"p80a_{idx_u}.py", f"def f(p):\n    return p.{fop}('y')\n", "AST_FORBIDDEN_CALL", f"R5_80_UNCOND_CALL_{idx_u}")
            _run_synthetic_ast_probe(tmp_r6, f"p80b_{idx_u}.py", f"def f(p):\n    return p.{fop}\n", "AST_FORBIDDEN_ATTR", f"R5_80_UNCOND_ATTR_{idx_u}")
            _run_synthetic_ast_probe(tmp_r6, f"p80c_{idx_u}.py", f"def f():\n    return {fop}\n", "AST_FORBIDDEN_CALL", f"R5_80_UNCOND_BARE_{idx_u}")

        scoped_fs_ops = ("un" + "link", "rm" + "dir", "mk" + "dir", "rep" + "lace")
        for idx_sc, sop in enumerate(scoped_fs_ops):
            _run_synthetic_ast_probe(tmp_r6, f"p80d_{idx_sc}.py", f"def f(p):\n    return p.{sop}()\n", "AST_FORBIDDEN_CALL", f"R5_80_NON_OS_CALL_{idx_sc}")
            _run_synthetic_ast_probe(tmp_r6, f"p80e_{idx_sc}.py", f"def f(p):\n    return p.{sop}\n", "AST_FORBIDDEN_ATTR", f"R5_80_NON_OS_ATTR_{idx_sc}")
            _run_synthetic_ast_probe(tmp_r6, f"p80f_{idx_sc}.py", f"def f():\n    return os.{sop}('x')\n", "AST_FORBIDDEN_CALL", f"R5_80_OS_OUTSIDE_CALL_{idx_sc}")
            _run_synthetic_ast_probe(tmp_r6, f"p80g_{idx_sc}.py", f"def f():\n    return os.{sop}\n", "AST_FORBIDDEN_ATTR", f"R5_80_OS_OUTSIDE_ATTR_{idx_sc}")
        _run_synthetic_ast_probe(tmp_r6, "p80_os_write_out.py", "def f():\n    return os.write(1, b'x')\n", "AST_FORBIDDEN_CALL", "R5_80_OS_WRITE_OUTSIDE")
        _run_synthetic_ast_probe(tmp_r6, "p80_os_rep_ref.py", "def _write_bytes_atomic_nofollow():\n    return os.replace\n", "AST_FORBIDDEN_ATTR", "R5_80_OS_REPLACE_UNCALLED")
        passed_ids.append("R5_80_R6_M2_FS_MUTATION_SCOPED_HELPERS")

    _require(
        len(passed_ids) == EXPECTED_R5_PROBE_COUNT,
        f"Expected {EXPECTED_R5_PROBE_COUNT} R5 probes, got {len(passed_ids)}",
        code="R5_COUNT_MISMATCH",
    )
    return {
        "all_passed": True,
        "passed_count": len(passed_ids),
        "probe_ids": passed_ids,
    }


# ---------------------------------------------------------------------------
# Live 100 Hz NVML Energy Telemetry Monitor (Lock + Safe Teardown)
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler with Lock, 64-bit 0x7FF throttle audit, and safe teardown."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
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
        self._thread: threading.Thread | None = None
        self._lib: Any = None
        self._handle = ctypes.c_void_p()
        self._exited = False
        self._shutdown_clean = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        lib.nvmlInit_v2.argtypes = []
        lib.nvmlInit_v2.restype = ctypes.c_int
        lib.nvmlShutdown.argtypes = []
        lib.nvmlShutdown.restype = ctypes.c_int
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed", code="NVML_INIT_FAIL")
        try:
            lib.nvmlDeviceGetHandleByIndex_v2.argtypes = [ctypes.c_uint, ctypes.POINTER(ctypes.c_void_p)]
            lib.nvmlDeviceGetHandleByIndex_v2.restype = ctypes.c_int
            lib.nvmlDeviceGetPowerUsage.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint)]
            lib.nvmlDeviceGetPowerUsage.restype = ctypes.c_int
            lib.nvmlDeviceGetTemperature.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.POINTER(ctypes.c_uint)]
            lib.nvmlDeviceGetTemperature.restype = ctypes.c_int
            lib.nvmlDeviceGetCurrentClocksThrottleReasons.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(ctypes.c_ulonglong),
            ]
            lib.nvmlDeviceGetCurrentClocksThrottleReasons.restype = ctypes.c_int
            rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
            _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed", code="NVML_HANDLE_FAIL")
        except BaseException:
            lib.nvmlShutdown()
            raise
        self._lib = lib
        with self._lock:
            self._stop = False
            self.samples_mw.clear()
            self.temps_c.clear()
            self.throttle_or_mask = 0
            self.power_getter_fails = 0
            self.temp_getter_fails = 0
            self.throttle_getter_fails = 0
            self._exited = False
            self._shutdown_clean = False
            self.t_start = time.monotonic()

        def _poll() -> None:
            pw = ctypes.c_uint()
            tp = ctypes.c_uint()
            th = ctypes.c_ulonglong()
            period = 1.0 / self.sample_hz
            while True:
                with self._lock:
                    if self._stop:
                        break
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

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        with self._lock:
            self._stop = True
        if self._thread is not None:
            self._thread.join(timeout=3.0)
        with self._lock:
            self.t_end = time.monotonic()
            self._exited = True
        if self._lib is not None:
            if self._thread is None or not self._thread.is_alive():
                rc_sd = self._lib.nvmlShutdown()
                self._shutdown_clean = (rc_sd == 0)
            else:
                self._shutdown_clean = False

    def summary(
        self,
        total_steps: int,
        tokens_processed: int | None = None,
        min_samples: int = 10,
        min_hz: float = 50.0,
        *,
        examples_processed: int | None = None,
    ) -> dict[str, Any]:
        """Compute NVML summary; tokens_processed is retained as legacy schema alias for batch examples."""
        with self._lock:
            _require(self._exited, "NvmlEnergyMonitor.summary() called before __exit__", code="NVML_NOT_EXITED")
            _require(self._shutdown_clean, "NVML poll thread did not exit cleanly before nvmlShutdown", code="NVML_SHUTDOWN_FAIL")
            _require(self.t_start is not None and self.t_end is not None, "Missing NVML timestamps", code="NVML_NO_TIME")
            dur = max(1e-6, float(self.t_end - self.t_start))
            n_samp = len(self.samples_mw)
            _require(n_samp >= 1, "Zero NVML samples captured", code="NVML_ZERO_SAMPLES")
            avg_w = (sum(self.samples_mw) / float(n_samp)) * 1e-3
            peak_t = float(max(self.temps_c) if self.temps_c else 0.0)
            mean_t = float(sum(self.temps_c) / float(len(self.temps_c)) if self.temps_c else 0.0)
            th_mask = int(self.throttle_or_mask)
            p_fails = int(self.power_getter_fails)
            t_fails = int(self.temp_getter_fails)
            th_fails = int(self.throttle_getter_fails)
        work_items = examples_processed if examples_processed is not None else tokens_processed
        _require(
            work_items is not None and int(total_steps) > 0 and int(work_items) > 0,
            "Non-positive steps/examples in NVML summary",
            code="NVML_NONPOS_WORK",
        )
        steps = int(total_steps)
        tok = int(work_items)
        energy_j = avg_w * dur
        hz = float(n_samp) / dur
        unk_bits = int(th_mask & (~NVML_KNOWN_THROTTLE_MASK))
        complete = (
            p_fails == 0
            and t_fails == 0
            and th_fails == 0
            and unk_bits == 0
            and n_samp >= int(min_samples)
            and hz >= float(min_hz)
            and avg_w > 0.0
            and energy_j > 0.0
        )
        return {
            "provenance_tag": NVML_PROVENANCE_TAG,
            "disclaimer": NVML_DISCLAIMER,
            "duration_s": dur,
            "total_steps": steps,
            "tokens_processed": tok,
            "examples_processed": tok,
            "nvml_samples": n_samp,
            "nvml_hz": hz,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_step": energy_j / float(steps),
            "energy_j_per_sample": energy_j / float(tok),
            "energy_samples_per_j": float(tok) / max(1e-12, energy_j),
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / max(1e-12, energy_j),
            "energy_wh_run": energy_j / 3600.0,
            "peak_temp_c": peak_t,
            "mean_temp_c": mean_t,
            "throttle_or_mask": th_mask,
            "unknown_throttle_bits": unk_bits,
            "power_getter_fails": p_fails,
            "temp_getter_fails": t_fails,
            "throttle_getter_fails": th_fails,
            "telemetry_complete": complete,
        }


# ---------------------------------------------------------------------------
# PyTorch Lazy-Imported Operators, Models & Datasets (S229 Exact Anchors)
# ---------------------------------------------------------------------------

def _torch_modules() -> tuple[Any, Any, Any]:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    return torch, nn, F


def _seed_everything(torch: Any, seed: int) -> None:
    torch.manual_seed(seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(seed)


def _col_bn_sphere(torch: Any, F: Any, h: Any, eps_std: float, eps_norm: float) -> Any:
    """Exact upstream the-puzzler/ANNA Col-BN + S^(C-1) projection."""
    mu = h.mean(dim=0, keepdim=True)
    sd = h.std(dim=0, keepdim=True, unbiased=False).clamp_min(eps_std)
    z_col = (h - mu) / sd
    return F.normalize(z_col, dim=-1, eps=eps_norm)


def _col_bn_sphere_batched(torch: Any, F: Any, hb: Any, eps_std: float, eps_norm: float) -> Any:
    """Batched [L, n, d] Col-BN + S^(C-1) projection mathematically identical to per-layer _col_bn_sphere."""
    mu = hb.mean(dim=1, keepdim=True)
    sd = hb.std(dim=1, keepdim=True, unbiased=False).clamp_min(eps_std)
    z_col = (hb - mu) / sd
    return F.normalize(z_col, dim=-1, eps=eps_norm)


def _col_bn_sphere_list(torch: Any, F: Any, hidden_list: list[Any], eps_std: float, eps_norm: float) -> list[Any]:
    """Compute Col-BN + S^(C-1) once per layer (shared across ANNA and spectral-floor losses)."""
    return [_col_bn_sphere(torch, F, h, eps_std=eps_std, eps_norm=eps_norm) for h in hidden_list]


def _get_eye(torch: Any, eye_cache: dict[tuple[Any, ...], Any], d: int, dtype: Any, device: Any) -> Any:
    key = ("eye", d, dtype, device)
    eye = eye_cache.get(key)
    if eye is None:
        eye = torch.eye(d, dtype=dtype, device=device)
        eye_cache[key] = eye
    return eye


def _get_eye_b(torch: Any, eye_cache: dict[tuple[Any, ...], Any], d: int, dtype: Any, device: Any) -> Any:
    key = ("eye_b", d, dtype, device)
    eye_b = eye_cache.get(key)
    if eye_b is None:
        eye_b = _get_eye(torch, eye_cache, d, dtype, device).unsqueeze(0)
        eye_cache[key] = eye_b
    return eye_b


def _get_eye_bool(torch: Any, eye_cache: dict[tuple[Any, ...], Any], n: int, device: Any, batched: bool = False) -> Any:
    key = ("eye_bool", n, device, batched)
    mask = eye_cache.get(key)
    if mask is None:
        m = torch.eye(n, dtype=torch.bool, device=device)
        mask = m.unsqueeze(0) if batched else m
        eye_cache[key] = mask
    return mask


def _anna_dirichlet_from_z(
    torch: Any,
    z_list: list[Any],
    ks: list[int],
    eye_cache: dict[tuple[Any, ...], Any] | None = None,
) -> Any:
    """ANNA spherical k-NN Laplacian Dirichlet loss via exact chordal identity ||z_a-z_b||^2 = 2 - 2<z_a,z_b>."""
    n_layers = len(z_list)
    _require(n_layers == len(ks) and n_layers >= 1, "Hidden/ks length mismatch", code="ANNA_KS_MISMATCH")
    cache = eye_cache if eye_cache is not None else {}
    shape_groups: dict[tuple[int, int], list[int]] = {}
    for idx, z in enumerate(z_list):
        shape_groups.setdefault((int(z.shape[0]), int(z.shape[1])), []).append(idx)

    total = z_list[0].new_zeros(())
    for (n, _d), idxs in shape_groups.items():
        if len(idxs) == 1:
            idx = idxs[0]
            z = z_list[idx]
            k_eff = min(int(ks[idx]), n - 1)
            _require(k_eff >= 1, "Batch too small for ANNA k-NN", code="ANNA_BATCH_SMALL")
            sim = z @ z.T
            eye_b = _get_eye_bool(torch, cache, n, z.device, batched=False)
            with torch.no_grad():
                nb = sim.detach().masked_fill(eye_b, -2.0).topk(k_eff, dim=1).indices
            loss_l = (2.0 - 2.0 * torch.gather(sim, 1, nb)).mean().clamp_min(0.0)
            total = total + loss_l
        else:
            zb = torch.stack([z_list[i] for i in idxs], dim=0)
            sims = torch.bmm(zb, zb.transpose(1, 2))
            eye_b = _get_eye_bool(torch, cache, n, zb.device, batched=True)
            with torch.no_grad():
                sims_det = sims.detach().masked_fill(eye_b, -2.0)
            for pos, idx in enumerate(idxs):
                k_eff = min(int(ks[idx]), n - 1)
                _require(k_eff >= 1, "Batch too small for ANNA k-NN", code="ANNA_BATCH_SMALL")
                with torch.no_grad():
                    nb = sims_det[pos].topk(k_eff, dim=1).indices
                loss_l = (2.0 - 2.0 * torch.gather(sims[pos], 1, nb)).mean().clamp_min(0.0)
                total = total + loss_l
    return total / float(n_layers)


def _epijepa_unconstrained_from_z(
    torch: Any,
    z_list: list[Any],
    eta: float,
    eye_cache: dict[tuple[Any, ...], Any],
) -> Any:
    """Exact Track S229 unconstrained isotropic EpiJEPA coding-rate deficit (zero-sync SPD cholesky_ex)."""
    n_layers = len(z_list)
    _require(n_layers >= 1, "Empty z_list in EpiJEPA", code="EPIJEPA_EMPTY")
    max_per_dim = 0.5 * math.log2(1.0 + eta)
    inv_ln2 = 1.0 / math.log(2.0)

    shape_groups: dict[tuple[int, int], list[int]] = {}
    for idx, z in enumerate(z_list):
        shape_groups.setdefault((int(z.shape[0]), int(z.shape[1])), []).append(idx)

    total = z_list[0].new_zeros(())
    for (n, d), idxs in shape_groups.items():
        scale = eta * float(d) / float(n)
        if len(idxs) == 1:
            z = z_list[idxs[0]]
            eye = _get_eye(torch, eye_cache, d, z.dtype, z.device)
            chol, _info = torch.linalg.cholesky_ex(eye + scale * (z.T @ z), check_errors=False)
            logdet = 2.0 * chol.diagonal().log().sum()
            bits_per_dim = (0.5 * logdet * inv_ln2) / float(d)
            total = total + (max_per_dim - bits_per_dim)
        else:
            zb = torch.stack([z_list[i] for i in idxs], dim=0)
            eye_b = _get_eye_b(torch, eye_cache, d, zb.dtype, zb.device)
            grams = torch.bmm(zb.transpose(1, 2), zb)
            chols, _info = torch.linalg.cholesky_ex(eye_b + scale * grams, check_errors=False)
            logdets = 2.0 * chols.diagonal(dim1=-2, dim2=-1).log().sum(dim=-1)
            bits_per_dim = (0.5 * logdets * inv_ln2) / float(d)
            total = total + (max_per_dim - bits_per_dim).sum()
    return total / float(n_layers)


def _hinged_epi_from_z(
    torch: Any,
    z_list: list[Any],
    eta: float,
    h_min: float,
    eye_cache: dict[tuple[Any, ...], Any],
    sign: float = 1.0,
) -> Any:
    """Hinged intrinsic-dimension spectral floor: sign * (1/L) sum_l max(0, H_min - S_epi(Z_l))^2.

    Uses dimension-invariant covariance coding rate S_epi(Z) = 0.5 * log2 det(I_d + eta * (1/n) Z^T Z).
    Condition number of I_d + (eta/n) Z^T Z is strictly bounded in [1, 1 + eta] (SPD -> zero-sync cholesky_ex).
    """
    n_layers = len(z_list)
    _require(n_layers >= 1, "Empty z_list in hinged Epi", code="HINGE_EMPTY")
    inv_ln2 = 1.0 / math.log(2.0)

    shape_groups: dict[tuple[int, int], list[int]] = {}
    for idx, z in enumerate(z_list):
        shape_groups.setdefault((int(z.shape[0]), int(z.shape[1])), []).append(idx)

    total = z_list[0].new_zeros(())
    for (n, d), idxs in shape_groups.items():
        scale = eta / float(n)
        if len(idxs) == 1:
            z = z_list[idxs[0]]
            eye = _get_eye(torch, eye_cache, d, z.dtype, z.device)
            chol, _info = torch.linalg.cholesky_ex(eye + scale * (z.T @ z), check_errors=False)
            logdet = 2.0 * chol.diagonal().log().sum()
            sepi = 0.5 * logdet * inv_ln2
            deficit = (h_min - sepi).clamp_min(0.0)
            total = total + deficit * deficit
        else:
            zb = torch.stack([z_list[i] for i in idxs], dim=0)
            eye_b = _get_eye_b(torch, eye_cache, d, zb.dtype, zb.device)
            grams = torch.bmm(zb.transpose(1, 2), zb)
            chols, _info = torch.linalg.cholesky_ex(eye_b + scale * grams, check_errors=False)
            logdets = 2.0 * chols.diagonal(dim1=-2, dim2=-1).log().sum(dim=-1)
            sepis = 0.5 * logdets * inv_ln2
            deficits = (h_min - sepis).clamp_min(0.0)
            total = total + (deficits * deficits).sum()
    return (sign / float(n_layers)) * total


def _apply_unit_grad(torch: Any, params: list[Any]) -> None:
    """Exact upstream anna/train.py:104-106 unit-norm global gradient normalization (zero CPU-GPU sync)."""
    grads = [p.grad for p in params if p.grad is not None]
    if not grads:
        return
    sq_sum = sum(g.detach().pow(2).sum() for g in grads)
    gn = torch.sqrt(sq_sum).clamp_min(1e-12)
    for g in grads:
        g.div_(gn)


def _measure_rep_metrics(
    torch: Any,
    F: Any,
    hidden_list: list[Any],
    eta: float,
    collapse_thr: float,
    eps_std: float,
    eps_norm: float,
) -> dict[str, float]:
    """Compute effective spectral rank, S_epi_cov bits, S229 log2 det bits, collapse frac, and offset_share."""
    eff_ranks: list[float] = []
    sepis: list[float] = []
    ldets: list[float] = []
    cfracs: list[float] = []
    nn99s: list[float] = []
    offsets: list[float] = []
    inv_ln2 = 1.0 / math.log(2.0)
    with torch.no_grad():
        for h in hidden_list:
            h64 = h.detach().double()
            h_mean_sq = float(h64.mean(dim=0).pow(2).sum().item())
            h_norm_sq = max(1e-12, float(h64.pow(2).sum(dim=1).mean().item()))
            offsets.append(h_mean_sq / h_norm_sq)

            z = _col_bn_sphere(torch, F, h.detach(), eps_std=eps_std, eps_norm=eps_norm).double()
            n, d = z.shape
            cov = (z.T @ z) / float(n)
            evals, evecs = torch.linalg.eigh(cov)
            evals = evals.clamp_min(0.0)
            s_ev = float(evals.sum().item())
            probs = evals / max(1e-12, s_ev)
            pos = probs[probs > 1e-15]
            ent = float((-(pos * pos.log())).sum().item())
            eff_ranks.append(math.exp(ent))

            eye = torch.eye(d, dtype=torch.float64, device=z.device)
            # Dimension-invariant covariance coding rate S_epi(Z) = 0.5*log2 det(I + eta * cov)
            _, logdet_cov = torch.linalg.slogdet(eye + eta * cov)
            sepis.append(float(0.5 * logdet_cov.item() * inv_ln2))
            # S229 ambient-scaled coding rate 0.5*log2 det(I + eta * d * cov)
            _, logdet_s229 = torch.linalg.slogdet(eye + (eta * float(d)) * cov)
            ldets.append(float(0.5 * logdet_s229.item() * inv_ln2))

            v1 = evecs[:, -1]
            abs_proj = (z @ v1).abs()
            cfracs.append(float((abs_proj > collapse_thr).double().mean().item()))

            z_sub = z[: min(n, 512)]
            sim = (z_sub @ z_sub.T).abs()
            sim.fill_diagonal_(-1.0)
            nn_max = sim.max(dim=1).values
            nn99s.append(float((nn_max > collapse_thr).double().mean().item()))

    return {
        "effective_rank": _mean(eff_ranks),
        "bottleneck_effective_rank": eff_ranks[-1],
        "sepi_cov_bits": _mean(sepis),
        "log2_det_bits": _mean(ldets),
        "antipodal_collapse_frac": _mean(cfracs),
        "nn_max_abs_cos_gt99_frac": _mean(nn99s),
        "offset_share": _mean(offsets),
    }


def _ramp_weight(max_val: float, step: int, start: int, end: int) -> float:
    if max_val == 0.0 or step < start:
        return 0.0
    if step >= end or end <= start:
        return max_val
    return max_val * float(step - start) / float(end - start)


def _build_grok_mlp(torch: Any, nn: Any, F: Any, modulus: int, d_emb: int, d_model: int, n_layers: int) -> Any:
    class GrokMLP(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.emb = nn.Embedding(modulus, d_emb)
            self.in_proj = nn.Linear(2 * d_emb, d_model)
            self.lns = nn.ModuleList([nn.LayerNorm(d_model) for _ in range(n_layers)])
            self.fc1 = nn.ModuleList([nn.Linear(d_model, d_model) for _ in range(n_layers)])
            self.fc2 = nn.ModuleList([nn.Linear(d_model, d_model) for _ in range(n_layers)])
            self.ln_out = nn.LayerNorm(d_model)
            self.head = nn.Linear(d_model, modulus)

        def forward(self, pairs: Any) -> tuple[Any, list[Any]]:
            ea = self.emb(pairs[:, 0])
            eb = self.emb(pairs[:, 1])
            h = self.in_proj(torch.cat([ea, eb], dim=-1))
            hiddens: list[Any] = []
            for ln, l1, l2 in zip(self.lns, self.fc1, self.fc2):
                u = F.gelu(l1(ln(h)))
                hiddens.append(u)
                h = h + l2(u)
            logits = self.head(self.ln_out(h))
            return logits, hiddens

    return GrokMLP()


def _build_manifold_ae(nn: Any, F: Any, ambient_dim: int, enc_dims: list[int], dec_dims: list[int]) -> Any:
    class ManifoldAE(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            e_layers: list[Any] = []
            in_d = ambient_dim
            for d_out in enc_dims:
                e_layers.append(nn.Linear(in_d, d_out))
                in_d = d_out
            self.enc = nn.ModuleList(e_layers)
            d_layers: list[Any] = []
            for d_out in dec_dims:
                d_layers.append(nn.Linear(in_d, d_out))
                in_d = d_out
            self.dec = nn.ModuleList(d_layers)

        def forward(self, x: Any) -> tuple[Any, list[Any]]:
            h = x
            hiddens: list[Any] = []
            last_idx = len(self.enc) - 1
            for i, layer in enumerate(self.enc):
                h = layer(h)
                if i < last_idx:
                    h = F.gelu(h)
                hiddens.append(h)
            y = h
            d_last = len(self.dec) - 1
            for i, layer in enumerate(self.dec):
                y = layer(y)
                if i < d_last:
                    y = F.gelu(y)
            return y, hiddens

    return ManifoldAE()


def _manifold_features_from_angles(torch: Any, theta: Any, phi: Any) -> Any:
    """Exact Track S229 deterministic 24D embedding: 8 symmetric Torus/Sphere dims + 16 asymmetric modes."""
    feats = [
        (2.0 + torch.cos(phi)) * torch.cos(theta),
        (2.0 + torch.cos(phi)) * torch.sin(theta),
        torch.sin(phi),
        torch.sin(theta) * torch.cos(phi),
        torch.sin(theta) * torch.sin(phi),
        torch.cos(theta),
        torch.cos(2.0 * theta) * torch.cos(phi),
        torch.sin(2.0 * phi) * torch.cos(theta),
    ]
    harm_specs = [
        (1.0, 2.0, 0.71, True),
        (2.0, 1.0, 1.37, False),
        (2.0, 3.0, 2.13, True),
        (3.0, 1.0, 0.43, False),
        (1.0, 3.0, 1.91, True),
        (3.0, 2.0, 2.77, False),
        (2.0, 2.0, 0.95, True),
        (3.0, 3.0, 1.63, False),
    ]
    for pm, qm, psi, use_cos in harm_specs:
        arg = pm * theta + qm * phi + psi if use_cos else pm * theta - qm * phi + psi
        feats.append(torch.cos(arg) if use_cos else torch.sin(arg))

    bump_specs = [
        (0.85, 1.20, 0.30),
        (1.90, 4.10, 0.35),
        (3.15, 0.75, 0.40),
        (4.55, 2.60, 0.45),
        (5.40, 5.10, 0.28),
        (2.40, 2.95, 0.38),
        (0.40, 4.85, 0.42),
        (4.10, 1.45, 0.32),
    ]
    for c_th, c_ph, sig in bump_specs:
        d2 = torch.sin(0.5 * (theta - c_th)) ** 2 + torch.sin(0.5 * (phi - c_ph)) ** 2
        feats.append(torch.exp(-d2 / (2.0 * sig * sig)))

    return torch.stack(feats, dim=-1)


def _generate_manifold_dataset(torch: Any, prereg: dict[str, Any], dev: Any) -> dict[str, Any]:
    t2 = prereg["task2_manifold_ae"]
    eps_std = float(prereg["operators"]["col_bn_eps"])
    n_tr = int(t2["n_train"])
    n_va = int(t2["n_val"])
    n_sym = int(t2["sym_probe_n"])
    k_int = int(t2["intrinsic_knn_k"])

    g_tr = torch.Generator(device="cpu").manual_seed(int(t2["train_data_seed"]))
    th_tr = torch.rand(n_tr, generator=g_tr) * (2.0 * math.pi)
    ph_tr = torch.rand(n_tr, generator=g_tr) * (2.0 * math.pi)

    g_va = torch.Generator(device="cpu").manual_seed(int(t2["val_data_seed"]))
    th_va = torch.rand(n_va, generator=g_va) * (2.0 * math.pi)
    ph_va = torch.rand(n_va, generator=g_va) * (2.0 * math.pi)

    tr_set = set(zip(th_tr.tolist(), ph_tr.tolist()))
    va_set = set(zip(th_va.tolist(), ph_va.tolist()))
    _require(len(tr_set & va_set) == 0, "Manifold train/val overlap detected", code="DATA_LEAKAGE")

    raw_tr = _manifold_features_from_angles(torch, th_tr, ph_tr)
    raw_va = _manifold_features_from_angles(torch, th_va, ph_va)

    mu = raw_tr.mean(dim=0, keepdim=True)
    sd = raw_tr.std(dim=0, keepdim=True, unbiased=False).clamp_min(eps_std)
    x_tr = (raw_tr - mu) / sd
    x_va = (raw_va - mu) / sd

    t2_emb = torch.stack([torch.cos(th_va), torch.sin(th_va), torch.cos(ph_va), torch.sin(ph_va)], dim=-1)
    dmat = torch.cdist(t2_emb, t2_emb, p=2)
    dmat.fill_diagonal_(1e9)
    val_true_nb = dmat.topk(k_int, dim=1, largest=False).indices

    g_sy = torch.Generator(device="cpu").manual_seed(int(t2["val_data_seed"]) + 100)
    th_sy = torch.rand(n_sym, generator=g_sy) * (2.0 * math.pi)
    ph_sy = torch.rand(n_sym, generator=g_sy) * (2.0 * math.pi)
    x_sy_a = (_manifold_features_from_angles(torch, th_sy, ph_sy) - mu) / sd
    x_sy_b = (_manifold_features_from_angles(torch, (2.0 * math.pi - th_sy) % (2.0 * math.pi), ph_sy) - mu) / sd

    return {
        "x_train": x_tr.to(dev),
        "x_val": x_va.to(dev),
        "val_true_nb": val_true_nb.to(dev),
        "x_sym_a": x_sy_a.to(dev),
        "x_sym_b": x_sy_b.to(dev),
    }


# ---------------------------------------------------------------------------
# Experiment Runners: Probe 0, Task 1, Task 2 (Exact Paired-Seed Fairness)
# ---------------------------------------------------------------------------

def _apply_arm_regularizer(
    torch: Any,
    F: Any,
    arm: str,
    hidden_list: list[Any],
    ks: list[int],
    w_anna: float,
    w_uncon: float,
    w_hinge: float,
    eta: float,
    h_min_pri: float,
    h_min_mod: float,
    eye_cache: dict[tuple[Any, ...], Any],
    eps_std: float,
    eps_norm: float,
) -> Any:
    """Compute exact ANNA + spectral regularizer sharing one batched Col-BN+Sphere pass & zero-sync cholesky_ex."""
    if arm == "BASELINE_STD":
        return hidden_list[0].new_zeros(())
    need_anna = w_anna > 0.0
    need_uncon = arm == "ANNA_EPI_UNCONSTRAINED" and w_uncon > 0.0
    need_hinge = (
        arm in ("ANNA_HINGED_FLOOR", "ANNA_HINGED_MOD", "R5_WRONG_SIGN_HINGE", "R5_SHUFFLED_LABELS")
        and w_hinge > 0.0
    )
    if not need_anna and not need_uncon and not need_hinge:
        return hidden_list[0].new_zeros(())

    n_layers = len(hidden_list)
    _require(n_layers == len(ks) and n_layers >= 1, "Hidden/ks length mismatch", code="ANNA_KS_MISMATCH")
    inv_ln2 = 1.0 / math.log(2.0)
    max_per_dim = 0.5 * math.log2(1.0 + eta) if need_uncon else 0.0
    h_min = h_min_mod if arm == "ANNA_HINGED_MOD" else h_min_pri
    hinge_sign = -1.0 if arm == "R5_WRONG_SIGN_HINGE" else 1.0

    # Group layers with identical (n, d) ONCE for batched Col-BN, bmm, and zero-sync cholesky_ex
    shape_groups: dict[tuple[int, int], list[int]] = {}
    for idx, h in enumerate(hidden_list):
        shape_groups.setdefault((int(h.shape[0]), int(h.shape[1])), []).append(idx)

    anna_sum = hidden_list[0].new_zeros(())
    epi_sum = hidden_list[0].new_zeros(())

    for (n, d), idxs in shape_groups.items():
        if len(idxs) == 1:
            idx = idxs[0]
            z = _col_bn_sphere(torch, F, hidden_list[idx], eps_std=eps_std, eps_norm=eps_norm)
            if need_anna:
                k_eff = min(int(ks[idx]), n - 1)
                _require(k_eff >= 1, "Batch too small for ANNA k-NN", code="ANNA_BATCH_SMALL")
                sim = z @ z.T
                eye_bool = _get_eye_bool(torch, eye_cache, n, z.device, batched=False)
                with torch.no_grad():
                    nb = sim.detach().masked_fill(eye_bool, -2.0).topk(k_eff, dim=1).indices
                anna_sum = anna_sum + (2.0 - 2.0 * torch.gather(sim, 1, nb)).mean().clamp_min(0.0)
            if need_uncon:
                eye = _get_eye(torch, eye_cache, d, z.dtype, z.device)
                chol, _info = torch.linalg.cholesky_ex(eye + (eta * float(d) / float(n)) * (z.T @ z), check_errors=False)
                bits_per_dim = (chol.diagonal().log().sum() * inv_ln2) / float(d)
                epi_sum = epi_sum + (max_per_dim - bits_per_dim)
            elif need_hinge:
                eye = _get_eye(torch, eye_cache, d, z.dtype, z.device)
                chol, _info = torch.linalg.cholesky_ex(eye + (eta / float(n)) * (z.T @ z), check_errors=False)
                sepi = chol.diagonal().log().sum() * inv_ln2
                deficit = (h_min - sepi).clamp_min(0.0)
                epi_sum = epi_sum + deficit * deficit
        else:
            hb = torch.stack([hidden_list[i] for i in idxs], dim=0)
            zb = _col_bn_sphere_batched(torch, F, hb, eps_std=eps_std, eps_norm=eps_norm)
            if need_anna:
                sims = torch.bmm(zb, zb.transpose(1, 2))
                eye_bool_b = _get_eye_bool(torch, eye_cache, n, zb.device, batched=True)
                with torch.no_grad():
                    sims_det = sims.detach().masked_fill(eye_bool_b, -2.0)
                for pos, idx in enumerate(idxs):
                    k_eff = min(int(ks[idx]), n - 1)
                    _require(k_eff >= 1, "Batch too small for ANNA k-NN", code="ANNA_BATCH_SMALL")
                    with torch.no_grad():
                        nb = sims_det[pos].topk(k_eff, dim=1).indices
                    anna_sum = anna_sum + (2.0 - 2.0 * torch.gather(sims[pos], 1, nb)).mean().clamp_min(0.0)
            if need_uncon:
                eye_b = _get_eye_b(torch, eye_cache, d, zb.dtype, zb.device)
                grams = torch.bmm(zb.transpose(1, 2), zb)
                chols, _info = torch.linalg.cholesky_ex(eye_b + (eta * float(d) / float(n)) * grams, check_errors=False)
                bits_per_dim = (chols.diagonal(dim1=-2, dim2=-1).log().sum(dim=-1) * inv_ln2) / float(d)
                epi_sum = epi_sum + (max_per_dim - bits_per_dim).sum()
            elif need_hinge:
                eye_b = _get_eye_b(torch, eye_cache, d, zb.dtype, zb.device)
                grams = torch.bmm(zb.transpose(1, 2), zb)
                chols, _info = torch.linalg.cholesky_ex(eye_b + (eta / float(n)) * grams, check_errors=False)
                sepis = chols.diagonal(dim1=-2, dim2=-1).log().sum(dim=-1) * inv_ln2
                deficits = (h_min - sepis).clamp_min(0.0)
                epi_sum = epi_sum + (deficits * deficits).sum()

    inv_l = 1.0 / float(n_layers)
    reg = hidden_list[0].new_zeros(())
    if need_anna:
        reg = reg + (w_anna * inv_l) * anna_sum
    if need_uncon:
        reg = reg + (w_uncon * inv_l) * epi_sum
    elif need_hinge:
        reg = reg + (w_hinge * hinge_sign * inv_l) * epi_sum
    return reg


def _run_probe0(
    torch: Any,
    nn: Any,
    F: Any,
    prereg: dict[str, Any],
    dev: Any,
    steps_override: int | None = None,
) -> tuple[dict[str, Any], int, int]:
    cfg = prereg["probe0_rank1_collapse"]
    ops = prereg["operators"]
    eta = float(ops["epijepa_eta"])
    h_min_pri = float(ops["h_min_primary_bits"])
    h_min_mod = float(ops["h_min_mod_bits"])
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    n = int(cfg["n_samples"])
    d = int(cfg["dim"])
    k_nb = int(cfg["k_neighbors"])
    eps = float(cfg["init_noise_eps"])
    steps = int(steps_override if steps_override is not None else cfg["steps"])
    lr = float(cfg["lr"])
    lam_anna = float(cfg["lam_anna"])
    lam_uncon = float(cfg["lam_epi_unconstrained"])
    lam_hinge = float(cfg["lam_hinge"])
    seeds = [int(s) for s in prereg["seeds"]]
    arms = list(cfg["arms"])
    eye_cache: dict[tuple[Any, ...], Any] = {}

    # Static exact Rank-1 check (eps = 0)
    g0 = torch.Generator(device="cpu").manual_seed(22900)
    u0 = torch.cat([torch.ones(n // 2), -torch.ones(n - n // 2)])
    s0 = torch.where(torch.arange(d) % 2 == 0, torch.ones(d), -torch.ones(d))
    m0 = torch.randn(d, generator=g0)
    h_exact = (u0[:, None] * s0[None, :] + m0[None, :]).to(dev)
    with torch.no_grad():
        z0 = _col_bn_sphere_list(torch, F, [h_exact], eps_std=eps_std, eps_norm=eps_norm)
        la0 = float(_anna_dirichlet_from_z(torch, z0, [k_nb]).item())
        met0 = _measure_rep_metrics(torch, F, [h_exact], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
        def0 = max(0.0, h_min_pri - met0["sepi_cov_bits"])

    direct_res: dict[str, dict[str, Any]] = {a: {} for a in arms}
    mlp_res: dict[str, dict[str, Any]] = {a: {} for a in arms}
    total_steps = 0
    total_examples = 0

    for seed in seeds:
        g = torch.Generator(device="cpu").manual_seed(seed * 17 + 1)
        u = torch.cat([torch.ones(n // 2), -torch.ones(n - n // 2)])
        u = u[torch.randperm(n, generator=g)]
        s = torch.where(torch.rand(d, generator=g) > 0.5, torch.ones(d), -torch.ones(d))
        m = torch.randn(d, generator=g)
        noise = torch.randn((n, d), generator=g)
        h_init = (u[:, None] * s[None, :] + m[None, :] + eps * noise).to(dev)
        init_met = _measure_rep_metrics(torch, F, [h_init], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)

        for arm in arms:
            _seed_everything(torch, seed)
            h_param = nn.Parameter(h_init.clone())
            opt = torch.optim.Adam([h_param], lr=lr)
            for _ in range(steps):
                opt.zero_grad(set_to_none=True)
                loss = _apply_arm_regularizer(
                    torch, F, arm, [h_param], [k_nb],
                    lam_anna, lam_uncon, lam_hinge, eta, h_min_pri, h_min_mod, eye_cache,
                    eps_std=eps_std, eps_norm=eps_norm,
                )
                loss.backward()
                opt.step()
            total_steps += steps
            total_examples += steps * n
            with torch.no_grad():
                zf = _col_bn_sphere_list(torch, F, [h_param], eps_std=eps_std, eps_norm=eps_norm)
                aloss = float(_anna_dirichlet_from_z(torch, zf, [k_nb]).item())
                met = _measure_rep_metrics(torch, F, [h_param], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
            direct_res[arm][str(seed)] = {
                "seed": seed,
                "final_effective_rank": met["effective_rank"],
                "final_antipodal_collapse_frac": met["antipodal_collapse_frac"],
                "final_nn_max_abs_cos_gt99_frac": met["nn_max_abs_cos_gt99_frac"],
                "final_anna_loss": aloss,
                "final_sepi_cov_bits": met["sepi_cov_bits"],
                "final_log2_det_bits": met["log2_det_bits"],
                "delta_sepi_from_init": met["sepi_cov_bits"] - init_met["sepi_cov_bits"],
            }
            del h_param, opt

        # Sub-probe 0b: Near-Rank-1 initialized 2-layer MLP dynamics
        in_d = int(cfg["mlp_in_dim"])
        hid_d = int(cfg["mlp_hidden_dim"])
        mse_w = float(cfg["mlp_task_mse_weight"])
        g_m = torch.Generator(device="cpu").manual_seed(seed * 31 + 7)
        x_m = torch.randn((n, in_d), generator=g_m).to(dev)
        u1 = torch.randn((hid_d, 1), generator=g_m)
        v1 = torch.randn((1, in_d), generator=g_m)
        w1_init = (u1 @ v1) / math.sqrt(float(in_d)) + eps * torch.randn((hid_d, in_d), generator=g_m)
        u2 = torch.randn((hid_d, 1), generator=g_m)
        v2 = torch.randn((1, hid_d), generator=g_m)
        w2_init = (u2 @ v2) / math.sqrt(float(hid_d)) + eps * torch.randn((hid_d, hid_d), generator=g_m)
        w3_init = 0.2 * torch.randn((in_d, hid_d), generator=g_m)

        for arm in arms:
            _seed_everything(torch, seed)
            l1 = nn.Linear(in_d, hid_d).to(dev)
            l2 = nn.Linear(hid_d, hid_d).to(dev)
            l3 = nn.Linear(hid_d, in_d).to(dev)
            with torch.no_grad():
                l1.weight.copy_(w1_init.to(dev))
                l1.bias.zero_()
                l2.weight.copy_(w2_init.to(dev))
                l2.bias.zero_()
                l3.weight.copy_(w3_init.to(dev))
                l3.bias.zero_()
            # Note (S230-L9): locked PREREG.json specifies lr=0.05 (direct dynamics) and omits mlp_lr;
            # Sub-probe 0b uses inherited Track S229 constant PROBE0_MLP_LR_S229_INHERITED = 0.01.
            opt = torch.optim.Adam(
                list(l1.parameters()) + list(l2.parameters()) + list(l3.parameters()),
                lr=PROBE0_MLP_LR_S229_INHERITED,
            )
            for _ in range(steps):
                opt.zero_grad(set_to_none=True)
                h1 = F.gelu(l1(x_m))
                h2 = F.gelu(l2(h1))
                out_m = l3(h2)
                loss = mse_w * F.mse_loss(out_m, x_m) + _apply_arm_regularizer(
                    torch, F, arm, [h1, h2], [k_nb, k_nb // 2],
                    lam_anna, lam_uncon, lam_hinge, eta, h_min_pri, h_min_mod, eye_cache,
                    eps_std=eps_std, eps_norm=eps_norm,
                )
                loss.backward()
                opt.step()
            total_steps += steps
            total_examples += steps * n
            with torch.no_grad():
                h1 = F.gelu(l1(x_m))
                h2 = F.gelu(l2(h1))
                met = _measure_rep_metrics(torch, F, [h1, h2], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
            mlp_res[arm][str(seed)] = {
                "seed": seed,
                "final_effective_rank": met["effective_rank"],
                "final_antipodal_collapse_frac": met["antipodal_collapse_frac"],
                "final_sepi_cov_bits": met["sepi_cov_bits"],
                "final_log2_det_bits": met["log2_det_bits"],
            }
            del l1, l2, l3, opt

    eye_cache.clear()
    out = {
        "static_exact_rank1_check": {
            "anna_loss_at_eps0": la0,
            "sepi_cov_bits_at_eps0": met0["sepi_cov_bits"],
            "hinge_deficit_primary_at_eps0": def0,
            "effective_rank_at_eps0": met0["effective_rank"],
            "antipodal_collapse_frac_at_eps0": met0["antipodal_collapse_frac"],
        },
        "direct_dynamics": direct_res,
        "mlp_dynamics": mlp_res,
    }
    return out, total_steps, total_examples


def _run_task1_grokking(
    torch: Any,
    nn: Any,
    F: Any,
    prereg: dict[str, Any],
    dev: Any,
    max_steps_override: int | None = None,
    eval_every_override: int | None = None,
) -> tuple[dict[str, Any], int, int]:
    cfg = prereg["task1_grokking"]
    ops = prereg["operators"]
    p = int(cfg["modulus"])
    n_tr = int(cfg["n_train"])
    n_va = int(cfg["n_val"])
    d_emb = int(cfg["d_emb"])
    d_model = int(cfg["d_model"])
    n_layers = int(cfg["n_layers"])
    bs = int(cfg["batch_size"])
    max_steps = int(max_steps_override if max_steps_override is not None else cfg["max_steps"])
    eval_every = int(eval_every_override if eval_every_override is not None else cfg["eval_every_steps"])
    grok_thr = float(cfg["grok_acc_threshold"])
    grok_thr_99 = float(cfg["s229_ref_acc_threshold"])
    lr = float(cfg["lr"])
    lr_warm = int(cfg["lr_warmup_steps"])
    betas = (float(cfg["betas"][0]), float(cfg["betas"][1]))
    adam_eps = float(cfg["adam_eps"])
    wd = float(cfg["weight_decay"])
    r_start = int(cfg["reg_ramp_start"])
    r_end = int(cfg["reg_ramp_end"])
    ks = [int(k) for k in cfg["anna_ks"]]
    lam_anna = float(cfg["lam_anna"])
    lam_uncon = float(cfg["lam_epi_unconstrained"])
    lam_hinge = float(cfg["lam_hinge"])
    eta = float(ops["epijepa_eta"])
    h_min_pri = float(ops["h_min_primary_bits"])
    h_min_mod = float(ops["h_min_mod_bits"])
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    seeds = [int(s) for s in prereg["seeds"]]
    arms = list(cfg["arms"])
    eye_cache: dict[tuple[Any, ...], Any] = {}

    grid_a = torch.arange(p).repeat_interleave(p)
    grid_b = torch.arange(p).repeat(p)
    all_x = torch.stack([grid_a, grid_b], dim=-1)
    all_y = (grid_a + grid_b) % p
    g_split = torch.Generator(device="cpu").manual_seed(int(cfg["data_split_seed"]))
    perm = torch.randperm(p * p, generator=g_split)
    tr_idx = perm[:n_tr]
    va_idx = perm[n_tr:]
    _require(len(tr_idx) == n_tr and len(va_idx) == n_va, "Bad grok split sizes", code="GROK_SPLIT_ERR")
    _require(len(set(tr_idx.tolist()) & set(va_idx.tolist())) == 0, "Grok train/val overlap", code="DATA_LEAKAGE")

    x_tr = all_x[tr_idx].to(dev)
    y_tr = all_y[tr_idx].to(dev)
    x_va = all_x[va_idx].to(dev)
    y_va = all_y[va_idx].to(dev)

    results: dict[str, dict[str, Any]] = {a: {} for a in arms}
    total_steps = 0
    total_examples = 0

    for seed in seeds:
        _seed_everything(torch, seed)
        base_model = _build_grok_mlp(torch, nn, F, p, d_emb, d_model, n_layers)
        init_sd = {k: v.detach().cpu().clone() for k, v in base_model.state_dict().items()}
        del base_model

        g_b = torch.Generator(device="cpu").manual_seed(seed * 1009 + 13)
        batch_indices = torch.randint(0, n_tr, (max_steps, bs), generator=g_b).to(dev)

        g_sh = torch.Generator(device="cpu").manual_seed(seed + 99991)
        y_tr_shuf = y_tr[torch.randperm(n_tr, generator=g_sh).to(dev)]
        y_va_shuf = y_va[torch.randperm(n_va, generator=g_sh).to(dev)]

        for arm in arms:
            _seed_everything(torch, seed)
            model = _build_grok_mlp(torch, nn, F, p, d_emb, d_model, n_layers).to(dev)
            model.load_state_dict({k: v.to(dev) for k, v in init_sd.items()}, strict=True)

            decay_params = [param for _name, param in model.named_parameters() if param.ndim >= 2]
            nodecay_params = [param for _name, param in model.named_parameters() if param.ndim < 2]
            opt_kw: dict[str, Any] = {"fused": True} if dev.type == "cuda" else {}
            opt = torch.optim.AdamW(
                [
                    {"params": decay_params, "weight_decay": wd},
                    {"params": nodecay_params, "weight_decay": 0.0},
                ],
                lr=lr,
                betas=betas,
                eps=adam_eps,
                **opt_kw,
            )
            cur_y_tr = y_tr_shuf if arm == "R5_SHUFFLED_LABELS" else y_tr
            cur_y_va = y_va_shuf if arm == "R5_SHUFFLED_LABELS" else y_va

            grok_step: int | None = None
            grok_step_99: int | None = None
            last_va = 0.0
            last_ta = 0.0

            for step in range(1, max_steps + 1):
                if step <= lr_warm:
                    cur_lr = lr * float(step) / float(max(1, lr_warm))
                    for pg in opt.param_groups:
                        pg["lr"] = cur_lr

                b_idx = batch_indices[step - 1]
                xb = x_tr[b_idx]
                yb = cur_y_tr[b_idx]

                logits, hiddens = model(xb)
                loss = F.cross_entropy(logits, yb)

                if arm != "BASELINE_STD" and step >= r_start:
                    w_a = _ramp_weight(lam_anna, step, r_start, r_end)
                    w_u = _ramp_weight(lam_uncon, step, r_start, r_end)
                    w_h = _ramp_weight(lam_hinge, step, r_start, r_end)
                    loss = loss + _apply_arm_regularizer(
                        torch, F, arm, hiddens, ks,
                        w_a, w_u, w_h, eta, h_min_pri, h_min_mod, eye_cache,
                        eps_std=eps_std, eps_norm=eps_norm,
                    )

                opt.zero_grad(set_to_none=True)
                loss.backward()
                opt.step()

                if step % eval_every == 0 or step == max_steps:
                    model.eval()
                    with torch.no_grad():
                        v_logits, _ = model(x_va)
                        last_va = float((v_logits.argmax(dim=-1) == cur_y_va).float().mean().item())
                        if grok_step_99 is None and last_va >= grok_thr_99:
                            grok_step_99 = step
                        if grok_step is None and last_va >= grok_thr:
                            grok_step = step
                        if step == max_steps:
                            t_logits, _ = model(x_tr)
                            last_ta = float((t_logits.argmax(dim=-1) == cur_y_tr).float().mean().item())
                    model.train()

            model.eval()
            with torch.no_grad():
                _, val_hiddens = model(x_va[:1024])
                met = _measure_rep_metrics(torch, F, val_hiddens, eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)

            total_steps += max_steps
            total_examples += max_steps * bs
            results[arm][str(seed)] = {
                "seed": seed,
                "steps_to_grok": grok_step,
                "steps_to_grok_99": grok_step_99,
                "final_val_acc": last_va,
                "final_train_acc": last_ta,
                "final_effective_rank": met["effective_rank"],
                "final_antipodal_collapse_frac": met["antipodal_collapse_frac"],
                "final_sepi_cov_bits": met["sepi_cov_bits"],
                "final_log2_det_bits": met["log2_det_bits"],
            }
            del model, opt

    eye_cache.clear()
    return results, total_steps, total_examples


def _run_task2_manifold_ae(
    torch: Any,
    nn: Any,
    F: Any,
    prereg: dict[str, Any],
    dev: Any,
    max_steps_override: int | None = None,
) -> tuple[dict[str, Any], int, int]:
    cfg = prereg["task2_manifold_ae"]
    ops = prereg["operators"]
    amb_d = int(cfg["ambient_dim"])
    enc_d = [int(x) for x in cfg["encoder_dims"]]
    dec_d = [int(x) for x in cfg["decoder_dims"]]
    bs = int(cfg["batch_size"])
    max_steps = int(max_steps_override if max_steps_override is not None else cfg["max_steps"])
    lr = float(cfg["lr"])
    lr_min = float(cfg["lr_min"])
    dec_frac = float(cfg["lr_decay_start_frac"])
    r_start = int(cfg["reg_ramp_start"])
    r_end = int(cfg["reg_ramp_end"])
    ks = [int(k) for k in cfg["anna_ks"]]
    lam_anna = float(cfg["lam_anna"])
    lam_uncon = float(cfg["lam_epi_unconstrained"])
    lam_hinge = float(cfg["lam_hinge"])
    use_unit_grad = bool(cfg["anna_unit_grad"])
    n_sym = int(cfg["sym_probe_n"])
    eta = float(ops["epijepa_eta"])
    h_min_pri = float(ops["h_min_primary_bits"])
    h_min_mod = float(ops["h_min_mod_bits"])
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    seeds = [int(s) for s in prereg["seeds"]]
    arms = list(cfg["arms"])
    eye_cache: dict[tuple[Any, ...], Any] = {}

    ds = _generate_manifold_dataset(torch, prereg, dev)
    x_tr = ds["x_train"]
    x_va = ds["x_val"]
    val_true_nb = ds["val_true_nb"]
    x_sym_a = ds["x_sym_a"]
    x_sym_b = ds["x_sym_b"]
    n_tr = x_tr.shape[0]

    results: dict[str, dict[str, Any]] = {a: {} for a in arms}
    total_steps = 0
    total_examples = 0

    for seed in seeds:
        _seed_everything(torch, seed)
        base_model = _build_manifold_ae(nn, F, amb_d, enc_d, dec_d)
        init_sd = {k: v.detach().cpu().clone() for k, v in base_model.state_dict().items()}
        del base_model

        g_b = torch.Generator(device="cpu").manual_seed(seed * 2029 + 19)
        batch_indices = torch.randint(0, n_tr, (max_steps, bs), generator=g_b).to(dev)

        for arm in arms:
            _seed_everything(torch, seed)
            model = _build_manifold_ae(nn, F, amb_d, enc_d, dec_d).to(dev)
            model.load_state_dict({k: v.to(dev) for k, v in init_sd.items()}, strict=True)
            params = list(model.parameters())
            opt_kw2: dict[str, Any] = {"fused": True} if dev.type == "cuda" else {}
            opt = torch.optim.Adam(params, lr=lr, **opt_kw2)

            t_dec = dec_frac * float(max_steps)
            for step in range(1, max_steps + 1):
                if float(step) >= t_dec:
                    prog = min(1.0, (float(step) - t_dec) / max(1.0, float(max_steps) - t_dec))
                    cur_lr = lr + (lr_min - lr) * prog
                    for pg in opt.param_groups:
                        pg["lr"] = cur_lr

                xb = x_tr[batch_indices[step - 1]]
                recon, hiddens = model(xb)
                loss = F.mse_loss(recon, xb)

                if arm != "BASELINE_STD" and step >= r_start:
                    w_a = _ramp_weight(lam_anna, step, r_start, r_end)
                    w_u = _ramp_weight(lam_uncon, step, r_start, r_end)
                    w_h = _ramp_weight(lam_hinge, step, r_start, r_end)
                    loss = loss + _apply_arm_regularizer(
                        torch, F, arm, hiddens, ks,
                        w_a, w_u, w_h, eta, h_min_pri, h_min_mod, eye_cache,
                        eps_std=eps_std, eps_norm=eps_norm,
                    )

                opt.zero_grad(set_to_none=True)
                loss.backward()
                # Note (S230-L8): matches upstream anna/train.py global unit-norm gradient scaling on all steps
                # 1..max_steps for regularized arms (including pre-ramp steps 1..reg_ramp_start-1).
                if use_unit_grad and arm != "BASELINE_STD":
                    _apply_unit_grad(torch, params)
                opt.step()

            model.eval()
            with torch.no_grad():
                val_recon, val_hiddens = model(x_va)
                val_mse = float(F.mse_loss(val_recon, x_va).item())
                met = _measure_rep_metrics(torch, F, val_hiddens, eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)

                dir_list: list[float] = []
                for h in val_hiddens:
                    z = _col_bn_sphere(torch, F, h, eps_std=eps_std, eps_norm=eps_norm)
                    e_dir = float(((z[:, None, :] - z[val_true_nb]) ** 2).sum(dim=-1).mean().item())
                    dir_list.append(e_dir)
                val_manifold_dir = _mean(dir_list)

                z_sub_list = _col_bn_sphere_list(torch, F, [h[:n_sym] for h in val_hiddens], eps_std=eps_std, eps_norm=eps_norm)
                val_anna_dir = float(_anna_dirichlet_from_z(torch, z_sub_list, ks).item())

                _, ha_list = model(x_sym_a)
                _, hb_list = model(x_sym_b)
                sym_scores: list[float] = []
                for ha, hb in zip(ha_list, hb_list):
                    hab = torch.cat([ha, hb], dim=0)
                    zab = _col_bn_sphere(torch, F, hab, eps_std=eps_std, eps_norm=eps_norm)
                    za = zab[: ha.shape[0]]
                    zb = zab[ha.shape[0] :]
                    sym_scores.append(float((za * zb).sum(dim=-1).mean().item()))
                val_refl_sym = _mean(sym_scores)

            total_steps += max_steps
            total_examples += max_steps * bs
            results[arm][str(seed)] = {
                "seed": seed,
                "val_mse": val_mse,
                "val_manifold_dirichlet": val_manifold_dir,
                "val_anna_dirichlet": val_anna_dir,
                "val_reflection_symmetry": val_refl_sym,
                "val_effective_rank": met["effective_rank"],
                "val_bottleneck_effective_rank": met["bottleneck_effective_rank"],
                "val_antipodal_collapse_frac": met["antipodal_collapse_frac"],
                "val_sepi_cov_bits": met["sepi_cov_bits"],
                "val_log2_det_bits": met["log2_det_bits"],
            }
            del model, opt

    eye_cache.clear()
    return results, total_steps, total_examples


def _execute_gpu_suite(prereg: dict[str, Any], dev: Any) -> tuple[dict[str, Any], int, int]:
    """Run Probe 0 + Task 1 + Task 2 inside isolated scope so zero CUDA tensors survive this call."""
    torch, nn, F = _torch_modules()
    t0 = time.monotonic()
    p0_out, s0, e0 = _run_probe0(torch, nn, F, prereg, dev)
    os.write(2, f"[S230] Probe 0 done in {time.monotonic() - t0:.1f}s\n".encode("utf-8"))
    t1 = time.monotonic()
    t1_out, s1, e1 = _run_task1_grokking(torch, nn, F, prereg, dev)
    os.write(2, f"[S230] Task 1 done in {time.monotonic() - t1:.1f}s\n".encode("utf-8"))
    t2 = time.monotonic()
    t2_out, s2, e2 = _run_task2_manifold_ae(torch, nn, F, prereg, dev)
    os.write(2, f"[S230] Task 2 done in {time.monotonic() - t2:.1f}s\n".encode("utf-8"))
    out = {
        "probe0_rank1_collapse": p0_out,
        "task1_grokking": t1_out,
        "task2_manifold_ae": t2_out,
    }
    return out, (s0 + s1 + s2), (e0 + e1 + e2)


# ---------------------------------------------------------------------------
# CLI Mode 1: --cpu-selftest (Pure Stdlib)
# ---------------------------------------------------------------------------

def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha, prereg_raw = load_prereg_strict_with_raw(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    exact_q = run_all_exact_q_proofs(prereg, prereg_raw=prereg_raw)
    _require(exact_q["all_passed"] is True, "Exact-Q proofs failed", code="EXACT_Q_FAIL")
    hyg_py = scan_python_ast_and_hygiene(_script_path())
    allowed = EXPECTED_FULL_FILES if (tdir / OUTCOMES_FILENAME).exists() else EXPECTED_PREGPU_FILES
    hyg_dir = scan_track_text_hygiene(tdir, allowed)
    r5 = run_r5_closure_probes(prereg, prereg_sha, prereg_raw=prereg_raw)
    min_r5 = _req_int(_get_key(prereg["kill_gates"]["KG-4"], "min_r5_closure_probes", "KG-4"), "KG-4.min_r5_closure_probes")
    _require(r5["all_passed"] is True and r5["passed_count"] >= min_r5, "R5 probes failed", code="R5_FAIL")

    # Dry-run verdict & report exact round-trip parity
    syn = _make_synthetic_passing_outcomes(prereg, prereg_sha)
    syn_sha = _sha256_bytes(canonical_json_bytes(syn))
    v1 = derive_verdict_from_outcomes(prereg, prereg_sha, syn, syn_sha, {**hyg_py, **hyg_dir}, r5, prereg_raw=prereg_raw)
    v2 = parse_json_bytes_strict(pretty_json_bytes(v1), "dryrun_verdict")
    _require(_strict_json_eq(v1, v2), "Dry-run verdict round-trip failed", code="DRYRUN_VERDICT_PARITY")
    rep1 = render_stage1_report(v1)
    rep2 = render_stage1_report(v2)
    _require(rep1 == rep2, "Dry-run report parity failed", code="DRYRUN_REPORT_PARITY")

    print(json.dumps({
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "exact_q_all_passed": exact_q["all_passed"],
        "r5_probes_passed": r5["passed_count"],
        "ast_clean": hyg_py["ast_clean"],
        "dir_hygiene_clean": hyg_dir["dir_hygiene_clean"],
        "dryrun_decision": v1["decision"],
    }, sort_keys=True, indent=2), flush=True)
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 2: --torch-selftest (CPU PyTorch Smoke, Zero GPU Usage)
# ---------------------------------------------------------------------------

def run_torch_selftest() -> int:
    tdir = _track_dir()
    prereg, _ = load_prereg_strict(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    torch, nn, F = _torch_modules()
    dev = torch.device("cpu")
    ops = prereg["operators"]
    eta = float(ops["epijepa_eta"])
    h_min_pri = float(ops["h_min_primary_bits"])
    h_min_mod = float(ops["h_min_mod_bits"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    eye_cache: dict[tuple[Any, ...], Any] = {}

    # 1. Exact batched vs unbatched operator parity (values + gradients)
    _seed_everything(torch, 777)
    hs_a = [torch.randn((64, 32), requires_grad=True) for _ in range(3)]
    hs_b = [h.detach().clone().requires_grad_(True) for h in hs_a]
    za = _col_bn_sphere_list(torch, F, hs_a, eps_std=eps_std, eps_norm=eps_norm)
    zb = _col_bn_sphere_list(torch, F, hs_b, eps_std=eps_std, eps_norm=eps_norm)

    loss_anna_batched = _anna_dirichlet_from_z(torch, za, [16, 8, 4])
    loss_anna_naive = sum(_anna_dirichlet_from_z(torch, [z], [k]) for z, k in zip(zb, [16, 8, 4])) / 3.0
    _require(abs(float(loss_anna_batched.item()) - float(loss_anna_naive.item())) < 1e-5, "ANNA batch parity failed", code="TORCH_ANNA_PARITY")

    loss_hinge_batched = _hinged_epi_from_z(torch, za, eta=eta, h_min=6.5, eye_cache=eye_cache, sign=1.0)
    loss_hinge_naive = sum(_hinged_epi_from_z(torch, [z], eta=eta, h_min=6.5, eye_cache=eye_cache, sign=1.0) for z in zb) / 3.0
    _require(abs(float(loss_hinge_batched.item()) - float(loss_hinge_naive.item())) < 1e-5, "Hinge batch parity failed", code="TORCH_HINGE_PARITY")

    loss_uncon_batched = _epijepa_unconstrained_from_z(torch, za, eta=eta, eye_cache=eye_cache)
    loss_uncon_naive = sum(_epijepa_unconstrained_from_z(torch, [z], eta=eta, eye_cache=eye_cache) for z in zb) / 3.0
    _require(abs(float(loss_uncon_batched.item()) - float(loss_uncon_naive.item())) < 1e-5, "Uncon batch parity failed", code="TORCH_UNCON_PARITY")

    (loss_anna_batched + loss_hinge_batched + loss_uncon_batched).backward()
    (loss_anna_naive + loss_hinge_naive + loss_uncon_naive).backward()
    for ha, hb in zip(hs_a, hs_b):
        _require(float((ha.grad - hb.grad).abs().max().item()) < 1e-4, "Gradient batch parity failed", code="TORCH_GRAD_PARITY")

    # 1b. Exact _apply_arm_regularizer fused batched parity vs naive per-layer reference
    hs_c = [h.detach().clone().requires_grad_(True) for h in hs_a]
    hs_d = [h.detach().clone().requires_grad_(True) for h in hs_a]
    reg_fused = _apply_arm_regularizer(
        torch, F, "ANNA_HINGED_FLOOR", hs_c, [16, 8, 4],
        1.0, 0.5, 5.0, eta, 6.5, h_min_mod, eye_cache,
        eps_std=eps_std, eps_norm=eps_norm,
    )
    zd = _col_bn_sphere_list(torch, F, hs_d, eps_std=eps_std, eps_norm=eps_norm)
    reg_ref = (
        1.0 * (sum(_anna_dirichlet_from_z(torch, [z], [k]) for z, k in zip(zd, [16, 8, 4])) / 3.0)
        + 5.0 * (sum(_hinged_epi_from_z(torch, [z], eta=eta, h_min=6.5, eye_cache=eye_cache, sign=1.0) for z in zd) / 3.0)
    )
    _require(abs(float(reg_fused.item()) - float(reg_ref.item())) < 1e-5, "Fused regularizer value mismatch", code="TORCH_FUSED_PARITY")
    reg_fused.backward()
    reg_ref.backward()
    for hc, hd in zip(hs_c, hs_d):
        _require(float((hc.grad - hd.grad).abs().max().item()) < 1e-4, "Fused regularizer grad mismatch", code="TORCH_FUSED_GRAD")

    # 2. Exact ZERO-GRADIENT DEAD-ZONE check above H_min (Gaussian isotropic d=32 has r_eff ~ 28 >> 6)
    _seed_everything(torch, 888)
    h_iso = torch.randn((256, 32), requires_grad=True)
    z_iso = _col_bn_sphere_list(torch, F, [h_iso], eps_std=eps_std, eps_norm=eps_norm)
    l_dead = _hinged_epi_from_z(torch, z_iso, eta=eta, h_min=h_min_pri, eye_cache=eye_cache, sign=1.0)
    l_dead.backward()
    _require(float(l_dead.item()) == 0.0, f"Dead-zone loss nonzero: {l_dead.item()}", code="TORCH_DEADZONE_LOSS")
    _require(float(h_iso.grad.abs().max().item()) == 0.0, f"Dead-zone grad nonzero: {h_iso.grad.abs().max().item()}", code="TORCH_DEADZONE_GRAD")

    # 3. Exact Rank-1 activation + positive gradient + wrong-sign inversion check
    u_r1 = torch.cat([torch.ones(64), -torch.ones(64)])
    s_r1 = torch.where(torch.arange(32) % 2 == 0, torch.ones(32), -torch.ones(32))
    h_r1 = (u_r1[:, None] * s_r1[None, :] + 0.02 * torch.randn((128, 32))).detach().requires_grad_(True)
    z_r1 = _col_bn_sphere_list(torch, F, [h_r1], eps_std=eps_std, eps_norm=eps_norm)
    l_act = _hinged_epi_from_z(torch, z_r1, eta=eta, h_min=h_min_pri, eye_cache=eye_cache, sign=1.0)
    l_ws = _hinged_epi_from_z(torch, z_r1, eta=eta, h_min=h_min_pri, eye_cache=eye_cache, sign=-1.0)
    _require(float(l_act.item()) > 5.0, f"Rank-1 hinge loss too small: {l_act.item()}", code="TORCH_R1_LOW")
    _require(abs(float(l_act.item()) + float(l_ws.item())) < 1e-5, "Wrong-sign negation mismatch", code="TORCH_WS_SIGN")
    l_act.backward()
    _require(float(h_r1.grad.abs().max().item()) > 1e-3, "Rank-1 hinge grad vanished", code="TORCH_R1_GRAD")

    # 4. End-to-end mini smoke of Probe 0, Task 1, Task 2 (short steps on CPU, exact arm wiring)
    p0_smoke, _, _ = _run_probe0(torch, nn, F, prereg, dev, steps_override=40)
    r_anna_p0 = p0_smoke["direct_dynamics"]["ANNA_ORIG"]["101"]["final_effective_rank"]
    r_hinge_p0 = p0_smoke["direct_dynamics"]["ANNA_HINGED_FLOOR"]["101"]["final_effective_rank"]
    r_mod_p0 = p0_smoke["direct_dynamics"]["ANNA_HINGED_MOD"]["101"]["final_effective_rank"]
    r_ws_p0 = p0_smoke["direct_dynamics"]["R5_WRONG_SIGN_HINGE"]["101"]["final_effective_rank"]
    _require(r_anna_p0 < 1.2, f"ANNA_ORIG failed to collapse in smoke: {r_anna_p0}", code="TORCH_SMOKE_ANNA")
    _require(r_ws_p0 < 1.2, f"R5_WRONG_SIGN_HINGE failed to collapse in smoke: {r_ws_p0}", code="TORCH_SMOKE_WS")
    _require(r_hinge_p0 >= 5.4, f"ANNA_HINGED_FLOOR failed floor in smoke: {r_hinge_p0}", code="TORCH_SMOKE_HINGE")
    _require(r_mod_p0 >= 9.0, f"ANNA_HINGED_MOD failed mod floor in smoke: {r_mod_p0}", code="TORCH_SMOKE_MOD")

    # Task 1 & Task 2 3-step wiring + strict=True state_dict smoke (exercise ramp active via small override)
    t1_cfg_copy = _clone_json(prereg)
    t1_cfg_copy["seeds"] = [101]
    t1_cfg_copy["task1_grokking"]["reg_ramp_start"] = 1
    t1_cfg_copy["task1_grokking"]["reg_ramp_end"] = 2
    t1_cfg_copy["task2_manifold_ae"]["reg_ramp_start"] = 1
    t1_cfg_copy["task2_manifold_ae"]["reg_ramp_end"] = 2
    t1_smoke, _, _ = _run_task1_grokking(torch, nn, F, t1_cfg_copy, dev, max_steps_override=3, eval_every_override=3)
    t2_smoke, _, _ = _run_task2_manifold_ae(torch, nn, F, t1_cfg_copy, dev, max_steps_override=3)
    for arm in prereg["task1_grokking"]["arms"]:
        _require(math.isfinite(t1_smoke[arm]["101"]["final_effective_rank"]), f"Task1 smoke NaN in {arm}", code="TORCH_T1_SMOKE")
    for arm in prereg["task2_manifold_ae"]["arms"]:
        _require(math.isfinite(t2_smoke[arm]["101"]["val_mse"]), f"Task2 smoke NaN in {arm}", code="TORCH_T2_SMOKE")

    print(json.dumps({
        "status": "TORCH_SELFTEST_PASS",
        "dead_zone_loss": float(l_dead.item()),
        "dead_zone_max_grad": float(h_iso.grad.abs().max().item()),
        "smoke_p0_ranks_s101": {
            "ANNA_ORIG": round(r_anna_p0, 3),
            "ANNA_HINGED_FLOOR": round(r_hinge_p0, 3),
            "ANNA_HINGED_MOD": round(r_mod_p0, 3),
            "R5_WRONG_SIGN_HINGE": round(r_ws_p0, 3),
        },
        "h_min_primary_bits": h_min_pri,
        "h_min_mod_bits": h_min_mod,
    }, sort_keys=True, indent=2), flush=True)
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 3: --run-live-gpu (1-Pass Guarded RTX 3080 Execution)
# ---------------------------------------------------------------------------

def run_live_gpu() -> int:
    tdir = _track_dir()
    prereg, prereg_sha, prereg_raw = load_prereg_strict_with_raw(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    dev_pol = prereg["device_policy"]
    torch, _, _ = _torch_modules()
    _require(torch.cuda.is_available(), "CUDA not available for --run-live-gpu", code="CUDA_UNAVAILABLE")

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.synchronize(dev)
    torch.cuda.reset_peak_memory_stats(dev)
    gpu_name = str(torch.cuda.get_device_name(dev))

    with NvmlEnergyMonitor(device_index=0, sample_hz=100.0) as mon:
        suite_out, total_steps, total_examples = _execute_gpu_suite(prereg, dev)
        torch.cuda.synchronize(dev)
        peak_vram_bytes = int(torch.cuda.max_memory_allocated(dev))
        peak_vram_gib = float(peak_vram_bytes) / float(1024 ** 3)
        gc.collect()
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        cuda_alloc_after = int(torch.cuda.memory_allocated(dev))

    nvml_summary = mon.summary(
        total_steps=total_steps,
        min_samples=int(dev_pol["nvml_min_samples"]),
        min_hz=float(dev_pol["nvml_min_hz"]),
        examples_processed=total_examples,
    )

    outcomes: dict[str, Any] = {
        "schema": "aletheia.track_s230.outcomes.v1",
        "prereg_sha256": prereg_sha,
        "probe0_rank1_collapse": suite_out["probe0_rank1_collapse"],
        "task1_grokking": suite_out["task1_grokking"],
        "task2_manifold_ae": suite_out["task2_manifold_ae"],
        "hardware": {
            "cuda_device_name": gpu_name,
            "peak_vram_bytes": peak_vram_bytes,
            "peak_vram_gib": peak_vram_gib,
            "cuda_alloc_after_bytes": cuda_alloc_after,
        },
        "nvml_telemetry": nvml_summary,
    }

    outcomes_bytes = pretty_json_bytes(outcomes)
    _write_bytes_atomic_nofollow(tdir / OUTCOMES_FILENAME, outcomes_bytes)
    outcomes_sha = _sha256_bytes(outcomes_bytes)

    hyg_py = scan_python_ast_and_hygiene(_script_path())
    r5 = run_r5_closure_probes(prereg, prereg_sha, prereg_raw=prereg_raw)

    # Pre-write real directory hygiene scan on existing files before writing STAGE1_VERDICT / STAGE1_REPORT
    hyg_pre_dir = scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, require_all=False)
    hyg_pre_all = {**hyg_py, **hyg_pre_dir}
    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_pre_all, r5, prereg_raw=prereg_raw)
    verdict_bytes = pretty_json_bytes(verdict)
    report_bytes = render_stage1_report(verdict).encode("utf-8")

    # Flush verdict & report BEFORE final teardown assert
    _write_bytes_atomic_nofollow(tdir / VERDICT_FILENAME, verdict_bytes)
    _write_bytes_atomic_nofollow(tdir / REPORT_FILENAME, report_bytes)

    hyg_dir_real = scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, require_all=True)
    hyg_all = {**hyg_py, **hyg_dir_real}
    verdict_rederived = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, r5, prereg_raw=prereg_raw)
    if not _strict_json_eq(verdict_rederived, verdict):
        verdict = verdict_rederived
        verdict_bytes = pretty_json_bytes(verdict)
        report_bytes = render_stage1_report(verdict).encode("utf-8")
        _write_bytes_atomic_nofollow(tdir / VERDICT_FILENAME, verdict_bytes)
        _write_bytes_atomic_nofollow(tdir / REPORT_FILENAME, report_bytes)

    gc.collect()
    torch.cuda.empty_cache()
    final_alloc = int(torch.cuda.memory_allocated(dev))
    _require(final_alloc == 0, f"Nonzero GPU teardown allocation: {final_alloc} B", code="CUDA_TEARDOWN_LEAK")

    print(json.dumps({
        "status": "LIVE_GPU_DONE",
        "decision": verdict["decision"],
        "overall_pass": verdict["overall_pass"],
        "kill_gates": {k: verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "peak_vram_gib": round(peak_vram_gib, 4),
        "cuda_alloc_after_bytes": final_alloc,
        "nvml_avg_power_w": round(nvml_summary["nvml_avg_power_w"], 2),
        "energy_j_per_step": round(nvml_summary["energy_j_per_step"], 6),
        "energy_j_per_sample": round(nvml_summary["energy_j_per_sample"], 8),
        "energy_wh_run": round(nvml_summary["energy_wh_run"], 6),
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _sha256_bytes(verdict_bytes),
        "report_sha256": _sha256_bytes(report_bytes),
    }, sort_keys=True, indent=2), flush=True)
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 4: --check (Pure-Stdlib Offline Re-Derivation & R4 Parity)
# ---------------------------------------------------------------------------

def run_check_verdict() -> int:
    tdir = _track_dir()
    prereg, prereg_sha, prereg_raw = load_prereg_strict_with_raw(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    hyg_py = scan_python_ast_and_hygiene(_script_path())
    hyg_dir = scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES)
    hyg_all = {**hyg_py, **hyg_dir}
    r5 = run_r5_closure_probes(prereg, prereg_sha, prereg_raw=prereg_raw)

    outcomes_raw = _read_regular_bytes_nofollow(tdir / OUTCOMES_FILENAME, max_bytes=MAX_JSON_BYTES)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    outcomes = parse_json_bytes_strict(outcomes_raw, OUTCOMES_FILENAME)

    rederived = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, r5, prereg_raw=prereg_raw)
    on_disk_raw = _read_regular_bytes_nofollow(tdir / VERDICT_FILENAME, max_bytes=MAX_JSON_BYTES)
    on_disk = parse_json_bytes_strict(on_disk_raw, VERDICT_FILENAME)
    _require(_strict_json_eq(rederived, on_disk), "Re-derived STAGE1_VERDICT.json differs from disk", code="VERDICT_PARITY_MISMATCH")

    rederived_rep = render_stage1_report(rederived)
    on_disk_rep_raw = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME, max_bytes=4 * 1024 * 1024)
    on_disk_rep = on_disk_rep_raw.decode("utf-8")
    _require(rederived_rep == on_disk_rep, "Re-derived STAGE1_REPORT.md differs from disk", code="REPORT_PARITY_MISMATCH")

    canon_verdict_sha = _sha256_bytes(canonical_json_bytes(rederived))
    receipt = {
        "status": "CHECK_PASS",
        "track_id": rederived["track_id"],
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "kill_gates": {k: rederived["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_disk_sha256": _sha256_bytes(on_disk_raw),
        "verdict_canonical_sha256": canon_verdict_sha,
        "report_disk_sha256": _sha256_bytes(on_disk_rep_raw),
        "r5_probes_passed": r5["passed_count"],
        "exact_q_all_passed": rederived["exact_q_proofs"]["all_passed"],
    }
    print(canonical_json_bytes(receipt).decode("ascii"), end="", flush=True)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track S230 (EXP-Q111c) Hinged Spectral-Floor ANNA Harness")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--cpu-selftest", action="store_true", help=f"Pure-stdlib exact-Q + {EXPECTED_R5_PROBE_COUNT} R5 probes + AST/hygiene")
    grp.add_argument("--torch-selftest", action="store_true", help="CPU PyTorch operator/batch parity + smoke")
    grp.add_argument("--run-live-gpu", action="store_true", help="1-pass guarded RTX 3080 live GPU run")
    grp.add_argument("--check", action="store_true", help="Pure-stdlib offline R4 verdict & report parity check")
    args = parser.parse_args()
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    return run_check_verdict()


if __name__ == "__main__":
    raise SystemExit(main())
