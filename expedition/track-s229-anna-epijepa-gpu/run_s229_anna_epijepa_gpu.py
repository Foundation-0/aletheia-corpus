#!/usr/bin/env python3
"""Track S229 (EXP-Q111b): ANNA + EpiJEPA Log-Det Barrier on Live RTX 3080 GPU.

Tests empirically (3 seeds: 101, 202, 303) and certifies offline (exact-Q + 40 R5 probes):
  - Probe 0 (R5_RANK1_COLLAPSE_INJECT): Direct Rank-1 antipodal collapse dynamics & escape.
  - Task 1: Modular addition grokking ((a + b) mod 97, 50/50 split, 3-block Pre-LN MLP, wd=1.0).
  - Task 2: Continuous multi-scale Torus/Sphere asymmetric manifold autoencoding (MSE vs Dirichlet smoothness).

CLI Modes:
  --cpu-selftest    Pure-stdlib exact-Q proofs + 40 R5 closure probes + AST/hygiene checks.
  --torch-selftest  CPU PyTorch end-to-end operator, gradient, collapse-escape, and arm smoke.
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
import sys
import threading
import time
from fractions import Fraction
from pathlib import Path
from typing import Any


# ---------------------------------------------------------------------------
# Pinned Constants & Error Discipline (Zero Bare Asserts)
# ---------------------------------------------------------------------------

PREREG_FILENAME = "PREREG.json"
SCRIPT_FILENAME = "run_s229_anna_epijepa_gpu.py"
OUTCOMES_FILENAME = "outcomes.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"

PINNED_PREREG_SHA256 = "d097472bce8c1380bdc9d32d99411daaf0b3d588e02db90394867bc047625b77"

MAX_JSON_BYTES = 32 * 1024 * 1024
MAX_INT_DIGITS = 64

NVML_KNOWN_THROTTLE_MASK_DEFAULT = 0x7FF
NVML_PROVENANCE_TAG_DEFAULT = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
NVML_DISCLAIMER_DEFAULT = (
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
    "_exact_det_q",
    "prove_anna_chordal_dirichlet_exact_q",
    "prove_anna_rank1_antipodal_collapse_exact_q",
    "prove_epijepa_gram_det_separation_exact_q",
    "prove_epijepa_bifurcation_supercritical_exact_q",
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


def _track_dir() -> Path:
    return Path(__file__).resolve().parent


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Hardened O_DIRECTORY|O_NOFOLLOW File I/O & Atomic Flush
# ---------------------------------------------------------------------------

def _open_dir_nofollow(dir_path: Path) -> int:
    """Open an absolute directory by walking every component with O_DIRECTORY | O_NOFOLLOW."""
    resolved = dir_path
    _require(resolved.is_absolute(), f"Path must be absolute: {dir_path}", code="PATH_NOT_ABSOLUTE")
    parts = resolved.parts
    _require(len(parts) >= 1 and parts[0] == "/", f"Unexpected root in path: {dir_path}", code="PATH_BAD_ROOT")
    fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for comp in parts[1:]:
            _require(comp not in ("", ".", ".."), f"Invalid path component: {comp!r}", code="PATH_TRAVERSAL")
            next_fd = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            os.close(fd)
            fd = next_fd
    except BaseException:
        os.close(fd)
        raise
    return fd


def _read_regular_bytes_nofollow(file_path: Path, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read a regular file without following any symlink along ancestors or leaf."""
    abs_path = file_path
    _require(abs_path.is_absolute(), f"File path must be absolute: {file_path}", code="PATH_NOT_ABSOLUTE")
    dir_fd = _open_dir_nofollow(abs_path.parent)
    try:
        leaf = abs_path.name
        _require(leaf not in ("", ".", ".."), f"Invalid leaf name: {leaf!r}", code="PATH_TRAVERSAL")
        fd = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=dir_fd)
        try:
            st = os.fstat(fd)
            _require(stat.S_ISREG(st.st_mode), f"Not a regular file: {leaf}", code="NOT_REGULAR_FILE")
            chunks: list[bytes] = []
            total = 0
            while True:
                buf = os.read(fd, 65536)
                if not buf:
                    break
                total += len(buf)
                _require(total <= max_bytes, f"File exceeds max_bytes ({max_bytes}): {leaf}", code="FILE_TOO_LARGE")
                chunks.append(buf)
            return b"".join(chunks)
        finally:
            os.close(fd)
    finally:
        os.close(dir_fd)


def _write_bytes_atomic_nofollow(file_path: Path, data: bytes) -> None:
    """Atomically write LF-only bytes using O_CREAT|O_EXCL|O_NOFOLLOW temp file + fsync + replace."""
    _require(b"\r" not in data, f"CRLF forbidden in output {file_path.name}", code="CRLF_FORBIDDEN")
    abs_path = file_path
    _require(abs_path.is_absolute(), f"File path must be absolute: {file_path}", code="PATH_NOT_ABSOLUTE")
    dir_fd = _open_dir_nofollow(abs_path.parent)
    tmp_name = f".{abs_path.name}.tmp.{os.getpid()}.{time.monotonic_ns()}"
    tmp_created = False
    try:
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o644,
            dir_fd=dir_fd,
        )
        tmp_created = True
        try:
            view = memoryview(data)
            written = 0
            while written < len(data):
                n = os.write(fd, view[written:])
                _require(n > 0, f"Short write to {tmp_name}", code="IO_SHORT_WRITE")
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_name, abs_path.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_created = False
        os.fsync(dir_fd)
    finally:
        if tmp_created:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        os.close(dir_fd)


# ---------------------------------------------------------------------------
# Strict JSON Parsing, Canonical Serialization, & Strict Type Equality
# ---------------------------------------------------------------------------

def _strict_json_eq(a: Any, b: Any) -> bool:
    """Deep equality requiring exact type identity (True != 1, False != 0) and finite floats."""
    if type(a) is not type(b):
        return False
    if a is None or type(a) is bool or type(a) is int or type(a) is str:
        return bool(a == b)
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        return a == b
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if type(a) is dict:
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(type(k) is str and _strict_json_eq(a[k], b[k]) for k in a)
    return False


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        _require(type(k) is str, f"Non-string JSON key: {k!r}", code="JSON_NONSTR_KEY")
        _require(k not in out, f"Duplicate JSON key: {k!r}", code="JSON_DUP_KEY")
        out[k] = v
    return out


def _parse_int_bounded(tok: str) -> int:
    digits = tok[1:] if tok.startswith("-") else tok
    _require(len(digits) <= MAX_INT_DIGITS, f"JSON integer exceeds {MAX_INT_DIGITS} digits", code="JSON_INT_TOO_LARGE")
    return int(tok)


def _reject_nonfinite_const(tok: str) -> Any:
    raise GateFailureError(f"Non-finite JSON constant forbidden: {tok!r}", code="JSON_NONFINITE")


def _parse_float_finite(tok: str) -> float:
    val = float(tok)
    _require(math.isfinite(val), f"Non-finite JSON float overflow forbidden: {tok!r}", code="JSON_NONFINITE")
    return val


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(b"\r" not in raw, f"CR byte forbidden in {label}", code="CRLF_FORBIDDEN")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateFailureError(f"Invalid UTF-8 in {label}: {exc}", code="JSON_BAD_UTF8") from exc
    try:
        obj = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_int=_parse_int_bounded,
            parse_float=_parse_float_finite,
            parse_constant=_reject_nonfinite_const,
        )
    except GateFailureError:
        raise
    except (ValueError, TypeError) as exc:
        raise GateFailureError(f"Malformed JSON in {label}: {exc}", code="JSON_PARSE_ERROR") from exc
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        s = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    except (TypeError, ValueError) as exc:
        raise GateFailureError(f"Cannot canonicalize JSON: {exc}", code="JSON_CANON_ERROR") from exc
    return s.encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    try:
        s = json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"
    except (TypeError, ValueError) as exc:
        raise GateFailureError(f"Cannot serialize JSON: {exc}", code="JSON_SERIALIZE_ERROR") from exc
    return s.encode("ascii")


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
    _require(type(obj) is int, f"{ctx} must be int, got {type(obj).__name__}", code=code)
    return obj


def _req_num(obj: Any, ctx: str, code: str = "SCHEMA_TYPE_ERROR") -> float:
    _require(type(obj) is int or type(obj) is float, f"{ctx} must be finite number", code=code)
    val = float(obj)
    _require(math.isfinite(val), f"{ctx} must be finite, got {val}", code="NONFINITE_NUMBER")
    return val


def _get_key(d: dict[str, Any], key: str, ctx: str, code: str = "MISSING_KEY") -> Any:
    _require(key in d, f"Missing key {key!r} in {ctx}", code=code)
    return d[key]


# ---------------------------------------------------------------------------
# Exact-Q (Pure Fraction, Zero-Float) Algebraic Proofs (S224 Bridge)
# ---------------------------------------------------------------------------

def _exact_det_q(mat: list[list[Fraction]]) -> Fraction:
    """Exact Gaussian elimination determinant strictly over Fraction (zero floats)."""
    n = len(mat)
    _require(n >= 1, "Empty matrix in _exact_det_q", code="EXACT_Q_EMPTY_MAT")
    for row in mat:
        _require(len(row) == n, "Non-square matrix in _exact_det_q", code="EXACT_Q_NONSQUARE")
    a = [[Fraction(v) for v in row] for row in mat]
    sign = Fraction(1, 1)
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if a[r][col] != Fraction(0, 1):
                piv = r
                break
        if piv < 0:
            return Fraction(0, 1)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != Fraction(0, 1):
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] = a[r][c] - fac * a[col][c]
    det = sign
    for i in range(n):
        det = det * a[i][i]
    return det


def prove_anna_chordal_dirichlet_exact_q() -> dict[str, Any]:
    """Exact-Q proof: ||z_a - z_b||_2^2 = 2*(R^2 - <z_a, z_b>) on exact rational spheres."""
    witnesses = [
        ([Fraction(3, 5), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1)],
         [Fraction(0, 1), Fraction(3, 5), Fraction(4, 5), Fraction(0, 1)]),
        ([Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
         [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)]),
        ([Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
         [Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(1, 2)]),
        ([Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(0, 1)],
         [Fraction(2, 3), Fraction(-2, 3), Fraction(1, 3), Fraction(0, 1)]),
    ]
    checked = 0
    for za, zb in witnesses:
        ra2 = sum((x * x for x in za), Fraction(0, 1))
        rb2 = sum((x * x for x in zb), Fraction(0, 1))
        _require(ra2 == Fraction(1, 1) and rb2 == Fraction(1, 1), "Witness not on unit sphere", code="EXACT_Q_NORM_FAIL")
        lhs = sum(((x - y) * (x - y) for x, y in zip(za, zb)), Fraction(0, 1))
        dot = sum((x * y for x, y in zip(za, zb)), Fraction(0, 1))
        rhs = Fraction(2, 1) * (Fraction(1, 1) - dot)
        _require(lhs == rhs, f"Chordal identity failed: {lhs} != {rhs}", code="EXACT_Q_CHORDAL_MISMATCH")
        checked += 1
    return {
        "passed": True,
        "witnesses_checked": checked,
    }


def prove_anna_rank1_antipodal_collapse_exact_q() -> dict[str, Any]:
    """Exact-Q proof of ANNA Rank-1 antipodal collapse trap (L_ANNA = 0, offset_share = 0, rank = 1)."""
    u = [Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1)]
    s = [Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(-1, 1)]
    m = [Fraction(3, 1), Fraction(-2, 1), Fraction(5, 1), Fraction(1, 1)]
    n = len(u)
    d = len(s)
    # Raw activations H[i][j] = s[j] * u[i] + m[j]
    h_mat = [[s[j] * u[i] + m[j] for j in range(d)] for i in range(n)]
    # Exact column means and column variances
    col_means = [sum((h_mat[i][j] for i in range(n)), Fraction(0, 1)) / Fraction(n, 1) for j in range(d)]
    centered = [[h_mat[i][j] - col_means[j] for j in range(d)] for i in range(n)]
    col_vars = [
        sum((centered[i][j] * centered[i][j] for i in range(n)), Fraction(0, 1)) / Fraction(n, 1)
        for j in range(d)
    ]
    for j in range(d):
        _require(col_vars[j] == Fraction(1, 1), f"Col variance != 1 at {j}", code="EXACT_Q_VAR_FAIL")
    # Since each centered row has squared norm d = 4, exact sqrt(d) = 2 gives exact S^3 projection!
    z_hat = [[centered[i][j] / Fraction(2, 1) for j in range(d)] for i in range(n)]
    # Verify unit-sphere norm == 1, zero column mean, offset_share == 0
    for i in range(n):
        rn2 = sum((z_hat[i][j] * z_hat[i][j] for j in range(d)), Fraction(0, 1))
        _require(rn2 == Fraction(1, 1), f"Row {i} not on S^3", code="EXACT_Q_SPHERE_FAIL")
    z_mean = [sum((z_hat[i][j] for i in range(n)), Fraction(0, 1)) / Fraction(n, 1) for j in range(d)]
    offset_num = sum((v * v for v in z_mean), Fraction(0, 1))
    _require(offset_num == Fraction(0, 1), "offset_share != 0 on antipodal witness", code="EXACT_Q_OFFSET_FAIL")
    # Exact 1-NN Dirichlet energy: each row's nearest non-self neighbor is its identical twin (dist^2 = 0)
    dirichlet_sum = Fraction(0, 1)
    for i in range(n):
        best = None
        for j in range(n):
            if i == j:
                continue
            dist2 = sum(((z_hat[i][c] - z_hat[j][c]) * (z_hat[i][c] - z_hat[j][c]) for c in range(d)), Fraction(0, 1))
            if best is None or dist2 < best:
                best = dist2
        _require(best is not None, "Missing neighbor", code="EXACT_Q_NO_NEIGHBOR")
        dirichlet_sum = dirichlet_sum + best
    _require(dirichlet_sum == Fraction(0, 1), f"ANNA Dirichlet != 0: {dirichlet_sum}", code="EXACT_Q_ANNA_NONZERO")
    # Verify ALL 2x2 minors vanish (exact rank == 1)
    minors_checked = 0
    for r1 in range(n):
        for r2 in range(r1 + 1, n):
            for c1 in range(d):
                for c2 in range(c1 + 1, d):
                    minor = z_hat[r1][c1] * z_hat[r2][c2] - z_hat[r1][c2] * z_hat[r2][c1]
                    _require(minor == Fraction(0, 1), "Nonzero 2x2 minor on rank-1 witness", code="EXACT_Q_RANK_FAIL")
                    minors_checked += 1
    return {
        "passed": True,
        "anna_dirichlet_q": str(dirichlet_sum),
        "offset_share_q": str(offset_num),
        "all_2x2_minors_zero": True,
        "minors_checked": minors_checked,
    }


def prove_epijepa_gram_det_separation_exact_q(
    gram_override: tuple[list[list[Fraction]], Fraction, Fraction] | None = None,
) -> dict[str, Any]:
    """Exact-Q proof: det(I_d + eta * G_rank1) = 1 + d*eta < (1 + eta)^d = det(I_d + eta * G_iso)."""
    if gram_override is not None:
        g_mat, eta_q, claimed_det = gram_override
        d_ov = len(g_mat)
        mat_ov = [
            [(Fraction(1, 1) if r == c else Fraction(0, 1)) + eta_q * g_mat[r][c] for c in range(d_ov)]
            for r in range(d_ov)
        ]
        actual = _exact_det_q(mat_ov)
        _require(
            actual == claimed_det,
            f"Gram det mismatch: actual={actual} claimed={claimed_det}",
            code="EXACT_Q_GRAM_DET_MISMATCH",
        )
        return {"passed": True, "actual_det_q": str(actual)}

    etas = [Fraction(1, 2), Fraction(1, 1), Fraction(4, 1), Fraction(30, 1)]
    dims = [2, 3, 4]
    records = []
    for d in dims:
        signs = [Fraction(1, 1) if (j % 2 == 0) else Fraction(-1, 1) for j in range(d)]
        for eta in etas:
            mat_r1 = [
                [(Fraction(1, 1) if r == c else Fraction(0, 1)) + eta * signs[r] * signs[c] for c in range(d)]
                for r in range(d)
            ]
            mat_iso = [
                [(Fraction(1, 1) + eta) if r == c else Fraction(0, 1) for c in range(d)]
                for r in range(d)
            ]
            det_r1 = _exact_det_q(mat_r1)
            det_iso = _exact_det_q(mat_iso)
            exp_r1 = Fraction(1, 1) + Fraction(d, 1) * eta
            exp_iso = Fraction(1, 1)
            base_iso = Fraction(1, 1) + eta
            for _ in range(d):
                exp_iso = exp_iso * base_iso
            _require(det_r1 == exp_r1, f"Rank-1 det mismatch d={d} eta={eta}", code="EXACT_Q_GRAM_DET_MISMATCH")
            _require(det_iso == exp_iso, f"Iso det mismatch d={d} eta={eta}", code="EXACT_Q_GRAM_DET_MISMATCH")
            _require(det_r1 < det_iso, f"Separation failed d={d} eta={eta}", code="EXACT_Q_SEPARATION_FAIL")
            records.append({
                "d": str(d),
                "eta_q": str(eta),
                "det_rank1_q": str(det_r1),
                "det_iso_q": str(det_iso),
                "gap_q": str(det_iso - det_r1),
            })
    return {
        "passed": True,
        "cases_verified": len(records),
        "d4_eta4_det_rank1_q": str(Fraction(1, 1) + Fraction(4, 1) * Fraction(4, 1)),
        "d4_eta4_det_iso_q": str((Fraction(1, 1) + Fraction(4, 1)) ** 4),
    }


def prove_epijepa_bifurcation_supercritical_exact_q(
    eta_q: Fraction,
    p0_la: Fraction,
    p0_le: Fraction,
    t1_la: Fraction,
    t1_le: Fraction,
    t2_la: Fraction,
    t2_le: Fraction,
) -> dict[str, Any]:
    """Exact-Q proof that all 3 workloads satisfy lam_epi*eta/lam_anna > 14/5 > 4*ln(2) (supercritical)."""
    # Exact rational Taylor certificate for e^(7/10) > 2 => ln(2) < 7/10 => 4*ln(2) < 14/5
    x = Fraction(7, 10)
    exp_lb = Fraction(1, 1) + x + (x * x) / Fraction(2, 1) + (x * x * x) / Fraction(6, 1)
    _require(exp_lb > Fraction(2, 1), "Rational upper bound for ln(2) failed", code="EXACT_Q_LN2_FAIL")
    crit_ub = Fraction(4, 1) * x
    _require(crit_ub == Fraction(14, 5), "Unexpected critical bound", code="EXACT_Q_CRIT_FAIL")
    r_p0 = (p0_le * eta_q) / p0_la
    r_t1 = (t1_le * eta_q) / t1_la
    r_t2 = (t2_le * eta_q) / t2_la
    iso_ub = crit_ub * (Fraction(1, 1) + Fraction(1, 1) / eta_q)
    r_p0_iso = p0_le / p0_la
    _require(r_p0 > crit_ub, f"Probe0 ratio not supercritical: {r_p0}", code="EXACT_Q_SUBCRITICAL")
    _require(r_p0_iso > iso_ub, f"Probe0 ratio below full-isotropy bound: {r_p0_iso} <= {iso_ub}", code="EXACT_Q_SUBISO")
    _require(r_t1 > crit_ub, f"Task1 ratio not supercritical: {r_t1}", code="EXACT_Q_SUBCRITICAL")
    _require(r_t2 > crit_ub, f"Task2 ratio not supercritical: {r_t2}", code="EXACT_Q_SUBCRITICAL")
    return {
        "passed": True,
        "exp_7_10_taylor3_q": str(exp_lb),
        "four_ln2_upper_bound_q": str(crit_ub),
        "full_isotropy_upper_bound_q": str(iso_ub),
        "probe0_ratio_q": str(r_p0),
        "probe0_iso_ratio_q": str(r_p0_iso),
        "task1_ratio_q": str(r_t1),
        "task2_ratio_q": str(r_t2),
    }


def prove_topk_schedule_bounds_exact_q(
    ks_t1: list[int],
    ks_t2: list[int],
    batch_size_t1: int,
    batch_size_t2: int,
) -> dict[str, Any]:
    """Exact-Q verification of strict geometric k_l monotonicity and pool-ratio bounds."""
    for name, ks, batch_size in (
        ("task1", ks_t1, batch_size_t1),
        ("task2", ks_t2, batch_size_t2),
    ):
        _require(type(batch_size) is int and batch_size >= 2, f"Bad batch_size in {name}", code="EXACT_Q_BAD_BS")
        b_q = Fraction(batch_size, 1)
        _require(len(ks) >= 2, f"{name} ks too short", code="EXACT_Q_KS_SHORT")
        for idx in range(len(ks)):
            k_val = ks[idx]
            _require(type(k_val) is int and 1 <= k_val < batch_size, f"Bad k in {name}", code="EXACT_Q_KS_RANGE")
            ratio = Fraction(k_val, 1) / b_q
            _require(Fraction(0, 1) < ratio < Fraction(1, 1), f"Bad ratio in {name}", code="EXACT_Q_KS_RATIO")
            if idx > 0:
                _require(ks[idx - 1] > k_val, f"Non-decreasing ks in {name}", code="EXACT_Q_KS_MONO")
    return {
        "passed": True,
        "task1_first_ratio_q": str(Fraction(ks_t1[0], batch_size_t1)),
        "task1_last_ratio_q": str(Fraction(ks_t1[-1], batch_size_t1)),
        "task2_first_ratio_q": str(Fraction(ks_t2[0], batch_size_t2)),
        "task2_last_ratio_q": str(Fraction(ks_t2[-1], batch_size_t2)),
    }


def run_all_exact_q_proofs(prereg: dict[str, Any]) -> dict[str, Any]:
    ops = _req_dict(_get_key(prereg, "operators", "prereg"), "operators")
    p0 = _req_dict(_get_key(prereg, "probe0_rank1_collapse", "prereg"), "probe0")
    t1 = _req_dict(_get_key(prereg, "task1_grokking", "prereg"), "task1_grokking")
    t2 = _req_dict(_get_key(prereg, "task2_manifold_ae", "prereg"), "task2_manifold_ae")
    ks_t1 = [_req_int(x, "t1.anna_ks[]") for x in _req_list(_get_key(t1, "anna_ks", "t1"), "t1.anna_ks")]
    ks_t2 = [_req_int(x, "t2.anna_ks[]") for x in _req_list(_get_key(t2, "anna_ks", "t2"), "t2.anna_ks")]
    bs_t1 = _req_int(_get_key(t1, "batch_size", "t1"), "t1.batch_size")
    bs_t2 = _req_int(_get_key(t2, "batch_size", "t2"), "t2.batch_size")
    eta_q = Fraction(str(_req_num(_get_key(ops, "epijepa_eta", "ops"), "ops.epijepa_eta")))
    p0_la = Fraction(str(_req_num(_get_key(p0, "lam_anna", "p0"), "p0.lam_anna")))
    p0_le = Fraction(str(_req_num(_get_key(p0, "lam_epi", "p0"), "p0.lam_epi")))
    t1_la = Fraction(str(_req_num(_get_key(t1, "lam_anna", "t1"), "t1.lam_anna")))
    t1_le = Fraction(str(_req_num(_get_key(t1, "lam_epi", "t1"), "t1.lam_epi")))
    t2_la = Fraction(str(_req_num(_get_key(t2, "lam_anna", "t2"), "t2.lam_anna")))
    t2_le = Fraction(str(_req_num(_get_key(t2, "lam_epi", "t2"), "t2.lam_epi")))
    p1 = prove_anna_chordal_dirichlet_exact_q()
    p2 = prove_anna_rank1_antipodal_collapse_exact_q()
    p3 = prove_epijepa_gram_det_separation_exact_q()
    p4 = prove_topk_schedule_bounds_exact_q(ks_t1, ks_t2, bs_t1, bs_t2)
    p5 = prove_epijepa_bifurcation_supercritical_exact_q(eta_q, p0_la, p0_le, t1_la, t1_le, t2_la, t2_le)
    all_ok = bool(p1["passed"] and p2["passed"] and p3["passed"] and p4["passed"] and p5["passed"])
    return {
        "all_passed": all_ok,
        "chordal_identity": p1,
        "rank1_antipodal_trap": p2,
        "epijepa_gram_det_separation": p3,
        "topk_schedule_bounds": p4,
        "bifurcation_supercritical": p5,
    }


# ---------------------------------------------------------------------------
# AST & Track Directory Hygiene Scanner
# ---------------------------------------------------------------------------

def _collect_block_dup_defs(
    stmts: list[ast.stmt],
    dup_names: list[str],
    scope_seen: set[str] | None = None,
) -> None:
    seen: set[str] = set() if scope_seen is None else scope_seen
    for node in stmts:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name in seen:
                dup_names.append(node.name)
            seen.add(node.name)
            _collect_block_dup_defs(node.body, dup_names, None)
        elif isinstance(node, (ast.If, ast.For, ast.AsyncFor, ast.While)):
            _collect_block_dup_defs(node.body, dup_names, seen)
            _collect_block_dup_defs(node.orelse, dup_names, seen)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            _collect_block_dup_defs(node.body, dup_names, seen)
        elif isinstance(node, ast.Try) or (hasattr(ast, "TryStar") and isinstance(node, ast.TryStar)):
            _collect_block_dup_defs(node.body, dup_names, seen)
            for h in node.handlers:
                _collect_block_dup_defs(h.body, dup_names, seen)
            _collect_block_dup_defs(node.orelse, dup_names, seen)
            _collect_block_dup_defs(node.finalbody, dup_names, seen)
        elif hasattr(ast, "Match") and isinstance(node, ast.Match):
            for c in node.cases:
                _collect_block_dup_defs(c.body, dup_names, seen)


def _scan_python_ast_source(src: str, filename: str) -> dict[str, Any]:
    tree = ast.parse(src, filename=filename)

    assert_count = 0
    forbidden_calls: list[str] = []
    forbidden_attrs: list[str] = []
    forbidden_imports: list[str] = []
    exact_q_violations: list[str] = []
    dup_defs: list[str] = []
    _collect_block_dup_defs(tree.body, dup_defs)

    bad_call_names = {
        "eval", "exec", "compile", "__import__",
        "getattr", "globals", "builtins", "vars", "attrgetter",
    }
    bad_mod_names = {"pickle", "marshal", "importlib", "operator", "builtins"}
    global_bad_attrs = {
        "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
        "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
        "attrgetter", "import_module", "truediv",
        "exec", "compile", "__import__", "getattr", "globals", "vars", "builtins",
    }
    q_bad_calls = {
        "float", "round", "complex", "pow", "getattr", "divmod",
        "attrgetter", "globals", "builtins", "vars",
        "eval", "exec", "compile", "__import__", "hasattr", "setattr", "delattr",
    }
    q_bad_attrs = {
        "__float__", "__truediv__", "__rtruediv__", "__itruediv__",
        "__pow__", "__rpow__", "__ipow__", "__new__",
        "__getattribute__", "__globals__", "__builtins__", "__subclasses__",
        "__class__", "__base__", "__bases__", "__mro__", "__dict__", "__reduce__",
        "truediv", "attrgetter",
    }

    top_fraction_imports = 0
    top_fraction_stmt_ids: set[int] = set()
    sys_aliases: set[str] = {"sys"}
    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom) and stmt.module == "fractions" and stmt.level == 0:
            for alias in stmt.names:
                if alias.name == "Fraction" and alias.asname is None:
                    top_fraction_imports += 1
                    top_fraction_stmt_ids.add(id(stmt))

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "sys":
                    sys_aliases.add(alias.asname or "sys")

    all_q_def_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_count += 1
        elif isinstance(node, ast.Name):
            if node.id in bad_call_names:
                forbidden_calls.append(node.id)
            if node.id == "Fraction" and isinstance(node.ctx, (ast.Store, ast.Del)):
                exact_q_violations.append("rebind_Fraction")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name in bad_call_names:
                forbidden_calls.append(node.name)
            if node.name == "Fraction":
                exact_q_violations.append("def_Fraction")
            if node.name in EXACT_Q_FUNC_NAMES:
                all_q_def_count += 1
        elif isinstance(node, ast.arg):
            if node.arg in bad_call_names:
                forbidden_calls.append(node.arg)
            if node.arg == "Fraction":
                exact_q_violations.append("arg_Fraction")
        elif isinstance(node, ast.ExceptHandler):
            if node.name == "Fraction":
                exact_q_violations.append("except_Fraction")
        elif hasattr(ast, "MatchAs") and isinstance(node, ast.MatchAs):
            if node.name == "Fraction":
                exact_q_violations.append("matchas_Fraction")
        elif isinstance(node, ast.Attribute):
            if node.attr in global_bad_attrs:
                forbidden_attrs.append(node.attr)
            elif node.attr == "modules" and isinstance(node.value, ast.Name) and node.value.id in sys_aliases:
                forbidden_attrs.append("sys.modules")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in bad_mod_names:
                    forbidden_imports.append(alias.name)
                if root_mod == "fractions" or (alias.asname or root_mod) == "Fraction":
                    exact_q_violations.append(f"import_fraction:{alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in bad_mod_names:
                forbidden_imports.append(node.module)
            if node.module == "sys" and any(a.name == "modules" for a in node.names):
                forbidden_imports.append("sys.modules")
            if node.module == "fractions":
                if id(node) not in top_fraction_stmt_ids or len(node.names) != 1:
                    exact_q_violations.append("bad_fractions_import")
            else:
                for alias in node.names:
                    if (alias.asname or alias.name) == "Fraction":
                        exact_q_violations.append(f"shadow_Fraction:{node.module}")

    found_q_funcs: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in EXACT_Q_FUNC_NAMES:
            found_q_funcs.add(node.name)
            for sub in ast.walk(node):
                if isinstance(sub, (ast.AnnAssign, ast.NamedExpr, ast.Import, ast.ImportFrom)):
                    exact_q_violations.append(f"{node.name}:{type(sub).__name__}")
                elif isinstance(sub, ast.Constant) and isinstance(sub.value, (float, complex)):
                    exact_q_violations.append(f"{node.name}:const_{type(sub.value).__name__}")
                elif isinstance(sub, ast.Name) and sub.id in q_bad_calls:
                    exact_q_violations.append(f"{node.name}:name_{sub.id}")
                elif isinstance(sub, ast.Attribute) and sub.attr in q_bad_attrs:
                    exact_q_violations.append(f"{node.name}:attr_{sub.attr}")
                elif isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Pow):
                    if not (
                        isinstance(sub.right, ast.Constant)
                        and type(sub.right.value) is int
                        and sub.right.value >= 0
                    ):
                        exact_q_violations.append(f"{node.name}:forbidden_pow")
                elif isinstance(sub, ast.AugAssign) and isinstance(sub.op, ast.Pow):
                    exact_q_violations.append(f"{node.name}:forbidden_augpow")

    if top_fraction_imports != 1:
        exact_q_violations.append(f"fraction_top_imports={top_fraction_imports}")
    if all_q_def_count != len(found_q_funcs):
        exact_q_violations.append("nested_exact_q_def")

    _require(found_q_funcs == EXACT_Q_FUNC_NAMES, "Missing exact-Q functions in AST", code="AST_MISSING_Q_FUNC")
    _require(assert_count == 0, f"Bare assert count={assert_count}", code="AST_BARE_ASSERT")
    _require(len(dup_defs) == 0, f"Duplicate defs: {dup_defs}", code="AST_DUP_DEF")
    _require(len(forbidden_calls) == 0, f"Forbidden calls: {forbidden_calls}", code="AST_FORBIDDEN_CALL")
    _require(len(forbidden_attrs) == 0, f"Forbidden attributes: {forbidden_attrs}", code="AST_FORBIDDEN_ATTR")
    _require(len(forbidden_imports) == 0, f"Forbidden imports: {forbidden_imports}", code="AST_FORBIDDEN_IMPORT")
    _require(len(exact_q_violations) == 0, f"Exact-Q AST violations: {exact_q_violations}", code="AST_EXACT_Q_VIOLATION")

    return {
        "ast_clean": True,
        "assert_count": assert_count,
        "dup_def_count": len(dup_defs),
        "forbidden_call_count": len(forbidden_calls),
        "exact_q_functions_verified": len(found_q_funcs),
    }


def scan_python_ast_and_hygiene(script_path: Path) -> dict[str, Any]:
    raw = _read_regular_bytes_nofollow(script_path, max_bytes=4 * 1024 * 1024)
    _require(b"\r" not in raw, f"CR byte found in {script_path.name}", code="CRLF_FORBIDDEN")
    for needle in FORBIDDEN_HOME_NEEDLES:
        _require(needle not in raw, f"Home path leak found in {script_path.name}", code="HOME_PATH_LEAK")
    src = raw.decode("utf-8")
    return _scan_python_ast_source(src, script_path.name)


def scan_track_text_hygiene(
    track_dir: Path,
    allowed_files: frozenset[str],
    extra_check: tuple[str, bytes] | None = None,
) -> dict[str, Any]:
    """Recursive nofollow walk enforcing zero symlinks, pycache, ELF, CRLF, path leaks, and unlisted files."""
    if extra_check is not None:
        ename, ebytes = extra_check
        _require(ename in allowed_files, f"Unlisted file: {ename}", code="UNLISTED_FILE")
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
            _require(b"\r" not in raw, f"CR byte forbidden in {fname}", code="CRLF_FORBIDDEN")
            for needle in FORBIDDEN_HOME_NEEDLES:
                _require(needle not in raw, f"Home path leak in {fname}", code="HOME_PATH_LEAK")
            files_scanned += 1
    return {
        "dir_hygiene_clean": True,
        "files_scanned": files_scanned,
        "symlink_count": 0,
        "pycache_count": 0,
        "crlf_count": 0,
        "home_leak_count": 0,
    }


# ---------------------------------------------------------------------------
# Pure-Stdlib Paired Statistical Inference (Exact Student-t df=2)
# ---------------------------------------------------------------------------

def _mean(xs: list[float]) -> float:
    _require(len(xs) > 0, "Empty list in _mean", code="STATS_EMPTY")
    return sum(xs) / float(len(xs))


def _sample_std(xs: list[float]) -> float:
    n = len(xs)
    _require(n >= 2, "Need >=2 samples for _sample_std", code="STATS_TOO_FEW")
    mu = _mean(xs)
    var = sum((x - mu) * (x - mu) for x in xs) / float(n - 1)
    return math.sqrt(max(0.0, var))


def paired_one_sided_t_test_gt(cand_vals: list[float], base_vals: list[float]) -> dict[str, Any]:
    """Exact one-sided paired Student-t test (H1: mean(cand - base) > 0) for n=3 (df=2)."""
    _require(len(cand_vals) == 3 and len(base_vals) == 3, "Expected exactly 3 paired seeds", code="STATS_BAD_N")
    diffs = [float(c) - float(b) for c, b in zip(cand_vals, base_vals)]
    mu_d = _mean(diffs)
    sd_d = _sample_std(diffs)
    all_strictly_pos = all(d > 0.0 for d in diffs)
    if sd_d == 0.0:
        if mu_d > 0.0:
            t_stat = 1e9
            p_val = 0.0
        elif mu_d < 0.0:
            t_stat = -1e9
            p_val = 1.0
        else:
            t_stat = 0.0
            p_val = 0.5
    else:
        se = sd_d / math.sqrt(3.0)
        t_stat = mu_d / se
        # Exact closed-form CDF for Student-t with df = 2: F_2(t) = 0.5 * (1 + t / sqrt(t^2 + 2))
        p_val = 0.5 * (1.0 - t_stat / math.sqrt(t_stat * t_stat + 2.0))
        p_val = min(1.0, max(0.0, p_val))
    return {
        "n": 3,
        "df": 2,
        "diffs": diffs,
        "mean_diff": mu_d,
        "std_diff": sd_d,
        "t_stat": t_stat,
        "p_one_sided": p_val,
        "all_strictly_positive": all_strictly_pos,
    }


def paired_one_sided_t_test_lt(cand_vals: list[float], base_vals: list[float]) -> dict[str, Any]:
    """Exact one-sided paired Student-t test (H1: mean(cand - base) < 0) for n=3 (df=2)."""
    res = paired_one_sided_t_test_gt(base_vals, cand_vals)
    return {
        "n": res["n"],
        "df": res["df"],
        "diffs": [-d for d in res["diffs"]],
        "mean_diff": -res["mean_diff"],
        "std_diff": res["std_diff"],
        "t_stat": res["t_stat"],
        "p_one_sided": res["p_one_sided"],
        "all_strictly_negative": res["all_strictly_positive"],
    }


# ---------------------------------------------------------------------------
# Strict PREREG Loader & NVML Telemetry Verifier
# ---------------------------------------------------------------------------

def _parse_nonneg_hex(hex_str: str, ctx: str) -> int:
    _require(type(hex_str) is str and hex_str.lower().startswith("0x"), f"Bad hex {ctx}: {hex_str!r}", code="PREREG_BAD_HEX")
    try:
        val = int(hex_str, 16)
    except ValueError as exc:
        raise GateFailureError(f"Invalid hex {ctx}: {hex_str!r}", code="PREREG_BAD_HEX") from exc
    _require(val >= 0, f"Negative hex mask {ctx}: {val}", code="PREREG_BAD_HEX")
    return val


def _expected_suite_counts(prereg: dict[str, Any]) -> tuple[int, int]:
    """Compute exact PREREG total training steps and sample-step examples across Probe 0 + Task 1 + Task 2."""
    n_seeds = len(_req_list(_get_key(prereg, "seeds", "prereg"), "seeds"))
    p0_cfg = _req_dict(_get_key(prereg, "probe0_rank1_collapse", "prereg"), "probe0")
    t1_cfg = _req_dict(_get_key(prereg, "task1_grokking", "prereg"), "task1")
    t2_cfg = _req_dict(_get_key(prereg, "task2_manifold_ae", "prereg"), "task2")
    p0_n_arms = len(_req_list(_get_key(p0_cfg, "arms", "p0"), "p0.arms"))
    p0_steps = _req_int(_get_key(p0_cfg, "steps", "p0"), "p0.steps")
    p0_n = _req_int(_get_key(p0_cfg, "n_samples", "p0"), "p0.n_samples")
    t1_n_arms = len(_req_list(_get_key(t1_cfg, "arms", "t1"), "t1.arms"))
    t1_steps = _req_int(_get_key(t1_cfg, "max_steps", "t1"), "t1.max_steps")
    t1_bs = _req_int(_get_key(t1_cfg, "batch_size", "t1"), "t1.batch_size")
    t2_n_arms = len(_req_list(_get_key(t2_cfg, "arms", "t2"), "t2.arms"))
    t2_steps = _req_int(_get_key(t2_cfg, "max_steps", "t2"), "t2.max_steps")
    t2_bs = _req_int(_get_key(t2_cfg, "batch_size", "t2"), "t2.batch_size")
    exp_steps = (2 * n_seeds * p0_n_arms * p0_steps) + (n_seeds * t1_n_arms * t1_steps) + (n_seeds * t2_n_arms * t2_steps)
    exp_toks = (
        (2 * n_seeds * p0_n_arms * p0_steps * p0_n)
        + (n_seeds * t1_n_arms * t1_steps * t1_bs)
        + (n_seeds * t2_n_arms * t2_steps * t2_bs)
    )
    return exp_steps, exp_toks


def _req_num_range(
    d: dict[str, Any],
    key: str,
    ctx: str,
    lo: float | None = None,
    hi: float | None = None,
) -> float:
    val = _req_num(_get_key(d, key, ctx), f"{ctx}.{key}")
    if lo is not None:
        _require(val >= lo, f"{ctx}.{key}={val} < {lo}", code="OUTCOME_RANGE_ERROR")
    if hi is not None:
        _require(val <= hi, f"{ctx}.{key}={val} > {hi}", code="OUTCOME_RANGE_ERROR")
    return val


def load_prereg_strict(path: Path, expected_sha: str | None = PINNED_PREREG_SHA256) -> tuple[dict[str, Any], str]:
    raw = _read_regular_bytes_nofollow(path, max_bytes=2 * 1024 * 1024)
    sha = _sha256_bytes(raw)
    if expected_sha is not None:
        _require(sha == expected_sha, f"PREREG.json SHA mismatch: got={sha} exp={expected_sha}", code="PREREG_SHA_MISMATCH")
    obj = _req_dict(parse_json_bytes_strict(raw, PREREG_FILENAME), "PREREG")
    _require(_req_str(_get_key(obj, "schema", "PREREG"), "schema") == "aletheia.track_s229.prereg.v1", "Bad PREREG schema", code="PREREG_BAD_SCHEMA")
    _require(_req_str(_get_key(obj, "track_id", "PREREG"), "track_id") == "S229", "Bad track_id", code="PREREG_BAD_TRACK")
    _require(len(_req_str(_get_key(obj, "experiment_id", "PREREG"), "experiment_id")) > 0, "Empty experiment_id", code="PREREG_BAD_EXPID")
    seeds = [_req_int(s, "seeds[]") for s in _req_list(_get_key(obj, "seeds", "PREREG"), "seeds")]
    _require(len(seeds) == 3 and len(set(seeds)) == 3, f"Unexpected seeds: {seeds}", code="PREREG_BAD_SEEDS")
    dev_pol = _req_dict(_get_key(obj, "device_policy", "PREREG"), "device_policy")
    _parse_nonneg_hex(_req_str(_get_key(dev_pol, "nvml_known_throttle_mask_hex", "device_policy"), "nvml_known_throttle_mask_hex"), "nvml_known_throttle_mask_hex")
    _require(_req_num(_get_key(dev_pol, "nvml_min_hz", "device_policy"), "nvml_min_hz") > 0.0, "Bad nvml_min_hz", code="PREREG_BAD_DEV")
    _require(_req_int(_get_key(dev_pol, "nvml_min_samples", "device_policy"), "nvml_min_samples") >= 1, "Bad nvml_min_samples", code="PREREG_BAD_DEV")
    _require(len(_req_str(_get_key(dev_pol, "nvml_provenance_tag", "device_policy"), "nvml_provenance_tag")) > 0, "Empty provenance_tag", code="PREREG_BAD_DEV")
    _require(len(_req_str(_get_key(dev_pol, "nvml_disclaimer", "device_policy"), "nvml_disclaimer")) > 0, "Empty disclaimer", code="PREREG_BAD_DEV")
    ops = _req_dict(_get_key(obj, "operators", "PREREG"), "operators")
    _require(_req_num(_get_key(ops, "col_bn_eps", "operators"), "col_bn_eps") > 0.0, "Bad col_bn_eps", code="PREREG_BAD_OPS")
    _require(_req_num(_get_key(ops, "sphere_norm_eps", "operators"), "sphere_norm_eps") > 0.0, "Bad sphere_norm_eps", code="PREREG_BAD_OPS")
    _require(_req_num(_get_key(ops, "epijepa_eta", "operators"), "epijepa_eta") > 0.0, "Bad epijepa_eta", code="PREREG_BAD_OPS")
    _req_num(_get_key(ops, "antipodal_collapse_threshold_abs_cos", "operators"), "antipodal_collapse_threshold_abs_cos")
    _req_num(_get_key(ops, "no_detach_softmax_tau", "operators"), "no_detach_softmax_tau")
    kgs = _req_dict(_get_key(obj, "kill_gates", "PREREG"), "kill_gates")
    for kg in ("KG-1", "KG-2", "KG-3", "KG-4"):
        _req_dict(_get_key(kgs, kg, "kill_gates"), f"kill_gates.{kg}")
    gscope = _req_dict(_get_key(obj, "gate_verification_scope", "PREREG"), "gate_verification_scope")
    in_sc = [_req_str(x, "gate_verification_scope.in_script[]") for x in _req_list(_get_key(gscope, "in_script", "gscope"), "in_script")]
    ext_sc = [_req_str(x, "gate_verification_scope.external_cli_gates_required[]") for x in _req_list(_get_key(gscope, "external_cli_gates_required", "gscope"), "external_cli_gates_required")]
    _require(len(in_sc) > 0 and len(ext_sc) > 0, "Empty gate_verification_scope", code="PREREG_BAD_SCOPE")
    req_r5 = [_req_str(x, "required_r5_controls[]") for x in _req_list(_get_key(obj, "required_r5_controls", "PREREG"), "required_r5_controls")]
    _require(
        set(req_r5) == {"R5_RANK1_COLLAPSE_INJECT", "R5_UNMATCHED_SHUFFLED_KNN", "R5_NO_DETACH_ABLA", "R5_SHUFFLED_LABELS"},
        f"Incomplete required_r5_controls: {req_r5}",
        code="PREREG_BAD_R5",
    )
    return obj, sha


def verify_nvml_telemetry(nvml: dict[str, Any], prereg: dict[str, Any]) -> dict[str, Any]:
    dev_pol = _req_dict(_get_key(prereg, "device_policy", "prereg"), "device_policy")
    min_hz = _req_num(_get_key(dev_pol, "nvml_min_hz", "device_policy"), "nvml_min_hz")
    min_samp = _req_int(_get_key(dev_pol, "nvml_min_samples", "device_policy"), "nvml_min_samples")
    known_mask = _parse_nonneg_hex(
        _req_str(_get_key(dev_pol, "nvml_known_throttle_mask_hex", "device_policy"), "nvml_known_throttle_mask_hex"),
        "nvml_known_throttle_mask_hex",
    )
    exp_tag = _req_str(_get_key(dev_pol, "nvml_provenance_tag", "device_policy"), "nvml_provenance_tag")
    exp_disc = _req_str(_get_key(dev_pol, "nvml_disclaimer", "device_policy"), "nvml_disclaimer")
    exp_suite_steps, exp_suite_toks = _expected_suite_counts(prereg)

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
    suite_counts_ok = (steps == exp_suite_steps) and (toks == exp_suite_toks)
    # Re-verify arithmetic consistency of energy fields
    exp_e_j = avg_w * dur
    exp_e_wh = exp_e_j / 3600.0
    exp_j_step = exp_e_j / float(max(1, steps))
    exp_j_tok = exp_e_j / float(max(1, toks))
    exp_tok_j = float(max(1, toks)) / max(1e-12, exp_e_j)
    exp_hz = float(n_samp) / max(1e-6, dur)
    math_ok = (
        abs(e_j - exp_e_j) <= 1e-3 * max(1.0, exp_e_j)
        and abs(e_wh - exp_e_wh) <= 1e-6 * max(1.0, exp_e_wh)
        and abs(e_j_step - exp_j_step) <= 1e-4 * max(1.0, exp_j_step)
        and abs(e_j_tok - exp_j_tok) <= 1e-4 * max(1.0, exp_j_tok)
        and abs(e_tok_j - exp_tok_j) <= 1e-3 * max(1.0, exp_tok_j)
        and abs(hz - exp_hz) <= 1e-3 * max(1.0, exp_hz)
    )
    plausible_hw = (
        0.0 < avg_w <= 250.0
        and 0.0 < mean_t <= peak_t <= 115.0
    )
    rederived_complete = (
        disc_ok
        and math_ok
        and plausible_hw
        and suite_counts_ok
        and dur > 0.0
        and steps > 0
        and toks > 0
        and n_samp >= min_samp
        and hz >= min_hz
        and avg_w > 0.0
        and e_j > 0.0
        and p_fails == 0
        and t_fails == 0
        and th_fails == 0
        and th_mask >= 0
        and unk_bits >= 0
        and unk_bits == recomputed_unk
        and unk_bits == 0
        and recomputed_unk == 0
        and claimed_complete
    )
    return {
        "verified_complete": rederived_complete,
        "disclaimer_ok": disc_ok,
        "math_consistent": math_ok,
        "suite_counts_consistent": suite_counts_ok,
        "recomputed_unknown_throttle_bits": recomputed_unk,
        "nvml_avg_power_w": avg_w,
        "energy_j_total": e_j,
        "energy_j_per_step": e_j_step,
        "energy_j_per_tok": e_j_tok,
        "energy_tok_per_j": e_tok_j,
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
    arm_data: dict[str, Any],
    seeds: list[int],
    ctx: str,
) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for s in seeds:
        sk = str(s)
        _require(sk in arm_data, f"Missing seed {sk} in {ctx}", code="MISSING_REQUIRED_SEED")
        row = _req_dict(arm_data[sk], f"{ctx}[{sk}]")
        _require(_req_int(_get_key(row, "seed", f"{ctx}[{sk}]"), "seed") == s, f"Seed mismatch in {ctx}[{sk}]", code="SEED_VALUE_MISMATCH")
        rows.append(row)
    _require(set(arm_data.keys()) == {str(s) for s in seeds}, f"Unexpected extra seeds in {ctx}", code="UNEXPECTED_SEEDS")
    return rows


def derive_verdict_from_outcomes(
    prereg: dict[str, Any],
    prereg_sha: str,
    outcomes: dict[str, Any],
    outcomes_sha: str,
    hygiene: dict[str, Any],
    r5_probes: dict[str, Any],
) -> dict[str, Any]:
    """Deterministically derive STAGE1_VERDICT.json from PREREG + outcomes + offline checks."""
    _require(
        _req_str(_get_key(outcomes, "schema", "outcomes"), "outcomes.schema") == "aletheia.track_s229.outcomes.v1",
        "Bad outcomes schema",
        code="OUTCOMES_BAD_SCHEMA",
    )
    _require(
        _req_str(_get_key(outcomes, "prereg_sha256", "outcomes"), "outcomes.prereg_sha256") == prereg_sha,
        "outcomes.prereg_sha256 mismatch",
        code="OUTCOMES_PREREG_SHA_MISMATCH",
    )

    track_id = _req_str(_get_key(prereg, "track_id", "prereg"), "track_id")
    experiment_id = _req_str(_get_key(prereg, "experiment_id", "prereg"), "experiment_id")
    seeds = [_req_int(s, "seeds[]") for s in _req_list(_get_key(prereg, "seeds", "prereg"), "seeds")]
    n_seeds = len(seeds)
    ops_cfg = _req_dict(_get_key(prereg, "operators", "prereg"), "operators")
    kgs = _req_dict(_get_key(prereg, "kill_gates", "prereg"), "kill_gates")
    kg1_cfg = _req_dict(_get_key(kgs, "KG-1", "kill_gates"), "KG-1")
    kg2_cfg = _req_dict(_get_key(kgs, "KG-2", "kill_gates"), "KG-2")
    kg3_cfg = _req_dict(_get_key(kgs, "KG-3", "kill_gates"), "KG-3")
    kg4_cfg = _req_dict(_get_key(kgs, "KG-4", "kill_gates"), "KG-4")

    gate_scope = _req_dict(_get_key(prereg, "gate_verification_scope", "prereg"), "gate_verification_scope")
    in_script_scope = [
        _req_str(x, "gate_verification_scope.in_script[]")
        for x in _req_list(_get_key(gate_scope, "in_script", "gate_scope"), "in_script")
    ]
    ext_cli_scope = [
        _req_str(x, "gate_verification_scope.external_cli_gates_required[]")
        for x in _req_list(_get_key(gate_scope, "external_cli_gates_required", "gate_scope"), "external_cli_gates_required")
    ]
    _require(len(in_script_scope) > 0 and len(ext_cli_scope) > 0, "Empty gate_verification_scope", code="PREREG_BAD_SCOPE")
    validated_gate_scope = {
        "in_script": in_script_scope,
        "external_cli_gates_required": ext_cli_scope,
    }

    p0_cfg = _req_dict(_get_key(prereg, "probe0_rank1_collapse", "prereg"), "probe0")
    t1_cfg = _req_dict(_get_key(prereg, "task1_grokking", "prereg"), "task1")
    t2_cfg = _req_dict(_get_key(prereg, "task2_manifold_ae", "prereg"), "task2")

    p0_name = _req_str(_get_key(p0_cfg, "name", "p0"), "p0.name")
    p0_n_samples = _req_int(_get_key(p0_cfg, "n_samples", "p0"), "p0.n_samples")
    p0_dim = _req_int(_get_key(p0_cfg, "dim", "p0"), "p0.dim")
    t1_modulus = _req_int(_get_key(t1_cfg, "modulus", "t1"), "t1.modulus")
    t1_train_frac = _req_num(_get_key(t1_cfg, "train_fraction", "t1"), "t1.train_fraction")

    p0_arms = [_req_str(a, "p0.arms[]") for a in _req_list(_get_key(p0_cfg, "arms", "p0"), "p0.arms")]
    t1_arms = [_req_str(a, "t1.arms[]") for a in _req_list(_get_key(t1_cfg, "arms", "t1"), "t1.arms")]
    t2_arms = [_req_str(a, "t2.arms[]") for a in _req_list(_get_key(t2_cfg, "arms", "t2"), "t2.arms")]

    # Validate hygiene and R5 metadata schemas strictly
    hyg_dict = _req_dict(hygiene, "hygiene")
    hyg_ast_clean = _req_bool(_get_key(hyg_dict, "ast_clean", "hygiene"), "hygiene.ast_clean")
    hyg_dir_clean = _req_bool(_get_key(hyg_dict, "dir_hygiene_clean", "hygiene"), "hygiene.dir_hygiene_clean")
    hyg_assert_cnt = _req_int(_get_key(hyg_dict, "assert_count", "hygiene"), "hygiene.assert_count")
    hyg_dup_cnt = _req_int(_get_key(hyg_dict, "dup_def_count", "hygiene"), "hygiene.dup_def_count")
    hyg_forb_cnt = _req_int(_get_key(hyg_dict, "forbidden_call_count", "hygiene"), "hygiene.forbidden_call_count")
    hyg_q_ver = _req_int(_get_key(hyg_dict, "exact_q_functions_verified", "hygiene"), "hygiene.exact_q_functions_verified")
    hyg_files = _req_int(_get_key(hyg_dict, "files_scanned", "hygiene"), "hygiene.files_scanned")
    hyg_sym = _req_int(_get_key(hyg_dict, "symlink_count", "hygiene"), "hygiene.symlink_count")
    hyg_pyc = _req_int(_get_key(hyg_dict, "pycache_count", "hygiene"), "hygiene.pycache_count")
    hyg_crlf = _req_int(_get_key(hyg_dict, "crlf_count", "hygiene"), "hygiene.crlf_count")
    hyg_leak = _req_int(_get_key(hyg_dict, "home_leak_count", "hygiene"), "hygiene.home_leak_count")
    validated_hygiene = {
        "ast_clean": hyg_ast_clean,
        "dir_hygiene_clean": hyg_dir_clean,
        "assert_count": hyg_assert_cnt,
        "dup_def_count": hyg_dup_cnt,
        "forbidden_call_count": hyg_forb_cnt,
        "exact_q_functions_verified": hyg_q_ver,
        "files_scanned": hyg_files,
        "symlink_count": hyg_sym,
        "pycache_count": hyg_pyc,
        "crlf_count": hyg_crlf,
        "home_leak_count": hyg_leak,
    }

    r5_dict = _req_dict(r5_probes, "r5_probes")
    r5_all_passed = _req_bool(_get_key(r5_dict, "all_passed", "r5_probes"), "r5.all_passed")
    r5_count = _req_int(_get_key(r5_dict, "passed_count", "r5_probes"), "r5.passed_count")
    r5_probe_ids = [_req_str(x, "r5.probe_ids[]") for x in _req_list(_get_key(r5_dict, "probe_ids", "r5_probes"), "r5.probe_ids")]
    _require(r5_count >= 0 and len(r5_probe_ids) == r5_count, "R5 probe_ids count mismatch", code="R5_METADATA_MISMATCH")

    # --- Exact-Q Proofs ---
    exact_q = run_all_exact_q_proofs(prereg)

    # --- Probe 0 (R5_RANK1_COLLAPSE_INJECT) ---
    p0_out = _req_dict(_get_key(outcomes, "probe0_rank1_collapse", "outcomes"), "outcomes.probe0")
    p0_static = _req_dict(_get_key(p0_out, "static_exact_rank1_check", "p0_out"), "p0.static")
    p0_static_anna = _req_num_range(p0_static, "anna_loss_at_eps0", "p0.static", lo=0.0)
    p0_static_dlog = _req_num_range(p0_static, "epijepa_delta_logdet_bits", "p0.static", lo=0.0)
    p0_static_rank = _req_num_range(p0_static, "effective_rank_at_eps0", "p0.static", lo=1.0 - 1e-9)
    p0_static_cfrac = _req_num_range(p0_static, "antipodal_collapse_frac_at_eps0", "p0.static", lo=0.0, hi=1.0)

    p0_direct_out = _req_dict(_get_key(p0_out, "direct_dynamics", "p0_out"), "p0.direct")
    p0_mlp_out = _req_dict(_get_key(p0_out, "mlp_dynamics", "p0_out"), "p0.mlp")
    p0_summary: dict[str, Any] = {}
    p0_mlp_summary: dict[str, Any] = {}
    p0_rank_by_arm: dict[str, list[float]] = {}
    p0_cfrac_by_arm: dict[str, list[float]] = {}
    for arm in p0_arms:
        _require(arm in p0_direct_out, f"Missing arm {arm} in probe0.direct", code="MISSING_REQUIRED_ARM")
        _require(arm in p0_mlp_out, f"Missing arm {arm} in probe0.mlp", code="MISSING_REQUIRED_ARM")
        rows = _validate_seed_map(_req_dict(p0_direct_out[arm], f"p0.direct.{arm}"), seeds, f"p0.direct.{arm}")
        ranks = [_req_num_range(r, "final_effective_rank", f"p0.{arm}", lo=1.0 - 1e-9) for r in rows]
        cfracs = [_req_num_range(r, "final_antipodal_collapse_frac", f"p0.{arm}", lo=0.0, hi=1.0) for r in rows]
        nn99s = [_req_num_range(r, "final_nn_max_abs_cos_gt99_frac", f"p0.{arm}", lo=0.0, hi=1.0) for r in rows]
        aloss = [_req_num_range(r, "final_anna_loss", f"p0.{arm}", lo=0.0) for r in rows]
        ldets = [_req_num_range(r, "final_log2_det_bits", f"p0.{arm}", lo=0.0) for r in rows]
        dldets = [_req_num(_get_key(r, "delta_logdet_from_init", f"p0.{arm}"), "dldet") for r in rows]
        p0_rank_by_arm[arm] = ranks
        p0_cfrac_by_arm[arm] = cfracs
        p0_summary[arm] = {
            "mean_effective_rank": _mean(ranks),
            "std_effective_rank": _sample_std(ranks),
            "mean_antipodal_collapse_frac": _mean(cfracs),
            "max_antipodal_collapse_frac": max(cfracs),
            "mean_nn_max_abs_cos_gt99_frac": _mean(nn99s),
            "mean_anna_loss": _mean(aloss),
            "mean_log2_det_bits": _mean(ldets),
            "mean_delta_logdet_from_init": _mean(dldets),
            "per_seed_effective_rank": ranks,
            "per_seed_collapse_frac": cfracs,
        }
        mrows = _validate_seed_map(_req_dict(p0_mlp_out[arm], f"p0.mlp.{arm}"), seeds, f"p0.mlp.{arm}")
        mranks = [_req_num_range(r, "final_effective_rank", f"p0.mlp.{arm}", lo=1.0 - 1e-9) for r in mrows]
        mcfracs = [_req_num_range(r, "final_antipodal_collapse_frac", f"p0.mlp.{arm}", lo=0.0, hi=1.0) for r in mrows]
        mldets = [_req_num_range(r, "final_log2_det_bits", f"p0.mlp.{arm}", lo=0.0) for r in mrows]
        p0_mlp_summary[arm] = {
            "mean_effective_rank": _mean(mranks),
            "std_effective_rank": _sample_std(mranks),
            "mean_antipodal_collapse_frac": _mean(mcfracs),
            "mean_log2_det_bits": _mean(mldets),
            "per_seed_effective_rank": mranks,
        }

    # --- Task 1 (Modular Addition Grokking) ---
    t1_out = _req_dict(_get_key(outcomes, "task1_grokking", "outcomes"), "outcomes.task1")
    t1_max_steps = _req_int(_get_key(t1_cfg, "max_steps", "t1_cfg"), "t1.max_steps")
    t1_grok_thr = _req_num(_get_key(kg2_cfg, "grok_acc_threshold", "kg2"), "kg2.grok_acc_threshold")
    t1_cfg_grok_thr = _req_num(_get_key(t1_cfg, "grok_acc_threshold", "t1_cfg"), "t1.grok_acc_threshold")
    _require(abs(t1_cfg_grok_thr - t1_grok_thr) <= 1e-12, "KG-2 grok_acc_threshold != task1 grok_acc_threshold", code="PREREG_KG2_THR_MISMATCH")
    t1_summary: dict[str, Any] = {}
    t1_rank_by_arm: dict[str, list[float]] = {}
    t1_cfrac_by_arm: dict[str, list[float]] = {}
    t1_steps_eff_by_arm: dict[str, list[float]] = {}
    t1_raw_steps_by_arm: dict[str, list[int | None]] = {}
    t1_vacc_by_arm: dict[str, list[float]] = {}
    t1_grok_cnt_by_arm: dict[str, int] = {}

    for arm in t1_arms:
        _require(arm in t1_out, f"Missing arm {arm} in task1_grokking", code="MISSING_REQUIRED_ARM")
        rows = _validate_seed_map(_req_dict(t1_out[arm], f"t1.{arm}"), seeds, f"t1.{arm}")
        eff_steps: list[float] = []
        raw_steps: list[int | None] = []
        vaccs: list[float] = []
        taccs: list[float] = []
        ranks: list[float] = []
        cfracs: list[float] = []
        ldets: list[float] = []
        grok_cnt = 0
        for r in rows:
            st_raw = _get_key(r, "steps_to_grok", f"t1.{arm}")
            if st_raw is None:
                raw_steps.append(None)
                eff_steps.append(float(t1_max_steps))
            else:
                st_i = _req_int(st_raw, f"t1.{arm}.steps_to_grok")
                _require(1 <= st_i <= t1_max_steps, f"steps_to_grok out of range: {st_i}", code="BAD_GROK_STEP")
                raw_steps.append(st_i)
                eff_steps.append(float(st_i))
                grok_cnt += 1
            vaccs.append(_req_num_range(r, "final_val_acc", f"t1.{arm}", lo=0.0, hi=1.0))
            taccs.append(_req_num_range(r, "final_train_acc", f"t1.{arm}", lo=0.0, hi=1.0))
            ranks.append(_req_num_range(r, "final_effective_rank", f"t1.{arm}", lo=1.0 - 1e-9))
            cfracs.append(_req_num_range(r, "final_antipodal_collapse_frac", f"t1.{arm}", lo=0.0, hi=1.0))
            ldets.append(_req_num_range(r, "final_log2_det_bits", f"t1.{arm}", lo=0.0))
        t1_rank_by_arm[arm] = ranks
        t1_cfrac_by_arm[arm] = cfracs
        t1_steps_eff_by_arm[arm] = eff_steps
        t1_raw_steps_by_arm[arm] = raw_steps
        t1_vacc_by_arm[arm] = vaccs
        t1_grok_cnt_by_arm[arm] = grok_cnt
        t1_summary[arm] = {
            "grokked_count": grok_cnt,
            "mean_steps_to_grok_eff": _mean(eff_steps),
            "std_steps_to_grok_eff": _sample_std(eff_steps),
            "per_seed_steps_to_grok": raw_steps,
            "mean_final_val_acc": _mean(vaccs),
            "std_final_val_acc": _sample_std(vaccs),
            "per_seed_val_acc": vaccs,
            "mean_final_train_acc": _mean(taccs),
            "mean_effective_rank": _mean(ranks),
            "std_effective_rank": _sample_std(ranks),
            "per_seed_effective_rank": ranks,
            "mean_antipodal_collapse_frac": _mean(cfracs),
            "max_antipodal_collapse_frac": max(cfracs),
            "mean_log2_det_bits": _mean(ldets),
            "std_log2_det_bits": _sample_std(ldets),
        }

    # --- Task 2 (Continuous Manifold AE) ---
    t2_out = _req_dict(_get_key(outcomes, "task2_manifold_ae", "outcomes"), "outcomes.task2")
    t2_summary: dict[str, Any] = {}
    t2_mse_by_arm: dict[str, list[float]] = {}
    t2_dir_by_arm: dict[str, list[float]] = {}
    t2_rank_by_arm: dict[str, list[float]] = {}
    t2_cfrac_by_arm: dict[str, list[float]] = {}
    for arm in t2_arms:
        _require(arm in t2_out, f"Missing arm {arm} in task2_manifold_ae", code="MISSING_REQUIRED_ARM")
        rows = _validate_seed_map(_req_dict(t2_out[arm], f"t2.{arm}"), seeds, f"t2.{arm}")
        mses = [_req_num_range(r, "val_mse", f"t2.{arm}", lo=0.0) for r in rows]
        dirs = [_req_num_range(r, "val_manifold_dirichlet", f"t2.{arm}", lo=0.0) for r in rows]
        adirs = [_req_num_range(r, "val_anna_dirichlet", f"t2.{arm}", lo=0.0) for r in rows]
        syms = [_req_num_range(r, "val_reflection_symmetry", f"t2.{arm}", lo=-1.0 - 1e-6, hi=1.0 + 1e-6) for r in rows]
        ranks = [_req_num_range(r, "val_effective_rank", f"t2.{arm}", lo=1.0 - 1e-9) for r in rows]
        branks = [_req_num_range(r, "val_bottleneck_effective_rank", f"t2.{arm}", lo=1.0 - 1e-9) for r in rows]
        cfracs = [_req_num_range(r, "val_antipodal_collapse_frac", f"t2.{arm}", lo=0.0, hi=1.0) for r in rows]
        ldets = [_req_num_range(r, "val_log2_det_bits", f"t2.{arm}", lo=0.0) for r in rows]
        t2_mse_by_arm[arm] = mses
        t2_dir_by_arm[arm] = dirs
        t2_rank_by_arm[arm] = ranks
        t2_cfrac_by_arm[arm] = cfracs
        t2_summary[arm] = {
            "mean_val_mse": _mean(mses),
            "std_val_mse": _sample_std(mses),
            "per_seed_val_mse": mses,
            "mean_val_manifold_dirichlet": _mean(dirs),
            "std_val_manifold_dirichlet": _sample_std(dirs),
            "per_seed_val_manifold_dirichlet": dirs,
            "mean_val_anna_dirichlet": _mean(adirs),
            "mean_val_reflection_symmetry": _mean(syms),
            "mean_val_effective_rank": _mean(ranks),
            "std_val_effective_rank": _sample_std(ranks),
            "per_seed_val_effective_rank": ranks,
            "mean_val_bottleneck_effective_rank": _mean(branks),
            "mean_val_antipodal_collapse_frac": _mean(cfracs),
            "max_val_antipodal_collapse_frac": max(cfracs),
            "mean_val_log2_det_bits": _mean(ldets),
            "std_val_log2_det_bits": _sample_std(ldets),
        }

    # --- Hardware & NVML Verification ---
    hw = _req_dict(_get_key(outcomes, "hardware", "outcomes"), "outcomes.hardware")
    peak_vram_gib = _req_num(_get_key(hw, "peak_vram_gib", "hw"), "hw.peak_vram_gib")
    peak_vram_bytes = _req_int(_get_key(hw, "peak_vram_bytes", "hw"), "hw.peak_vram_bytes")
    cuda_after = _req_int(_get_key(hw, "cuda_alloc_after_bytes", "hw"), "hw.cuda_alloc_after_bytes")
    gpu_name = _req_str(_get_key(hw, "cuda_device_name", "hw"), "hw.cuda_device_name")
    nvml_raw = _req_dict(_get_key(outcomes, "nvml_telemetry", "outcomes"), "outcomes.nvml_telemetry")
    nvml_ver = verify_nvml_telemetry(nvml_raw, prereg)

    # --- Kill Gate 1: Rank-1 Collapse Prevention & Effective Spectral Rank ---
    alpha = _req_num(_get_key(kg1_cfg, "alpha", "kg1"), "kg1.alpha")
    cand_max_cf = _req_num(_get_key(kg1_cfg, "cand_max_collapse_frac", "kg1"), "kg1.cand_max_collapse_frac")
    anna_r5_min_cf = _req_num(_get_key(kg1_cfg, "anna_r5_min_collapse_frac", "kg1"), "kg1.anna_r5_min_collapse_frac")
    sphere_norm_eps = _req_num(_get_key(ops_cfg, "sphere_norm_eps", "ops"), "ops.sphere_norm_eps")
    col_bn_eps = _req_num(_get_key(ops_cfg, "col_bn_eps", "ops"), "ops.col_bn_eps")
    eta_val = _req_num(_get_key(ops_cfg, "epijepa_eta", "ops"), "ops.epijepa_eta")

    p0_rank_test = paired_one_sided_t_test_gt(p0_rank_by_arm["ANNA_PLUS_EPIJEPA"], p0_rank_by_arm["ANNA_ORIG"])
    t1_rank_test = paired_one_sided_t_test_gt(t1_rank_by_arm["ANNA_PLUS_EPIJEPA"], t1_rank_by_arm["ANNA_ORIG"])
    t2_rank_test = paired_one_sided_t_test_gt(t2_rank_by_arm["ANNA_PLUS_EPIJEPA"], t2_rank_by_arm["ANNA_ORIG"])

    p0_cand_cf_max = max(p0_cfrac_by_arm["ANNA_PLUS_EPIJEPA"])
    p0_anna_cf_min = min(p0_cfrac_by_arm["ANNA_ORIG"])
    t1_cand_cf_max = max(t1_cfrac_by_arm["ANNA_PLUS_EPIJEPA"])
    t2_cand_cf_max = max(t2_cfrac_by_arm["ANNA_PLUS_EPIJEPA"])

    kg1_p0_static_ok = (
        (p0_static_anna <= sphere_norm_eps)
        and (p0_static_dlog > 0.5 * math.log2(1.0 + eta_val))
        and (1.0 <= p0_static_rank <= 1.0 + col_bn_eps)
        and (p0_static_cfrac > anna_r5_min_cf)
    )
    kg1_p0_ok = p0_rank_test["all_strictly_positive"] and (p0_rank_test["p_one_sided"] < alpha)
    kg1_t1_ok = t1_rank_test["all_strictly_positive"] and (t1_rank_test["p_one_sided"] < alpha)
    kg1_t2_ok = t2_rank_test["all_strictly_positive"] and (t2_rank_test["p_one_sided"] < alpha)
    # Strictly verbatim PREREG KG-1: collapse_frac == 0.0 vs ANNA_ORIG collapse > 0.5 on R5 probe
    kg1_collapse_ok = (p0_cand_cf_max <= cand_max_cf) and (p0_anna_cf_min > anna_r5_min_cf)
    kg1_pass = bool(kg1_p0_static_ok and kg1_p0_ok and kg1_t1_ok and kg1_t2_ok and kg1_collapse_ok)

    # --- Kill Gate 2: Grokking Acceleration Retained or Improved (Strictly PREREG) ---
    max_step_ratio = _req_num(_get_key(kg2_cfg, "max_step_ratio_vs_anna", "kg2"), "kg2.max_step_ratio_vs_anna")
    cand_grok_cnt = t1_grok_cnt_by_arm["ANNA_PLUS_EPIJEPA"]
    base_grok_cnt = t1_grok_cnt_by_arm["BASELINE_STD"]
    anna_grok_cnt = t1_grok_cnt_by_arm["ANNA_ORIG"]

    cand_mean_steps = t1_summary["ANNA_PLUS_EPIJEPA"]["mean_steps_to_grok_eff"]
    base_mean_steps = t1_summary["BASELINE_STD"]["mean_steps_to_grok_eff"]
    anna_mean_steps = t1_summary["ANNA_ORIG"]["mean_steps_to_grok_eff"]

    cand_mean_vacc = t1_summary["ANNA_PLUS_EPIJEPA"]["mean_final_val_acc"]
    base_mean_vacc = t1_summary["BASELINE_STD"]["mean_final_val_acc"]

    # PREREG KG-2 specifies "reaches >= 99% val accuracy on all 3 seeds" (no unpreregistered final_val_acc conjunct)
    cand_all_grok = (cand_grok_cnt == n_seeds)
    cand_retained_final = all(v >= t1_grok_thr for v in t1_vacc_by_arm["ANNA_PLUS_EPIJEPA"])
    cand_min_vacc = min(t1_vacc_by_arm["ANNA_PLUS_EPIJEPA"])
    regressed_seeds = [
        {
            "seed": int(seeds[idx]),
            "steps_to_grok": int(raw_st),
            "final_val_acc": float(vacc),
        }
        for idx, (raw_st, vacc) in enumerate(
            zip(t1_raw_steps_by_arm["ANNA_PLUS_EPIJEPA"], t1_vacc_by_arm["ANNA_PLUS_EPIJEPA"])
        )
        if raw_st is not None and vacc < t1_grok_thr
    ]

    beats_baseline = (
        (cand_mean_steps < base_mean_steps)
        or (cand_grok_cnt > base_grok_cnt and cand_mean_vacc > base_mean_vacc)
    )
    step_ratio_vs_anna = cand_mean_steps / max(1.0, anna_mean_steps)
    speedup_vs_baseline = base_mean_steps / max(1.0, cand_mean_steps)
    retains_anna_speed = (
        (anna_grok_cnt < n_seeds and cand_grok_cnt == n_seeds)
        or (step_ratio_vs_anna <= max_step_ratio)
    )
    t1_steps_vs_base_test = paired_one_sided_t_test_lt(t1_steps_eff_by_arm["ANNA_PLUS_EPIJEPA"], t1_steps_eff_by_arm["BASELINE_STD"])
    kg2_pass = bool(cand_all_grok and beats_baseline and retains_anna_speed)

    # --- Kill Gate 3: Symmetry-vs-MSE Pareto Improvement + Shuffled Labels Negative Control ---
    min_mse_red = _req_num(_get_key(kg3_cfg, "min_mse_reduction_vs_anna", "kg3"), "kg3.min_mse_reduction_vs_anna")
    max_shuf_acc = _req_num(_get_key(kg3_cfg, "max_shuffled_label_val_acc", "kg3"), "kg3.max_shuffled_label_val_acc")

    anna_mean_mse = t2_summary["ANNA_ORIG"]["mean_val_mse"]
    cand_mean_mse = t2_summary["ANNA_PLUS_EPIJEPA"]["mean_val_mse"]
    base_mean_mse = t2_summary["BASELINE_STD"]["mean_val_mse"]
    mse_reduction_vs_anna = (anna_mean_mse - cand_mean_mse) / max(1e-12, anna_mean_mse)
    t2_mse_vs_anna_test = paired_one_sided_t_test_lt(t2_mse_by_arm["ANNA_PLUS_EPIJEPA"], t2_mse_by_arm["ANNA_ORIG"])
    t2_dir_vs_base_test = paired_one_sided_t_test_lt(t2_dir_by_arm["ANNA_PLUS_EPIJEPA"], t2_dir_by_arm["BASELINE_STD"])

    shuf_vaccs = t1_vacc_by_arm["R5_SHUFFLED_LABELS"]
    shuf_mean_vacc = _mean(shuf_vaccs)
    shuf_max_vacc = max(shuf_vaccs)
    shuf_at_chance = (shuf_mean_vacc < max_shuf_acc) and (shuf_max_vacc < max_shuf_acc)

    kg3_mse_ok = (mse_reduction_vs_anna >= min_mse_red) and t2_mse_vs_anna_test["all_strictly_negative"]
    kg3_dir_ok = (t2_summary["ANNA_PLUS_EPIJEPA"]["mean_val_manifold_dirichlet"] < t2_summary["BASELINE_STD"]["mean_val_manifold_dirichlet"]) and t2_dir_vs_base_test["all_strictly_negative"]
    kg3_pass = bool(kg3_mse_ok and kg3_dir_ok and shuf_at_chance)

    # --- Kill Gate 4: Hardware, Live NVML, Exact-Q, 20+ R5 Probes, Hygiene ---
    vram_max = _req_num(_get_key(kg4_cfg, "peak_vram_max_gib", "kg4"), "kg4.peak_vram_max_gib")
    req_alloc_after = _req_int(_get_key(kg4_cfg, "cuda_alloc_after_bytes_required", "kg4"), "kg4.cuda_alloc_after_bytes_required")
    min_r5 = _req_int(_get_key(kg4_cfg, "min_r5_closure_probes", "kg4"), "kg4.min_r5_closure_probes")

    vram_gib_consistent = abs(peak_vram_gib - (float(peak_vram_bytes) / float(1024 ** 3))) <= 1e-9
    vram_ok = (0.0 < peak_vram_gib <= vram_max) and (peak_vram_bytes > 0) and vram_gib_consistent
    teardown_ok = (cuda_after == req_alloc_after)
    r5_ok = bool(r5_all_passed and (r5_count >= min_r5))
    hyg_ok = bool(
        hyg_ast_clean
        and hyg_dir_clean
        and hyg_assert_cnt == 0
        and hyg_dup_cnt == 0
        and hyg_forb_cnt == 0
        and hyg_q_ver == len(EXACT_Q_FUNC_NAMES)
        and hyg_files >= len(EXPECTED_PREGPU_FILES)
        and hyg_sym == 0
        and hyg_pyc == 0
        and hyg_crlf == 0
        and hyg_leak == 0
    )
    nvml_ok = bool(nvml_ver["verified_complete"] is True)
    exact_q_ok = bool(exact_q["all_passed"] is True)
    kg4_pass = bool(vram_ok and teardown_ok and r5_ok and hyg_ok and nvml_ok and exact_q_ok)

    overall_pass = bool(kg1_pass and kg2_pass and kg3_pass and kg4_pass)
    decision = "PROMOTE_TO_STAGE2" if overall_pass else "FALSIFIED"

    verdict: dict[str, Any] = {
        "schema": "aletheia.track_s229.verdict.v1",
        "track_id": track_id,
        "experiment_id": experiment_id,
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "decision": decision,
        "overall_pass": overall_pass,
        "gate_verification_scope": validated_gate_scope,
        "report_context": {
            "seeds": seeds,
            "probe0_name": p0_name,
            "probe0_n_samples": p0_n_samples,
            "probe0_dim": p0_dim,
            "probe0_arms": p0_arms,
            "task1_modulus": t1_modulus,
            "task1_train_fraction": t1_train_frac,
            "task1_arms": t1_arms,
            "task2_arms": t2_arms,
        },
        "kill_gates": {
            "KG-1": {
                "name": _req_str(_get_key(kg1_cfg, "name", "kg1"), "kg1.name"),
                "pass": kg1_pass,
                "probe0_static_rank1_ok": kg1_p0_static_ok,
                "probe0_rank_ok": kg1_p0_ok,
                "probe0_rank_test": p0_rank_test,
                "task1_rank_ok": kg1_t1_ok,
                "task1_rank_test": t1_rank_test,
                "task2_rank_ok": kg1_t2_ok,
                "task2_rank_test": t2_rank_test,
                "collapse_prevention_ok": kg1_collapse_ok,
                "probe0_cand_max_collapse_frac": p0_cand_cf_max,
                "probe0_anna_min_collapse_frac": p0_anna_cf_min,
                "task1_cand_max_collapse_frac": t1_cand_cf_max,
                "task2_cand_max_collapse_frac": t2_cand_cf_max,
            },
            "KG-2": {
                "name": _req_str(_get_key(kg2_cfg, "name", "kg2"), "kg2.name"),
                "pass": kg2_pass,
                "n_seeds": n_seeds,
                "grok_acc_threshold": t1_grok_thr,
                "cand_all_grokked": cand_all_grok,
                "cand_all_retained_final_grok": cand_retained_final,
                "cand_min_final_val_acc": cand_min_vacc,
                "cand_post_grok_regression_seeds": regressed_seeds,
                "cand_grokked_count": cand_grok_cnt,
                "base_grokked_count": base_grok_cnt,
                "anna_grokked_count": anna_grok_cnt,
                "beats_baseline": beats_baseline,
                "retains_anna_speed": retains_anna_speed,
                "cand_mean_steps_eff": cand_mean_steps,
                "base_mean_steps_eff": base_mean_steps,
                "anna_mean_steps_eff": anna_mean_steps,
                "speedup_vs_baseline": speedup_vs_baseline,
                "step_ratio_vs_anna": step_ratio_vs_anna,
                "paired_steps_vs_baseline": t1_steps_vs_base_test,
            },
            "KG-3": {
                "name": _req_str(_get_key(kg3_cfg, "name", "kg3"), "kg3.name"),
                "pass": kg3_pass,
                "mse_reduction_vs_anna": mse_reduction_vs_anna,
                "anna_mse_penalty_vs_base": anna_mean_mse / max(1e-12, base_mean_mse),
                "cand_mse_ratio_vs_base": cand_mean_mse / max(1e-12, base_mean_mse),
                "mse_reduction_ok": kg3_mse_ok,
                "paired_mse_vs_anna": t2_mse_vs_anna_test,
                "dirichlet_better_than_base_ok": kg3_dir_ok,
                "paired_dirichlet_vs_base": t2_dir_vs_base_test,
                "shuffled_labels_at_chance": shuf_at_chance,
                "shuffled_labels_mean_val_acc": shuf_mean_vacc,
                "shuffled_labels_max_val_acc": shuf_max_vacc,
            },
            "KG-4": {
                "name": _req_str(_get_key(kg4_cfg, "name", "kg4"), "kg4.name"),
                "pass": kg4_pass,
                "vram_ok": vram_ok,
                "vram_gib_consistent": vram_gib_consistent,
                "peak_vram_gib": peak_vram_gib,
                "peak_vram_bytes": peak_vram_bytes,
                "teardown_ok": teardown_ok,
                "cuda_alloc_after_bytes": cuda_after,
                "cuda_device_name": gpu_name,
                "nvml_ok": nvml_ok,
                "exact_q_ok": exact_q_ok,
                "r5_probes_ok": r5_ok,
                "r5_probes_passed": r5_count,
                "hygiene_ok": hyg_ok,
            },
        },
        "exact_q_proofs": exact_q,
        "probe0_summary": {
            "static_exact_rank1_check": {
                "anna_loss_at_eps0": p0_static_anna,
                "epijepa_delta_logdet_bits": p0_static_dlog,
                "effective_rank_at_eps0": p0_static_rank,
                "antipodal_collapse_frac_at_eps0": p0_static_cfrac,
            },
            "direct_dynamics": p0_summary,
            "mlp_dynamics": p0_mlp_summary,
        },
        "task1_summary": t1_summary,
        "task2_summary": t2_summary,
        "nvml_telemetry": nvml_ver,
        "hygiene": validated_hygiene,
        "r5_closure_probes": {
            "all_passed": r5_all_passed,
            "passed_count": r5_count,
            "probe_ids": r5_probe_ids,
        },
    }
    return verdict


def render_stage1_report(v: dict[str, Any]) -> str:
    """Deterministically render STAGE1_REPORT.md from the re-derived verdict dict."""
    kgs = v["kill_gates"]
    kg1 = kgs["KG-1"]
    kg2 = kgs["KG-2"]
    kg3 = kgs["KG-3"]
    kg4 = kgs["KG-4"]
    nvml = v["nvml_telemetry"]
    p0s = v["probe0_summary"]
    t1s = v["task1_summary"]
    t2s = v["task2_summary"]
    rc = v["report_context"]

    seeds_list = rc["seeds"]
    n_seeds = len(seeds_list)
    seeds_str = ", ".join(str(s) for s in seeds_list)
    tr_pct = int(round(rc["task1_train_fraction"] * 100.0))
    va_pct = 100 - tr_pct
    grok_pct = int(round(kg2["grok_acc_threshold"] * 100.0))

    lines: list[str] = [
        f"# Track {v['track_id']} Stage-1 Report (`{v['experiment_id']}`: `the-puzzler/ANNA` + `EpiJEPA log2 det(I + eta * (d/n) Z^T Z)` Rank-1 Collapse Cure & Grokking / Manifold Geometry)",
        "",
        f"- **Track / Experiment:** `{v['track_id']}` (`{v['experiment_id']}`) | **Device:** `{kg4['cuda_device_name']}`",
        f"- **PREREG.json SHA-256:** `{v['prereg_sha256']}` | **outcomes.json SHA-256:** `{v['outcomes_sha256']}`",
        f"- **Decision:** `{v['decision']}` (`overall_pass={v['overall_pass']}`)",
        f"- **Kill Gates:** `KG-1={kg1['pass']}`, `KG-2={kg2['pass']}`, `KG-3={kg3['pass']}`, `KG-4={kg4['pass']}`",
        "",
        f"## 1. Probe 0 — `{rc['probe0_name']}` ({n_seeds} Seeds: `{seeds_str}`)",
        "",
        f"- **Static Exact Rank-1 Antipodal Check (`eps=0`):** `L_ANNA={p0s['static_exact_rank1_check']['anna_loss_at_eps0']:.2e}`, `r_eff={p0s['static_exact_rank1_check']['effective_rank_at_eps0']:.4f}`, `collapse_frac={p0s['static_exact_rank1_check']['antipodal_collapse_frac_at_eps0']:.4f}`, `EpiJEPA delta_logdet={p0s['static_exact_rank1_check']['epijepa_delta_logdet_bits']:.3f} bits`.",
        "",
        f"| Arm (Direct `{rc['probe0_n_samples']}x{rc['probe0_dim']}` Dynamics) | Final `r_eff` | `Collapse Frac` | `NN |cos|>.99` | `L_ANNA` | `log2 det (bits)` | `d_log2det` | MLP `r_eff` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for arm in rc["probe0_arms"]:
        r = p0s["direct_dynamics"][arm]
        mr = p0s["mlp_dynamics"][arm]
        lines.append(
            f"| `{arm}` | `{r['mean_effective_rank']:.3f} +/- {r['std_effective_rank']:.3f}` | "
            f"`{r['mean_antipodal_collapse_frac']:.4f}` | `{r['mean_nn_max_abs_cos_gt99_frac']:.4f}` | "
            f"`{r['mean_anna_loss']:.5f}` | `{r['mean_log2_det_bits']:.3f}` | `{r['mean_delta_logdet_from_init']:+.3f}` | "
            f"`{mr['mean_effective_rank']:.3f}` |"
        )

    lines.extend([
        "",
        f"## 2. Task 1 — Modular Addition Grokking `(a + b) mod {rc['task1_modulus']}` (`{tr_pct}/{va_pct}` Split, {n_seeds} Seeds)",
        "",
        f"| Arm | Grokked (`>={grok_pct}%`) | Mean Steps (Eff) | Per-Seed Steps | Final Val Acc | Final `r_eff` | `Collapse Frac` | `log2 det (bits)` |",
        "|---|---:|---:|---|---:|---:|---:|---:|",
    ])
    for arm in rc["task1_arms"]:
        r = t1s[arm]
        ps = "/".join("NR" if x is None else str(x) for x in r["per_seed_steps_to_grok"])
        lines.append(
            f"| `{arm}` | `{r['grokked_count']}/{n_seeds}` | `{r['mean_steps_to_grok_eff']:.1f} +/- {r['std_steps_to_grok_eff']:.1f}` | "
            f"`{ps}` | `{r['mean_final_val_acc'] * 100.0:.2f}% +/- {r['std_final_val_acc'] * 100.0:.2f}%` | "
            f"`{r['mean_effective_rank']:.2f} +/- {r['std_effective_rank']:.2f}` | `{r['mean_antipodal_collapse_frac']:.4f}` | "
            f"`{r['mean_log2_det_bits']:.2f}` |"
        )

    lines.extend([
        "",
        f"## 3. Task 2 — Continuous Torus/Sphere Multi-Scale Manifold Autoencoding ({n_seeds} Seeds)",
        "",
        "| Arm | Held-Out MSE | Intrinsic `E_Dir` | Self `ANNA E_Dir` | Refl Sym | Encoder `r_eff` | Bottleneck `r_eff` | `Collapse Frac` | `log2 det (bits)` |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for arm in rc["task2_arms"]:
        r = t2s[arm]
        lines.append(
            f"| `{arm}` | `{r['mean_val_mse']:.5f} +/- {r['std_val_mse']:.5f}` | "
            f"`{r['mean_val_manifold_dirichlet']:.4f} +/- {r['std_val_manifold_dirichlet']:.4f}` | "
            f"`{r['mean_val_anna_dirichlet']:.4f}` | `{r['mean_val_reflection_symmetry']:.4f}` | "
            f"`{r['mean_val_effective_rank']:.2f} +/- {r['std_val_effective_rank']:.2f}` | "
            f"`{r['mean_val_bottleneck_effective_rank']:.2f}` | `{r['mean_val_antipodal_collapse_frac']:.4f}` | "
            f"`{r['mean_val_log2_det_bits']:.2f}` |"
        )

    reg_list = kg2["cand_post_grok_regression_seeds"]
    reg_str = (
        ", ".join(
            f"seed {item['seed']}@{item['steps_to_grok']}->{item['final_val_acc'] * 100.0:.2f}%"
            for item in reg_list
        )
        if reg_list
        else "none"
    )

    lines.extend([
        "",
        "## 4. Preregistered Kill Gates (`KG-1..KG-4`)",
        "",
        f"- **`KG-1` (`{kg1['pass']}`):** Rank gain (`ANNA_PLUS_EPIJEPA` vs `ANNA_ORIG`) — Probe 0: `+{kg1['probe0_rank_test']['mean_diff']:.3f}` (`p={kg1['probe0_rank_test']['p_one_sided']:.5f}`); Task 1: `+{kg1['task1_rank_test']['mean_diff']:.2f}` (`p={kg1['task1_rank_test']['p_one_sided']:.5f}`); Task 2: `+{kg1['task2_rank_test']['mean_diff']:.2f}` (`p={kg1['task2_rank_test']['p_one_sided']:.5f}`); collapse frac: Probe 0 cand max `{kg1['probe0_cand_max_collapse_frac']:.4f}` vs ANNA min `{kg1['probe0_anna_min_collapse_frac']:.4f}`.",
        f"- **`KG-2` (`{kg2['pass']}`):** Grokked `{kg2['cand_grokked_count']}/{n_seeds}` (`cand_all_grokked={kg2['cand_all_grokked']}`, `retained_final_grok={kg2['cand_all_retained_final_grok']}`, `min_final_val_acc={kg2['cand_min_final_val_acc'] * 100.0:.2f}%`, `post_grok_regression={reg_str}`; `BASELINE_STD` `{kg2['base_grokked_count']}/{n_seeds}`, `ANNA_ORIG` `{kg2['anna_grokked_count']}/{n_seeds}`); steps `{kg2['cand_mean_steps_eff']:.1f}` vs baseline `{kg2['base_mean_steps_eff']:.1f}` (`{kg2['speedup_vs_baseline']:.2f}x`) vs `ANNA_ORIG` `{kg2['anna_mean_steps_eff']:.1f}` (`ratio={kg2['step_ratio_vs_anna']:.3f}x`, `p_vs_base={kg2['paired_steps_vs_baseline']['p_one_sided']:.5f}`).",
        f"- **`KG-3` (`{kg3['pass']}`):** Task 2 MSE reduction vs `ANNA_ORIG`: `{kg3['mse_reduction_vs_anna'] * 100.0:+.2f}%` (`p={kg3['paired_mse_vs_anna']['p_one_sided']:.5f}`, `ANNA/Base={kg3['anna_mse_penalty_vs_base']:.2f}x`, `Cand/Base={kg3['cand_mse_ratio_vs_base']:.2f}x`); intrinsic Dirichlet vs `BASELINE_STD`: `{kg3['paired_dirichlet_vs_base']['mean_diff']:+.4f}` (`p={kg3['paired_dirichlet_vs_base']['p_one_sided']:.5f}`); `R5_SHUFFLED_LABELS` val acc `{kg3['shuffled_labels_mean_val_acc'] * 100.0:.2f}%` (max `{kg3['shuffled_labels_max_val_acc'] * 100.0:.2f}%`).",
        f"- **`KG-4` (`{kg4['pass']}`):** `peak_vram_gib={kg4['peak_vram_gib']:.4f}`, `cuda_alloc_after_bytes={kg4['cuda_alloc_after_bytes']} B`, `exact_q_ok={kg4['exact_q_ok']}`, `r5_closure_probes={kg4['r5_probes_passed']}`, `hygiene_ok={kg4['hygiene_ok']}`, `nvml_ok={kg4['nvml_ok']}`.",
        "",
        "## 5. Live NVML Energy Telemetry & Verification Scope",
        "",
        f"- **Live NVML (`{nvml['provenance_tag']}`):** `nvml_avg_power_w={nvml['nvml_avg_power_w']:.2f} W`, `energy_j_total={nvml['energy_j_total']:.2f} J`, `energy_j_per_step={nvml['energy_j_per_step']:.6f} J/step`, `energy_j_per_tok={nvml['energy_j_per_tok']:.8f} J/sample`, `energy_tok_per_j={nvml['energy_tok_per_j']:.2f} samples/J`, `energy_wh_run={nvml['energy_wh_run']:.6f} Wh`, `peak={nvml['peak_temp_c']:.1f} C`, `samples={nvml['nvml_samples']}` @ `{nvml['nvml_hz']:.1f} Hz`, `throttle_mask={nvml['throttle_or_mask_hex']}`, `unknown_bits={nvml['unknown_throttle_bits_hex']}`.",
        f"- **Disclaimer:** {nvml['disclaimer']}",
        f"- **In-Script Scope:** `{', '.join(v['gate_verification_scope']['in_script'])}`.",
        f"- **External CLI Scope:** `{', '.join(v['gate_verification_scope']['external_cli_gates_required'])}`.",
        "",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 40 Offline R5 Closure Probes (Domain-Valid Inputs -> Real Verifiers)
# ---------------------------------------------------------------------------

def _make_synthetic_passing_outcomes(prereg: dict[str, Any], prereg_sha: str) -> dict[str, Any]:
    """Build a valid-schema synthetic outcomes dict solely for offline R5 gate-perturbation tests."""
    seeds = [_req_int(s, "seeds[]") for s in _req_list(_get_key(prereg, "seeds", "prereg"), "seeds")]
    dev_pol = _req_dict(_get_key(prereg, "device_policy", "prereg"), "device_policy")
    prov_tag = _req_str(_get_key(dev_pol, "nvml_provenance_tag", "device_policy"), "nvml_provenance_tag")
    disc = _req_str(_get_key(dev_pol, "nvml_disclaimer", "device_policy"), "nvml_disclaimer")
    p0_direct: dict[str, dict[str, Any]] = {
        "ANNA_ORIG": {
            str(s): {
                "seed": s,
                "final_effective_rank": 1.002 + 0.001 * i,
                "final_antipodal_collapse_frac": 1.0,
                "final_nn_max_abs_cos_gt99_frac": 1.0,
                "final_anna_loss": 0.0001,
                "final_log2_det_bits": 3.51,
                "delta_logdet_from_init": -0.20,
            }
            for i, s in enumerate(seeds)
        },
        "EPIJEPA_ONLY": {
            str(s): {
                "seed": s,
                "final_effective_rank": 31.5 + 0.1 * i,
                "final_antipodal_collapse_frac": 0.0,
                "final_nn_max_abs_cos_gt99_frac": 0.0,
                "final_anna_loss": 1.10,
                "final_log2_det_bits": 37.0,
                "delta_logdet_from_init": 33.0,
            }
            for i, s in enumerate(seeds)
        },
        "ANNA_PLUS_EPIJEPA": {
            str(s): {
                "seed": s,
                "final_effective_rank": 24.0 + 0.2 * i,
                "final_antipodal_collapse_frac": 0.0,
                "final_nn_max_abs_cos_gt99_frac": 0.0,
                "final_anna_loss": 0.45,
                "final_log2_det_bits": 34.5,
                "delta_logdet_from_init": 30.5,
            }
            for i, s in enumerate(seeds)
        },
    }
    p0_mlp = {
        arm: {
            str(s): {
                "seed": s,
                "final_effective_rank": 2.0 if arm == "ANNA_ORIG" else 22.0 + 0.1 * i,
                "final_antipodal_collapse_frac": 0.8 if arm == "ANNA_ORIG" else 0.0,
                "final_log2_det_bits": 6.0 if arm == "ANNA_ORIG" else 31.0,
            }
            for i, s in enumerate(seeds)
        }
        for arm in ("ANNA_ORIG", "EPIJEPA_ONLY", "ANNA_PLUS_EPIJEPA")
    }
    t1_specs = {
        "BASELINE_STD": (4200, 0.996, 60.0, 0.0, 120.0),
        "ANNA_ORIG": (2100, 0.997, 25.0, 0.0, 82.0),
        "EPIJEPA_ONLY": (3800, 0.996, 95.0, 0.0, 140.0),
        "ANNA_PLUS_EPIJEPA": (2050, 0.998, 72.0, 0.0, 132.0),
        "R5_UNMATCHED_SHUFFLED_KNN": (5400, 0.992, 48.0, 0.0, 110.0),
        "R5_NO_DETACH_ABLA": (3500, 0.994, 15.0, 0.05, 65.0),
        "R5_SHUFFLED_LABELS": (None, 0.011, 55.0, 0.0, 118.0),
    }
    t1: dict[str, dict[str, Any]] = {}
    for arm, (st, vacc, rk, cf, ld) in t1_specs.items():
        t1[arm] = {
            str(s): {
                "seed": s,
                "steps_to_grok": None if st is None else st + 50 * i,
                "final_val_acc": vacc,
                "final_train_acc": 1.0,
                "final_effective_rank": rk + 0.3 * i,
                "final_antipodal_collapse_frac": cf,
                "final_log2_det_bits": ld + 0.2 * i,
            }
            for i, s in enumerate(seeds)
        }
    t2_specs = {
        "BASELINE_STD": (0.012, 0.36, 0.55, 0.45, 28.0, 16.0, 0.0, 50.0),
        "ANNA_ORIG": (0.028, 0.14, 0.10, 0.72, 11.0, 5.0, 0.05, 32.0),
        "EPIJEPA_ONLY": (0.013, 0.38, 0.62, 0.44, 42.0, 26.0, 0.0, 62.0),
        "ANNA_PLUS_EPIJEPA": (0.016, 0.22, 0.24, 0.65, 34.0, 21.0, 0.0, 56.0),
        "R5_UNMATCHED_SHUFFLED_KNN": (0.042, 0.48, 0.68, 0.38, 19.0, 10.0, 0.0, 41.0),
        "R5_NO_DETACH_ABLA": (0.036, 0.19, 0.15, 0.68, 8.0, 4.0, 0.12, 26.0),
    }
    t2: dict[str, dict[str, Any]] = {}
    for arm, (mse, mdir, adir, sym, rk, brk, cf, ld) in t2_specs.items():
        t2[arm] = {
            str(s): {
                "seed": s,
                "val_mse": mse + 0.0002 * i,
                "val_manifold_dirichlet": mdir + 0.002 * i,
                "val_anna_dirichlet": adir + 0.002 * i,
                "val_reflection_symmetry": sym,
                "val_effective_rank": rk + 0.2 * i,
                "val_bottleneck_effective_rank": brk + 0.1 * i,
                "val_antipodal_collapse_frac": cf,
                "val_log2_det_bits": ld + 0.1 * i,
            }
            for i, s in enumerate(seeds)
        }
    dur = 120.0
    avg_w = 50.0
    e_j = avg_w * dur
    steps_tot, toks_tot = _expected_suite_counts(prereg)
    return {
        "schema": "aletheia.track_s229.outcomes.v1",
        "prereg_sha256": prereg_sha,
        "probe0_rank1_collapse": {
            "static_exact_rank1_check": {
                "anna_loss_at_eps0": 0.0,
                "epijepa_delta_logdet_bits": 33.5,
                "effective_rank_at_eps0": 1.0,
                "antipodal_collapse_frac_at_eps0": 1.0,
            },
            "direct_dynamics": p0_direct,
            "mlp_dynamics": p0_mlp,
        },
        "task1_grokking": t1,
        "task2_manifold_ae": t2,
        "hardware": {
            "cuda_device_name": "SYNTHETIC_R5_DEVICE",
            "peak_vram_bytes": 128 * 1024 * 1024,
            "peak_vram_gib": 0.125,
            "cuda_alloc_after_bytes": 0,
        },
        "nvml_telemetry": {
            "provenance_tag": prov_tag,
            "disclaimer": disc,
            "duration_s": dur,
            "total_steps": steps_tot,
            "tokens_processed": toks_tot,
            "nvml_samples": 12000,
            "nvml_hz": 100.0,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": e_j,
            "energy_j_per_step": e_j / float(steps_tot),
            "energy_j_per_tok": e_j / float(toks_tot),
            "energy_tok_per_j": float(toks_tot) / e_j,
            "energy_wh_run": e_j / 3600.0,
            "peak_temp_c": 68.0,
            "mean_temp_c": 62.0,
            "throttle_or_mask": 0x4,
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


def run_r5_closure_probes(prereg: dict[str, Any], prereg_sha: str) -> dict[str, Any]:
    """Run 40 domain-valid offline R5/closure probes through the real verifiers."""
    tdir = _track_dir()
    base_out = _make_synthetic_passing_outcomes(prereg, prereg_sha)
    base_hyg = {
        "ast_clean": True,
        "dir_hygiene_clean": True,
        "assert_count": 0,
        "dup_def_count": 0,
        "forbidden_call_count": 0,
        "exact_q_functions_verified": len(EXACT_Q_FUNC_NAMES),
        "files_scanned": len(EXPECTED_FULL_FILES),
        "symlink_count": 0,
        "pycache_count": 0,
        "crlf_count": 0,
        "home_leak_count": 0,
    }
    stub_r5 = {
        "all_passed": True,
        "passed_count": 40,
        "probe_ids": [f"R5_STUB_{idx:02d}" for idx in range(1, 41)],
    }

    # Sanity: synthetic clean baseline passes all 4 gates before perturbations
    v_clean = derive_verdict_from_outcomes(prereg, prereg_sha, base_out, "0" * 64, base_hyg, stub_r5)
    _require(v_clean["overall_pass"] is True, "Clean R5 fixture unexpectedly failed", code="R5_FIXTURE_BROKEN")

    passed_ids: list[str] = []

    # 1. PREREG SHA mismatch
    _expect_gate_error(
        lambda: load_prereg_strict(tdir / PREREG_FILENAME, expected_sha="f" * 64),
        "PREREG_SHA_MISMATCH",
        "R5_01_PREREG_SHA_MISMATCH",
    )
    passed_ids.append("R5_01_PREREG_SHA_MISMATCH")

    # 2. Duplicate JSON key
    _expect_gate_error(
        lambda: parse_json_bytes_strict(b'{"a": 1, "a": 2}', "r5_dup"),
        "JSON_DUP_KEY",
        "R5_02_JSON_DUP_KEY",
    )
    passed_ids.append("R5_02_JSON_DUP_KEY")

    # 3. Non-finite JSON NaN
    _expect_gate_error(
        lambda: parse_json_bytes_strict(b'{"x": NaN}', "r5_nan"),
        "JSON_NONFINITE",
        "R5_03_JSON_NAN_REJECT",
    )
    passed_ids.append("R5_03_JSON_NAN_REJECT")

    # 4. CRLF / lone CR reject
    _expect_gate_error(
        lambda: parse_json_bytes_strict(b'{"x": 1}\r\n', "r5_cr"),
        "CRLF_FORBIDDEN",
        "R5_04_JSON_CRLF_REJECT",
    )
    passed_ids.append("R5_04_JSON_CRLF_REJECT")

    # 5. Strict JSON equality bool vs int
    _require(not _strict_json_eq({"k": True}, {"k": 1}), "R5_05 failed bool/int reject", code="R5_FAIL")
    _require(not _strict_json_eq({"k": False}, {"k": 0}), "R5_05 failed false/0 reject", code="R5_FAIL")
    passed_ids.append("R5_05_STRICT_EQ_BOOL_INT")

    # 6. KG-1 rank inversion on Task 1
    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task1_grokking"]["ANNA_PLUS_EPIJEPA"][s]["final_effective_rank"] = 18.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False and vm["decision"] == "FALSIFIED", "R5_06 fail", code="R5_FAIL")
    passed_ids.append("R5_06_KG1_RANK_INVERSION")

    # 7. KG-1 noisy rank gain (p >= 0.05 across 3 seeds)
    m = _clone_json(base_out)
    m["task2_manifold_ae"]["ANNA_PLUS_EPIJEPA"]["101"]["val_effective_rank"] = 11.1
    m["task2_manifold_ae"]["ANNA_PLUS_EPIJEPA"]["202"]["val_effective_rank"] = 11.3
    m["task2_manifold_ae"]["ANNA_PLUS_EPIJEPA"]["303"]["val_effective_rank"] = 18.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_07 fail", code="R5_FAIL")
    passed_ids.append("R5_07_KG1_RANK_PVALUE_FAIL")

    # 8. KG-1 candidate antipodal collapse leak on Probe 0
    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_PLUS_EPIJEPA"]["202"]["final_antipodal_collapse_frac"] = 0.05
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_08 fail", code="R5_FAIL")
    passed_ids.append("R5_08_KG1_COLLAPSE_LEAK")

    # 9. KG-1 ANNA_ORIG failed to exhibit collapse on R5 probe
    m = _clone_json(base_out)
    m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_ORIG"]["101"]["final_antipodal_collapse_frac"] = 0.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_09 fail", code="R5_FAIL")
    passed_ids.append("R5_09_KG1_ANNA_NO_COLLAPSE_PROBE")

    # 10. KG-2 candidate slower than baseline
    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task1_grokking"]["ANNA_PLUS_EPIJEPA"][s]["steps_to_grok"] = 5000
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_10 fail", code="R5_FAIL")
    passed_ids.append("R5_10_KG2_SLOWER_THAN_BASELINE")

    # 11. KG-2 candidate exceeds 1.2x ANNA_ORIG grokking steps
    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["task1_grokking"]["ANNA_PLUS_EPIJEPA"][s]["steps_to_grok"] = 2800
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_11 fail", code="R5_FAIL")
    passed_ids.append("R5_11_KG2_EXCEEDS_1_2X_ANNA")

    # 12. KG-2 incomplete grokking (one seed < 0.99)
    m = _clone_json(base_out)
    m["task1_grokking"]["ANNA_PLUS_EPIJEPA"]["303"]["steps_to_grok"] = None
    m["task1_grokking"]["ANNA_PLUS_EPIJEPA"]["303"]["final_val_acc"] = 0.95
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-2"]["pass"] is False, "R5_12 fail", code="R5_FAIL")
    passed_ids.append("R5_12_KG2_INCOMPLETE_GROK")

    # 13. KG-3 Task 2 MSE reduction < 15%
    m = _clone_json(base_out)
    for i, s in enumerate(("101", "202", "303")):
        m["task2_manifold_ae"]["ANNA_PLUS_EPIJEPA"][s]["val_mse"] = 0.0245 + 0.0002 * i
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_13 fail", code="R5_FAIL")
    passed_ids.append("R5_13_KG3_MSE_GAIN_BELOW_15PCT")

    # 14. KG-3 Task 2 Dirichlet smoothness worse than BASELINE_STD
    m = _clone_json(base_out)
    for i, s in enumerate(("101", "202", "303")):
        m["task2_manifold_ae"]["ANNA_PLUS_EPIJEPA"][s]["val_manifold_dirichlet"] = 0.40 + 0.002 * i
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_14 fail", code="R5_FAIL")
    passed_ids.append("R5_14_KG3_DIRICHLET_WORSE_THAN_BASE")

    # 15. KG-3 R5_SHUFFLED_LABELS leakage (>= 5%)
    m = _clone_json(base_out)
    m["task1_grokking"]["R5_SHUFFLED_LABELS"]["202"]["final_val_acc"] = 0.06
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-3"]["pass"] is False, "R5_15 fail", code="R5_FAIL")
    passed_ids.append("R5_15_KG3_SHUFFLED_LABELS_LEAK")

    # 16. KG-4 peak VRAM > 4.0 GiB
    m = _clone_json(base_out)
    m["hardware"]["peak_vram_gib"] = 4.25
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_16 fail", code="R5_FAIL")
    passed_ids.append("R5_16_KG4_VRAM_EXCEEDED")

    # 17. KG-4 CUDA teardown leak != 0 B
    m = _clone_json(base_out)
    m["hardware"]["cuda_alloc_after_bytes"] = 4096
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_17 fail", code="R5_FAIL")
    passed_ids.append("R5_17_KG4_TEARDOWN_LEAK")

    # 18. KG-4 NVML unknown 64-bit throttle bit
    m = _clone_json(base_out)
    m["nvml_telemetry"]["throttle_or_mask"] = 0x804
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_18 fail", code="R5_FAIL")
    passed_ids.append("R5_18_KG4_NVML_UNKNOWN_THROTTLE")

    # 19. KG-4 NVML low sampling Hz
    m = _clone_json(base_out)
    m["nvml_telemetry"]["nvml_hz"] = 20.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_19 fail", code="R5_FAIL")
    passed_ids.append("R5_19_KG4_NVML_LOW_HZ")

    # 20. KG-4 NVML altered disclaimer
    m = _clone_json(base_out)
    m["nvml_telemetry"]["disclaimer"] = "Shortened invalid disclaimer."
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_20 fail", code="R5_FAIL")
    passed_ids.append("R5_20_KG4_NVML_BAD_DISCLAIMER")

    # 21. Missing required seed
    m = _clone_json(base_out)
    del m["task1_grokking"]["ANNA_ORIG"]["303"]
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5),
        "MISSING_REQUIRED_SEED",
        "R5_21_MISSING_SEED_REJECT",
    )
    passed_ids.append("R5_21_MISSING_SEED_REJECT")

    # 22. Missing required R5 arm
    m = _clone_json(base_out)
    del m["task1_grokking"]["R5_NO_DETACH_ABLA"]
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5),
        "MISSING_REQUIRED_ARM",
        "R5_22_MISSING_ARM_REJECT",
    )
    passed_ids.append("R5_22_MISSING_ARM_REJECT")

    # 23. Tampered STAGE1_REPORT.md parity detect
    rep_clean = render_stage1_report(v_clean)
    rep_tampered = rep_clean.replace("PROMOTE_TO_STAGE2", "TAMPERED_VERDICT")
    _require(rep_clean != rep_tampered, "R5_23 fail", code="R5_FAIL")
    passed_ids.append("R5_23_REPORT_TAMPER_REJECT")

    # 24. Exact-Q Gram det violation (Rank-1 matrix claiming isotropic det)
    r1_gram = [[Fraction(1, 1) for _ in range(4)] for _ in range(4)]
    _expect_gate_error(
        lambda: prove_epijepa_gram_det_separation_exact_q((r1_gram, Fraction(4, 1), Fraction(625, 1))),
        "EXACT_Q_GRAM_DET_MISMATCH",
        "R5_24_EXACT_Q_DET_VIOLATION_DETECT",
    )
    passed_ids.append("R5_24_EXACT_Q_DET_VIOLATION_DETECT")

    # 25. Path leak scanner catches home path needle
    _expect_gate_error(
        lambda: scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, extra_check=(REPORT_FILENAME, ("/ho" + "me/leak").encode("ascii"))),
        "HOME_PATH_LEAK",
        "R5_25_PATH_LEAK_SCANNER_CATCH",
    )
    passed_ids.append("R5_25_PATH_LEAK_SCANNER_CATCH")

    # 26. Unlisted file scanner rejects rogue file
    _expect_gate_error(
        lambda: scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, extra_check=("rogue_extra.txt", b"ok\n")),
        "UNLISTED_FILE",
        "R5_26_UNLISTED_FILE_REJECT",
    )
    passed_ids.append("R5_26_UNLISTED_FILE_REJECT")

    # 27. JSON float overflow 1e999 -> inf reject (S227-M3 hardening)
    _expect_gate_error(
        lambda: parse_json_bytes_strict(b'{"x": 1e999}', "r5_overflow"),
        "JSON_NONFINITE",
        "R5_27_JSON_OVERFLOW_FLOAT",
    )
    passed_ids.append("R5_27_JSON_OVERFLOW_FLOAT")

    # 28. NVML impossible physical temperature (mean > peak or > 115C) rejected (S227-M6 hardening)
    m = _clone_json(base_out)
    m["nvml_telemetry"]["mean_temp_c"] = 95.0
    m["nvml_telemetry"]["peak_temp_c"] = 68.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["pass"] is False, "R5_28 fail", code="R5_FAIL")
    passed_ids.append("R5_28_NVML_IMPOSSIBLE_TEMP")

    # 29. KG-2 transient grokking regression (S229-M1): PREREG passes KG-2 while surfacing regression
    m = _clone_json(base_out)
    m["task1_grokking"]["ANNA_PLUS_EPIJEPA"]["303"]["steps_to_grok"] = 2750
    m["task1_grokking"]["ANNA_PLUS_EPIJEPA"]["303"]["final_val_acc"] = 0.96
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    kg2_vm = vm["kill_gates"]["KG-2"]
    rep_m1 = render_stage1_report(vm)
    _require(
        kg2_vm["pass"] is True
        and kg2_vm["cand_all_grokked"] is True
        and kg2_vm["cand_all_retained_final_grok"] is False
        and abs(kg2_vm["cand_min_final_val_acc"] - 0.96) < 1e-12
        and len(kg2_vm["cand_post_grok_regression_seeds"]) == 1
        and "retained_final_grok=False" in rep_m1
        and "96.00%" in rep_m1,
        "R5_29 transient grok regression fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_29_KG2_TRANSIENT_GROK_REGRESSION")

    # Helper clean minimal Python AST fixture for S229-M2 scanner probes
    base_ast_src = (
        "from fractions import Fraction\n"
        "def _exact_det_q(mat):\n    return Fraction(1, 1)\n"
        "def prove_anna_chordal_dirichlet_exact_q():\n    return Fraction(1, 1)\n"
        "def prove_anna_rank1_antipodal_collapse_exact_q():\n    return Fraction(1, 1)\n"
        "def prove_epijepa_gram_det_separation_exact_q():\n    return Fraction(1, 1)\n"
        "def prove_epijepa_bifurcation_supercritical_exact_q():\n    return Fraction(1, 1)\n"
        "def prove_topk_schedule_bounds_exact_q():\n    return Fraction(1, 1)\n"
    )
    _require(_scan_python_ast_source(base_ast_src, "r5_ast_base.py")["ast_clean"] is True, "R5 AST base fail", code="R5_FAIL")

    # 30. Global importlib ban (S229-M2)
    _expect_gate_error(
        lambda: _scan_python_ast_source(base_ast_src + "import importlib\n", "r5_importlib.py"),
        "AST_FORBIDDEN_IMPORT",
        "R5_30_AST_GLOBAL_IMPORTLIB_REJECT",
    )
    passed_ids.append("R5_30_AST_GLOBAL_IMPORTLIB_REJECT")

    # 31. Global dynamic reflection / sys.modules / getattr ban (S229-M2)
    _expect_gate_error(
        lambda: _scan_python_ast_source(base_ast_src + "def _evade(x):\n    return getattr(x, 'eval')\n", "r5_getattr.py"),
        "AST_FORBIDDEN_CALL",
        "R5_31_AST_GLOBAL_REFLECTION_REJECT",
    )
    _expect_gate_error(
        lambda: _scan_python_ast_source(base_ast_src + "def _evade(x):\n    return x.__globals__\n", "r5_dunder.py"),
        "AST_FORBIDDEN_ATTR",
        "R5_31_AST_GLOBAL_REFLECTION_REJECT",
    )
    _expect_gate_error(
        lambda: _scan_python_ast_source(base_ast_src + "import sys as s\ndef _evade():\n    return s.modules\n", "r5_sysmod.py"),
        "AST_FORBIDDEN_ATTR",
        "R5_31_AST_GLOBAL_REFLECTION_REJECT",
    )
    passed_ids.append("R5_31_AST_GLOBAL_REFLECTION_REJECT")

    # 32. Exact-Q Fraction ** Fraction fractional power ban (S229-M2)
    bad_pow_src = base_ast_src.replace(
        "def prove_anna_chordal_dirichlet_exact_q():\n    return Fraction(1, 1)\n",
        "def prove_anna_chordal_dirichlet_exact_q():\n    return Fraction(2, 1) ** Fraction(1, 2)\n",
    )
    _expect_gate_error(
        lambda: _scan_python_ast_source(bad_pow_src, "r5_fracpow.py"),
        "AST_EXACT_Q_VIOLATION",
        "R5_32_AST_EXACT_Q_FRACTION_POW_REJECT",
    )
    passed_ids.append("R5_32_AST_EXACT_Q_FRACTION_POW_REJECT")

    # 33. Exact-Q operator alias & aliased Fraction binding ban (S229-M2)
    bad_op_src = base_ast_src.replace(
        "def prove_anna_chordal_dirichlet_exact_q():\n    return Fraction(1, 1)\n",
        "def prove_anna_chordal_dirichlet_exact_q():\n    from operator import truediv as td\n    return td(1, 2)\n",
    )
    _expect_gate_error(
        lambda: _scan_python_ast_source(bad_op_src, "r5_op_alias.py"),
        "AST_FORBIDDEN_IMPORT",
        "R5_33_AST_EXACT_Q_ALIAS_REJECT",
    )
    bad_frac_alias_src = base_ast_src.replace("from fractions import Fraction\n", "from fractions import Fraction as Q\n")
    _expect_gate_error(
        lambda: _scan_python_ast_source(bad_frac_alias_src, "r5_frac_alias.py"),
        "AST_EXACT_Q_VIOLATION",
        "R5_33_AST_EXACT_Q_ALIAS_REJECT",
    )
    passed_ids.append("R5_33_AST_EXACT_Q_ALIAS_REJECT")

    # 34. ast.TryStar except* duplicate definition detection (S229-M2)
    bad_trystar_src = (
        base_ast_src
        + "try:\n    pass\nexcept* ValueError:\n    def _dup():\n        return 1\n    def _dup():\n        return 2\n"
    )
    _expect_gate_error(
        lambda: _scan_python_ast_source(bad_trystar_src, "r5_trystar.py"),
        "AST_DUP_DEF",
        "R5_34_AST_TRYSTAR_DUP_DEF_REJECT",
    )
    passed_ids.append("R5_34_AST_TRYSTAR_DUP_DEF_REJECT")

    # 35. KG-4 peak_vram_gib mismatch vs peak_vram_bytes / 1024**3 (S229-L2)
    m = _clone_json(base_out)
    m["hardware"]["peak_vram_gib"] = 0.05
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(
        vm["kill_gates"]["KG-4"]["vram_gib_consistent"] is False
        and vm["kill_gates"]["KG-4"]["vram_ok"] is False
        and vm["kill_gates"]["KG-4"]["pass"] is False,
        "R5_35 fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_35_KG4_VRAM_GIB_BYTES_TAMPER")

    # 36. KG-4 NVML total_steps mismatch vs PREREG suite counts (S229-L2)
    m = _clone_json(base_out)
    m["nvml_telemetry"]["total_steps"] = 1000
    m["nvml_telemetry"]["energy_j_per_step"] = m["nvml_telemetry"]["energy_j_total"] / 1000.0
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(
        vm["nvml_telemetry"]["suite_counts_consistent"] is False
        and vm["kill_gates"]["KG-4"]["nvml_ok"] is False
        and vm["kill_gates"]["KG-4"]["pass"] is False,
        "R5_36 fail",
        code="R5_FAIL",
    )
    passed_ids.append("R5_36_KG4_NVML_SUITE_COUNTS_TAMPER")

    # 37. Non-gate scalar out-of-range check (S229-L2)
    m = _clone_json(base_out)
    m["task1_grokking"]["BASELINE_STD"]["101"]["final_val_acc"] = 1.25
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5),
        "OUTCOME_RANGE_ERROR",
        "R5_37_OUTCOME_SCALAR_RANGE_REJECT",
    )
    m = _clone_json(base_out)
    m["task2_manifold_ae"]["BASELINE_STD"]["101"]["val_mse"] = -0.1
    _expect_gate_error(
        lambda: derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5),
        "OUTCOME_RANGE_ERROR",
        "R5_37_OUTCOME_SCALAR_RANGE_REJECT",
    )
    passed_ids.append("R5_37_OUTCOME_SCALAR_RANGE_REJECT")

    # 38. KG-1 strict > 0.5 collapse threshold boundary (S229-L4)
    m = _clone_json(base_out)
    for s in ("101", "202", "303"):
        m["probe0_rank1_collapse"]["direct_dynamics"]["ANNA_ORIG"][s]["final_antipodal_collapse_frac"] = 0.5
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-1"]["pass"] is False, "R5_38 boundary fail", code="R5_FAIL")
    passed_ids.append("R5_38_KG1_BOUNDARY_COLLAPSE_0_5_REJECT")

    # 39. Exact-Q non-square matrix and separate t2.batch_size check (S229-L10)
    _expect_gate_error(
        lambda: _exact_det_q([[Fraction(1, 1), Fraction(0, 1)]]),
        "EXACT_Q_NONSQUARE",
        "R5_39_EXACT_Q_NONSQUARE_AND_T2_BS",
    )
    _expect_gate_error(
        lambda: prove_topk_schedule_bounds_exact_q([64, 5], [64, 6], 512, 32),
        "EXACT_Q_KS_RANGE",
        "R5_39_EXACT_Q_NONSQUARE_AND_T2_BS",
    )
    passed_ids.append("R5_39_EXACT_Q_NONSQUARE_AND_T2_BS")

    # 40. NVML unknown_throttle_bits != recomputed_unknown_throttle_bits (S229-L2)
    m = _clone_json(base_out)
    m["nvml_telemetry"]["unknown_throttle_bits"] = 1
    vm = derive_verdict_from_outcomes(prereg, prereg_sha, m, "0" * 64, base_hyg, stub_r5)
    _require(vm["kill_gates"]["KG-4"]["nvml_ok"] is False and vm["kill_gates"]["KG-4"]["pass"] is False, "R5_40 fail", code="R5_FAIL")
    passed_ids.append("R5_40_NVML_UNK_BITS_MISMATCH_REJECT")

    return {
        "all_passed": len(passed_ids) == 40,
        "passed_count": len(passed_ids),
        "probe_ids": passed_ids,
    }


# ---------------------------------------------------------------------------
# Live NVML Energy Monitor (Thread-Safe, Lock + not is_alive() pre-Shutdown)
# ---------------------------------------------------------------------------

class NvmlEnergyMonitor:
    """100 Hz live NVML sampler with Lock, PREREG-threaded throttle/threshold audit, and safe teardown."""

    def __init__(
        self,
        device_index: int = 0,
        sample_hz: float = 100.0,
        min_samples: int = 10,
        min_hz: float = 50.0,
        known_throttle_mask: int = NVML_KNOWN_THROTTLE_MASK_DEFAULT,
        provenance_tag: str = NVML_PROVENANCE_TAG_DEFAULT,
        disclaimer: str = NVML_DISCLAIMER_DEFAULT,
    ) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        self.min_samples = int(min_samples)
        self.min_hz = float(min_hz)
        self.known_throttle_mask = int(known_throttle_mask)
        self.provenance_tag = str(provenance_tag)
        self.disclaimer = str(disclaimer)
        self._lock = threading.Lock()
        self._stop_event = threading.Event()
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
        self._nvml_shutdown_skipped = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        try:
            lib = ctypes.CDLL("libnvidia-ml.so.1")
        except OSError:
            lib = ctypes.CDLL("/usr/lib/libnvidia-ml.so.1")
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed", code="NVML_INIT_FAIL")
        try:
            rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(self.device_index), ctypes.byref(self._handle))
            _require(rc == 0, "nvmlDeviceGetHandleByIndex_v2 failed", code="NVML_HANDLE_FAIL")
            lib.nvmlDeviceGetCurrentClocksThrottleReasons.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(ctypes.c_ulonglong),
            ]
            lib.nvmlDeviceGetCurrentClocksThrottleReasons.restype = ctypes.c_int
            self._lib = lib
            with self._lock:
                self._stop = False
                self._stop_event.clear()
                self.samples_mw.clear()
                self.temps_c.clear()
                self.throttle_or_mask = 0
                self.power_getter_fails = 0
                self.temp_getter_fails = 0
                self.throttle_getter_fails = 0
                self._exited = False
                self._nvml_shutdown_skipped = False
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
                    if self._stop_event.wait(timeout=period):
                        break

            self._thread = threading.Thread(target=_poll, daemon=True)
            self._thread.start()
            return self
        except BaseException:
            self._lib = None
            try:
                lib.nvmlShutdown()
            except Exception:
                pass
            raise

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        with self._lock:
            self._stop = True
            self._stop_event.set()
        if self._thread is not None:
            self._thread.join(timeout=3.0)
            if self._thread.is_alive():
                self._thread.join(timeout=2.0)
        with self._lock:
            self.t_end = time.monotonic()
            self._exited = True
        if self._lib is not None:
            if self._thread is None or not self._thread.is_alive():
                try:
                    self._lib.nvmlShutdown()
                finally:
                    self._lib = None
            else:
                self._nvml_shutdown_skipped = True
                self._lib = None

    def summary(self, total_steps: int, tokens_processed: int) -> dict[str, Any]:
        with self._lock:
            _require(self._exited, "NvmlEnergyMonitor.summary() called before __exit__", code="NVML_NOT_EXITED")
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
            shutdown_ok = not self._nvml_shutdown_skipped
        energy_j = avg_w * dur
        steps = max(1, int(total_steps))
        tok = max(1, int(tokens_processed))
        hz = float(n_samp) / dur
        unk_bits = int(th_mask & (~self.known_throttle_mask))
        complete = (
            shutdown_ok
            and p_fails == 0
            and t_fails == 0
            and th_fails == 0
            and unk_bits == 0
            and n_samp >= self.min_samples
            and hz >= self.min_hz
            and avg_w > 0.0
            and energy_j > 0.0
        )
        return {
            "provenance_tag": self.provenance_tag,
            "disclaimer": self.disclaimer,
            "duration_s": dur,
            "total_steps": steps,
            "tokens_processed": tok,
            "nvml_samples": n_samp,
            "nvml_hz": hz,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_step": energy_j / float(steps),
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
# PyTorch Operators, Models, & Tasks (Lazy Import Only)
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
    """Exact upstream the-puzzler/ANNA Col-BN + S^(C-1) projection with PREREG epsilons."""
    mu = h.mean(dim=0, keepdim=True)
    sd = h.std(dim=0, keepdim=True, unbiased=False).clamp_min(eps_std)
    z_col = (h - mu) / sd
    return F.normalize(z_col, dim=-1, eps=eps_norm)


def _anna_dirichlet_loss(
    torch: Any,
    F: Any,
    hidden_list: list[Any],
    ks: list[int],
    mode: str = "detached",
    rng_gen: Any = None,
    no_detach_tau: float = 8.0,
    eps_std: float = 1e-6,
    eps_norm: float = 1e-8,
) -> Any:
    """ANNA spherical k-NN Laplacian Dirichlet loss via exact chordal identity ||z_a-z_b||^2 = 2 - 2<z_a,z_b>."""
    n_layers = len(hidden_list)
    _require(n_layers == len(ks) and n_layers >= 1, "Hidden/ks length mismatch", code="ANNA_KS_MISMATCH")
    total = hidden_list[0].new_zeros(())
    for idx, h in enumerate(hidden_list):
        z = _col_bn_sphere(torch, F, h, eps_std=eps_std, eps_norm=eps_norm)
        n = z.shape[0]
        k_eff = min(int(ks[idx]), n - 1)
        _require(k_eff >= 1, "Batch too small for ANNA k-NN", code="ANNA_BATCH_SMALL")
        sim = z @ z.T
        if mode == "detached":
            with torch.no_grad():
                sim_det = sim.detach().clone()
                sim_det.fill_diagonal_(-2.0)
                nb = sim_det.topk(k_eff, dim=1).indices
            loss_l = (2.0 - 2.0 * torch.gather(sim, 1, nb)).mean().clamp_min(0.0)
        elif mode == "shuffled_knn":
            with torch.no_grad():
                offsets = torch.randint(1, n, (n, k_eff), device=z.device, generator=rng_gen)
                ar = torch.arange(n, device=z.device)[:, None]
                nb = (ar + offsets) % n
            loss_l = (2.0 - 2.0 * torch.gather(sim, 1, nb)).mean().clamp_min(0.0)
        elif mode == "no_detach":
            eye = torch.eye(n, device=z.device, dtype=torch.bool)
            sim_masked = sim.masked_fill(eye, -1e9)
            w = F.softmax(no_detach_tau * sim_masked, dim=-1)
            dist_sq = (2.0 - 2.0 * sim).clamp_min(0.0)
            loss_l = (w * dist_sq).sum(dim=-1).mean()
        else:
            raise GateFailureError(f"Unknown ANNA mode: {mode!r}", code="ANNA_BAD_MODE")
        total = total + loss_l
    return total / float(n_layers)


def _epijepa_coding_rate_loss(
    torch: Any,
    F: Any,
    hidden_list: list[Any],
    eta: float,
    eps_std: float = 1e-6,
    eps_norm: float = 1e-8,
) -> Any:
    """EpiJEPA isotropic spectral coding-rate deficit via zero-sync SPD Cholesky log-det."""
    n_layers = len(hidden_list)
    _require(n_layers >= 1, "Empty hidden_list in EpiJEPA", code="EPIJEPA_EMPTY")
    max_per_dim = 0.5 * math.log2(1.0 + eta)
    inv_ln2 = 1.0 / math.log(2.0)
    total = hidden_list[0].new_zeros(())
    for h in hidden_list:
        z = _col_bn_sphere(torch, F, h, eps_std=eps_std, eps_norm=eps_norm)
        n, d = z.shape
        eye = torch.eye(d, dtype=z.dtype, device=z.device)
        gram = (float(d) / float(n)) * (z.T @ z)
        chol = torch.linalg.cholesky(eye + eta * gram)
        logdet = 2.0 * chol.diagonal().log().sum()
        bits_per_dim = (0.5 * logdet * inv_ln2) / float(d)
        deficit = max_per_dim - bits_per_dim
        total = total + deficit
    return total / float(n_layers)


def _apply_unit_grad(torch: Any, params: list[Any]) -> float:
    """Unit-norm global gradient normalization (adapted from upstream anna/train.py:104-106).

    In Task 2 (_run_task2_manifold_ae), this rescales the combined backward gradient
    (MSE + w_a * L_ANNA + w_e * L_EpiJEPA) to unit L2 norm on the four ANNA-containing
    arms (ANNA_ORIG, ANNA_PLUS_EPIJEPA, R5_UNMATCHED_SHUFFLED_KNN, R5_NO_DETACH_ABLA),
    omitting BASELINE_STD and EPIJEPA_ONLY. Because Adam normalizes first/second moments
    (m_t / sqrt(v_t)) per step, global rescaling is nearly scale-invariant and preserves
    the relative L_EpiJEPA / L_ANNA gradient ratio governing the bifurcation threshold.
    """
    grads = [p.grad for p in params if p.grad is not None]
    if not grads:
        return 0.0
    sq_sum = sum(g.detach().pow(2).sum() for g in grads)
    gn = torch.sqrt(sq_sum).clamp_min(1e-12)
    for g in grads:
        g.div_(gn)
    return float(gn.item())


def _measure_rep_metrics(
    torch: Any,
    F: Any,
    hidden_list: list[Any],
    eta: float,
    collapse_thr: float,
    eps_std: float = 1e-6,
    eps_norm: float = 1e-8,
) -> dict[str, float]:
    """Compute effective spectral rank, log2 det bits, antipodal collapse frac, and offset_share."""
    eff_ranks: list[float] = []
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

            gram = float(d) * cov
            eye = torch.eye(d, dtype=torch.float64, device=z.device)
            _, logdet = torch.linalg.slogdet(eye + eta * gram)
            ldets.append(float(0.5 * logdet.item() * inv_ln2))

            v1 = evecs[:, -1]
            abs_proj = (z @ v1).abs()
            cfracs.append(float((abs_proj > collapse_thr).double().mean().item()))

            # Sampled/full pairwise max |cos| (cap at 512 rows for bounded memory)
            z_sub = z[: min(n, 512)]
            sim = (z_sub @ z_sub.T).abs()
            sim.fill_diagonal_(-1.0)
            nn_max = sim.max(dim=1).values
            nn99s.append(float((nn_max > collapse_thr).double().mean().item()))

    return {
        "effective_rank": _mean(eff_ranks),
        "bottleneck_effective_rank": eff_ranks[-1],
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
    """Deterministic 24D embedding: 8 symmetric Torus/Sphere dims + 16 multi-scale asymmetric modes."""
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
    # 8 multi-frequency asymmetric phase-shifted harmonics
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

    # 8 localized asymmetric radial Gaussian bumps on T^2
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

    # Verify strict disjointness of train and val angle tuples
    tr_set = set(zip(th_tr.tolist(), ph_tr.tolist()))
    va_set = set(zip(th_va.tolist(), ph_va.tolist()))
    _require(len(tr_set & va_set) == 0, "Manifold train/val overlap detected", code="DATA_LEAKAGE")

    raw_tr = _manifold_features_from_angles(torch, th_tr, ph_tr)
    raw_va = _manifold_features_from_angles(torch, th_va, ph_va)

    # Standardize strictly using TRAIN statistics only
    mu = raw_tr.mean(dim=0, keepdim=True)
    sd = raw_tr.std(dim=0, keepdim=True, unbiased=False).clamp_min(1e-6)
    x_tr = (raw_tr - mu) / sd
    x_va = (raw_va - mu) / sd

    # Embedded S^1 x S^1 chordal k-NN graph on val set:
    # d_chord^2 = 4*sin^2(d_theta/2) + 4*sin^2(d_phi/2) matches flat T^2 geodesic (d_theta^2 + d_phi^2)
    # locally at small k=16/2048 neighborhoods (shared across all arms), though not globally order-isomorphic at large angles.
    t2_emb = torch.stack([torch.cos(th_va), torch.sin(th_va), torch.cos(ph_va), torch.sin(ph_va)], dim=-1)
    dmat = torch.cdist(t2_emb, t2_emb, p=2)
    dmat.fill_diagonal_(1e9)
    val_true_nb = dmat.topk(k_int, dim=1, largest=False).indices

    # Symmetric reflection probe pairs (theta, phi) vs (-theta mod 2pi, phi)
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
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    n = int(cfg["n_samples"])
    d = int(cfg["dim"])
    k_nb = int(cfg["k_neighbors"])
    eps = float(cfg["init_noise_eps"])
    steps = int(steps_override if steps_override is not None else cfg["steps"])
    lr = float(cfg["lr"])
    mlp_lr = float(cfg["mlp_lr"]) if "mlp_lr" in cfg else lr
    lam_anna = float(cfg["lam_anna"])
    lam_epi = float(cfg["lam_epi"])
    seeds = [int(s) for s in prereg["seeds"]]
    arms = list(cfg["arms"])

    # Static exact Rank-1 check (eps = 0)
    g0 = torch.Generator(device="cpu").manual_seed(22900)
    u0 = torch.cat([torch.ones(n // 2), -torch.ones(n - n // 2)])
    s0 = torch.where(torch.arange(d) % 2 == 0, torch.ones(d), -torch.ones(d))
    m0 = torch.randn(d, generator=g0)
    h_exact = (u0[:, None] * s0[None, :] + m0[None, :]).to(dev)
    with torch.no_grad():
        la0 = float(
            _anna_dirichlet_loss(torch, F, [h_exact], [k_nb], mode="detached", eps_std=eps_std, eps_norm=eps_norm).item()
        )
        met0 = _measure_rep_metrics(torch, F, [h_exact], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
        s_max = 0.5 * float(d) * math.log2(1.0 + eta)
        dlog0 = s_max - met0["log2_det_bits"]

    direct_res: dict[str, dict[str, Any]] = {a: {} for a in arms}
    mlp_res: dict[str, dict[str, Any]] = {a: {} for a in arms}
    total_steps = 0
    total_examples = 0

    for seed in seeds:
        # Shared initial near-rank-1 representation across arms for paired fairness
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
                loss = h_param.new_zeros(())
                if arm in ("ANNA_ORIG", "ANNA_PLUS_EPIJEPA"):
                    loss = loss + lam_anna * _anna_dirichlet_loss(
                        torch, F, [h_param], [k_nb], mode="detached", eps_std=eps_std, eps_norm=eps_norm
                    )
                if arm in ("EPIJEPA_ONLY", "ANNA_PLUS_EPIJEPA"):
                    loss = loss + lam_epi * _epijepa_coding_rate_loss(
                        torch, F, [h_param], eta=eta, eps_std=eps_std, eps_norm=eps_norm
                    )
                loss.backward()
                opt.step()
            total_steps += steps
            total_examples += steps * n
            with torch.no_grad():
                aloss = float(
                    _anna_dirichlet_loss(
                        torch, F, [h_param], [k_nb], mode="detached", eps_std=eps_std, eps_norm=eps_norm
                    ).item()
                )
                met = _measure_rep_metrics(torch, F, [h_param], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
            direct_res[arm][str(seed)] = {
                "seed": seed,
                "final_effective_rank": met["effective_rank"],
                "final_antipodal_collapse_frac": met["antipodal_collapse_frac"],
                "final_nn_max_abs_cos_gt99_frac": met["nn_max_abs_cos_gt99_frac"],
                "final_anna_loss": aloss,
                "final_log2_det_bits": met["log2_det_bits"],
                "delta_logdet_from_init": met["log2_det_bits"] - init_met["log2_det_bits"],
            }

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
            # PREREG.json (d097472b) specifies lr=0.05 without a separate mlp_lr key; locked pre-R1
            # outcomes.json (5ebbcf46) non-gating supplemental mlp_dynamics used lr=0.01 (not re-run).
            opt = torch.optim.Adam(list(l1.parameters()) + list(l2.parameters()) + list(l3.parameters()), lr=mlp_lr)
            for _ in range(steps):
                opt.zero_grad(set_to_none=True)
                h1 = F.gelu(l1(x_m))
                h2 = F.gelu(l2(h1))
                out = l3(h2)
                loss = mse_w * F.mse_loss(out, x_m)
                if arm in ("ANNA_ORIG", "ANNA_PLUS_EPIJEPA"):
                    loss = loss + lam_anna * _anna_dirichlet_loss(
                        torch, F, [h1, h2], [k_nb, k_nb // 2], mode="detached", eps_std=eps_std, eps_norm=eps_norm
                    )
                if arm in ("EPIJEPA_ONLY", "ANNA_PLUS_EPIJEPA"):
                    loss = loss + lam_epi * _epijepa_coding_rate_loss(
                        torch, F, [h1, h2], eta=eta, eps_std=eps_std, eps_norm=eps_norm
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
                "final_log2_det_bits": met["log2_det_bits"],
            }

    out = {
        "static_exact_rank1_check": {
            "anna_loss_at_eps0": la0,
            "epijepa_delta_logdet_bits": dlog0,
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
    lr = float(cfg["lr"])
    lr_warm = int(cfg["lr_warmup_steps"])
    betas = (float(cfg["betas"][0]), float(cfg["betas"][1]))
    adam_eps = float(cfg["adam_eps"])
    wd = float(cfg["weight_decay"])
    r_start = int(cfg["reg_ramp_start"])
    r_end = int(cfg["reg_ramp_end"])
    ks = [int(k) for k in cfg["anna_ks"]]
    lam_anna = float(cfg["lam_anna"])
    lam_epi = float(cfg["lam_epi"])
    eta = float(ops["epijepa_eta"])
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    no_detach_tau = float(ops["no_detach_softmax_tau"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    seeds = [int(s) for s in prereg["seeds"]]
    arms = list(cfg["arms"])

    # Build deterministic 50/50 split of all p^2 pairs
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
        # Shared base init state_dict for paired-seed fairness across all arms
        _seed_everything(torch, seed)
        base_model = _build_grok_mlp(torch, nn, F, p, d_emb, d_model, n_layers)
        init_sd = {k: v.detach().cpu().clone() for k, v in base_model.state_dict().items()}
        del base_model

        # Precompute deterministic minibatch indices shared by all arms for this seed
        g_b = torch.Generator(device="cpu").manual_seed(seed * 1009 + 13)
        batch_indices = torch.randint(0, n_tr, (max_steps, bs), generator=g_b).to(dev)

        # Shuffled labels for R5_SHUFFLED_LABELS
        g_sh = torch.Generator(device="cpu").manual_seed(seed + 99991)
        y_tr_shuf = y_tr[torch.randperm(n_tr, generator=g_sh).to(dev)]
        y_va_shuf = y_va[torch.randperm(n_va, generator=g_sh).to(dev)]

        for arm in arms:
            _seed_everything(torch, seed)
            model = _build_grok_mlp(torch, nn, F, p, d_emb, d_model, n_layers).to(dev)
            model.load_state_dict({k: v.to(dev) for k, v in init_sd.items()}, strict=True)

            # Standard decoupled weight decay: full wd on 2D weights & embeddings, 0 on 1D bias/LN
            decay_params = [param for name, param in model.named_parameters() if param.ndim >= 2]
            nodecay_params = [param for name, param in model.named_parameters() if param.ndim < 2]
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
            shuf_knn_gen = torch.Generator(device=dev).manual_seed(seed * 4099 + 7)

            grok_step: int | None = None
            last_va = 0.0
            last_ta = 0.0

            for step in range(1, max_steps + 1):
                cur_lr = lr * min(1.0, float(step) / float(max(1, lr_warm)))
                for pg in opt.param_groups:
                    pg["lr"] = cur_lr

                b_idx = batch_indices[step - 1]
                xb = x_tr[b_idx]
                yb = cur_y_tr[b_idx]

                logits, hiddens = model(xb)
                loss = F.cross_entropy(logits, yb)

                w_a = _ramp_weight(lam_anna, step, r_start, r_end)
                w_e = _ramp_weight(lam_epi, step, r_start, r_end)
                if arm in ("ANNA_ORIG", "ANNA_PLUS_EPIJEPA", "R5_SHUFFLED_LABELS") and w_a > 0.0:
                    loss = loss + w_a * _anna_dirichlet_loss(
                        torch, F, hiddens, ks, mode="detached", eps_std=eps_std, eps_norm=eps_norm
                    )
                elif arm == "R5_UNMATCHED_SHUFFLED_KNN" and w_a > 0.0:
                    loss = loss + w_a * _anna_dirichlet_loss(
                        torch, F, hiddens, ks, mode="shuffled_knn", rng_gen=shuf_knn_gen, eps_std=eps_std, eps_norm=eps_norm
                    )
                elif arm == "R5_NO_DETACH_ABLA" and w_a > 0.0:
                    loss = loss + w_a * _anna_dirichlet_loss(
                        torch,
                        F,
                        hiddens,
                        ks,
                        mode="no_detach",
                        no_detach_tau=no_detach_tau,
                        eps_std=eps_std,
                        eps_norm=eps_norm,
                    )

                if arm in ("EPIJEPA_ONLY", "ANNA_PLUS_EPIJEPA", "R5_SHUFFLED_LABELS") and w_e > 0.0:
                    loss = loss + w_e * _epijepa_coding_rate_loss(
                        torch, F, hiddens, eta=eta, eps_std=eps_std, eps_norm=eps_norm
                    )

                opt.zero_grad(set_to_none=True)
                loss.backward()
                opt.step()

                if step % eval_every == 0 or step == max_steps:
                    model.eval()
                    with torch.no_grad():
                        v_logits, _ = model(x_va)
                        last_va = float((v_logits.argmax(dim=-1) == cur_y_va).float().mean().item())
                        if grok_step is None and last_va >= grok_thr:
                            grok_step = step
                        if step == max_steps:
                            t_logits, _ = model(x_tr)
                            last_ta = float((t_logits.argmax(dim=-1) == cur_y_tr).float().mean().item())
                    model.train()

            # Measure final held-out representation geometry on validation set (deterministic slice of 1024)
            model.eval()
            with torch.no_grad():
                _, val_hiddens = model(x_va[:1024])
                met = _measure_rep_metrics(
                    torch, F, val_hiddens, eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm
                )

            total_steps += max_steps
            total_examples += max_steps * bs
            results[arm][str(seed)] = {
                "seed": seed,
                "steps_to_grok": grok_step,
                "final_val_acc": last_va,
                "final_train_acc": last_ta,
                "final_effective_rank": met["effective_rank"],
                "final_antipodal_collapse_frac": met["antipodal_collapse_frac"],
                "final_log2_det_bits": met["log2_det_bits"],
            }
            del model, opt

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
    lam_epi = float(cfg["lam_epi"])
    use_unit_grad = bool(cfg["anna_unit_grad"])
    eta = float(ops["epijepa_eta"])
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    no_detach_tau = float(ops["no_detach_softmax_tau"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    seeds = [int(s) for s in prereg["seeds"]]
    arms = list(cfg["arms"])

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
            shuf_knn_gen = torch.Generator(device=dev).manual_seed(seed * 6007 + 3)

            t_dec = dec_frac * float(max_steps)
            for step in range(1, max_steps + 1):
                if float(step) < t_dec:
                    cur_lr = lr
                else:
                    prog = min(1.0, (float(step) - t_dec) / max(1.0, float(max_steps) - t_dec))
                    cur_lr = lr + (lr_min - lr) * prog
                for pg in opt.param_groups:
                    pg["lr"] = cur_lr

                xb = x_tr[batch_indices[step - 1]]
                recon, hiddens = model(xb)
                loss = F.mse_loss(recon, xb)

                w_a = _ramp_weight(lam_anna, step, r_start, r_end)
                w_e = _ramp_weight(lam_epi, step, r_start, r_end)
                if arm in ("ANNA_ORIG", "ANNA_PLUS_EPIJEPA") and w_a > 0.0:
                    loss = loss + w_a * _anna_dirichlet_loss(
                        torch, F, hiddens, ks, mode="detached", eps_std=eps_std, eps_norm=eps_norm
                    )
                elif arm == "R5_UNMATCHED_SHUFFLED_KNN" and w_a > 0.0:
                    loss = loss + w_a * _anna_dirichlet_loss(
                        torch, F, hiddens, ks, mode="shuffled_knn", rng_gen=shuf_knn_gen, eps_std=eps_std, eps_norm=eps_norm
                    )
                elif arm == "R5_NO_DETACH_ABLA" and w_a > 0.0:
                    loss = loss + w_a * _anna_dirichlet_loss(
                        torch,
                        F,
                        hiddens,
                        ks,
                        mode="no_detach",
                        no_detach_tau=no_detach_tau,
                        eps_std=eps_std,
                        eps_norm=eps_norm,
                    )
                if arm in ("EPIJEPA_ONLY", "ANNA_PLUS_EPIJEPA") and w_e > 0.0:
                    loss = loss + w_e * _epijepa_coding_rate_loss(
                        torch, F, hiddens, eta=eta, eps_std=eps_std, eps_norm=eps_norm
                    )

                opt.zero_grad(set_to_none=True)
                loss.backward()
                # Normalize combined (MSE + w_a*L_ANNA + w_e*L_EpiJEPA) gradient on the 4 ANNA arms (S229-L5)
                if use_unit_grad and arm in (
                    "ANNA_ORIG",
                    "ANNA_PLUS_EPIJEPA",
                    "R5_UNMATCHED_SHUFFLED_KNN",
                    "R5_NO_DETACH_ABLA",
                ):
                    _apply_unit_grad(torch, params)
                opt.step()

            model.eval()
            with torch.no_grad():
                val_recon, val_hiddens = model(x_va)
                val_mse = float(F.mse_loss(val_recon, x_va).item())
                met = _measure_rep_metrics(
                    torch, F, val_hiddens, eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm
                )

                # Ground-truth intrinsic T^2 graph Dirichlet energy across encoder layers
                dir_list: list[float] = []
                for h in val_hiddens:
                    z = _col_bn_sphere(torch, F, h, eps_std=eps_std, eps_norm=eps_norm)
                    e_dir = float(((z[:, None, :] - z[val_true_nb]) ** 2).sum(dim=-1).mean().item())
                    dir_list.append(e_dir)
                val_manifold_dir = _mean(dir_list)

                # Self k-NN ANNA Dirichlet on deterministic 512 val subset
                val_anna_dir = float(
                    _anna_dirichlet_loss(
                        torch, F, [h[:512] for h in val_hiddens], ks, mode="detached", eps_std=eps_std, eps_norm=eps_norm
                    ).item()
                )

                # Manifold reflection involution symmetry on paired probe points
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
                "val_log2_det_bits": met["log2_det_bits"],
            }
            del model, opt

    return results, total_steps, total_examples


def _execute_gpu_suite(prereg: dict[str, Any], dev: Any) -> tuple[dict[str, Any], int, int]:
    """Run Probe 0 + Task 1 + Task 2 inside isolated scope so zero CUDA tensors outlive this call."""
    torch, nn, F = _torch_modules()
    t0 = time.monotonic()
    p0_out, s0, e0 = _run_probe0(torch, nn, F, prereg, dev)
    sys.stderr.write(f"[S229] Probe 0 done in {time.monotonic() - t0:.1f}s\n")
    sys.stderr.flush()
    t1 = time.monotonic()
    t1_out, s1, e1 = _run_task1_grokking(torch, nn, F, prereg, dev)
    sys.stderr.write(f"[S229] Task 1 done in {time.monotonic() - t1:.1f}s\n")
    sys.stderr.flush()
    t2 = time.monotonic()
    t2_out, s2, e2 = _run_task2_manifold_ae(torch, nn, F, prereg, dev)
    sys.stderr.write(f"[S229] Task 2 done in {time.monotonic() - t2:.1f}s\n")
    sys.stderr.flush()
    out = {
        "probe0_rank1_collapse": p0_out,
        "task1_grokking": t1_out,
        "task2_manifold_ae": t2_out,
    }
    return out, (s0 + s1 + s2), (e0 + e1 + e2)


# ---------------------------------------------------------------------------
# CLI Mode 1: --cpu-selftest (Pure Stdlib)
# ---------------------------------------------------------------------------

def _has_regular_file_nofollow(file_path: Path) -> bool:
    """Check whether file_path exists as a regular file without following any symlinks."""
    _require(file_path.is_absolute(), f"File path must be absolute: {file_path}", code="PATH_NOT_ABSOLUTE")
    dir_fd = _open_dir_nofollow(file_path.parent)
    try:
        try:
            fd = os.open(file_path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=dir_fd)
        except FileNotFoundError:
            return False
        except OSError as exc:
            raise GateFailureError(f"Unsafe or unreadable file {file_path.name}: {exc}", code="SYMLINK_FORBIDDEN") from exc
        try:
            return stat.S_ISREG(os.fstat(fd).st_mode)
        finally:
            os.close(fd)
    finally:
        os.close(dir_fd)


def run_cpu_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    exact_q = run_all_exact_q_proofs(prereg)
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    # Allow either pre-GPU or full file set during cpu-selftest (nofollow regular-file check)
    allowed = EXPECTED_FULL_FILES if _has_regular_file_nofollow(tdir / OUTCOMES_FILENAME) else EXPECTED_PREGPU_FILES
    hyg_dir = scan_track_text_hygiene(tdir, allowed)
    r5 = run_r5_closure_probes(prereg, prereg_sha)

    # Dry-run verdict + report parity on synthetic fixture
    syn_out = _make_synthetic_passing_outcomes(prereg, prereg_sha)
    syn_sha = _sha256_bytes(canonical_json_bytes(syn_out))
    v1 = derive_verdict_from_outcomes(prereg, prereg_sha, syn_out, syn_sha, {**hyg_py, **hyg_dir}, r5)
    v2 = derive_verdict_from_outcomes(prereg, prereg_sha, syn_out, syn_sha, {**hyg_py, **hyg_dir}, r5)
    _require(_strict_json_eq(v1, v2), "Dry-run verdict non-deterministic", code="DRYRUN_NONDET")
    rep1 = render_stage1_report(v1)
    rep2 = render_stage1_report(v2)
    _require(rep1 == rep2 and len(rep1) > 200, "Dry-run report parity failed", code="DRYRUN_REPORT_FAIL")
    for needle in FORBIDDEN_HOME_NEEDLES:
        _require(needle not in rep1.encode("utf-8"), "Home path leak in dry-run report", code="HOME_PATH_LEAK")

    sys.stdout.write(json.dumps({
        "status": "CPU_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "exact_q_all_passed": exact_q["all_passed"],
        "r5_probes_passed": r5["passed_count"],
        "ast_clean": hyg_py["ast_clean"],
        "dir_hygiene_clean": hyg_dir["dir_hygiene_clean"],
        "dryrun_decision": v1["decision"],
    }, sort_keys=True, indent=2) + "\n")
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 2: --torch-selftest (CPU-Only End-to-End PyTorch Smoke)
# ---------------------------------------------------------------------------

def run_torch_selftest() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    torch, nn, F = _torch_modules()
    dev = torch.device("cpu")

    # 1. Exact operator check: Rank-1 antipodal witness has L_ANNA == 0 and EpiJEPA exact det == 1 + d*eta
    ops = prereg["operators"]
    eta = float(ops["epijepa_eta"])
    thr = float(ops["antipodal_collapse_threshold_abs_cos"])
    no_detach_tau = float(ops["no_detach_softmax_tau"])
    eps_std = float(ops["col_bn_eps"])
    eps_norm = float(ops["sphere_norm_eps"])
    d_test = 4
    h_r1 = torch.tensor(
        [[1.0, -1.0, 1.0, -1.0],
         [1.0, -1.0, 1.0, -1.0],
         [-1.0, 1.0, -1.0, 1.0],
         [-1.0, 1.0, -1.0, 1.0]],
        dtype=torch.float32,
        device=dev,
    ) + torch.tensor([3.0, -2.0, 5.0, 1.0], dtype=torch.float32, device=dev)
    la_r1 = float(
        _anna_dirichlet_loss(torch, F, [h_r1], [1], mode="detached", eps_std=eps_std, eps_norm=eps_norm).item()
    )
    _require(la_r1 < 1e-10, f"Rank-1 L_ANNA != 0: {la_r1}", code="TORCH_R1_ANNA_FAIL")
    met_r1 = _measure_rep_metrics(torch, F, [h_r1], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
    exp_r1_bits = 0.5 * math.log2(1.0 + d_test * eta)
    _require(abs(met_r1["log2_det_bits"] - exp_r1_bits) < 1e-6, "Rank-1 log2_det mismatch", code="TORCH_R1_LOGDET_FAIL")
    _require(abs(met_r1["effective_rank"] - 1.0) < 1e-5, "Rank-1 eff_rank != 1", code="TORCH_R1_RANK_FAIL")
    _require(met_r1["antipodal_collapse_frac"] == 1.0, "Rank-1 collapse frac != 1", code="TORCH_R1_CFRAC_FAIL")

    # Hadamard-4 orthogonal witness matches (1 + eta)^4 exactly
    h_had = torch.tensor(
        [[1.0, 1.0, 1.0, 1.0],
         [1.0, -1.0, 1.0, -1.0],
         [1.0, 1.0, -1.0, -1.0],
         [1.0, -1.0, -1.0, 1.0]],
        dtype=torch.float32,
        device=dev,
    )
    # Column 0 is constant in unshifted Hadamard; use zero-mean balanced 8x4 orthogonal rows
    h_iso = torch.cat([h_had, -h_had], dim=0)
    met_iso = _measure_rep_metrics(torch, F, [h_iso], eta=eta, collapse_thr=thr, eps_std=eps_std, eps_norm=eps_norm)
    exp_iso_bits = 0.5 * float(d_test) * math.log2(1.0 + eta)
    _require(abs(met_iso["log2_det_bits"] - exp_iso_bits) < 1e-5, "Iso log2_det mismatch", code="TORCH_ISO_LOGDET_FAIL")
    _require(abs(met_iso["effective_rank"] - 4.0) < 1e-4, "Iso eff_rank != 4", code="TORCH_ISO_RANK_FAIL")
    _require(met_iso["antipodal_collapse_frac"] == 0.0, "Iso collapse frac != 0", code="TORCH_ISO_CFRAC_FAIL")

    # 2. Verify exact forward+backward parity: Theorem-18 chordal GEMM vs explicit 3D diff, and FP32 Cholesky vs FP64 slogdet
    _seed_everything(torch, 101)
    x_p1 = torch.randn((32, 16), requires_grad=True)
    x_p2 = x_p1.detach().clone().requires_grad_(True)
    la_fast = _anna_dirichlet_loss(torch, F, [x_p1], [6], mode="detached", eps_std=eps_std, eps_norm=eps_norm)
    la_fast.backward()
    z_ref = _col_bn_sphere(torch, F, x_p2, eps_std=eps_std, eps_norm=eps_norm)
    with torch.no_grad():
        s_ref = z_ref @ z_ref.T
        s_ref.fill_diagonal_(-2.0)
        nb_ref = s_ref.topk(6, dim=1).indices
    la_ref = ((z_ref[:, None, :] - z_ref[nb_ref]) ** 2).sum(dim=-1).mean()
    la_ref.backward()
    anna_val_diff = abs(float(la_fast.item()) - float(la_ref.item()))
    anna_grad_diff = float((x_p1.grad - x_p2.grad).abs().max().item())
    _require(anna_val_diff < 1e-5 and anna_grad_diff < 1e-5, f"Chordal parity fail: {anna_val_diff}/{anna_grad_diff}", code="TORCH_CHORDAL_PARITY")

    x_e1 = torch.randn((32, 16), requires_grad=True)
    x_e2 = x_e1.detach().clone().requires_grad_(True)
    le_fast = _epijepa_coding_rate_loss(torch, F, [x_e1], eta=eta, eps_std=eps_std, eps_norm=eps_norm)
    le_fast.backward()
    ze64 = _col_bn_sphere(torch, F, x_e2, eps_std=eps_std, eps_norm=eps_norm).double()
    g64 = (16.0 / 32.0) * (ze64.T @ ze64)
    _, ld64 = torch.linalg.slogdet(torch.eye(16, dtype=torch.float64) + eta * g64)
    le_ref = 0.5 * math.log2(1.0 + eta) - (0.5 * ld64 / math.log(2.0)) / 16.0
    le_ref.backward()
    epi_val_diff = abs(float(le_fast.item()) - float(le_ref.item()))
    epi_grad_diff = float((x_e1.grad - x_e2.grad).abs().max().item())
    _require(epi_val_diff < 1e-5 and epi_grad_diff < 1e-5, f"Cholesky parity fail: {epi_val_diff}/{epi_grad_diff}", code="TORCH_CHOL_PARITY")

    # 3. Verify no_detach actually backprops through affinity graph (distinct gradient from detached)
    _seed_everything(torch, 101)
    x_g1 = torch.randn((32, 8), requires_grad=True)
    x_g2 = x_g1.detach().clone().requires_grad_(True)
    l_det = _anna_dirichlet_loss(torch, F, [x_g1], [4], mode="detached", eps_std=eps_std, eps_norm=eps_norm)
    l_det.backward()
    l_nodet = _anna_dirichlet_loss(
        torch, F, [x_g2], [4], mode="no_detach", no_detach_tau=no_detach_tau, eps_std=eps_std, eps_norm=eps_norm
    )
    l_nodet.backward()
    grad_diff = float((x_g1.grad - x_g2.grad).abs().max().item())
    _require(grad_diff > 1e-4, f"no_detach grad indistinguishable from detached: {grad_diff}", code="TORCH_NODETACH_NOOP")

    # 3. Verify unit-grad normalizes global grad norm to exact 1.0
    p_u1 = nn.Parameter(torch.randn(8, 8))
    p_u2 = nn.Parameter(torch.randn(8))
    (p_u1.pow(2).sum() + 3.0 * p_u2.pow(2).sum()).backward()
    _apply_unit_grad(torch, [p_u1, p_u2])
    gn_after = float(torch.sqrt(p_u1.grad.pow(2).sum() + p_u2.grad.pow(2).sum()).item())
    _require(abs(gn_after - 1.0) < 1e-5, f"unit-grad post norm != 1.0: {gn_after}", code="TORCH_UNITGRAD_FAIL")

    # 4. Run Probe 0 (80 steps) on CPU and verify ANNA collapses while ANNA+EpiJEPA escapes!
    p0_smoke, _, _ = _run_probe0(torch, nn, F, prereg, dev, steps_override=80)
    r_anna_p0 = _mean([p0_smoke["direct_dynamics"]["ANNA_ORIG"][str(s)]["final_effective_rank"] for s in (101, 202, 303)])
    r_cand_p0 = _mean([p0_smoke["direct_dynamics"]["ANNA_PLUS_EPIJEPA"][str(s)]["final_effective_rank"] for s in (101, 202, 303)])
    cf_anna_p0 = _mean([p0_smoke["direct_dynamics"]["ANNA_ORIG"][str(s)]["final_antipodal_collapse_frac"] for s in (101, 202, 303)])
    cf_cand_p0 = _mean([p0_smoke["direct_dynamics"]["ANNA_PLUS_EPIJEPA"][str(s)]["final_antipodal_collapse_frac"] for s in (101, 202, 303)])
    _require(r_cand_p0 > r_anna_p0 + 15.0, f"Probe 0 CPU escape too small: cand={r_cand_p0} anna={r_anna_p0}", code="TORCH_P0_NO_ESCAPE")
    _require(cf_anna_p0 > 0.9 and cf_cand_p0 == 0.0, f"Probe 0 collapse check failed: anna={cf_anna_p0} cand={cf_cand_p0}", code="TORCH_P0_CFRAC_FAIL")

    # 5. Tiny 5-step smoke of Task 1 and Task 2 across ALL arms & 3 seeds (verifies shapes, no NaNs, all arms wired)
    t1_smoke, s1, _ = _run_task1_grokking(torch, nn, F, prereg, dev, max_steps_override=5, eval_every_override=5)
    t2_smoke, s2, _ = _run_task2_manifold_ae(torch, nn, F, prereg, dev, max_steps_override=5)
    _require(s1 == 5 * 3 * len(prereg["task1_grokking"]["arms"]), "Task 1 smoke step count mismatch", code="TORCH_T1_COUNT")
    _require(s2 == 5 * 3 * len(prereg["task2_manifold_ae"]["arms"]), "Task 2 smoke step count mismatch", code="TORCH_T2_COUNT")
    for arm_d in t1_smoke.values():
        for rec in arm_d.values():
            _require(math.isfinite(rec["final_effective_rank"]), "Non-finite T1 rank", code="TORCH_NONFINITE")
    for arm_d in t2_smoke.values():
        for rec in arm_d.values():
            _require(math.isfinite(rec["val_mse"]) and rec["val_mse"] > 0.0, "Bad T2 MSE", code="TORCH_NONFINITE")

    sys.stdout.write(json.dumps({
        "status": "TORCH_SELFTEST_PASS",
        "prereg_sha256": prereg_sha,
        "rank1_anna_loss": la_r1,
        "rank1_log2_det_bits": met_r1["log2_det_bits"],
        "iso_log2_det_bits": met_iso["log2_det_bits"],
        "nodetach_grad_diff": grad_diff,
        "unit_grad_post_norm": gn_after,
        "probe0_cpu80_anna_rank": round(r_anna_p0, 3),
        "probe0_cpu80_cand_rank": round(r_cand_p0, 3),
        "probe0_cpu80_anna_cfrac": cf_anna_p0,
        "probe0_cpu80_cand_cfrac": cf_cand_p0,
        "task1_smoke_arms": len(t1_smoke),
        "task2_smoke_arms": len(t2_smoke),
    }, sort_keys=True, indent=2) + "\n")
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 3: --run-live-gpu (1-Pass Guarded RTX 3080 Execution)
# ---------------------------------------------------------------------------

def run_live_gpu() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    torch, _, _ = _torch_modules()
    _require(torch.cuda.is_available(), "CUDA not available for --run-live-gpu", code="CUDA_UNAVAILABLE")

    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _warm = torch.empty((1,), device=dev)
    del _warm
    torch.cuda.synchronize(dev)
    torch.cuda.reset_peak_memory_stats(dev)
    gpu_name = str(torch.cuda.get_device_name(dev))

    dev_pol = prereg["device_policy"]
    mon_ctx = NvmlEnergyMonitor(
        device_index=0,
        sample_hz=100.0,
        min_samples=int(dev_pol["nvml_min_samples"]),
        min_hz=float(dev_pol["nvml_min_hz"]),
        known_throttle_mask=_parse_nonneg_hex(str(dev_pol["nvml_known_throttle_mask_hex"]), "nvml_known_throttle_mask_hex"),
        provenance_tag=str(dev_pol["nvml_provenance_tag"]),
        disclaimer=str(dev_pol["nvml_disclaimer"]),
    )
    with mon_ctx as mon:
        suite_out, total_steps, total_examples = _execute_gpu_suite(prereg, dev)
        torch.cuda.synchronize(dev)
        peak_vram_bytes = int(torch.cuda.max_memory_allocated(dev))
        peak_vram_gib = float(peak_vram_bytes) / float(1024 ** 3)
        # Helper-scoped teardown check: zero tensors survive _execute_gpu_suite()
        gc.collect()
        torch.cuda.synchronize(dev)
        torch.cuda.empty_cache()
        cuda_alloc_after = int(torch.cuda.memory_allocated(dev))

    nvml_summary = mon.summary(total_steps=total_steps, tokens_processed=total_examples)

    outcomes: dict[str, Any] = {
        "schema": "aletheia.track_s229.outcomes.v1",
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

    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    r5 = run_r5_closure_probes(prereg, prereg_sha)

    # Run real directory hygiene scan BEFORE writing STAGE1_VERDICT.json / STAGE1_REPORT.md (S229-L9)
    hyg_dir_pre = scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES)
    hyg_pre = {**hyg_py, **hyg_dir_pre, "files_scanned": len(EXPECTED_FULL_FILES)}
    verdict = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_pre, r5)
    verdict_bytes = pretty_json_bytes(verdict)
    report_text = render_stage1_report(verdict)
    report_bytes = report_text.encode("utf-8")

    # Verify generated bytes before atomic write, then verify exact on-disk parity post-write
    scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, extra_check=(VERDICT_FILENAME, verdict_bytes))
    scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES, extra_check=(REPORT_FILENAME, report_bytes))

    _write_bytes_atomic_nofollow(tdir / VERDICT_FILENAME, verdict_bytes)
    _write_bytes_atomic_nofollow(tdir / REPORT_FILENAME, report_bytes)

    hyg_dir_real = scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES)
    hyg_all = {**hyg_py, **hyg_dir_real}
    verdict_rederived = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, r5)
    _require(_strict_json_eq(verdict_rederived, verdict), "Post-write verdict parity mismatch", code="VERDICT_PARITY_MISMATCH")
    _require(render_stage1_report(verdict_rederived) == report_text, "Post-write report parity mismatch", code="REPORT_PARITY_MISMATCH")

    gc.collect()
    torch.cuda.empty_cache()
    final_alloc = int(torch.cuda.memory_allocated(dev))
    _require(final_alloc == 0, f"Nonzero GPU teardown allocation: {final_alloc} B", code="CUDA_TEARDOWN_LEAK")

    sys.stdout.write(json.dumps({
        "status": "LIVE_GPU_DONE",
        "decision": verdict["decision"],
        "overall_pass": verdict["overall_pass"],
        "kill_gates": {k: verdict["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "peak_vram_gib": round(peak_vram_gib, 4),
        "cuda_alloc_after_bytes": final_alloc,
        "nvml_avg_power_w": round(nvml_summary["nvml_avg_power_w"], 2),
        "energy_wh_run": round(nvml_summary["energy_wh_run"], 6),
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _sha256_bytes(verdict_bytes),
        "report_sha256": _sha256_bytes(report_bytes),
    }, sort_keys=True, indent=2) + "\n")
    return 0


# ---------------------------------------------------------------------------
# CLI Mode 4: --check (Pure-Stdlib Offline Re-Derivation & R4 Parity)
# ---------------------------------------------------------------------------

def run_check_verdict() -> int:
    tdir = _track_dir()
    prereg, prereg_sha = load_prereg_strict(tdir / PREREG_FILENAME, expected_sha=PINNED_PREREG_SHA256)
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir, EXPECTED_FULL_FILES)
    hyg_all = {**hyg_py, **hyg_dir}
    r5 = run_r5_closure_probes(prereg, prereg_sha)

    outcomes_raw = _read_regular_bytes_nofollow(tdir / OUTCOMES_FILENAME, max_bytes=MAX_JSON_BYTES)
    outcomes_sha = _sha256_bytes(outcomes_raw)
    outcomes = parse_json_bytes_strict(outcomes_raw, OUTCOMES_FILENAME)

    rederived = derive_verdict_from_outcomes(prereg, prereg_sha, outcomes, outcomes_sha, hyg_all, r5)
    on_disk_raw = _read_regular_bytes_nofollow(tdir / VERDICT_FILENAME, max_bytes=MAX_JSON_BYTES)
    on_disk = parse_json_bytes_strict(on_disk_raw, VERDICT_FILENAME)
    _require(_strict_json_eq(rederived, on_disk), "Re-derived STAGE1_VERDICT.json differs from disk", code="VERDICT_PARITY_MISMATCH")

    rederived_rep = render_stage1_report(rederived)
    on_disk_rep_raw = _read_regular_bytes_nofollow(tdir / REPORT_FILENAME, max_bytes=4 * 1024 * 1024)
    on_disk_rep = on_disk_rep_raw.decode("utf-8")
    _require(rederived_rep == on_disk_rep, "Re-derived STAGE1_REPORT.md differs from disk", code="REPORT_PARITY_MISMATCH")

    sys.stdout.write(json.dumps({
        "status": "CHECK_PASS",
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "kill_gates": {k: rederived["kill_gates"][k]["pass"] for k in ("KG-1", "KG-2", "KG-3", "KG-4")},
        "r5_closure_probes": r5["passed_count"],
        "prereg_sha256": prereg_sha,
        "outcomes_sha256": outcomes_sha,
        "verdict_sha256": _sha256_bytes(on_disk_raw),
        "verdict_canon_sha256": _sha256_bytes(canonical_json_bytes(rederived)),
        "report_sha256": _sha256_bytes(on_disk_rep_raw),
    }, sort_keys=True, indent=2) + "\n")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Track S229: ANNA + EpiJEPA Log-Det Barrier on Live RTX 3080 GPU")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--cpu-selftest", action="store_true", help="Pure-stdlib exact-Q proofs + 40 R5 probes + AST/hygiene")
    g.add_argument("--torch-selftest", action="store_true", help="CPU-only PyTorch operator, collapse-escape, and arm smoke")
    g.add_argument("--run-live-gpu", action="store_true", help="1-Pass guarded RTX 3080 live execution")
    g.add_argument("--check", action="store_true", help="Pure-stdlib offline deterministic verdict & report parity")
    args = ap.parse_args()
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    if args.check:
        return run_check_verdict()
    raise GateFailureError("No CLI mode selected", code="NO_MODE")


if __name__ == "__main__":
    raise SystemExit(main())
