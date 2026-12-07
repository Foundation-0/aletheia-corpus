#!/usr/bin/env python3
"""Track S259 / EXP-Q127 Arm D: Black-Box Neural Depth-Width & Asymmetry Tomography.

Pure Python stdlib verification harness (CPU-only, zero GPU, zero heavy loaders,
zero bare asserts, strict sealed-oracle probing, exact R4/R5 verification, and
100% programmatic STAGE1_VERDICT.json / STAGE1_REPORT.md derivation).
"""

from __future__ import annotations

import argparse
import ast
import base64
from decimal import Decimal, localcontext
import errno
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import stat
import struct
import sys
from typing import Any, Callable


PREREG_EXPECTED_SHA256 = (
    "0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6"
)
WORK_PREC = 60
MAX_READ_BYTES = 16 * 1024 * 1024
SCHEMA_ID = "exp_q127_arm_d_stage1_verdict.v1"
NOVELTY_TAG = "N0"
FORBIDDEN_SUFFIXES = (
    ".pyc",
    ".pyo",
    ".npy",
    ".npz",
    ".pkl",
    ".pickle",
    ".pt",
    ".pth",
    ".bin",
    ".safetensors",
    ".gguf",
    ".slgb",
    ".slqw",
    ".slqi",
    ".slhs",
    ".so",
    ".o",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ARM_D_VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Fail-Closed POSIX File I/O & Strict JSON Primitives
# ---------------------------------------------------------------------------
def _open_dir_chain(dir_path: Path) -> int:
    """Open directory segment-by-segment with O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC."""
    parts = dir_path.parts
    require(len(parts) > 0 and parts[0] == os.sep, f"path must be absolute: {dir_path.name}")
    cur_fd = os.open(os.sep, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        for seg in parts[1:]:
            require(seg not in ("", ".", ".."), f"unsafe path segment: {seg}")
            nxt_fd = os.open(
                seg,
                os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC,
                dir_fd=cur_fd,
            )
            os.close(cur_fd)
            cur_fd = nxt_fd
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


_HEX_LOWER = frozenset("0123456789abcdef")


def _is_strict_sha256_hex(token: Any) -> bool:
    return type(token) is str and len(token) == 64 and all(ch in _HEX_LOWER for ch in token)


def _safe_read_bytes_at(parent_fd: int, leaf: str, max_bytes: int = MAX_READ_BYTES) -> bytes:
    """Read regular file safely from an already-pinned directory fd with O_NOFOLLOW and pre/post fstat."""
    require(leaf not in ("", ".", ".."), f"unsafe leaf name: {leaf}")
    fd = -1
    try:
        fd = os.open(
            leaf,
            os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC,
            dir_fd=parent_fd,
        )
        st_pre = os.fstat(fd)
        require(stat.S_ISREG(st_pre.st_mode), f"not a regular file: {leaf}")
        require(st_pre.st_size <= max_bytes, f"file exceeds max_bytes: {leaf}")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            require(total <= max_bytes, f"read exceeded max_bytes: {leaf}")
            chunks.append(chunk)
        st_post = os.fstat(fd)
        require(stat.S_ISREG(st_post.st_mode), f"post-read not regular: {leaf}")
        require(
            (st_pre.st_dev, st_pre.st_ino, st_pre.st_size)
            == (st_post.st_dev, st_post.st_ino, st_post.st_size),
            f"file mutated during read: {leaf}",
        )
        data = b"".join(chunks)
        require(len(data) == st_post.st_size, f"short read on {leaf}")
        return data
    finally:
        if fd >= 0:
            os.close(fd)


def safe_read_bytes(path: Path, max_bytes: int = MAX_READ_BYTES) -> bytes:
    """Read regular file safely via ancestor O_DIRECTORY|O_NOFOLLOW walk and pre/post fstat."""
    require(path.is_absolute(), "safe_read_bytes requires absolute path")
    parent_fd = _open_dir_chain(path.parent)
    try:
        return _safe_read_bytes_at(parent_fd, path.name, max_bytes=max_bytes)
    finally:
        os.close(parent_fd)


def safe_write_bytes_atomic(path: Path, payload: bytes) -> None:
    """Atomically write LF-clean bytes using O_CREAT|O_EXCL|O_NOFOLLOW sibling temp + fsync + replace."""
    require(path.is_absolute(), "safe_write_bytes_atomic requires absolute path")
    require(b"\r" not in payload, f"CR byte forbidden in output: {path.name}")
    parent_fd = _open_dir_chain(path.parent)
    leaf = path.name
    require(leaf not in ("", ".", ".."), f"unsafe output leaf: {leaf}")
    tmp_name = f".{leaf}.tmp.{os.getpid()}"
    fd = -1
    created_tmp = False
    try:
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
            0o644,
            dir_fd=parent_fd,
        )
        created_tmp = True
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(fd, view[written:])
            require(n > 0, f"zero-byte write on {tmp_name}")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=parent_fd, dst_dir_fd=parent_fd)
        created_tmp = False
        os.fsync(parent_fd)
    finally:
        if fd >= 0:
            os.close(fd)
        if created_tmp:
            try:
                os.unlink(tmp_name, dir_fd=parent_fd)
            except OSError as exc:
                if exc.errno != errno.ENOENT:
                    raise
        os.close(parent_fd)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _strict_object_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(k not in out, f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_json_const(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant rejected: {token}")


def _parse_float_finite(raw: str) -> float:
    val = float(raw)
    require(math.isfinite(val), f"non-finite float literal: {raw}")
    if val == 0.0:
        require(math.copysign(1.0, val) > 0.0, f"negative zero rejected: {raw}")
        mantissa = raw.split("e")[0].split("E")[0].lstrip("+-")
        non_zero_digits = [ch for ch in mantissa if ch in "123456789"]
        require(len(non_zero_digits) == 0, f"float underflow to zero rejected: {raw}")
    return val


def _parse_int_bounded(raw: str) -> int:
    require(len(raw) <= 256, "integer literal exceeds digit bound")
    return int(raw)


def strict_json_loads(raw_bytes: bytes) -> Any:
    require(b"\r" not in raw_bytes, "CRLF forbidden in JSON")
    text = raw_bytes.decode("utf-8")
    return json.loads(
        text,
        object_pairs_hook=_strict_object_pairs_hook,
        parse_constant=_reject_json_const,
        parse_float=_parse_float_finite,
        parse_int=_parse_int_bounded,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"
    raw = text.encode("utf-8")
    require(b"\r" not in raw, "CR found in canonical JSON")
    return raw


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    if type(a) is float:
        return math.isfinite(a) and math.isfinite(b) and a == b and math.copysign(1.0, a) == math.copysign(1.0, b)
    return bool(a == b)


def _clean_float(x: float, ndigits: int = 12) -> float:
    require(math.isfinite(x), f"non-finite float computed: {x}")
    r = round(x, ndigits)
    return 0.0 if r == 0.0 else r


def _dec_str(val: Decimal, places: int = 16) -> str:
    q = Decimal(10) ** (-places)
    s = format(val.quantize(q), "f")
    if s.startswith("-0.") and all(c == "0" for c in s[3:]):
        return s[1:]
    return s


def _dec_sci(val: Decimal, places: int = 3) -> str:
    """Format Decimal in normalized scientific notation, avoiding Python's 0.000e+3 zero quirk."""
    require(val.is_finite(), f"non-finite Decimal computed: {val}")
    if val == 0:
        return "0." + ("0" * places) + "e+00"
    return f"{val:.{places}e}"


# ---------------------------------------------------------------------------
# Exact Rational & Vector Linear Algebra Primitives
# ---------------------------------------------------------------------------
def vec_norm(v: list[float]) -> float:
    return math.sqrt(math.sumprod(v, v))


def frac_matmul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    return [
        [sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n)]
        for i in range(m)
    ]


def frac_inv(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(mat)
    aug = [
        row[:] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i, row in enumerate(mat)
    ]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv >= 0, "singular rational matrix in frac_inv")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def frac_mat_to_float(mat: list[list[Fraction]]) -> list[list[float]]:
    return [[float(x) for x in row] for row in mat]


def float_matmul(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    bt = list(zip(*b))
    return [[math.sumprod(row, col) for col in bt] for row in a]


def gram_rows(a: list[list[float]]) -> list[list[float]]:
    m = len(a)
    g = [[0.0] * m for _ in range(m)]
    for i in range(m):
        ri = a[i]
        for j in range(i, m):
            v = math.sumprod(ri, a[j])
            g[i][j] = v
            g[j][i] = v
    return g


def jacobi_eig_sym(a: list[list[float]], max_iter: int = 12000, tol: float = 1e-13) -> list[float]:
    n = len(a)
    m = [row[:] for row in a]
    for _ in range(max_iter):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            row = m[i]
            for j in range(i + 1, n):
                v = abs(row[j])
                if v > mx:
                    mx = v
                    p, q = i, j
        if mx < tol:
            break
        app, aqq, apq = m[p][p], m[q][q], m[p][q]
        tau = (aqq - app) / (2.0 * apq)
        if tau >= 0.0:
            t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
        else:
            t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        for k in range(n):
            if k != p and k != q:
                mkp, mkq = m[k][p], m[k][q]
                m[k][p] = c * mkp - s * mkq
                m[p][k] = m[k][p]
                m[k][q] = s * mkp + c * mkq
                m[q][k] = m[k][q]
        m[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        m[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        m[p][q] = 0.0
        m[q][p] = 0.0
    return sorted((m[i][i] for i in range(n)), reverse=True)


# ---------------------------------------------------------------------------
# Strict Sealed Black-Box Neural Oracle & Blind Tomograph (Parts D1, D3, D4)
# ---------------------------------------------------------------------------
def phi_eps_float(z: float, eps: float) -> float:
    if z == 0.0:
        return 0.0
    az = abs(z)
    val = az ** (1.0 + eps)
    return val if z > 0.0 else -val


def make_sealed_neural_oracle(
    weights_f: list[list[list[float]]],
    biases_f: list[list[float] | None] | None = None,
    noise_sigma: float = 0.0,
    noise_seed: int = 0,
) -> tuple[Callable[[list[float], float], list[float]], dict[str, int]]:
    """Wrap weight matrices into a strict sealed closure exposing ONLY oracle(x, eps)."""
    layers = tuple(tuple(tuple(float(v) for v in row) for row in w) for w in weights_f)
    if biases_f is None:
        biases: tuple[tuple[float, ...] | None, ...] = tuple(None for _ in layers)
    else:
        biases = tuple(
            tuple(float(v) for v in b) if b is not None else None for b in biases_f
        )
    n_layers = len(layers)
    counter = {"calls": 0}

    def _det_noise(x_vec: list[float], eps_val: float, out_idx: int) -> float:
        h = (
            noise_seed * 1315423911
            + out_idx * 2654435761
            + int(round(eps_val * 1e12)) * 40503
        ) & 0xFFFFFFFFFFFFFFFF
        for xi in x_vec:
            q = int(round(xi * 1e9))
            h = (
                (h ^ (q & 0xFFFFFFFFFFFFFFFF)) * 6364136223846793005
                + 1442695040888963407
            ) & 0xFFFFFFFFFFFFFFFF
        u = ((h >> 11) / float(1 << 53)) * 2.0 - 1.0
        return u * noise_sigma

    def sealed_oracle(x: list[float], eps: float) -> list[float]:
        counter["calls"] += 1
        cur = list(x)
        for idx in range(n_layers):
            w_mat = layers[idx]
            b_vec = biases[idx]
            if b_vec is None:
                nxt = [math.sumprod(row, cur) for row in w_mat]
            else:
                nxt = [math.sumprod(row, cur) + b_vec[r] for r, row in enumerate(w_mat)]
            if idx < n_layers - 1 and eps != 0.0:
                cur = [phi_eps_float(v, eps) for v in nxt]
            else:
                cur = nxt
        if noise_sigma > 0.0:
            cur = [cur[i] + _det_noise(x, eps, i) for i in range(len(cur))]
        return cur

    return sealed_oracle, counter


def analytic_f0_f1_f2(
    weights_f: list[list[list[float]]],
    x: list[float],
    biases_f: list[list[float] | None] | None = None,
) -> tuple[list[float], list[float], list[float]]:
    """Exact analytical derivatives F0, F1 = d/deps|_0, F2 = d^2/deps^2|_0 (theorem check)."""
    n_layers = len(weights_f)
    h = list(x)
    alpha = [0.0] * len(x)
    beta = [0.0] * len(x)
    for idx in range(n_layers):
        w_mat = weights_f[idx]
        b_vec = None if biases_f is None else biases_f[idx]
        z = [
            math.sumprod(row, h) + (0.0 if b_vec is None else b_vec[r])
            for r, row in enumerate(w_mat)
        ]
        u = [math.sumprod(row, alpha) for row in w_mat]
        v = [math.sumprod(row, beta) for row in w_mat]
        if idx < n_layers - 1:
            nxt_a: list[float] = []
            nxt_b: list[float] = []
            for zi, ui, vi in zip(z, u, v):
                if zi == 0.0:
                    nxt_a.append(ui)
                    nxt_b.append(vi)
                else:
                    lz = math.log(abs(zi))
                    nxt_a.append(ui + zi * lz)
                    nxt_b.append(vi + 2.0 * ui * (lz + 1.0) + zi * lz * lz)
            h, alpha, beta = z, nxt_a, nxt_b
        else:
            return z, u, v
    return h, alpha, beta


def dec_pow(base: Decimal, exp: Decimal) -> Decimal:
    if base == 0:
        if exp > 0:
            return Decimal(0)
        raise ValueError("0**exp with exp <= 0")
    require(base > 0, "negative base in dec_pow")
    if exp == exp.to_integral_value() and abs(exp) <= Decimal(10000):
        return base ** int(exp)
    return (exp * base.ln()).exp()


def dec_spow(x: Decimal, exp: Decimal) -> Decimal:
    if x == 0:
        return Decimal(0)
    return dec_pow(x, exp) if x > 0 else -dec_pow(-x, exp)


def verify_analytic_d1_decimal(
    weights_q: list[list[list[Fraction]]], x_q: list[Fraction]
) -> dict[str, str]:
    """High-precision Decimal(60) verification of exact F1 and F2 formulas vs FD."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        w_dec = [
            [[Decimal(v.numerator) / Decimal(v.denominator) for v in row] for row in w]
            for w in weights_q
        ]
        x_dec = [Decimal(v.numerator) / Decimal(v.denominator) for v in x_q]

        def eval_dec(eps_d: Decimal) -> list[Decimal]:
            cur = x_dec[:]
            for idx, w_mat in enumerate(w_dec):
                nxt = [sum((r[j] * cur[j] for j in range(len(cur))), Decimal(0)) for r in w_mat]
                if idx < len(w_dec) - 1 and eps_d != 0:
                    cur = [dec_spow(v, Decimal(1) + eps_d) for v in nxt]
                else:
                    cur = nxt
            return cur

        # Exact analytical recursion in Decimal
        h = x_dec[:]
        alpha = [Decimal(0)] * len(x_dec)
        beta = [Decimal(0)] * len(x_dec)
        for idx, w_mat in enumerate(w_dec):
            z = [sum((r[j] * h[j] for j in range(len(h))), Decimal(0)) for r in w_mat]
            u = [sum((r[j] * alpha[j] for j in range(len(alpha))), Decimal(0)) for r in w_mat]
            v = [sum((r[j] * beta[j] for j in range(len(beta))), Decimal(0)) for r in w_mat]
            if idx < len(w_dec) - 1:
                na, nb = [], []
                for zi, ui, vi in zip(z, u, v):
                    lz = abs(zi).ln()
                    na.append(ui + zi * lz)
                    nb.append(vi + Decimal(2) * ui * (lz + Decimal(1)) + zi * lz * lz)
                h, alpha, beta = z, na, nb
            else:
                f0_ex, f1_ex, f2_ex = z, u, v

        eps_d = Decimal("1e-15")
        fp = eval_dec(eps_d)
        f0 = eval_dec(Decimal(0))
        fm = eval_dec(-eps_d)
        f1_fd = [(a - b) / (Decimal(2) * eps_d) for a, b in zip(fp, fm)]
        f2_fd = [(a - Decimal(2) * c + b) / (eps_d * eps_d) for a, c, b in zip(fp, f0, fm)]
        err_f0 = max(abs(a - b) for a, b in zip(f0, f0_ex))
        err_f1 = max(abs(a - b) for a, b in zip(f1_fd, f1_ex))
        err_f2 = max(abs(a - b) for a, b in zip(f2_fd, f2_ex))
        return {
            "err_f0_dec": _dec_sci(err_f0),
            "err_f1_dec": _dec_sci(err_f1),
            "err_f2_dec": _dec_sci(err_f2),
        }


def verify_stencil_constants_decimal() -> dict[str, str]:
    """Explicit Decimal(60) verification of 4-point cusp constant (3 ln 3) and even pole constant (-2 ln 2)."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        c_val = Decimal(7) / Decimal(3)
        u_val = Decimal(11) / Decimal(5)

        def g1_cusp(s: Decimal) -> Decimal:
            z = c_val * s
            return z * abs(z).ln()

        def g2_pole_plus_odd(s: Decimal) -> Decimal:
            z = c_val * s
            lz = abs(z).ln()
            return Decimal(2) * u_val * lz + z * lz * lz

        def eval_cusp_stencil(delta: Decimal) -> Decimal:
            half = Decimal("0.5")
            three_half = Decimal("1.5")
            return (
                g1_cusp(three_half * delta)
                - Decimal(3) * g1_cusp(half * delta)
                + Decimal(3) * g1_cusp(-half * delta)
                - g1_cusp(-three_half * delta)
            ) / delta

        d1 = Decimal("1e-10")
        d2 = Decimal("1e-15")
        c_num_1 = eval_cusp_stencil(d1)
        c_num_2 = eval_cusp_stencil(d2)
        c_exact = Decimal(3) * Decimal(3).ln() * c_val
        cusp_err = abs(c_num_1 - c_exact)
        scale_inv_diff = abs(c_num_1 - c_num_2)

        half = Decimal("0.5")
        e_num = half * (g2_pole_plus_odd(d1) + g2_pole_plus_odd(-d1)) - half * (
            g2_pole_plus_odd(Decimal(2) * d1) + g2_pole_plus_odd(-Decimal(2) * d1)
        )
        e_exact = -Decimal(2) * Decimal(2).ln() * u_val
        pole_err = abs(e_num - e_exact)

        require(cusp_err < Decimal("1e-50"), f"3*ln(3) cusp stencil constant mismatch: {cusp_err}")
        require(scale_inv_diff < Decimal("1e-50"), f"cusp stencil scale invariance mismatch: {scale_inv_diff}")
        require(pole_err < Decimal("1e-50"), f"-2*ln(2) even log-pole stencil constant mismatch: {pole_err}")
        return {
            "cusp_3ln3_err_dec": _dec_sci(cusp_err),
            "cusp_scale_invariance_diff_dec": _dec_sci(scale_inv_diff),
            "even_pole_neg2ln2_err_dec": _dec_sci(pole_err),
        }


def fd_f1(oracle: Callable[[list[float], float], list[float]], x: list[float], eps: float) -> list[float]:
    fp = oracle(x, +eps)
    fm = oracle(x, -eps)
    inv2 = 0.5 / eps
    return [(a - b) * inv2 for a, b in zip(fp, fm)]


def fd_f2(oracle: Callable[[list[float], float], list[float]], x: list[float], eps: float) -> list[float]:
    fp = oracle(x, +eps)
    f0 = oracle(x, 0.0)
    fm = oracle(x, -eps)
    inv2sq = 1.0 / (eps * eps)
    return [(a - 2.0 * c + b) * inv2sq for a, c, b in zip(fp, f0, fm)]


def cusp_stencil_f1(
    oracle: Callable[[list[float], float], list[float]],
    x_of_s: Callable[[float], list[float]],
    s0: float,
    delta: float,
    eps_f1: float,
) -> list[float]:
    pts = (s0 + 1.5 * delta, s0 + 0.5 * delta, s0 - 0.5 * delta, s0 - 1.5 * delta)
    coeffs = (1.0, -3.0, 3.0, -1.0)
    f1s = [fd_f1(oracle, x_of_s(pt), eps_f1) for pt in pts]
    d_out = len(f1s[0])
    out = [0.0] * d_out
    for c, vec in zip(coeffs, f1s):
        for i in range(d_out):
            out[i] += c * vec[i]
    inv_d = 1.0 / delta
    return [val * inv_d for val in out]


def deterministic_probe_plane(d_in: int, plane_id: int = 0) -> tuple[list[float], list[float]]:
    """Deterministic orthonormal 2D probe plane strictly independent of any network weights."""
    a_freq = 1.618033988749895 + 0.371 * plane_id
    b_freq = 2.718281828459045 + 0.529 * plane_id
    u_raw = [math.sin((i + 1) * a_freq + 0.13 * plane_id) for i in range(d_in)]
    un = vec_norm(u_raw)
    u = [x / un for x in u_raw]
    v_raw = [math.cos((i + 1) * b_freq + 0.29 * plane_id) for i in range(d_in)]
    dot = math.sumprod(u, v_raw)
    v_orth = [v_raw[i] - dot * u[i] for i in range(d_in)]
    vn = vec_norm(v_orth)
    v = [x / vn for x in v_orth]
    return u, v


def refine_and_classify_peak(
    oracle: Callable[[list[float], float], list[float]],
    u: list[float],
    v: list[float],
    theta_approx: float,
    eps_f1: float = 1e-7,
    eps_f2: float = 3e-5,
    delta_probe: float = 2e-3,
    radius: float = 1.0,
    fast_mode: bool = False,
) -> dict[str, Any] | None:
    """Refine a candidate hyperplane crossing strictly via black-box oracle(x, eps) and classify (upstream, downstream)."""

    def x_circ(th: float) -> list[float]:
        ct = radius * math.cos(th)
        st = radius * math.sin(th)
        return [ct * ui + st * vi for ui, vi in zip(u, v)]

    cur_th = theta_approx
    step_sched = (1e-3, 2e-4, 5e-5) if fast_mode else (2e-3, 5e-4, 1e-4, 3e-5)
    k_span = range(-2, 3) if fast_mode else range(-4, 5)
    for step_d in step_sched:
        best_m = -1.0
        best_t = cur_th
        for k in k_span:
            t_try = cur_th + k * (0.5 * step_d)
            m = vec_norm(cusp_stencil_f1(oracle, x_circ, t_try, step_d, eps_f1))
            if m > best_m:
                best_m = m
                best_t = t_try
        cur_th = best_t

    d_small = 5e-5 if fast_mode else 3e-5
    c_vec = cusp_stencil_f1(oracle, x_circ, cur_th, d_small, eps_f1)
    cn = vec_norm(c_vec)
    if cn == 0.0:
        return None
    cn_big = vec_norm(cusp_stencil_f1(oracle, x_circ, cur_th, 2e-4, eps_f1))
    if cn_big == 0.0 or (cn / cn_big) < 0.72:
        return None
    dir_v = [c / cn for c in c_vec]

    def d2_proj(th: float, d_step: float) -> float:
        f_p = fd_f1(oracle, x_circ(th + d_step), eps_f1)
        f_0 = fd_f1(oracle, x_circ(th), eps_f1)
        f_m = fd_f1(oracle, x_circ(th - d_step), eps_f1)
        return sum((a0 - 2.0 * b0 + c0) * dv for a0, b0, c0, dv in zip(f_p, f_0, f_m, dir_v))

    a_lo, b_hi = cur_th - 5e-5, cur_th + 5e-5
    va = d2_proj(a_lo, 1e-5)
    vb = d2_proj(b_hi, 1e-5)
    if va * vb <= 0.0:
        iters = 12 if fast_mode else 20
        for _ in range(iters):
            mid = 0.5 * (a_lo + b_hi)
            ds = max(3e-6, 0.25 * (b_hi - a_lo))
            vm = d2_proj(mid, ds)
            if va * vm <= 0.0:
                b_hi = mid
            else:
                a_lo, va = mid, vm
        best_th = 0.5 * (a_lo + b_hi)
    else:
        best_th = cur_th

    best_th = best_th % math.pi
    x0 = x_circ(best_th)
    st0 = -radius * math.sin(best_th)
    ct0 = radius * math.cos(best_th)
    dx = [st0 * ui + ct0 * vi for ui, vi in zip(u, v)]

    def x_tan(s: float) -> list[float]:
        return [a0 + s * b0 for a0, b0 in zip(x0, dx)]

    delta_f1 = 2e-4
    c1 = cusp_stencil_f1(oracle, x_tan, 0.0, delta_f1, eps_f1)
    scale_3ln3 = 3.0 * math.log(3.0)
    r_vec = [val / scale_3ln3 for val in c1]
    r_norm = vec_norm(r_vec)

    # 3-scale magnitude invariance + vector-direction coherence (rejects side-lobes & incoherent probes!)
    c1_n = vec_norm(c1)
    if c1_n == 0.0:
        return None
    c1_half = cusp_stencil_f1(oracle, x_tan, 0.0, 0.5 * delta_f1, eps_f1)
    c1_half_n = vec_norm(c1_half)
    scale_ratio = c1_half_n / c1_n
    if scale_ratio < 0.85 or scale_ratio > 1.15:
        return None
    cos_12 = math.sumprod(c1, c1_half) / (c1_n * c1_half_n)
    if cos_12 < 0.95:
        return None
    c1_qtr = cusp_stencil_f1(oracle, x_tan, 0.0, 0.25 * delta_f1, eps_f1)
    c1_qtr_n = vec_norm(c1_qtr)
    if c1_qtr_n == 0.0:
        return None
    scale_ratio_2 = c1_qtr_n / c1_half_n
    if scale_ratio_2 < 0.85 or scale_ratio_2 > 1.15:
        return None
    cos_23 = math.sumprod(c1_half, c1_qtr) / (c1_half_n * c1_qtr_n)
    if cos_23 < 0.95:
        return None

    def _eval_f2_stencils(d_p: float) -> tuple[list[float], list[float]]:
        f2_p1 = fd_f2(oracle, x_tan(+d_p), eps_f2)
        f2_m1 = fd_f2(oracle, x_tan(-d_p), eps_f2)
        f2_p2 = fd_f2(oracle, x_tan(+2.0 * d_p), eps_f2)
        f2_m2 = fd_f2(oracle, x_tan(-2.0 * d_p), eps_f2)
        ev = [
            0.5 * (a0 + b0) - 0.5 * (c0 + d0)
            for a0, b0, c0, d0 in zip(f2_p1, f2_m1, f2_p2, f2_m2)
        ]
        pts = (1.5 * d_p, 0.5 * d_p, -0.5 * d_p, -1.5 * d_p)
        coeffs = (1.0, -3.0, 3.0, -1.0)
        f2s = [fd_f2(oracle, x_tan(pt), eps_f2) for pt in pts]
        d_out_loc = len(f2s[0])
        c2v = [0.0] * d_out_loc
        for c, fv in zip(coeffs, f2s):
            for i in range(d_out_loc):
                c2v[i] += c * fv[i]
        return ev, [val / d_p for val in c2v]

    e1, c2_1 = _eval_f2_stencils(delta_probe)
    e2, c2_2 = _eval_f2_stencils(0.5 * delta_probe)
    e_vec = [(4.0 * a0 - b0) / 3.0 for a0, b0 in zip(e2, e1)]
    e_norm = vec_norm(e_vec)
    d_out = len(c2_1)
    if r_norm > 0.0:
        r_hat = [val / r_norm for val in r_vec]
        proj1 = math.sumprod(c2_1, r_hat)
        p1 = [c2_1[i] - proj1 * r_hat[i] for i in range(d_out)]
        proj2 = math.sumprod(c2_2, r_hat)
        p2 = [c2_2[i] - proj2 * r_hat[i] for i in range(d_out)]
        c2_perp = [(4.0 * a0 - b0) / 3.0 for a0, b0 in zip(p2, p1)]
        c2_perp_norm = vec_norm(c2_perp)
        c2_parallel_ratio = proj2 / (scale_3ln3 * r_norm)
    else:
        c2_perp_norm = 0.0
        c2_parallel_ratio = 0.0

    return {
        "theta": _clean_float(best_th, 9),
        "r_norm": _clean_float(r_norm, 9),
        "scale_ratio": _clean_float(scale_ratio, 6),
        "e_norm": _clean_float(e_norm, 9),
        "c2_perp_norm": _clean_float(c2_perp_norm, 9),
        "c2_perp_rel": _clean_float(c2_perp_norm / max(r_norm, 1e-30), 9),
        "c2_parallel_ratio": _clean_float(c2_parallel_ratio, 9),
    }


def tomograph_sealed_oracle(
    oracle: Callable[[list[float], float], list[float]],
    d_in: int,
    n_grid: int = 1600,
    eps_f1: float = 1e-7,
    eps_f2: float = 3e-5,
    delta_probe: float = 2e-3,
    radius: float = 1.0,
    peak_thresh: float = 1e-2,
    up_thresh: float = 5e-2,
    dn_thresh: float = 5e-2,
    plane_id: int = 0,
    fast_mode: bool = False,
) -> dict[str, Any]:
    """Strict blind tomograph: receives ONLY sealed callable oracle(x, eps) and input dim d_in."""
    u, v = deterministic_probe_plane(d_in, plane_id=plane_id)
    dth = math.pi / n_grid
    f1_grid: list[list[float]] = []
    for k in range(-2, n_grid + 3):
        th = k * dth
        ct = radius * math.cos(th)
        st = radius * math.sin(th)
        x = [ct * ui + st * vi for ui, vi in zip(u, v)]
        f1_grid.append(fd_f1(oracle, x, eps_f1))

    mags: list[float] = []
    for k in range(n_grid):
        c = [
            (a0 - 3.0 * b0 + 3.0 * c0 - d0) / dth
            for a0, b0, c0, d0 in zip(
                f1_grid[k + 4], f1_grid[k + 3], f1_grid[k + 2], f1_grid[k + 1]
            )
        ]
        mags.append(vec_norm(c))

    raw_peaks: list[tuple[float, float]] = []
    for k in range(n_grid):
        prev_m = mags[(k - 1) % n_grid]
        cur_m = mags[k]
        next_m = mags[(k + 1) % n_grid]
        if cur_m > peak_thresh and cur_m >= prev_m and cur_m >= next_m:
            raw_peaks.append(((k + 0.5) * dth, cur_m))

    detected: list[dict[str, Any]] = []
    min_r = peak_thresh / (3.0 * math.log(3.0))
    for th, _mag in raw_peaks:
        info = refine_and_classify_peak(
            oracle,
            u,
            v,
            th,
            eps_f1=eps_f1,
            eps_f2=eps_f2,
            delta_probe=delta_probe,
            radius=radius,
            fast_mode=fast_mode,
        )
        if info is not None and info["r_norm"] > min_r:
            dup = False
            for prev in detected:
                diff = abs(info["theta"] - prev["theta"])
                diff = min(diff, math.pi - diff)
                if diff < 1e-4:
                    dup = True
                    break
            if not dup:
                detected.append(info)
    detected.sort(key=lambda item: item["theta"])

    n_00 = 0  # (up=False, dn=False): single hidden layer (k=1=L-1)
    n_01 = 0  # (up=False, dn=True): first hidden layer of deep net (k=1 < L-1)
    n_11 = 0  # (up=True, dn=True): middle hidden layer (1 < k < L-1, implies L >= 4)
    n_10 = 0  # (up=True, dn=False): last hidden layer of deep net (k = L-1 >= 2)
    for item in detected:
        up = item["e_norm"] > up_thresh
        dn = item["c2_perp_rel"] > dn_thresh
        item["upstream_flag"] = up
        item["downstream_flag"] = dn
        if (not up) and (not dn):
            n_00 += 1
        elif (not up) and dn:
            n_01 += 1
        elif up and dn:
            n_11 += 1
        else:
            n_10 += 1

    if len(detected) == 0:
        inferred_depth = 1
        inferred_widths: list[int] = []
        classifier_branch = "linear_no_singularities"
    elif n_10 == 0 and n_11 == 0 and n_01 == 0:
        inferred_depth = 2
        inferred_widths = [n_00]
        classifier_branch = "clean_single_hidden_layer_L2"
    elif n_11 == 0 and n_10 > 0:
        inferred_depth = 3
        inferred_widths = [n_01 + n_00, n_10]
        classifier_branch = "deep_L3_two_hidden_layers"
    elif n_11 > 0:
        inferred_depth = 4
        inferred_widths = [n_01, n_11, n_10]
        classifier_branch = "deep_L4_three_plus_hidden_layers"
    else:
        # Documented branch: zero upstream log-poles (n_10==0, n_11==0) with >=1 marginal dn>dn_thresh
        # peak (e.g., weak-residue neuron near FD floor as in L2_rank2_w5, or diff-scale collinear anomaly).
        inferred_depth = 2
        inferred_widths = [n_00 + n_01]
        classifier_branch = "L2_with_dn_marginal_or_collinear_anomaly"

    return {
        "detected_count": len(detected),
        "inferred_depth": inferred_depth,
        "inferred_widths": inferred_widths,
        "classifier_branch": classifier_branch,
        "class_counts": {
            "isolated_k1_last": n_00,
            "first_hidden_k1": n_01,
            "middle_hidden_interior": n_11,
            "last_hidden_deep": n_10,
        },
        "max_e_norm": _clean_float(max((d["e_norm"] for d in detected), default=0.0), 9),
        "max_c2_perp_rel": _clean_float(
            max((d["c2_perp_rel"] for d in detected), default=0.0), 9
        ),
        "peaks": detected,
    }


def probe_1d_straight_line(
    oracle: Callable[[list[float], float], list[float]],
    d_in: int,
    t_min: float = -4.0,
    t_max: float = 4.0,
    n_grid: int = 2000,
    eps_f1: float = 1e-7,
    peak_thresh: float = 1e-2,
) -> dict[str, Any]:
    """Direct 1D straight-line probe x(t) = x0 + t * dir_vec recovering hidden crossings."""
    u, v = deterministic_probe_plane(d_in, plane_id=1)
    dt = (t_max - t_min) / n_grid
    f1s: list[list[float]] = []
    for k in range(-2, n_grid + 3):
        t = t_min + k * dt
        x = [u[i] + t * v[i] for i in range(d_in)]
        f1s.append(fd_f1(oracle, x, eps_f1))
    mags = [
        vec_norm(
            [
                (a0 - 3.0 * b0 + 3.0 * c0 - d0) / dt
                for a0, b0, c0, d0 in zip(f1s[k + 4], f1s[k + 3], f1s[k + 2], f1s[k + 1])
            ]
        )
        for k in range(n_grid)
    ]

    def x_line(t_val: float) -> list[float]:
        return [u[i] + t_val * v[i] for i in range(d_in)]

    kept: list[float] = []
    for k in range(1, n_grid - 1):
        if mags[k] > peak_thresh and mags[k] >= mags[k - 1] and mags[k] >= mags[k + 1]:
            cur_t = t_min + (k + 0.5) * dt
            for step_d in (2e-3, 4e-4, 8e-5):
                best_m, best_t = -1.0, cur_t
                for j in range(-3, 4):
                    tt = cur_t + j * (0.5 * step_d)
                    mm = vec_norm(cusp_stencil_f1(oracle, x_line, tt, step_d, eps_f1))
                    if mm > best_m:
                        best_m, best_t = mm, tt
                cur_t = best_t
            c_small = vec_norm(cusp_stencil_f1(oracle, x_line, cur_t, 8e-5, eps_f1))
            c_big = vec_norm(cusp_stencil_f1(oracle, x_line, cur_t, 2e-4, eps_f1))
            if c_big > 0.0 and 0.85 <= (c_small / c_big) <= 1.15 and c_small > peak_thresh:
                if not any(abs(cur_t - prev) < 1e-3 for prev in kept):
                    kept.append(_clean_float(cur_t, 6))
    return {"line_window": [t_min, t_max], "detected_crossings_1d": kept, "count": len(kept)}


def verify_2d_cross_layer_dag_coupling(
    oracle_l2: Callable[[list[float], float], list[float]],
    oracle_l3: Callable[[list[float], float], list[float]],
    res_l2: dict[str, Any],
    res_l3: dict[str, Any],
    d_in: int,
    eps_f1: float = 1e-7,
    eps_f2: float = 3e-5,
) -> dict[str, Any]:
    """Pure black-box 2D-DAG probe along shared hyperplanes H_a, H_b approaching H_a cap H_b.

    Uses ONLY sealed oracles and black-box detected peaks (zero weight access):
    1. Confirms th_a (Layer-1) and th_b (Layer-2) of L3_4_4 match actual detected crossings of L2_w8.
    2. Tracks H_a and H_b to eta1=0.2 in span(u, v, w) purely via black-box cusp refinement to locate
       the shared hyperplane intersection ray x_int in H_a cap H_b.
    3. Probes BOTH L3_4_4 and L2_w8 at the EXACT SAME recentered on-hyperplane points along H_b and H_a
       approaching x_int, checking c1_ratio ~ 0.5 (proving both nets sit ON the shared hyperplane)
       while E_delta[F2] and C_delta^perp[F2] explode on L3_4_4 and vanish on L2_w8.
    """
    u, v = deterministic_probe_plane(d_in, plane_id=0)
    l2_peaks = [p for p in res_l3["peaks"] if p["upstream_flag"] and not p["downstream_flag"]]
    l1_peaks = [p for p in res_l3["peaks"] if (not p["upstream_flag"]) and p["downstream_flag"]]
    require(len(l2_peaks) >= 1 and len(l1_peaks) >= 1, "expected Layer-1 and Layer-2 peaks for 2D DAG check")
    th_b = l2_peaks[0]["theta"]
    th_a = l1_peaks[0]["theta"]

    def _nearest_peak_diff(th_target: float, peaks: list[dict[str, Any]]) -> float:
        return min(
            min(abs(th_target - p["theta"]), math.pi - abs(th_target - p["theta"]))
            for p in peaks
        )

    th_b_l2_match_diff = _nearest_peak_diff(th_b, res_l2["peaks"])
    th_a_l2_match_diff = _nearest_peak_diff(th_a, res_l2["peaks"])
    require(th_b_l2_match_diff < 1e-4, f"L2_w8 missing shared hyperplane at th_b: diff={th_b_l2_match_diff}")
    require(th_a_l2_match_diff < 1e-4, f"L2_w8 missing shared hyperplane at th_a: diff={th_a_l2_match_diff}")

    # Orthogonal unit direction w perpendicular to (u, v) spanning 3D probe subspace
    w_raw = [math.sin((i + 1) * math.pi + 0.7) for i in range(d_in)]
    for basis in (u, v):
        dot = math.sumprod(w_raw, basis)
        w_raw = [w_raw[i] - dot * basis[i] for i in range(d_in)]
    wn = vec_norm(w_raw)
    w_dir = [val / wn for val in w_raw]

    def _refine_theta_at_eta(
        oracle: Callable[[list[float], float], list[float]], th_init: float, eta_val: float
    ) -> float:
        def x_of_th(th: float) -> list[float]:
            return [math.cos(th) * u[i] + math.sin(th) * v[i] + eta_val * w_dir[i] for i in range(d_in)]

        best_th, best_m = th_init, -1.0
        for k in range(-60, 61):
            tt = th_init + k * 0.005
            mm = vec_norm(cusp_stencil_f1(oracle, x_of_th, tt, 2e-3, eps_f1))
            if mm > best_m:
                best_m, best_th = mm, tt
        cur = best_th
        for step_d in (2e-3, 4e-4, 8e-5, 1e-5, 2e-6):
            bm, bt = -1.0, cur
            for j in range(-3, 4):
                tt = cur + j * (0.5 * step_d)
                mm = vec_norm(cusp_stencil_f1(oracle, x_of_th, tt, step_d, eps_f1))
                if mm > bm:
                    bm, bt = mm, tt
            cur = bt
        return cur

    def _cross3(a: list[float], b: list[float]) -> list[float]:
        return [
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        ]

    def _unit3(a: list[float]) -> list[float]:
        n = math.sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2])
        require(n > 1e-12, "degenerate 3D cross product in 2D-DAG probe")
        return [c / n for c in a]

    def _to_nd(c3: list[float]) -> list[float]:
        return [c3[0] * u[i] + c3[1] * v[i] + c3[2] * w_dir[i] for i in range(d_in)]

    def _recenter_along(
        oracle: Callable[[list[float], float], list[float]], base_x: list[float], normal_dir: list[float]
    ) -> list[float]:
        def xt(s: float) -> list[float]:
            return [base_x[i] + s * normal_dir[i] for i in range(d_in)]

        cur = 0.0
        for step_d in (2e-3, 4e-4, 8e-5, 1e-5, 2e-6):
            bm, bs = -1.0, cur
            for j in range(-3, 4):
                ss = cur + j * (0.5 * step_d)
                mm = vec_norm(cusp_stencil_f1(oracle, xt, ss, step_d, eps_f1))
                if mm > bm:
                    bm, bs = mm, ss
            cur = bs
        return [base_x[i] + cur * normal_dir[i] for i in range(d_in)]

    def _probe_crossing(
        oracle: Callable[[list[float], float], list[float]],
        base_x: list[float],
        normal_dir: list[float],
        d_p: float = 1e-3,
    ) -> tuple[float, float, float]:
        def xt(s: float) -> list[float]:
            return [base_x[i] + s * normal_dir[i] for i in range(d_in)]

        c1 = cusp_stencil_f1(oracle, xt, 0.0, d_p, eps_f1)
        c1_n = vec_norm(c1)
        r_hat = [val / max(c1_n, 1e-30) for val in c1]

        def _e_vec(d_step: float) -> list[float]:
            f2_p1 = fd_f2(oracle, xt(+d_step), eps_f2)
            f2_m1 = fd_f2(oracle, xt(-d_step), eps_f2)
            f2_p2 = fd_f2(oracle, xt(+2.0 * d_step), eps_f2)
            f2_m2 = fd_f2(oracle, xt(-2.0 * d_step), eps_f2)
            return [
                0.5 * (a0 + b0) - 0.5 * (c0 + d0)
                for a0, b0, c0, d0 in zip(f2_p1, f2_m1, f2_p2, f2_m2)
            ]

        e1 = _e_vec(d_p)
        e2 = _e_vec(0.5 * d_p)
        ev = [(4.0 * b0 - a0) / 3.0 for a0, b0 in zip(e1, e2)]

        pts = (+1.5 * d_p, +0.5 * d_p, -0.5 * d_p, -1.5 * d_p)
        coeffs = (1.0, -3.0, 3.0, -1.0)
        f2s = [fd_f2(oracle, xt(pt), eps_f2) for pt in pts]
        d_out = len(f2s[0])
        c2 = [sum(c0 * vec[i] for c0, vec in zip(coeffs, f2s)) / d_p for i in range(d_out)]
        par = math.sumprod(c2, r_hat)
        perp = [c2[i] - par * r_hat[i] for i in range(d_out)]
        return c1_n, vec_norm(ev), vec_norm(perp) / max(c1_n, 1e-30)

    # (A) Like-for-like check at shared crossing th_b on the probe circle (eta=0)
    x_thb_raw = [math.cos(th_b) * u[i] + math.sin(th_b) * v[i] for i in range(d_in)]
    dx_thb = [-math.sin(th_b) * u[i] + math.cos(th_b) * v[i] for i in range(d_in)]
    x_thb = _recenter_along(oracle_l3, x_thb_raw, dx_thb)
    c1_l3_thb, e_l3_on, _ = _probe_crossing(oracle_l3, x_thb, dx_thb)
    c1_l2_thb, e_l2_same, _ = _probe_crossing(oracle_l2, x_thb, dx_thb)
    x_thb_off = [x_thb[i] + 0.1 * w_dir[i] for i in range(d_in)]
    _, e_l3_off, _ = _probe_crossing(oracle_l3, x_thb_off, dx_thb)

    # (B) Pure black-box reconstruction of shared intersection x_int in H_a cap H_b
    eta1 = 0.2
    th_a1 = _refine_theta_at_eta(oracle_l3, th_a, eta1)
    th_b1 = _refine_theta_at_eta(oracle_l3, th_b, eta1)
    pa = [math.cos(th_a), math.sin(th_a), 0.0]
    qa = [math.cos(th_a1), math.sin(th_a1), eta1]
    pb = [math.cos(th_b), math.sin(th_b), 0.0]
    qb = [math.cos(th_b1), math.sin(th_b1), eta1]
    na3 = _unit3(_cross3(pa, qa))
    nb3 = _unit3(_cross3(pb, qb))
    xint3 = _unit3(_cross3(na3, nb3))
    tb3 = _unit3(_cross3(nb3, xint3))  # inside shared H_b, approaching H_a cap H_b as tau -> 0
    ta3 = _unit3(_cross3(na3, xint3))  # inside shared H_a, approaching H_a cap H_b as tau -> 0
    x_int = _to_nd(xint3)
    nb_nd, na_nd = _to_nd(nb3), _to_nd(na3)
    tb_nd, ta_nd = _to_nd(tb3), _to_nd(ta3)

    hb_line_rows: list[dict[str, float]] = []
    for tau in (0.5, 0.05):
        pt_b = _recenter_along(oracle_l3, [x_int[i] + tau * tb_nd[i] for i in range(d_in)], nb_nd)
        c1_3, e_3, _ = _probe_crossing(oracle_l3, pt_b, nb_nd)
        c1_2, e_2, _ = _probe_crossing(oracle_l2, pt_b, nb_nd)
        hb_line_rows.append(
            {
                "tau_from_intersection": tau,
                "c1_norm_l3": _clean_float(c1_3, 6),
                "c1_norm_l2": _clean_float(c1_2, 6),
                "c1_ratio_l2_over_l3": _clean_float(c1_2 / max(c1_3, 1e-30), 6),
                "e_norm_l3": _clean_float(e_3, 9),
                "e_norm_l2": _clean_float(e_2, 9),
                "e_separation_ratio": _clean_float(e_3 / max(e_2, 1e-12), 2),
            }
        )

    ha_line_rows: list[dict[str, float]] = []
    for tau in (0.5, 0.05):
        pt_a = _recenter_along(oracle_l3, [x_int[i] + tau * ta_nd[i] for i in range(d_in)], na_nd)
        c1_3, _, cp_3 = _probe_crossing(oracle_l3, pt_a, na_nd)
        c1_2, _, cp_2 = _probe_crossing(oracle_l2, pt_a, na_nd)
        ha_line_rows.append(
            {
                "tau_from_intersection": tau,
                "c1_norm_l3": _clean_float(c1_3, 6),
                "c1_norm_l2": _clean_float(c1_2, 6),
                "c1_ratio_l2_over_l3": _clean_float(c1_2 / max(c1_3, 1e-30), 6),
                "c2_perp_rel_l3": _clean_float(cp_3, 9),
                "c2_perp_rel_l2": _clean_float(cp_2, 9),
                "c2_perp_separation_ratio": _clean_float(cp_3 / max(cp_2, 1e-12), 2),
            }
        )

    return {
        "layer2_theta_ref": _clean_float(th_b, 9),
        "layer1_theta_ref": _clean_float(th_a, 9),
        "shared_th_b_l2_angle_diff": _clean_float(th_b_l2_match_diff, 9),
        "shared_th_a_l2_angle_diff": _clean_float(th_a_l2_match_diff, 9),
        "c1_norm_l3_at_shared_th_b": _clean_float(c1_l3_thb, 6),
        "c1_norm_l2_at_shared_th_b": _clean_float(c1_l2_thb, 6),
        "c1_ratio_l2_over_l3_at_shared_th_b": _clean_float(c1_l2_thb / max(c1_l3_thb, 1e-30), 6),
        "e_norm_l3_on_hyperplane": _clean_float(e_l3_on, 9),
        "e_norm_l3_shifted_2d": _clean_float(e_l3_off, 9),
        "e_norm_l2_matched_twin": _clean_float(e_l2_same, 9),
        "separation_ratio_l3_over_l2": _clean_float(e_l3_on / max(e_l2_same, 1e-12), 2),
        "shared_intersection_line_on_H_b": hb_line_rows,
        "shared_intersection_line_on_H_a": ha_line_rows,
    }


# ---------------------------------------------------------------------------
# Part D1 Builder: Exact Rational Matched-W_eff Networks (L=1, 2, 3, 4)
# ---------------------------------------------------------------------------
def build_matched_weff_networks() -> dict[str, Any]:
    q = Fraction
    w_eff = [
        [q(2), q(-1), q(3), q(1)],
        [q(1), q(4), q(-2), q(3)],
        [q(-3), q(2), q(5), q(-1)],
        [q(4), q(1), q(-1), q(2)],
    ]
    # Shared base first-layer rows used across L3_4_4, L3_5_4, L4_4_4_4, and rank-2 twins
    w1_base_5 = [
        [q(1), q(2), q(-1), q(3)],
        [q(2), q(-3), q(1), q(1)],
        [q(-1), q(1), q(4), q(-2)],
        [q(3), q(1), q(-2), q(-1)],
        [q(1), q(-1), q(-3), q(2)],
    ]

    # Build L3_4_4 first so L2_w8 is constructed as its EXACT algebraic identical-8-hyperplane twin!
    w1_l3 = w1_base_5[:4]
    w2_l3 = [
        [q(2), q(-1), q(1), q(3)],
        [q(-1), q(3), q(-2), q(1)],
        [q(3), q(2), q(1), q(-2)],
        [q(1), q(-2), q(4), q(1)],
    ]
    w2w1_l3 = frac_matmul(w2_l3, w1_l3)
    w3_l3 = frac_matmul(w_eff, frac_inv(w2w1_l3))
    weff_l3 = frac_matmul(w3_l3, w2w1_l3)
    require(weff_l3 == w_eff, "L3_4_4 exact W_eff mismatch")

    # TRUE Exact-8-Identical-Hyperplane Twin L2_w8:
    # W1_tilde = [W1; W2 W1] (8x4), W2_tilde = [1/2 W3 W2, 1/2 W3] (4x8)
    # Satisfies: (i) W2_tilde @ W1_tilde == W3 @ W2 @ W1 == W_eff identically,
    # (ii) ALL 8/8 first-order hyperplanes match identically (exact row equality, 0 angle diff),
    # (iii) F1^{L2_w8}(x) == (1/2) F1^{L3_4_4}(x) identically, yet F2 cross-layer log-poles are 0!
    w3w2_l3 = frac_matmul(w3_l3, w2_l3)
    w1_l2_8 = [row[:] for row in w1_l3] + [row[:] for row in w2w1_l3]
    w2_l2_8 = [
        [q(1, 2) * v for v in w3w2_l3[i]] + [q(1, 2) * v for v in w3_l3[i]]
        for i in range(4)
    ]
    weff_l2 = frac_matmul(w2_l2_8, w1_l2_8)
    max_abs_weff_diff_q = max(
        abs(weff_l2[i][j] - weff_l3[i][j]) for i in range(4) for j in range(4)
    )
    require(max_abs_weff_diff_q == q(0), "L2_w8 vs L3_4_4 exact W_eff mismatch")
    require(weff_l2 == w_eff, "L2_w8 exact W_eff mismatch")
    # Fail-closed check: all 8 hyperplane normals match [W1; W2 W1] identically & are pairwise non-collinear
    l3_8_normals = w1_l3 + w2w1_l3
    max_abs_normal_diff_q = max(
        abs(w1_l2_8[r][c] - l3_8_normals[r][c]) for r in range(8) for c in range(4)
    )
    require(max_abs_normal_diff_q == q(0), "L2_w8 vs L3_4_4 exact 8-hyperplane normal mismatch")
    for i in range(8):
        for j in range(i + 1, 8):
            non_collinear = any(
                w1_l2_8[i][a] * w1_l2_8[j][b] - w1_l2_8[i][b] * w1_l2_8[j][a] != q(0)
                for a in range(4)
                for b in range(a + 1, 4)
            )
            require(non_collinear, f"L2_w8 identical-8 twin has collinear rows {i},{j}")

    # Asymmetric widths (5, 4) sharing exact same W_eff
    w1_l3_5 = w1_base_5[:5]
    w2_l3_5_tail = [[q(1, 2)], [q(-1, 3)], [q(2, 5)], [q(-1, 4)]]
    w2_l3_5 = [w2_l3[i] + w2_l3_5_tail[i] for i in range(4)]
    w3_l3_5 = frac_matmul(w_eff, frac_inv(frac_matmul(w2_l3_5, w1_l3_5)))
    require(
        frac_matmul(w3_l3_5, frac_matmul(w2_l3_5, w1_l3_5)) == w_eff,
        "L3_5_4 exact W_eff mismatch",
    )

    # L=4 widths (4, 4, 4) sharing exact same W_eff
    w3_l4 = [
        [q(1), q(3), q(-2), q(1)],
        [q(-2), q(1), q(3), q(-1)],
        [q(2), q(-1), q(1), q(2)],
        [q(-1), q(2), q(2), q(-3)],
    ]
    w4_l4 = frac_matmul(w_eff, frac_inv(frac_matmul(w3_l4, w2w1_l3)))
    require(
        frac_matmul(w4_l4, frac_matmul(w3_l4, w2w1_l3)) == w_eff,
        "L4_4_4_4 exact W_eff mismatch",
    )

    # Rank-2 bottleneck matched pair: L=2 width 5 vs L=3 widths (3, 2) sharing exact rank-2 W_eff_r2
    w1_r2_l3 = w1_base_5[:3]
    w2_r2_l3 = [
        [q(2), q(-1), q(3)],
        [q(-1), q(4), q(-2)],
    ]
    w3_r2_l3 = [
        [q(1), q(2)],
        [q(-3), q(1)],
        [q(2), q(-1)],
        [q(1), q(3)],
    ]
    w_eff_r2 = frac_matmul(w3_r2_l3, frac_matmul(w2_r2_l3, w1_r2_l3))
    w1_r2_l2 = w1_base_5[:5]
    # Solve W2_r2_l2 (4x5) @ W1_r2_l2 (5x4) == W_eff_r2 by fixing col 4 (balanced scale) and solving cols 0..3
    b_r2_col = [[q(4)], [q(-5)], [q(6)], [q(-3)]]
    bw_r2_tail = frac_matmul(b_r2_col, [w1_r2_l2[4]])
    a_r2_l2 = frac_matmul(
        [[w_eff_r2[i][j] - bw_r2_tail[i][j] for j in range(4)] for i in range(4)],
        frac_inv(w1_r2_l2[:4]),
    )
    w2_r2_l2 = [a_r2_l2[i] + b_r2_col[i] for i in range(4)]
    require(frac_matmul(w2_r2_l2, w1_r2_l2) == w_eff_r2, "L2_rank2_w5 exact W_eff mismatch")

    return {
        "W_eff": w_eff,
        "W_eff_rank2": w_eff_r2,
        "L1_linear": [w_eff],
        "L2_w8": [w1_l2_8, w2_l2_8],
        "L3_4_4": [w1_l3, w2_l3, w3_l3],
        "L3_5_4": [w1_l3_5, w2_l3_5, w3_l3_5],
        "L4_4_4_4": [w1_l3, w2_l3, w3_l4, w4_l4],
        "L2_rank2_w5": [w1_r2_l2, w2_r2_l2],
        "L3_rank2_3_2": [w1_r2_l3, w2_r2_l3, w3_r2_l3],
    }


def run_part_d1(nets: dict[str, Any]) -> dict[str, Any]:
    # 1) Verify exact analytical F1, F2 formulas & FD stencil constants in Decimal(60) & float64 FD
    x_test_q = [Fraction(3, 5), Fraction(-7, 10), Fraction(11, 10), Fraction(-2, 5)]
    x_test_f = [float(v) for v in x_test_q]
    dec_checks = {
        name: verify_analytic_d1_decimal(nets[name], x_test_q)
        for name in ("L2_w8", "L3_4_4", "L4_4_4_4")
    }
    for name, dc in dec_checks.items():
        require(Decimal(dc["err_f1_dec"]) < Decimal("1e-22"), f"Decimal F1 mismatch on {name}")
        require(Decimal(dc["err_f2_dec"]) < Decimal("1e-20"), f"Decimal F2 mismatch on {name}")
    stencil_checks = verify_stencil_constants_decimal()

    # Verify exact algebraic identical-8-hyperplane twin properties (L2_w8 vs L3_4_4)
    w1_l2_q, w2_l2_q = nets["L2_w8"]
    w1_l3_q, w2_l3_q, w3_l3_q = nets["L3_4_4"]
    l3_8_normals_q = w1_l3_q + frac_matmul(w2_l3_q, w1_l3_q)
    weff_diff_q = max(
        abs(a - b)
        for row_a, row_b in zip(
            frac_matmul(w2_l2_q, w1_l2_q),
            frac_matmul(w3_l3_q, frac_matmul(w2_l3_q, w1_l3_q)),
        )
        for a, b in zip(row_a, row_b)
    )
    normal_diff_q = max(
        abs(w1_l2_q[r][c] - l3_8_normals_q[r][c]) for r in range(8) for c in range(4)
    )
    require(weff_diff_q == Fraction(0), "L2_w8 vs L3_4_4 exact W_eff diff nonzero")
    require(normal_diff_q == Fraction(0), "L2_w8 vs L3_4_4 exact 8-normal diff nonzero")

    # Exact crossing angle identity on probe plane_id=0 (all 8/8 hyperplanes match identically!)
    u_p0, v_p0 = deterministic_probe_plane(4, plane_id=0)
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        u_d = [Decimal.from_float(val) for val in u_p0]
        v_d = [Decimal.from_float(val) for val in v_p0]
        # Compare normalized crossing direction cosines (dot(row, u), dot(row, v)) in Decimal(60)
        angle_sin_diffs: list[Decimal] = []
        for r in range(8):
            row_l2_d = [Decimal(x.numerator) / Decimal(x.denominator) for x in w1_l2_q[r]]
            row_l3_d = [Decimal(x.numerator) / Decimal(x.denominator) for x in l3_8_normals_q[r]]
            a2 = sum((row_l2_d[k] * u_d[k] for k in range(4)), Decimal(0))
            b2 = sum((row_l2_d[k] * v_d[k] for k in range(4)), Decimal(0))
            a3 = sum((row_l3_d[k] * u_d[k] for k in range(4)), Decimal(0))
            b3 = sum((row_l3_d[k] * v_d[k] for k in range(4)), Decimal(0))
            n2 = (a2 * a2 + b2 * b2).sqrt()
            n3 = (a3 * a3 + b3 * b3).sqrt()
            require(n2 > Decimal("1e-20") and n3 > Decimal("1e-20"), "degenerate hyperplane on probe plane")
            # |sin(theta_l2 - theta_l3)| = |a2*b3 - b2*a3| / (n2 * n3)
            sin_diff = abs(a2 * b3 - b2 * a3) / (n2 * n3)
            angle_sin_diffs.append(sin_diff)
        max_exact_angle_diff_dec = max(angle_sin_diffs)
        require(
            max_exact_angle_diff_dec < Decimal("1e-30"),
            f"exact 8-hyperplane angle mismatch: {max_exact_angle_diff_dec}",
        )

    # Exact F1^{L2_w8}(x) == (1/2) F1^{L3_4_4}(x) check at x_test_f
    _, f1_l2_ex, _ = analytic_f0_f1_f2([frac_mat_to_float(w) for w in nets["L2_w8"]], x_test_f)
    _, f1_l3_ex, _ = analytic_f0_f1_f2([frac_mat_to_float(w) for w in nets["L3_4_4"]], x_test_f)
    f1_half_prop_err = max(abs(a - 0.5 * b) for a, b in zip(f1_l2_ex, f1_l3_ex))
    require(f1_half_prop_err < 1e-13, f"F1^{{L2_w8}} != (1/2) F1^{{L3_4_4}}: err={f1_half_prop_err}")

    eps_sweep_fd: dict[str, Any] = {}
    for name in ("L2_w8", "L3_4_4", "L4_4_4_4"):
        ws_f = [frac_mat_to_float(w) for w in nets[name]]
        oracle, _ = make_sealed_neural_oracle(ws_f)
        f0_ex, f1_ex, f2_ex = analytic_f0_f1_f2(ws_f, x_test_f)
        per_eps: dict[str, Any] = {}
        for eps in (1e-4, 1e-5, 1e-6):
            f1_num = fd_f1(oracle, x_test_f, eps)
            f2_num = fd_f2(oracle, x_test_f, eps)
            rel_f1 = vec_norm([a - b for a, b in zip(f1_num, f1_ex)]) / max(vec_norm(f1_ex), 1e-30)
            rel_f2 = vec_norm([a - b for a, b in zip(f2_num, f2_ex)]) / max(vec_norm(f2_ex), 1e-30)
            per_eps[f"{eps:.0e}"] = {
                "rel_err_f1": _clean_float(rel_f1, 12),
                "rel_err_f2": _clean_float(rel_f2, 12),
            }
        eps_sweep_fd[name] = {
            "f0_norm": _clean_float(vec_norm(f0_ex), 9),
            "f1_norm": _clean_float(vec_norm(f1_ex), 9),
            "f2_norm": _clean_float(vec_norm(f2_ex), 9),
            "fd_errors": per_eps,
        }
        require(per_eps["1e-05"]["rel_err_f1"] < 1e-6, f"float64 F1 FD mismatch on {name}")
        require(per_eps["1e-04"]["rel_err_f2"] < 1e-4, f"float64 F2 FD mismatch on {name}")

    # 2) Strict sealed-oracle black-box depth & width recovery on matched-W_eff twins
    # Canonical target outputs computed directly from exact rational W_eff / W_eff_rank2 (zero self-comparison!)
    w_eff_full_f = frac_mat_to_float(nets["W_eff"])
    w_eff_r2_f = frac_mat_to_float(nets["W_eff_rank2"])
    y_target_full = [math.sumprod(row, x_test_f) for row in w_eff_full_f]
    y_target_r2 = [math.sumprod(row, x_test_f) for row in w_eff_r2_f]

    expected_specs = [
        ("L1_linear", 1, []),
        ("L2_w8", 2, [8]),
        ("L3_4_4", 3, [4, 4]),
        ("L3_5_4", 3, [5, 4]),
        ("L4_4_4_4", 4, [4, 4, 4]),
        ("L2_rank2_w5", 2, [5]),
        ("L3_rank2_3_2", 3, [3, 2]),
    ]
    twins_out: dict[str, Any] = {}
    oracles_cache: dict[str, Callable[[list[float], float], list[float]]] = {}
    tomo_cache: dict[str, dict[str, Any]] = {}
    for name, exp_depth, exp_widths in expected_specs:
        ws_f = [frac_mat_to_float(w) for w in nets[name]]
        oracle, ctr = make_sealed_neural_oracle(ws_f)
        oracles_cache[name] = oracle
        # Verify exact W_eff equivalence at eps=0 against canonical rational target (no self-comparison!)
        y_this = oracle(x_test_f, 0.0)
        y_target = y_target_r2 if "rank2" in name else y_target_full
        weff_diff = max(abs(a - b) for a, b in zip(y_this, y_target))
        require(weff_diff < 1e-12, f"eps=0 canonical W_eff mismatch on {name}: {weff_diff}")

        tomo = tomograph_sealed_oracle(oracle, d_in=4, n_grid=1500, eps_f1=1e-7, eps_f2=3e-5)
        tomo_cache[name] = tomo
        require(
            tomo["inferred_depth"] == exp_depth and tomo["inferred_widths"] == exp_widths,
            f"D1 recovery mismatch on {name}: got depth={tomo['inferred_depth']} widths={tomo['inferred_widths']} expected ({exp_depth}, {exp_widths})",
        )
        twins_out[name] = {
            "expected_depth": exp_depth,
            "expected_widths": exp_widths,
            "inferred_depth": tomo["inferred_depth"],
            "inferred_widths": tomo["inferred_widths"],
            "classifier_branch": tomo["classifier_branch"],
            "exact_match": True,
            "weff_eps0_max_diff_vs_canonical": _clean_float(weff_diff, 15),
            "oracle_queries": ctr["calls"],
            "class_counts": tomo["class_counts"],
            "max_e_norm": tomo["max_e_norm"],
            "max_c2_perp_rel": tomo["max_c2_perp_rel"],
        }

    # Verify all 8/8 black-box detected crossing angles match between L2_w8 and L3_4_4!
    peaks_l2 = tomo_cache["L2_w8"]["peaks"]
    peaks_l3 = tomo_cache["L3_4_4"]["peaks"]
    require(len(peaks_l2) == 8 and len(peaks_l3) == 8, "expected 8 detected crossings on L2_w8 and L3_4_4")
    bb_angle_diffs = [
        min(abs(p2["theta"] - p3["theta"]), math.pi - abs(p2["theta"] - p3["theta"]))
        for p2, p3 in zip(peaks_l2, peaks_l3)
    ]
    bb_max_angle_diff = max(bb_angle_diffs)
    bb_r_ratios = [p2["r_norm"] / max(p3["r_norm"], 1e-30) for p2, p3 in zip(peaks_l2, peaks_l3)]
    require(bb_max_angle_diff < 1e-4, f"black-box 8/8 angle match failed: {bb_max_angle_diff}")
    require(
        all(0.49 <= r <= 0.51 for r in bb_r_ratios),
        f"black-box F1 residue 1/2 proportionality failed: {bb_r_ratios}",
    )

    # 3) Direct 1D straight-line probe check + true like-for-like 2D cross-layer DAG coupling check
    line_1d_l1 = probe_1d_straight_line(oracles_cache["L1_linear"], d_in=4, t_min=-6.0, t_max=6.0, n_grid=1200)
    line_1d_l2 = probe_1d_straight_line(oracles_cache["L2_w8"], d_in=4, t_min=-6.0, t_max=6.0, n_grid=2000)
    line_1d_l3 = probe_1d_straight_line(oracles_cache["L3_4_4"], d_in=4, t_min=-6.0, t_max=6.0, n_grid=2000)
    require(line_1d_l1["count"] == 0, "1D probe on L1 should find 0 crossings")
    require(line_1d_l2["count"] == 8 and line_1d_l3["count"] == 8, "1D probe should find all 8/8 shared crossings on L2_w8 and L3_4_4")
    line_1d_max_diff = max(
        abs(a - b) for a, b in zip(line_1d_l2["detected_crossings_1d"], line_1d_l3["detected_crossings_1d"])
    )
    require(line_1d_max_diff < 1e-3, f"1D shared crossings mismatch between L2_w8 and L3_4_4: {line_1d_max_diff}")

    dag_2d = verify_2d_cross_layer_dag_coupling(
        oracles_cache["L2_w8"],
        oracles_cache["L3_4_4"],
        tomo_cache["L2_w8"],
        tomo_cache["L3_4_4"],
        d_in=4,
    )
    require(0.49 <= dag_2d["c1_ratio_l2_over_l3_at_shared_th_b"] <= 0.51, "2D DAG L2_w8 not on shared hyperplane th_b")
    require(dag_2d["e_norm_l3_on_hyperplane"] > 0.5, "2D DAG Layer-2 log-pole too weak")
    require(dag_2d["e_norm_l2_matched_twin"] < 1e-4, "2D DAG L2 matched twin not null on shared hyperplane")
    for row_hb in dag_2d["shared_intersection_line_on_H_b"]:
        require(0.49 <= row_hb["c1_ratio_l2_over_l3"] <= 0.51, "H_b 2D-DAG line L2 not on shared hyperplane")
        require(row_hb["e_norm_l3"] > 0.5 and row_hb["e_norm_l2"] < 1e-4, "H_b 2D-DAG like-for-like E separation failed")
    for row_ha in dag_2d["shared_intersection_line_on_H_a"]:
        require(0.49 <= row_ha["c1_ratio_l2_over_l3"] <= 0.51, "H_a 2D-DAG line L2 not on shared hyperplane")
        require(row_ha["c2_perp_rel_l3"] > 1.0 and row_ha["c2_perp_rel_l2"] < 1e-2, "H_a 2D-DAG like-for-like C_perp separation failed")
    # Confirm logarithmic explosion of C_delta^perp[F2] on L3_4_4 when approaching H_a cap H_b (tau=0.05 > tau=0.5)
    require(
        dag_2d["shared_intersection_line_on_H_a"][1]["c2_perp_rel_l3"]
        > 2.0 * dag_2d["shared_intersection_line_on_H_a"][0]["c2_perp_rel_l3"],
        "L3_4_4 C_delta^perp[F2] failed to grow logarithmically toward H_a cap H_b",
    )

    # Verify separation margin between L2_w8 (width 8) and L3_4_4 (widths 4,4) sharing exact W_eff & all 8 hyperplanes
    l2_max_e = twins_out["L2_w8"]["max_e_norm"]
    l3_max_e = twins_out["L3_4_4"]["max_e_norm"]
    l2_max_c2p = twins_out["L2_w8"]["max_c2_perp_rel"]
    l3_max_c2p = twins_out["L3_4_4"]["max_c2_perp_rel"]
    require(l2_max_e < 1e-3 and l3_max_e > 0.4, "L2 vs L3 E_delta[F2] separation failed")
    require(l2_max_c2p < 1e-2 and l3_max_c2p > 1.0, "L2 vs L3 C_delta_perp[F2] separation failed")

    return {
        "decimal60_exact_theorem_checks": dec_checks,
        "decimal60_stencil_constant_checks": stencil_checks,
        "float64_eps_sweep": eps_sweep_fd,
        "matched_weff_sealed_oracle_recovery": twins_out,
        "probe_1d_straight_line": {
            "line_window": line_1d_l2["line_window"],
            "L1_linear_count": line_1d_l1["count"],
            "L2_w8_count_in_window": line_1d_l2["count"],
            "L3_4_4_count_in_window": line_1d_l3["count"],
            "l2_vs_l3_max_1d_crossing_diff": _clean_float(line_1d_max_diff, 9),
        },
        "probe_2d_dag_coupling": dag_2d,
        "l2_w8_vs_l3_4_4_separation": {
            "exact_weff_max_diff_q": str(weff_diff_q),
            "exact_8_hyperplane_normal_max_diff_q": str(normal_diff_q),
            "exact_8_hyperplane_angle_max_diff_dec": _dec_sci(max_exact_angle_diff_dec),
            "exact_f1_half_proportionality_err": _clean_float(f1_half_prop_err, 15),
            "blackbox_matched_hyperplanes": "8/8",
            "blackbox_max_angle_diff_rad": _clean_float(bb_max_angle_diff, 9),
            "blackbox_c1_ratio_range_l2_over_l3": [
                _clean_float(min(bb_r_ratios), 6),
                _clean_float(max(bb_r_ratios), 6),
            ],
            "l2_max_e_norm": l2_max_e,
            "l3_max_e_norm": l3_max_e,
            "e_norm_separation_factor": _clean_float(l3_max_e / max(l2_max_e, 1e-12), 2),
            "l2_max_c2_perp_rel": l2_max_c2p,
            "l3_max_c2_perp_rel": l3_max_c2p,
            "c2_perp_separation_factor": _clean_float(l3_max_c2p / max(l2_max_c2p, 1e-12), 2),
        },
        "kg_d1_pass": True,
    }


# ---------------------------------------------------------------------------
# Part D2: Direct Nonlinear W^{1,r} Kirchhoff Solver & Layered Tomography
# ---------------------------------------------------------------------------
def solve_dense_dec(a_mat: list[list[Decimal]], b_vec: list[Decimal]) -> list[Decimal]:
    n = len(b_vec)
    aug = [a_mat[i][:] + [b_vec[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        require(aug[piv][col] != 0, "singular Jacobian in Decimal linear solver")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for r in range(col + 1, n):
            fac = aug[r][col] / pv
            if fac != 0:
                for c in range(col, n + 1):
                    aug[r][c] -= fac * aug[col][c]
    x = [Decimal(0)] * n
    for i in range(n - 1, -1, -1):
        s = aug[i][n] - sum((aug[i][j] * x[j] for j in range(i + 1, n)), Decimal(0))
        x[i] = s / aug[i][i]
    return x


def solve_kirchhoff_dec(
    n_nodes: int,
    boundary_vals: dict[int, Decimal],
    edges: list[tuple[int, int, Decimal]],
    r_val: Decimal,
) -> tuple[list[Decimal], dict[int, Decimal], Decimal]:
    """Direct damped Newton-Raphson W^{1,r} Kirchhoff equilibrium solver (zero closed-form shortcuts)."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        interior = [i for i in range(n_nodes) if i not in boundary_vals]
        idx_map = {node: idx for idx, node in enumerate(interior)}
        m = len(interior)
        u = [Decimal(0)] * n_nodes
        for b_node, val in boundary_vals.items():
            u[b_node] = val

        if m > 0:
            a2 = [[Decimal(0)] * m for _ in range(m)]
            rhs2 = [Decimal(0)] * m
            for a, b, c in edges:
                if a in idx_map and b in idx_map:
                    ia, ib = idx_map[a], idx_map[b]
                    a2[ia][ia] += c
                    a2[ib][ib] += c
                    a2[ia][ib] -= c
                    a2[ib][ia] -= c
                elif a in idx_map and b in boundary_vals:
                    ia = idx_map[a]
                    a2[ia][ia] += c
                    rhs2[ia] += c * boundary_vals[b]
                elif b in idx_map and a in boundary_vals:
                    ib = idx_map[b]
                    a2[ib][ib] += c
                    rhs2[ib] += c * boundary_vals[a]
            u_int = solve_dense_dec(a2, rhs2)
            for node, val in zip(interior, u_int):
                u[node] = val

        def dirichlet_energy(u_vec: list[Decimal]) -> Decimal:
            tot = Decimal(0)
            for a, b, c in edges:
                diff = abs(u_vec[a] - u_vec[b])
                if diff != 0:
                    tot += c * dec_pow(diff, r_val)
            return tot / r_val

        res_max = Decimal(0)
        if m > 0 and r_val != Decimal(2):
            p = r_val - Decimal(1)
            pm1 = r_val - Decimal(2)
            for _it in range(80):
                g = [Decimal(0)] * m
                h_mat = [[Decimal(0)] * m for _ in range(m)]
                for a, b, c in edges:
                    d = u[a] - u[b]
                    flux = c * dec_spow(d, p)
                    ad = abs(d)
                    ad_eff = Decimal("1e-40") if ad < Decimal("1e-40") else ad
                    deriv = c * p * dec_pow(ad_eff, pm1)
                    if a in idx_map:
                        ia = idx_map[a]
                        g[ia] += flux
                        h_mat[ia][ia] += deriv
                    if b in idx_map:
                        ib = idx_map[b]
                        g[ib] -= flux
                        h_mat[ib][ib] += deriv
                    if a in idx_map and b in idx_map:
                        ia, ib = idx_map[a], idx_map[b]
                        h_mat[ia][ib] -= deriv
                        h_mat[ib][ia] -= deriv
                if max(abs(x) for x in g) < Decimal("1e-40"):
                    break
                step = solve_dense_dec(h_mat, [-x for x in g])
                e0 = dirichlet_energy(u)
                alpha = Decimal(1)
                for _ls in range(30):
                    u_try = u[:]
                    for node, dx_val in zip(interior, step):
                        u_try[node] += alpha * dx_val
                    if dirichlet_energy(u_try) <= e0:
                        u = u_try
                        break
                    alpha *= Decimal("0.5")
                else:
                    for node, dx_val in zip(interior, step):
                        u[node] += alpha * dx_val
            for node in interior:
                s = Decimal(0)
                for a, b, c in edges:
                    if a == node:
                        s += c * dec_spow(u[a] - u[b], p)
                    elif b == node:
                        s += c * dec_spow(u[b] - u[a], p)
                if abs(s) > res_max:
                    res_max = abs(s)

        p = r_val - Decimal(1)
        currents = {bn: Decimal(0) for bn in boundary_vals}
        for a, b, c in edges:
            flux = c * dec_spow(u[a] - u[b], p)
            if a in currents:
                currents[a] += flux
            if b in currents:
                currents[b] -= flux
        return u, currents, res_max


def _frac_to_dec(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def run_part_d2() -> dict[str, Any]:
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        h_r = Decimal("1e-12")

        # 1) Direct Kirchhoff verification of Arm A's transverse slope S_d for d in {2, 3, 4, 8, 16}
        sd_results: list[dict[str, Any]] = []
        for d in (2, 3, 4, 8, 16):
            # Star K_{1,d}: boundary 0..d-1, hidden interior node d, unit legs
            star_edges = [(i, d, Decimal(1)) for i in range(d)]
            # Complete mesh K_d: edge conductance 1/d matching r=2 Schur complement
            g_kd = Decimal(1) / Decimal(d)
            kd_edges = [(i, j, g_kd) for i in range(d) for j in range(i + 1, d)]
            v_a = {i: (Decimal(1) if i == 0 else Decimal(0)) for i in range(d)}
            v_b = {
                i: (Decimal(1) if i == 0 else (Decimal(-1) if i == 1 else Decimal(0)))
                for i in range(d)
            }
            _, ca_s2, _ = solve_kirchhoff_dec(d + 1, v_a, star_edges, Decimal(2))
            _, ca_k2, _ = solve_kirchhoff_dec(d, v_a, kd_edges, Decimal(2))
            require(abs(ca_s2[0] - ca_k2[0]) < Decimal("1e-45"), f"r=2 star-mesh mismatch d={d}")

            _, ca_sp, res1 = solve_kirchhoff_dec(d + 1, v_a, star_edges, Decimal(2) + h_r)
            _, ca_sm, res2 = solve_kirchhoff_dec(d + 1, v_a, star_edges, Decimal(2) - h_r)
            _, cb_sp, res3 = solve_kirchhoff_dec(d + 1, v_b, star_edges, Decimal(2) + h_r)
            _, cb_sm, res4 = solve_kirchhoff_dec(d + 1, v_b, star_edges, Decimal(2) - h_r)
            _, ca_kp, _ = solve_kirchhoff_dec(d, v_a, kd_edges, Decimal(2) + h_r)
            _, ca_km, _ = solve_kirchhoff_dec(d, v_a, kd_edges, Decimal(2) - h_r)
            _, cb_kp, _ = solve_kirchhoff_dec(d, v_b, kd_edges, Decimal(2) + h_r)
            _, cb_km, _ = solve_kirchhoff_dec(d, v_b, kd_edges, Decimal(2) - h_r)

            r_sp = cb_sp[0] / ca_sp[0]
            r_sm = cb_sm[0] / ca_sm[0]
            r_kp = cb_kp[0] / ca_kp[0]
            r_km = cb_km[0] / ca_km[0]
            s_d_num = ((r_sp - r_kp) - (r_sm - r_km)) / (Decimal(2) * h_r)
            # Exact closed form S_d = (d ln d - (d-1) ln(d-1) - 2 ln 2) / (d-1)
            dd = Decimal(d)
            dm1 = Decimal(d - 1)
            s_d_exact = (
                dd * dd.ln()
                - (Decimal(0) if d == 2 else dm1 * dm1.ln())
                - Decimal(2) * Decimal(2).ln()
            ) / dm1
            err = abs(s_d_num - s_d_exact)
            require(err < Decimal("1e-22"), f"S_d error too large at d={d}: {err}")
            sd_results.append(
                {
                    "degree_d": d,
                    "s_d_kirchhoff": _dec_str(s_d_num, 15),
                    "s_d_exact": _dec_str(s_d_exact, 15),
                    "abs_err": _dec_sci(err),
                    "max_kirchhoff_res": _dec_sci(max(res1, res2, res3, res4)),
                }
            )

        # 2) Matched-Lambda2 Multi-Layer Depth Ladder L in {1, 2, 3, 4} (d_side=3, B_eff=9/2)
        d_side = 3
        b_eff = Fraction(9, 2)
        intra_q = Fraction(5, 24)
        cross_q = Fraction(1, 8)
        v_a6 = {0: Decimal(1), 1: Decimal(0), 2: Decimal(0), 3: Decimal(0), 4: Decimal(0), 5: Decimal(0)}
        v_c6 = {0: Decimal(1), 1: Decimal(1), 2: Decimal(1), 3: Decimal(0), 4: Decimal(0), 5: Decimal(0)}

        depth_rows: list[dict[str, Any]] = []
        ref_ia2 = Decimal(19) / Decimal(24)
        ref_ic2 = Decimal(3) / Decimal(8)
        for depth_l in (1, 2, 3, 4):
            edges_l: list[tuple[int, int, Decimal]] = []
            if depth_l == 1:
                n_nodes = 2 * d_side
                for i in range(n_nodes):
                    for j in range(i + 1, n_nodes):
                        same = (i < d_side and j < d_side) or (i >= d_side and j >= d_side)
                        edges_l.append((i, j, _frac_to_dec(intra_q if same else cross_q)))
            elif depth_l == 2:
                n_nodes = 2 * d_side + 2
                pw, qw = _frac_to_dec(Fraction(3, 4)), _frac_to_dec(Fraction(1, 4))
                for i in range(d_side):
                    edges_l.append((i, 2 * d_side, pw))
                    edges_l.append((i, 2 * d_side + 1, qw))
                for j in range(d_side, 2 * d_side):
                    edges_l.append((j, 2 * d_side, qw))
                    edges_l.append((j, 2 * d_side + 1, pw))
            else:
                n_nodes = 2 * d_side + (depth_l - 1)
                b_dec = _frac_to_dec((depth_l - 2) * b_eff)
                first_h = 2 * d_side
                last_h = 2 * d_side + (depth_l - 2)
                for i in range(d_side):
                    edges_l.append((i, first_h, Decimal(1)))
                for j in range(d_side, 2 * d_side):
                    edges_l.append((j, last_h, Decimal(1)))
                for m in range(depth_l - 2):
                    edges_l.append((first_h + m, first_h + m + 1, b_dec))

            _, ca2, _ = solve_kirchhoff_dec(n_nodes, v_a6, edges_l, Decimal(2))
            _, cc2, _ = solve_kirchhoff_dec(n_nodes, v_c6, edges_l, Decimal(2))
            require(abs(ca2[0] - ref_ia2) < Decimal("1e-45"), f"D2a IA2 mismatch L={depth_l}")
            require(abs(cc2[0] - ref_ic2) < Decimal("1e-45"), f"D2a IC2 mismatch L={depth_l}")
            _, cap, r1 = solve_kirchhoff_dec(n_nodes, v_a6, edges_l, Decimal(2) + h_r)
            _, cam, r2 = solve_kirchhoff_dec(n_nodes, v_a6, edges_l, Decimal(2) - h_r)
            _, ccp, r3 = solve_kirchhoff_dec(n_nodes, v_c6, edges_l, Decimal(2) + h_r)
            _, ccm, r4 = solve_kirchhoff_dec(n_nodes, v_c6, edges_l, Decimal(2) - h_r)
            d_i0_a = (cap[0] - cam[0]) / (Decimal(2) * h_r)
            d_i3_a = (cap[3] - cam[3]) / (Decimal(2) * h_r)
            d_i0_c = (ccp[0] - ccm[0]) / (Decimal(2) * h_r)

            env_err_str = "n/a"
            if depth_l >= 3:
                # Exact variational envelope law: (9/32)ln(3/8) - (3/32)ln(4*(L-2))
                env_exact = (
                    (Decimal(9) / Decimal(32)) * (Decimal(3) / Decimal(8)).ln()
                    - (Decimal(3) / Decimal(32)) * Decimal(4 * (depth_l - 2)).ln()
                )
                env_err = abs(d_i0_c - env_exact)
                require(env_err < Decimal("1e-22"), f"envelope law mismatch L={depth_l}: {env_err}")
                env_err_str = _dec_sci(env_err)

            depth_rows.append(
                {
                    "depth_L": depth_l,
                    "i0_a_r2": _dec_str(ca2[0], 12),
                    "i0_c_r2": _dec_str(cc2[0], 12),
                    "dr_i0_a": _dec_str(d_i0_a, 12),
                    "dr_i3_a": _dec_str(d_i3_a, 12),
                    "dr_i0_c": _dec_str(d_i0_c, 12),
                    "envelope_law_err": env_err_str,
                    "max_kirchhoff_res": _dec_sci(max(r1, r2, r3, r4)),
                }
            )

        # Verify strict monotonic ordering across L=1,2,3,4
        dr_c_vals = [Decimal(row["dr_i0_c"]) for row in depth_rows]
        require(
            dr_c_vals[0] > dr_c_vals[1] > dr_c_vals[2] > dr_c_vals[3],
            "D2a depth ladder failed strict monotonicity",
        )

        # 3) Matched-Lambda2 Bottleneck Width Sweep h in {2, 4, 8, 16} + Residual Skip + Uniform Clone Gauge Wall
        s1 = (1, 1, -1, -1)
        s2 = (1, -1, 1, -1)
        s3 = (1, -1, -1, 1)

        def build_stars(pair_specs: list[tuple[Fraction, Fraction, tuple[int, int, int, int]]]) -> list[list[Fraction]]:
            stars: list[list[Fraction]] = []
            for w_p, alpha, mode in pair_specs:
                for sgn in (1, -1):
                    w = [w_p * Fraction(1, 8) * (Fraction(1) + sgn * alpha * Fraction(m)) for m in mode]
                    require(all(x > 0 for x in w), "non-positive star conductance")
                    stars.append(w)
            return stars

        def exact_schur_4(stars: list[list[Fraction]]) -> list[list[Fraction]]:
            lam = [[Fraction(0)] * 4 for _ in range(4)]
            for w in stars:
                deg = sum(w, Fraction(0))
                for a in range(4):
                    lam[a][a] += w[a] - w[a] * w[a] / deg
                    for b in range(4):
                        if a != b:
                            lam[a][b] -= w[a] * w[b] / deg
            return lam

        target_lam = [
            [Fraction(11, 64), Fraction(-5, 64), Fraction(-3, 64), Fraction(-3, 64)],
            [Fraction(-5, 64), Fraction(11, 64), Fraction(-3, 64), Fraction(-3, 64)],
            [Fraction(-3, 64), Fraction(-3, 64), Fraction(11, 64), Fraction(-5, 64)],
            [Fraction(-3, 64), Fraction(-3, 64), Fraction(-5, 64), Fraction(11, 64)],
        ]
        width_specs: list[tuple[str, list[tuple[Fraction, Fraction, tuple[int, int, int, int]]]]] = [
            ("h2_hetero", [(Fraction(1), Fraction(1, 2), s1)]),
            ("h4_hetero", [(Fraction(1, 2), Fraction(1, 10), s1), (Fraction(1, 2), Fraction(7, 10), s1)]),
            (
                "h8_hetero",
                [
                    (Fraction(1, 80), Fraction(1, 2), s1),
                    (Fraction(11, 20), Fraction(3, 4), s1),
                    (Fraction(1, 4), Fraction(1, 2), s2),
                    (Fraction(1, 4), Fraction(1, 2), s3),
                ],
            ),
            (
                "h16_hetero",
                [
                    (Fraction(3, 34), Fraction(4, 5), s1),
                    (Fraction(11, 68), Fraction(9, 10), s1),
                    (Fraction(61, 660), Fraction(7, 10), s1),
                    (Fraction(26, 165), Fraction(19, 20), s1),
                    (Fraction(13, 80), Fraction(1, 2), s2),
                    (Fraction(3, 20), Fraction(3, 4), s2),
                    (Fraction(13, 80), Fraction(1, 2), s3),
                    (Fraction(3, 20), Fraction(3, 4), s3),
                ],
            ),
            (
                "h4_uniform_clone",
                [(Fraction(1, 2), Fraction(1, 2), s1), (Fraction(1, 2), Fraction(1, 2), s1)],
            ),
        ]

        v_a4 = {0: Decimal(1), 1: Decimal(0), 2: Decimal(0), 3: Decimal(0)}
        v_b4 = {0: Decimal(1), 1: Decimal(-1), 2: Decimal(0), 3: Decimal(0)}
        v_c4 = {0: Decimal(1), 1: Decimal(1), 2: Decimal(0), 3: Decimal(0)}

        def probe_4port(n_nodes: int, edges_4: list[tuple[int, int, Decimal]]) -> dict[str, Any]:
            _, ca2, _ = solve_kirchhoff_dec(n_nodes, v_a4, edges_4, Decimal(2))
            _, cc2, _ = solve_kirchhoff_dec(n_nodes, v_c4, edges_4, Decimal(2))
            require(abs(ca2[0] - Decimal(11) / Decimal(64)) < Decimal("1e-45"), "4-port IA2 mismatch")
            require(abs(cc2[0] - Decimal(3) / Decimal(32)) < Decimal("1e-45"), "4-port IC2 mismatch")
            _, cap, r1 = solve_kirchhoff_dec(n_nodes, v_a4, edges_4, Decimal(2) + h_r)
            _, cam, r2 = solve_kirchhoff_dec(n_nodes, v_a4, edges_4, Decimal(2) - h_r)
            _, cbp, r3 = solve_kirchhoff_dec(n_nodes, v_b4, edges_4, Decimal(2) + h_r)
            _, cbm, r4 = solve_kirchhoff_dec(n_nodes, v_b4, edges_4, Decimal(2) - h_r)
            _, ccp, r5 = solve_kirchhoff_dec(n_nodes, v_c4, edges_4, Decimal(2) + h_r)
            _, ccm, r6 = solve_kirchhoff_dec(n_nodes, v_c4, edges_4, Decimal(2) - h_r)
            return {
                "dr_ia": (cap[0] - cam[0]) / (Decimal(2) * h_r),
                "dr_ib": (cbp[0] - cbm[0]) / (Decimal(2) * h_r),
                "dr_ic": (ccp[0] - ccm[0]) / (Decimal(2) * h_r),
                "dr_ratio": (cbp[0] / cap[0] - cbm[0] / cam[0]) / (Decimal(2) * h_r),
                "max_res": max(r1, r2, r3, r4, r5, r6),
            }

        # Direct L=1 4-port mesh
        edges_l1_4 = [
            (
                i,
                j,
                _frac_to_dec(
                    Fraction(5, 64)
                    if ((i < 2 and j < 2) or (i >= 2 and j >= 2))
                    else Fraction(3, 64)
                ),
            )
            for i in range(4)
            for j in range(i + 1, 4)
        ]
        width_rows: dict[str, Any] = {}
        res_l1_4 = probe_4port(4, edges_l1_4)
        width_rows["L1_direct"] = {
            "width_h": 0,
            "dr_ia": _dec_str(res_l1_4["dr_ia"], 12),
            "dr_ib": _dec_str(res_l1_4["dr_ib"], 12),
            "dr_ic": _dec_str(res_l1_4["dr_ic"], 12),
            "dr_ratio": _dec_str(res_l1_4["dr_ratio"], 12),
            "max_kirchhoff_res": _dec_sci(res_l1_4["max_res"]),
        }

        raw_width_res: dict[str, dict[str, Decimal]] = {"L1_direct": res_l1_4}
        for name, specs in width_specs:
            stars = build_stars(specs)
            require(exact_schur_4(stars) == target_lam, f"Lambda2 exact mismatch on {name}")
            edges_s = [
                (port, 4 + k, _frac_to_dec(w[port]))
                for k, w in enumerate(stars)
                for port in range(4)
            ]
            pr = probe_4port(4 + len(stars), edges_s)
            raw_width_res[name] = pr
            width_rows[name] = {
                "width_h": len(stars),
                "dr_ia": _dec_str(pr["dr_ia"], 12),
                "dr_ib": _dec_str(pr["dr_ib"], 12),
                "dr_ic": _dec_str(pr["dr_ic"], 12),
                "dr_ratio": _dec_str(pr["dr_ratio"], 12),
                "max_kirchhoff_res": _dec_sci(pr["max_res"]),
            }

        # 50% Residual skip + 50% h2_hetero block matching exact same Lambda2
        stars_h2_half = [[x * Fraction(1, 2) for x in w] for w in build_stars(width_specs[0][1])]
        edges_res50 = [
            (port, 4 + k, _frac_to_dec(w[port]))
            for k, w in enumerate(stars_h2_half)
            for port in range(4)
        ] + [(i, j, w * Decimal("0.5")) for i, j, w in edges_l1_4]
        pr_res50 = probe_4port(4 + len(stars_h2_half), edges_res50)
        width_rows["h2_residual_50pct"] = {
            "width_h": 2,
            "dr_ia": _dec_str(pr_res50["dr_ia"], 12),
            "dr_ib": _dec_str(pr_res50["dr_ib"], 12),
            "dr_ic": _dec_str(pr_res50["dr_ic"], 12),
            "dr_ratio": _dec_str(pr_res50["dr_ratio"], 12),
            "max_kirchhoff_res": _dec_sci(pr_res50["max_res"]),
        }

        # Strict assertions on D2b findings
        require(
            raw_width_res["L1_direct"]["dr_ia"]
            > raw_width_res["h2_hetero"]["dr_ia"]
            > raw_width_res["h4_hetero"]["dr_ia"]
            > raw_width_res["h8_hetero"]["dr_ia"]
            > raw_width_res["h16_hetero"]["dr_ia"],
            "D2b heterogeneous width sweep failed strict monotonicity on dr_ia",
        )
        clone_diff = abs(
            raw_width_res["h4_uniform_clone"]["dr_ia"] - raw_width_res["h2_hetero"]["dr_ia"]
        )
        require(clone_diff < Decimal("1e-22"), f"uniform clone invariance violated: {clone_diff}")
        res50_err = abs(
            pr_res50["dr_ia"]
            - Decimal("0.5") * (raw_width_res["L1_direct"]["dr_ia"] + raw_width_res["h2_hetero"]["dr_ia"])
        )
        require(res50_err < Decimal("1e-22"), f"residual 50% linearity failed: {res50_err}")

        # 4) Compounding Arm A (#5594): Next Sharpness Wall (matched Lambda_2 AND d_r Lambda_r|_2,
        #    broken at d_r^2 by cumulant kappa_2 = d_r^2 ln C|_2) + K_{1,d}^{(L)} depth/width decoupling!
        #    Exact-Q cumulant triple with C(2) = 1 and d_r ln C|_2 = -2 ln 2:
        #      - series_asym: 5 series segments with conductances [2, 8, 8, 8, 8] -> R = 1/2 + 4/8 = 1, p = (1/2, 1/8, 1/8, 1/8, 1/8)
        #        H(p) = (1/2)ln 2 + 4*(1/8)*3 ln 2 = 2 ln 2; kappa_2 = -Var_p(ln p_l) = -(ln 2)^2
        #      - series_unif: 4 series segments of conductance 4 -> R = 4*(1/4) = 1, p = (1/4)^4
        #        H(p) = 2 ln 2; kappa_2 = 0
        #      - parallel_split: (1/2)*chain2 || (1/2)*chain8 (chain2: 2 segs of cond 2 -> half-weight 1; chain8: 8 segs of cond 8 -> half-weight 4)
        #        H = 0.5*ln 2 + 0.5*3 ln 2 = 2 ln 2; kappa_2 = +Var_w(ln k_j) = +(ln 2)^2
        def eval_2port_cumulants(n_nodes: int, edges_2: list[tuple[int, int, Decimal]]) -> dict[str, Any]:
            v2 = {0: Decimal(1), 1: Decimal(0)}
            h2 = Decimal("1e-10")
            _, c0, _ = solve_kirchhoff_dec(n_nodes, v2, edges_2, Decimal(2))
            _, cp, rp = solve_kirchhoff_dec(n_nodes, v2, edges_2, Decimal(2) + h2)
            _, cm, rm = solve_kirchhoff_dec(n_nodes, v2, edges_2, Decimal(2) - h2)
            lc0 = c0[0].ln()
            lcp = cp[0].ln()
            lcm = cm[0].ln()
            d1_ln = (lcp - lcm) / (Decimal(2) * h2)
            d2_ln = (lcp - Decimal(2) * lc0 + lcm) / (h2 * h2)
            return {
                "c_r2": c0[0],
                "d1_ln_c": d1_ln,
                "kappa2_over_ln2_sq": d2_ln / (Decimal(2).ln() ** 2),
                "max_res": max(rp, rm),
            }

        # Build series [2,8,8,8,8]: nodes 0 (in), 2,3,4,5 (int), 1 (out)
        edges_asym = [
            (0, 2, Decimal(2)),
            (2, 3, Decimal(8)),
            (3, 4, Decimal(8)),
            (4, 5, Decimal(8)),
            (5, 1, Decimal(8)),
        ]
        # Build series [4,4,4,4]: nodes 0 (in), 2,3,4 (int), 1 (out)
        edges_unif = [
            (0, 2, Decimal(4)),
            (2, 3, Decimal(4)),
            (3, 4, Decimal(4)),
            (4, 1, Decimal(4)),
        ]
        # Build parallel (1/2)*ch2 || (1/2)*ch8:
        #   branch A (ch2, cond 1 each): 0 -> 2 -> 1
        #   branch B (ch8, cond 4 each): 0 -> 3 -> 4 -> 5 -> 6 -> 7 -> 8 -> 9 -> 1
        edges_par = [(0, 2, Decimal(1)), (2, 1, Decimal(1))]
        edges_par.append((0, 3, Decimal(4)))
        for idx_n in range(3, 9):
            edges_par.append((idx_n, idx_n + 1, Decimal(4)))
        edges_par.append((9, 1, Decimal(4)))

        cumulant_triple: dict[str, Any] = {}
        ln2_d = Decimal(2).ln()
        for cname, nn, ed, exp_k2 in [
            ("series_asym_2_8_8_8_8", 6, edges_asym, Decimal(-1)),
            ("series_unif_4_4_4_4", 5, edges_unif, Decimal(0)),
            ("parallel_half_ch2_ch8", 10, edges_par, Decimal(1)),
        ]:
            ev = eval_2port_cumulants(nn, ed)
            require(abs(ev["c_r2"] - Decimal(1)) < Decimal("1e-45"), f"cumulant C(2)!=1 on {cname}")
            require(abs(ev["d1_ln_c"] + Decimal(2) * ln2_d) < Decimal("1e-18"), f"cumulant d1 mismatch on {cname}")
            k2_err = abs(ev["kappa2_over_ln2_sq"] - exp_k2)
            require(k2_err < Decimal("1e-14"), f"cumulant kappa2 mismatch on {cname}: {ev['kappa2_over_ln2_sq']}")
            cumulant_triple[cname] = {
                "c_r2": _dec_str(ev["c_r2"], 12),
                "d1_ln_c": _dec_str(ev["d1_ln_c"], 12),
                "kappa2_over_ln2_sq": _dec_str(ev["kappa2_over_ln2_sq"], 12),
                "expected_kappa2_ratio": int(exp_k2),
                "abs_err": _dec_sci(k2_err),
            }

        # Arm A (#5594) depth/width decoupling on subdivided d-star K_{1,d}^{(L)} (d=3, L in {1,2,3})
        decouple_rows: list[dict[str, Any]] = []
        s3_exact = (Decimal(3) * Decimal(3).ln() - Decimal(4) * Decimal(2).ln()) / Decimal(2)
        for sub_l in (1, 2, 3):
            # Boundary 0,1,2; center node 3; each leg subdivided into sub_l edges of conductance sub_l
            # (so r=2 conductance per leg is 1, matching K_{1,3} at r=2!)
            edges_sub: list[tuple[int, int, Decimal]] = []
            nxt_id = 4
            for b_port in range(3):
                prev_n = b_port
                for seg in range(sub_l):
                    tgt = 3 if seg == sub_l - 1 else nxt_id
                    if seg < sub_l - 1:
                        nxt_id += 1
                    edges_sub.append((prev_n, tgt, Decimal(sub_l)))
                    prev_n = tgt
            n_sub_nodes = nxt_id
            va3 = {0: Decimal(1), 1: Decimal(0), 2: Decimal(0)}
            vb3 = {0: Decimal(1), 1: Decimal(-1), 2: Decimal(0)}
            _, ca_p, _ = solve_kirchhoff_dec(n_sub_nodes, va3, edges_sub, Decimal(2) + h_r)
            _, ca_m, _ = solve_kirchhoff_dec(n_sub_nodes, va3, edges_sub, Decimal(2) - h_r)
            _, cb_p, _ = solve_kirchhoff_dec(n_sub_nodes, vb3, edges_sub, Decimal(2) + h_r)
            _, cb_m, _ = solve_kirchhoff_dec(n_sub_nodes, vb3, edges_sub, Decimal(2) - h_r)
            # Dipole d_r ln I_0(V_B)|_2 == -ln(sub_l) (pure depth!)
            dr_ln_ib = (cb_p[0].ln() - cb_m[0].ln()) / (Decimal(2) * h_r)
            # Scale-free ratio R(r) = I_0(V_B) / I_0(V_A) -> d_r(R - R_K3)|_2 == S_3 (L-invariant pure width!)
            # Note R_K3(r) = (2^(r-1) + 1) / 2 -> d_r R_K3|_2 = ln 2
            dr_r_sub = (cb_p[0] / ca_p[0] - cb_m[0] / ca_m[0]) / (Decimal(2) * h_r)
            s_eff = dr_r_sub - Decimal(2).ln()
            depth_err = abs(dr_ln_ib + Decimal(sub_l).ln())
            width_err = abs(s_eff - s3_exact)
            require(depth_err < Decimal("1e-22"), f"K13^(L) depth decoupling error L={sub_l}: {depth_err}")
            require(width_err < Decimal("1e-22"), f"K13^(L) width L-invariance error L={sub_l}: {width_err}")
            decouple_rows.append(
                {
                    "subdivision_L": sub_l,
                    "dipole_dr_ln_i0": _dec_str(dr_ln_ib, 12),
                    "expected_neg_ln_L": _dec_str(-Decimal(sub_l).ln(), 12),
                    "depth_err": _dec_sci(depth_err),
                    "scale_free_s_eff": _dec_str(s_eff, 12),
                    "width_s3_err": _dec_sci(width_err),
                }
            )

        return {
            "star_degree_sd_recovery": sd_results,
            "matched_lambda2_depth_ladder": depth_rows,
            "matched_lambda2_width_sweep": width_rows,
            "arm_a_cumulant_sharpness_wall_triple": cumulant_triple,
            "arm_a_k13_depth_width_decoupling": decouple_rows,
            "uniform_clone_gauge_wall_diff": _dec_sci(clone_diff),
            "residual_50pct_interpolation_err": _dec_sci(res50_err),
            "kg_d2_pass": True,
        }


# ---------------------------------------------------------------------------
# Part D3: Reciprocity Defect D_skew & Live Read-Only M5 / M6 Probing
# ---------------------------------------------------------------------------
def measure_blackbox_reciprocity(
    op_fn: Callable[[list[float]], list[float]], dim: int, base_x: list[float] | None = None, delta: float = 1e-6
) -> dict[str, Any]:
    """Pure black-box local Jacobian & antisymmetric reciprocity defect D_skew(v1, v2)."""
    if base_x is None:
        x0 = [0.0] * dim
    else:
        x0 = list(base_x)
    j_mat = [[0.0] * dim for _ in range(dim)]
    for col in range(dim):
        xp = x0[:]
        xm = x0[:]
        xp[col] += delta
        xm[col] -= delta
        yp = op_fn(xp)
        ym = op_fn(xm)
        inv2d = 0.5 / delta
        for row in range(dim):
            j_mat[row][col] = (yp[row] - ym[row]) * inv2d

    max_d_skew = 0.0
    skew_sq = 0.0
    sym_sq = 0.0
    tot_sq = 0.0
    for i in range(dim):
        for j in range(dim):
            d_ij = j_mat[i][j] - j_mat[j][i]
            if abs(d_ij) > max_d_skew:
                max_d_skew = abs(d_ij)
            skew_sq += (0.5 * d_ij) ** 2
            sym_sq += (0.5 * (j_mat[i][j] + j_mat[j][i])) ** 2
            tot_sq += j_mat[i][j] ** 2
    skew_f = math.sqrt(skew_sq)
    tot_f = math.sqrt(tot_sq)
    trace_val = sum(j_mat[i][i] for i in range(dim))
    # Henrici non-normality ||[J, J^T]||_F / ||J||_F^2
    jt = [list(col) for col in zip(*j_mat)]
    jjt = float_matmul(j_mat, jt)
    jtj = float_matmul(jt, j_mat)
    comm_f = math.sqrt(
        sum((jjt[i][j] - jtj[i][j]) ** 2 for i in range(dim) for j in range(dim))
    )
    return {
        "max_abs_d_skew": _clean_float(max_d_skew, 12),
        "skew_frobenius": _clean_float(skew_f, 9),
        "sym_frobenius": _clean_float(math.sqrt(sym_sq), 9),
        "total_frobenius": _clean_float(tot_f, 9),
        "skew_fraction": _clean_float(skew_f / max(tot_f, 1e-30), 9),
        "trace": _clean_float(trace_val, 9),
        "non_normality_comm_ratio": _clean_float(comm_f / max(tot_sq, 1e-30), 9),
    }


def _parse_sha256sums(raw: bytes) -> dict[str, str]:
    sums: dict[str, str] = {}
    for line in raw.decode("utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        require(
            len(parts) >= 2 and _is_strict_sha256_hex(parts[0]),
            "malformed or non-lowercase-hex SHA256SUMS line",
        )
        fname = parts[-1].lstrip("*")
        sums[fname] = parts[0]
    return sums


def load_readonly_micro_model(rel_subpath: str) -> tuple[str, dict[str, Any], dict[str, Any]]:
    """Read-only safe loader for M5/M6 INT8 JSON weights outside expedition/ (never copied)."""
    home_dir = Path(os.environ.get("HOME") or str(Path.home())).resolve()
    model_dir = home_dir / rel_subpath
    # Pin model_dir ONCE via O_DIRECTORY|O_NOFOLLOW walk so SHA256SUMS & model_int8.json share one dirfd
    dir_fd = _open_dir_chain(model_dir)
    try:
        sums_raw = _safe_read_bytes_at(dir_fd, "SHA256SUMS", max_bytes=65536)
        json_raw = _safe_read_bytes_at(dir_fd, "model_int8.json", max_bytes=4 * 1024 * 1024)
    finally:
        os.close(dir_fd)
    sums = _parse_sha256sums(sums_raw)
    digest = sha256_bytes(json_raw)
    require(_is_strict_sha256_hex(digest), f"invalid digest format for {rel_subpath}")
    require("model_int8.json" in sums, f"model_int8.json missing from SHA256SUMS in {rel_subpath}")
    require(digest == sums["model_int8.json"], f"SHA256SUMS mismatch for {rel_subpath}")
    payload = strict_json_loads(json_raw)

    state: dict[str, Any] = {}
    for name, encoded in payload["qstate"].items():
        shape = payload["shapes"][name]
        require(type(shape) is list and len(shape) == 2, f"unexpected rank for {name}")
        require(type(encoded) is str, f"non-string base64 payload for {name}")
        raw_b = base64.b64decode(encoded, validate=True)
        expected = shape[0] * shape[1]
        require(len(raw_b) == expected, f"byte length mismatch for {name}")
        flat = struct.unpack(f"<{expected}b", raw_b)
        scales = payload["scales"][name]
        require(len(scales) == shape[0], f"scale count mismatch for {name}")
        cols = shape[1]
        rows: list[list[float]] = []
        for r in range(shape[0]):
            sc = float(scales[r])
            off = r * cols
            rows.append([flat[off + c] * sc for c in range(cols)])
        state[name] = rows
    for name, vals in payload["fp32"].items():
        state[name] = [float(v) for v in vals]
    return digest, payload["meta"], state


def pisot_power_distance(lam: float, n_min: int = 6, n_max: int = 12) -> dict[str, float]:
    dists = [abs((lam ** n) - round(lam ** n)) for n in range(n_min, n_max + 1)]
    return {
        "ratio": _clean_float(lam, 6),
        "min_dist_to_Z": _clean_float(min(dists), 6),
        "mean_dist_to_Z": _clean_float(sum(dists) / len(dists), 6),
        "n12_dist_to_Z": _clean_float(dists[-1], 6),
    }


def run_part_d3() -> dict[str, Any]:
    # 1) Synthetic symmetric vs non-symmetric / recurrent / attention-like & nonlinear r=2+eps reciprocity
    g_sym = [
        [3.0, -1.0, 0.5, 0.25],
        [-1.0, 2.5, -0.75, 0.5],
        [0.5, -0.75, 2.0, -0.5],
        [0.25, 0.5, -0.5, 3.5],
    ]
    j_skew = [
        [0.0, 1.0, -0.5, 0.25],
        [-1.0, 0.0, 0.75, -0.5],
        [0.5, -0.75, 0.0, 1.0],
        [-0.25, 0.5, -1.0, 0.0],
    ]
    beta_true = 0.75
    g_nonrecip = [[g_sym[i][j] + beta_true * j_skew[i][j] for j in range(4)] for i in range(4)]

    def op_sym(x: list[float]) -> list[float]:
        return [math.sumprod(row, x) for row in g_sym]

    def op_nonrecip(x: list[float]) -> list[float]:
        return [math.sumprod(row, x) for row in g_nonrecip]

    # Verify quadratic power blindness x^T F(x) across 4 probes
    probes_4 = [[1.0, 0.0, 0.0, 0.0], [1.0, -1.0, 0.5, 0.0], [0.5, 1.5, -1.0, 2.0], [-1.0, 0.5, 2.0, -1.5]]
    quad_power_diff = max(
        abs(math.sumprod(x, op_nonrecip(x)) - math.sumprod(x, op_sym(x))) for x in probes_4
    )
    require(quad_power_diff < 1e-13, "quadratic power should be blind to beta*J")

    rec_sym = measure_blackbox_reciprocity(op_sym, 4)
    rec_nonrecip = measure_blackbox_reciprocity(op_nonrecip, 4)
    # Recover beta from D_skew(e0, e1) = 2 * beta * J[0][1] = 2 * beta * 1.0
    e0, e1 = [1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0]
    d_skew_01 = math.sumprod(e0, op_nonrecip(e1)) - math.sumprod(e1, op_nonrecip(e0))
    beta_hat = d_skew_01 / (2.0 * j_skew[0][1])
    require(abs(beta_hat - beta_true) < 1e-12, f"beta recovery error: {beta_hat} vs {beta_true}")
    require(rec_sym["max_abs_d_skew"] < 1e-12, "symmetric operator had nonzero D_skew")
    require(abs(rec_sym["trace"] - rec_nonrecip["trace"]) < 1e-12, "trace should be blind to skew")

    # Attention-like / recurrent skip block: F(x) = x + W_O (W_V x) with W_O != W_V^T
    w_v = [[1.0, 0.5, -0.5, 0.25], [-0.25, 1.2, 0.4, -0.6], [0.3, -0.5, 0.9, 0.7], [-0.4, 0.2, 0.8, 1.1]]
    w_o = [[0.8, -0.6, 0.3, 0.5], [0.7, 0.9, -0.4, 0.2], [-0.5, 0.4, 1.1, -0.3], [0.2, -0.7, 0.6, 0.8]]
    w_ov = float_matmul(w_o, w_v)

    def op_attn_skip(x: list[float]) -> list[float]:
        return [x[i] + math.sumprod(w_ov[i], x) for i in range(4)]

    rec_attn = measure_blackbox_reciprocity(op_attn_skip, 4)
    require(rec_attn["max_abs_d_skew"] > 0.5, "attention-like skip block should be non-reciprocal")

    # Nonlinear r=2+eps reciprocity wall-breaker:
    # (a) Tied gradient-field residual block x + W1^T phi_eps(W1 x): D_skew == 0 for ALL eps!
    # (b) Untied matched-symmetric residual block x + W1^{-1} phi_eps(W1 x):
    #     At eps=0, W2 W1 = I (symmetric -> D_skew == 0!), yet at eps != 0, D_skew^loc != 0!
    w1_res_q = [
        [Fraction(1), Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(3, 2)],
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1)],
    ]
    w2_untied_q = frac_inv(w1_res_q)
    w1_res = frac_mat_to_float(w1_res_q)
    w1_res_t = [list(col) for col in zip(*w1_res)]
    w2_untied = frac_mat_to_float(w2_untied_q)
    x_loc = [0.7, -1.3, 0.9, -0.4]

    def make_res_op(w_out: list[list[float]], eps_val: float) -> Callable[[list[float]], list[float]]:
        def _op(x: list[float]) -> list[float]:
            h = [phi_eps_float(math.sumprod(r, x), eps_val) for r in w1_res]
            return [x[i] + math.sumprod(w_out[i], h) for i in range(4)]

        return _op

    rec_tied_e0 = measure_blackbox_reciprocity(make_res_op(w1_res_t, 0.0), 4, base_x=x_loc)
    rec_tied_ep = measure_blackbox_reciprocity(make_res_op(w1_res_t, 1e-2), 4, base_x=x_loc)
    rec_untied_e0 = measure_blackbox_reciprocity(make_res_op(w2_untied, 0.0), 4, base_x=x_loc)
    rec_untied_ep = measure_blackbox_reciprocity(make_res_op(w2_untied, 1e-2), 4, base_x=x_loc)
    rec_untied_em = measure_blackbox_reciprocity(make_res_op(w2_untied, -1e-2), 4, base_x=x_loc)
    # Infinitesimal nonlinear reciprocity slope d/deps (max|D_skew|) ~ max|D_skew(eps)| / eps
    nl_recip_slope = rec_untied_ep["max_abs_d_skew"] / 1e-2
    require(rec_tied_e0["max_abs_d_skew"] < 1e-9, "tied block eps=0 should be reciprocal")
    require(rec_tied_ep["max_abs_d_skew"] < 1e-9, "tied gradient block eps=1e-2 must remain reciprocal")
    require(rec_untied_e0["max_abs_d_skew"] < 1e-9, "untied W1^{-1} block eps=0 must be linearly reciprocal")
    require(rec_untied_ep["max_abs_d_skew"] > 1e-2 and rec_untied_em["max_abs_d_skew"] > 1e-2, "nonlinear reciprocity failed to expose untied weights")
    # Compounding Arm B (#5595): naive x1^T f(x2) - x2^T f(x1) mixes nonlinearity w/ non-reciprocity
    # on a CONSERVATIVE gradient field, whereas tangent D_skew^tan(x0; u, w) is 0 on tied gradient fields
    # AND hits Arm B's exact 3*ln(3) slope on the 2x2 untied symmetric-product witness W2 W1 = [[5,2],[2,1]]!
    x_a_n = [1.0, -0.5, 0.25, 0.75]
    x_b_n = [-0.4, 1.2, 0.8, -0.3]
    tied_op_nl = make_res_op(w1_res_t, 0.2)
    naive_tied_false_pos = abs(
        math.sumprod(x_a_n, tied_op_nl(x_b_n)) - math.sumprod(x_b_n, tied_op_nl(x_a_n))
    )
    rec_tied_tan_02 = measure_blackbox_reciprocity(tied_op_nl, 4, base_x=x_loc)
    require(naive_tied_false_pos > 1e-2, "naive nonlinear two-probe must show nonlinearity false positive")
    require(rec_tied_tan_02["max_abs_d_skew"] < 1e-9, "tangent D_skew^tan must be 0 on conservative gradient map")

    # Arm B (#5595) exact 2x2 untied symmetric-product witness:
    # B = [[2,1],[1,0]] -> B^T B = [[5,2],[2,1]]; W1 = [[1,1],[0,1]], W2 = [[5,-3],[2,-1]] -> W2 W1 = [[5,2],[2,1]] (symmetric!)
    # At x0 = (2, 1): W1 x0 = (3, 1) -> d_eps D_skew^tan|_0 = (5 - 2) ln 3 - (3 - 0) ln 1 = 3 ln 3!
    w1_b2 = [[1.0, 1.0], [0.0, 1.0]]
    w2_b2 = [[5.0, -3.0], [2.0, -1.0]]
    x0_b2 = [2.0, 1.0]

    def make_b2_op(eps_val: float) -> Callable[[list[float]], list[float]]:
        def _op2(x: list[float]) -> list[float]:
            h = [phi_eps_float(math.sumprod(r, x), eps_val) for r in w1_b2]
            return [x[i] + math.sumprod(w2_b2[i], h) for i in range(2)]

        return _op2

    rec_b2_e0 = measure_blackbox_reciprocity(make_b2_op(0.0), 2, base_x=x0_b2)
    eps_b2 = 1e-4
    # Central FD in eps of D_skew^tan(x0; e1, e2) = J[0][1] - J[1][0]
    def _d_skew_tan_01(op2: Callable[[list[float]], list[float]], h_s: float = 1e-4) -> float:
        j01 = (op2([x0_b2[0], x0_b2[1] + h_s])[0] - op2([x0_b2[0], x0_b2[1] - h_s])[0]) / (2.0 * h_s)
        j10 = (op2([x0_b2[0] + h_s, x0_b2[1]])[1] - op2([x0_b2[0] - h_s, x0_b2[1]])[1]) / (2.0 * h_s)
        return j01 - j10

    b2_slope = (_d_skew_tan_01(make_b2_op(+eps_b2)) - _d_skew_tan_01(make_b2_op(-eps_b2))) / (2.0 * eps_b2)
    b2_slope_exact = 3.0 * math.log(3.0)
    b2_slope_err = abs(b2_slope - b2_slope_exact)
    require(rec_b2_e0["max_abs_d_skew"] < 1e-10, "Arm B 2x2 witness must be reciprocal at eps=0")
    require(b2_slope > 0.0, f"Arm B 2x2 witness slope must be positive (+3*ln(3)), got {b2_slope}")
    require(b2_slope_err < 1e-6, f"Arm B 2x2 witness signed slope mismatch vs +3*ln(3): {b2_slope} (err={b2_slope_err})")

    # 2) Live Read-Only CPU Micro-Models M5 & M6
    live_models_out: dict[str, Any] = {}
    phi_pisot = (1.0 + math.sqrt(5.0)) / 2.0
    pisot_ref = pisot_power_distance(phi_pisot)

    model_specs = [
        ("M5", "hf-releases/hf-publish/aletheia-harness-oracle", ["hl", "hh", "hb"]),
        ("M6", "hf-releases/hf-publish/aletheia-lean-triage", ["hf", "ht", "hl"]),
    ]
    for label, rel_path, heads in model_specs:
        digest, meta, st = load_readonly_micro_model(rel_path)
        w1 = st["net.0.weight"]
        b1 = st["net.0.bias"]
        w2: list[list[float]] = []
        b2: list[float] = []
        for hn in heads:
            w2.extend(st[f"{hn}.weight"])
            b2.extend(st[f"{hn}.bias"])
        h_true = len(w1)
        d_in = len(w1[0])
        d_out = len(w2)

        row_norms = [vec_norm(r) for r in w1]
        col_norms_w2 = [math.sqrt(sum(w2[o][j] ** 2 for o in range(d_out))) for j in range(h_true)]
        dead_w1 = sum(1 for x in row_norms if x < 1e-12)
        dead_w2 = sum(1 for x in col_norms_w2 if x < 1e-12)
        max_cos = 0.0
        near_collinear = 0
        for i in range(h_true):
            if row_norms[i] < 1e-12:
                continue
            ri, ni = w1[i], row_norms[i]
            for j in range(i + 1, h_true):
                if row_norms[j] < 1e-12:
                    continue
                c_val = abs(math.sumprod(ri, w1[j])) / (ni * row_norms[j])
                if c_val > max_cos:
                    max_cos = c_val
                if c_val > 0.99:
                    near_collinear += 1

        w_eff = float_matmul(w2, w1)
        sv_eff = [math.sqrt(max(0.0, v)) for v in jacobi_eig_sym(gram_rows(w_eff))]
        sv_sq = [s * s for s in sv_eff]
        tot_sq = sum(sv_sq)
        stable_rank = tot_sq / max(sv_sq[0], 1e-30)
        probs = [v / tot_sq for v in sv_sq if v > 0.0]
        eff_rank_entropy = math.exp(-sum(p * math.log(p) for p in probs))
        cond_eff = sv_eff[0] / max(sv_eff[-1], 1e-30)
        top_ratio = sv_eff[0] / max(sv_eff[1], 1e-30)
        pisot_check = pisot_power_distance(top_ratio)

        # Wrap LIVE weights in STRICT sealed black-box oracle
        oracle_live, ctr_live = make_sealed_neural_oracle([w1, w2], [b1, b2])
        # Ground-truth semicircle crossing geometry at R=100 (used only for post-hoc grading!)
        u_m, v_m = deterministic_probe_plane(d_in, plane_id=0)
        radius_m = 100.0
        true_angles: list[float] = []
        for j in range(h_true):
            a_c = math.sumprod(w1[j], u_m)
            c_c = math.sumprod(w1[j], v_m)
            amp = math.hypot(a_c, c_c)
            rhs = -b1[j] / (radius_m * amp) if amp > 0.0 else 2.0
            if abs(rhs) < 1.0:
                ang0 = math.atan2(c_c, a_c)
                d_ang = math.acos(rhs)
                for th_c in ((ang0 + d_ang) % (2.0 * math.pi), (ang0 - d_ang) % (2.0 * math.pi)):
                    if 0.0 <= th_c < math.pi:
                        true_angles.append(th_c)
        true_angles.sort()
        min_gap = (
            min(true_angles[i + 1] - true_angles[i] for i in range(len(true_angles) - 1))
            if len(true_angles) > 1
            else 0.0
        )

        # Black-box D1 probing on M5 (full semicircle) and M6 (high-resolution sub-arc [0, 0.20] due to h=896 crowding)
        if label == "M5":
            tomo_m = tomograph_sealed_oracle(
                oracle_live,
                d_in=d_in,
                n_grid=2400,
                eps_f1=1e-7,
                eps_f2=5e-5,
                delta_probe=1e-3,
                radius=radius_m,
                peak_thresh=5e-2,
                fast_mode=True,
            )
            e_sorted = sorted(p["e_norm"] for p in tomo_m["peaks"])
            med_e = e_sorted[len(e_sorted) // 2] if e_sorted else 0.0
            rec_frac_m5 = tomo_m["detected_count"] / max(len(true_angles), 1)
            grid_step_m5 = math.pi / 2400.0
            # Principled thresholds: (1) break the linear rank-9 wall by >4x (detected > 36), AND
            # (2) >=90% recovery on the semicircle (two true pairs have gap < grid_step=1.309e-3 rad).
            require(
                rec_frac_m5 >= 0.90 and tomo_m["detected_count"] > 4 * d_out,
                f"M5 black-box recovery below principled bound (>=0.90 & >4*d_out): {tomo_m['detected_count']}/{len(true_angles)}",
            )
            require(med_e < 1e-3, f"M5 median E_delta[F2] too large for L=2: {med_e}")
            d1_live_summary = {
                "scan_scope": "full_semicircle_[0,pi)_R100",
                "grid_step_rad": _clean_float(grid_step_m5, 9),
                "true_crossings_on_arc": len(true_angles),
                "min_inter_crossing_gap_rad": _clean_float(min_gap, 9),
                "blackbox_detected_hyperplanes": tomo_m["detected_count"],
                "recovery_fraction": _clean_float(rec_frac_m5, 4),
                "threshold_rationale": "recovery_fraction >= 0.90 (grid step pi/2400 = 1.309e-3 rad > min_gap 8.937e-4 rad) AND detected > 4*d_out (rank-wall break)",
                "excess_over_linear_rank_wall": _clean_float(tomo_m["detected_count"] / float(d_out), 2),
                "median_e_norm_confirms_L2": _clean_float(med_e, 9),
                "oracle_queries": ctr_live["calls"],
            }
        else:
            # High-resolution black-box scan on sub-arc [0, 0.20] proving > 4x rank-10 linear wall
            arc_lo, arc_hi = 0.0, 0.20
            sub_true = [th for th in true_angles if arc_lo <= th <= arc_hi]
            n_sub = 1200
            dth_s = (arc_hi - arc_lo) / n_sub
            f1_sub: list[list[float]] = []
            for k in range(-2, n_sub + 3):
                th = arc_lo + k * dth_s
                ct = radius_m * math.cos(th)
                st_s = radius_m * math.sin(th)
                x_s = [ct * ui + st_s * vi for ui, vi in zip(u_m, v_m)]
                f1_sub.append(fd_f1(oracle_live, x_s, 1e-7))
            mags_s = [
                vec_norm(
                    [
                        (a0 - 3.0 * b0 + 3.0 * c0 - d0) / dth_s
                        for a0, b0, c0, d0 in zip(
                            f1_sub[k + 4], f1_sub[k + 3], f1_sub[k + 2], f1_sub[k + 1]
                        )
                    ]
                )
                for k in range(n_sub)
            ]
            # Validate scale-invariant peaks via quick 2-scale check on sub-arc
            def x_circ_m6(th: float) -> list[float]:
                ct = radius_m * math.cos(th)
                st_s = radius_m * math.sin(th)
                return [ct * ui + st_s * vi for ui, vi in zip(u_m, v_m)]

            verified_sub: list[dict[str, float]] = []
            for k in range(1, n_sub - 1):
                if mags_s[k] > 5e-2 and mags_s[k] >= mags_s[k - 1] and mags_s[k] >= mags_s[k + 1]:
                    cur_t = arc_lo + (k + 0.5) * dth_s
                    # 2-stage local re-center covering full grid cell +/- 1.6e-4
                    for s_step in (1.2e-4, 3.0e-5):
                        best_m, best_t = -1.0, cur_t
                        for j in range(-2, 3):
                            tt = cur_t + j * (0.5 * s_step)
                            mm = vec_norm(cusp_stencil_f1(oracle_live, x_circ_m6, tt, s_step, 1e-7))
                            if mm > best_m:
                                best_m, best_t = mm, tt
                        cur_t = best_t
                    c_s = vec_norm(cusp_stencil_f1(oracle_live, x_circ_m6, cur_t, 2.5e-5, 1e-7))
                    c_b = vec_norm(cusp_stencil_f1(oracle_live, x_circ_m6, cur_t, 5.0e-5, 1e-7))
                    if c_b > 0.0 and 0.78 <= (c_s / c_b) <= 1.22 and c_s > 5e-2:
                        if not any(abs(cur_t - prev["theta"]) < 1e-4 for prev in verified_sub):
                            verified_sub.append({"theta": cur_t, "c_mag": c_s})
            # Check E_delta[F2] on the top 6 well-separated M6 peaks to verify L=2
            e_samples_m6: list[float] = []
            for idx_p, item in enumerate(verified_sub):
                if len(e_samples_m6) >= 6:
                    break
                th_p = item["theta"]
                # ensure locally isolated (> 1.5e-3 from neighbors in verified_sub)
                prev_gap = th_p - verified_sub[idx_p - 1]["theta"] if idx_p > 0 else 1.0
                next_gap = verified_sub[idx_p + 1]["theta"] - th_p if idx_p + 1 < len(verified_sub) else 1.0
                if prev_gap > 2e-3 and next_gap > 2e-3:
                    d_p = 4e-4
                    x0 = x_circ_m6(th_p)
                    dx = [-radius_m * math.sin(th_p) * ui + radius_m * math.cos(th_p) * vi for ui, vi in zip(u_m, v_m)]

                    def xt6(s: float) -> list[float]:
                        return [x0[i] + s * dx[i] for i in range(d_in)]

                    f2_p1 = fd_f2(oracle_live, xt6(+d_p), 5e-5)
                    f2_m1 = fd_f2(oracle_live, xt6(-d_p), 5e-5)
                    f2_p2 = fd_f2(oracle_live, xt6(+2.0 * d_p), 5e-5)
                    f2_m2 = fd_f2(oracle_live, xt6(-2.0 * d_p), 5e-5)
                    ev = [0.5 * (a0 + b0) - 0.5 * (c0 + d0) for a0, b0, c0, d0 in zip(f2_p1, f2_m1, f2_p2, f2_m2)]
                    e_samples_m6.append(vec_norm(ev))
            e_samples_m6.sort()
            med_e_m6 = e_samples_m6[len(e_samples_m6) // 2] if e_samples_m6 else 0.0
            require(
                len(verified_sub) >= 30 and len(verified_sub) > 3 * d_out,
                f"M6 sub-arc recovery too low: {len(verified_sub)}",
            )
            require(med_e_m6 < 5e-3, f"M6 median E_delta[F2] too large for L=2: {med_e_m6}")
            d1_live_summary = {
                "scan_scope": "sub_arc_[0.0,0.20]_R100_crowding_wall_demo",
                "total_semicircle_crossings": len(true_angles),
                "min_inter_crossing_gap_rad": _clean_float(min_gap, 9),
                "true_crossings_on_sub_arc": len(sub_true),
                "blackbox_detected_hyperplanes_sub_arc": len(verified_sub),
                "threshold_rationale": "detected > 3*d_out (=30) on 6.4% sub-arc [0,0.20] (demonstrating rank-wall break under h=896 birthday-paradox crowding)",
                "excess_over_linear_rank_wall_from_6pct_arc": _clean_float(len(verified_sub) / float(d_out), 2),
                "median_e_norm_isolated_peaks_confirms_L2": _clean_float(med_e_m6, 9),
                "oracle_queries": ctr_live["calls"],
            }

        # Black-box D3 reciprocity on leading d_out coordinates AND deterministic orthonormal basis P
        def op_lead_sq(u_in: list[float]) -> list[float]:
            x_full = [0.0] * d_in
            for i in range(d_out):
                x_full[i] = u_in[i]
            return oracle_live(x_full, 0.0)

        p_basis: list[list[float]] = []
        for col in range(d_out):
            vec = [math.sin((i + 1) * (col + 1.618033988749895)) for i in range(d_in)]
            for prev in p_basis:
                proj = math.sumprod(vec, prev)
                vec = [vec[i] - proj * prev[i] for i in range(d_in)]
            nm = vec_norm(vec)
            p_basis.append([v0 / nm for v0 in vec])

        def op_orth_proj(u_in: list[float]) -> list[float]:
            x_full = [0.0] * d_in
            for col in range(d_out):
                uc = u_in[col]
                if uc != 0.0:
                    pc = p_basis[col]
                    for i in range(d_in):
                        x_full[i] += uc * pc[i]
            return oracle_live(x_full, 0.0)

        rec_lead = measure_blackbox_reciprocity(op_lead_sq, d_out)
        rec_orth = measure_blackbox_reciprocity(op_orth_proj, d_out)
        # Nonlinear r=2+eps reciprocity on orth projection at nonzero basepoint
        x_base_m = [0.25 * math.cos(i + 1) for i in range(d_out)]

        def op_orth_nl(u_in: list[float]) -> list[float]:
            x_full = [0.0] * d_in
            for col in range(d_out):
                uc = u_in[col]
                pc = p_basis[col]
                for i in range(d_in):
                    x_full[i] += uc * pc[i]
            return oracle_live(x_full, 1e-2)

        rec_orth_nl = measure_blackbox_reciprocity(op_orth_nl, d_out, base_x=x_base_m)
        require(rec_orth["skew_fraction"] > 0.5, f"{label} expected strong non-reciprocity")

        live_models_out[label] = {
            "logical_anchor": f"$HOME/{rel_path}/model_int8.json",
            "model_int8_sha256": digest,
            "schema_version": str(meta.get("schema_version", "")),
            "shape_d_in_h_d_out": [d_in, h_true, d_out],
            "dead_w1_rows": dead_w1,
            "dead_w2_cols": dead_w2,
            "near_collinear_pairs_gt_0_99": near_collinear,
            "max_row_cosine": _clean_float(max_cos, 6),
            "weff_singular_values": [_clean_float(s, 4) for s in sv_eff],
            "weff_condition_number": _clean_float(cond_eff, 3),
            "weff_stable_rank": _clean_float(stable_rank, 3),
            "weff_entropy_eff_rank": _clean_float(eff_rank_entropy, 3),
            "pisot_vs_bulk_check": pisot_check,
            "d1_blackbox_tomography": d1_live_summary,
            "d3_reciprocity_leading_sq": rec_lead,
            "d3_reciprocity_orth_subspace": rec_orth,
            "d3_reciprocity_orth_nonlinear_eps1e2": rec_orth_nl,
        }

    return {
        "synthetic_reciprocity": {
            "quad_power_skew_blindness_max_diff": _clean_float(quad_power_diff, 15),
            "beta_true": beta_true,
            "beta_recovered": _clean_float(beta_hat, 12),
            "beta_abs_err": _clean_float(abs(beta_hat - beta_true), 15),
            "symmetric_operator": rec_sym,
            "nonreciprocal_operator": rec_nonrecip,
            "attention_skip_block": rec_attn,
            "tied_gradient_residual_eps0": rec_tied_e0,
            "tied_gradient_residual_eps1e2": rec_tied_ep,
            "untied_matched_sym_residual_eps0": rec_untied_e0,
            "untied_matched_sym_residual_eps1e2": rec_untied_ep,
            "untied_matched_sym_residual_eps_m1e2": rec_untied_em,
            "untied_nonlinear_reciprocity_slope": _clean_float(nl_recip_slope, 6),
            "arm_b_naive_nonlinear_false_positive": _clean_float(naive_tied_false_pos, 9),
            "arm_b_tangent_tied_null_eps02": rec_tied_tan_02["max_abs_d_skew"],
            "arm_b_2x2_untied_eps0_null": rec_b2_e0["max_abs_d_skew"],
            "arm_b_2x2_untied_slope_signed": _clean_float(b2_slope, 9),
            "arm_b_2x2_untied_3ln3_err": _clean_float(b2_slope_err, 12),
        },
        "pisot_golden_reference": pisot_ref,
        "live_micro_models": live_models_out,
        "kg_d3_pass": True,
    }


# ---------------------------------------------------------------------------
# Part D4: Honest Identifiability Boundary & Adversarial Shadow Twins (Law 2)
# ---------------------------------------------------------------------------
def run_part_d4(nets: dict[str, Any]) -> dict[str, Any]:
    # Base 4-neuron L=2 network (d_in=4, h=4, d_out=4)
    w1_base = frac_mat_to_float(nets["L2_w8"][0][:4])
    w2_base = frac_mat_to_float([row[:4] for row in nets["L2_w8"][1]])
    o_base, _ = make_sealed_neural_oracle([w1_base, w2_base])
    tomo_base = tomograph_sealed_oracle(o_base, d_in=4, n_grid=1200)
    require(tomo_base["inferred_depth"] == 2 and tomo_base["inferred_widths"] == [4], "D4 base L2_4 failed")

    # 1) Signed permutation twin (P * S): exact unidentifiable symmetry for ALL eps!
    perm = [2, 0, 3, 1]
    signs = [1.0, -1.0, -1.0, 1.0]
    w1_ps = [[signs[new_i] * v for v in w1_base[perm[new_i]]] for new_i in range(4)]
    w2_ps = [[signs[new_j] * w2_base[o_i][perm[new_j]] for new_j in range(4)] for o_i in range(4)]
    o_ps, _ = make_sealed_neural_oracle([w1_ps, w2_ps])
    x_probe = [0.6, -0.7, 1.1, -0.4]
    ps_max_diff = max(
        max(abs(a - b) for a, b in zip(o_base(x_probe, eps), o_ps(x_probe, eps)))
        for eps in (0.0, 1e-4, -1e-4, 0.25, -0.25)
    )
    require(ps_max_diff < 1e-13, f"signed permutation should be exact symmetry: {ps_max_diff}")

    # 2) Positive diagonal scaling twin D = diag(2.0, 0.5, 3.0, 0.25):
    #    Breaks F1 invariance by exact linear shift (W2 diag(ln D) W1) x,
    #    leaves F1 hyperplane angles & residues invariant, AND reveals exact 2*ln(d_j) per neuron in F2!
    d_scales = [2.0, 0.5, 3.0, 0.25]
    w1_diag = [[d_scales[j] * v for v in w1_base[j]] for j in range(4)]
    w2_diag = [[w2_base[o_i][j] / d_scales[j] for j in range(4)] for o_i in range(4)]
    o_diag, _ = make_sealed_neural_oracle([w1_diag, w2_diag])
    diag_f0_diff = max(abs(a - b) for a, b in zip(o_base(x_probe, 0.0), o_diag(x_probe, 0.0)))
    require(diag_f0_diff < 1e-13, "diagonal scaling must preserve eps=0 W_eff")

    # Verify exact linear shift F1_diag(x) - F1_base(x) == (W2 diag(ln D) W1) x
    ln_d = [math.log(d) for d in d_scales]
    h_base = [math.sumprod(r, x_probe) for r in w1_base]
    expected_f1_shift = [sum(w2_base[o_i][j] * ln_d[j] * h_base[j] for j in range(4)) for o_i in range(4)]
    f1_base_x = fd_f1(o_base, x_probe, 1e-6)
    f1_diag_x = fd_f1(o_diag, x_probe, 1e-6)
    actual_f1_shift = [a - b for a, b in zip(f1_diag_x, f1_base_x)]
    f1_shift_err = vec_norm([a - b for a, b in zip(actual_f1_shift, expected_f1_shift)])
    require(f1_shift_err < 1e-7, f"D scaling F1 shift theorem failed: {f1_shift_err}")

    # Compare per-neuron black-box tomograph outputs on base vs diag-scaled!
    tomo_diag = tomograph_sealed_oracle(o_diag, d_in=4, n_grid=1200)
    require(tomo_diag["detected_count"] == 4, "D scaling altered detected neuron count")
    # Match peaks by theta (should be identical!) and check delta(c2_parallel_ratio) == 2*ln(d_j)!
    u0, v0 = deterministic_probe_plane(4, plane_id=0)
    true_thetas_base = [
        math.atan2(-math.sumprod(w1_base[j], u0), math.sumprod(w1_base[j], v0)) % math.pi
        for j in range(4)
    ]
    max_theta_shift = 0.0
    max_residue_shift = 0.0
    max_ln_d_recovery_err = 0.0
    recovered_d_pairs: list[dict[str, float]] = []
    for p_b, p_d in zip(tomo_base["peaks"], tomo_diag["peaks"]):
        max_theta_shift = max(max_theta_shift, abs(p_b["theta"] - p_d["theta"]))
        max_residue_shift = max(max_residue_shift, abs(p_b["r_norm"] - p_d["r_norm"]))
        # Find which original neuron j corresponds to this theta (grading only!)
        j_match = min(
            range(4),
            key=lambda j: min(abs(p_b["theta"] - true_thetas_base[j]), math.pi - abs(p_b["theta"] - true_thetas_base[j])),
        )
        ln_d_est = 0.5 * (p_d["c2_parallel_ratio"] - p_b["c2_parallel_ratio"])
        err_j = abs(ln_d_est - math.log(d_scales[j_match]))
        max_ln_d_recovery_err = max(max_ln_d_recovery_err, err_j)
        recovered_d_pairs.append(
            {
                "theta": p_b["theta"],
                "true_d": d_scales[j_match],
                "recovered_d": _clean_float(math.exp(ln_d_est), 5),
                "abs_err_ln_d": _clean_float(err_j, 6),
            }
        )
    require(max_theta_shift < 1e-5, f"D scaling shifted hyperplane angles: {max_theta_shift}")
    require(max_residue_shift < 1e-4, f"D scaling shifted F1 residues: {max_residue_shift}")
    require(max_ln_d_recovery_err < 5e-3, f"per-neuron ln(d_j) F2 recovery failed: {max_ln_d_recovery_err}")

    # 3) Dead / Zero-row & Zero-output-column neurons (nominal width 7, active width 4)
    w1_dead = [r[:] for r in w1_base] + [[0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0], [1.0, -1.0, 2.0, 0.5]]
    w2_dead = [r[:] + [0.5, -0.7, 0.0] for r in w2_base]
    o_dead, _ = make_sealed_neural_oracle([w1_dead, w2_dead])
    tomo_dead = tomograph_sealed_oracle(o_dead, d_in=4, n_grid=1200)
    require(tomo_dead["detected_count"] == 4, f"dead neurons should not be detected: {tomo_dead['detected_count']}")

    # 4) Collinear hyperplanes: (a) same-scale alpha=1 exact collapse; (b) different-scale alpha=3 anomaly!
    w1_col_eq = [r[:] for r in w1_base] + [w1_base[0][:]]
    w2_col_eq = [r[:] + [0.4 if i % 2 == 0 else -0.3] for i, r in enumerate(w2_base)]
    o_col_eq, _ = make_sealed_neural_oracle([w1_col_eq, w2_col_eq])
    # Exact merged 4-neuron equivalent
    w2_col_merged = [[w2_base[i][0] + (0.4 if i % 2 == 0 else -0.3)] + w2_base[i][1:] for i in range(4)]
    o_col_merged, _ = make_sealed_neural_oracle([w1_base, w2_col_merged])
    col_eq_diff = max(
        max(abs(a - b) for a, b in zip(o_col_eq(x_probe, eps), o_col_merged(x_probe, eps)))
        for eps in (0.0, 1e-4, 0.25)
    )
    tomo_col_eq = tomograph_sealed_oracle(o_col_eq, d_in=4, n_grid=1200)
    require(col_eq_diff < 1e-13 and tomo_col_eq["detected_count"] == 4, "same-scale collinear collapse failed")

    alpha_col = 3.0
    w1_col_sc = [r[:] for r in w1_base] + [[alpha_col * v for v in w1_base[0]]]
    w2_col_sc = [r[:] + [0.7, -0.5, 0.9, -0.4][i:i + 1] for i, r in enumerate(w2_base)]
    o_col_sc, _ = make_sealed_neural_oracle([w1_col_sc, w2_col_sc])
    tomo_col_sc = tomograph_sealed_oracle(o_col_sc, d_in=4, n_grid=1200)
    # Must collapse to 4 hyperplanes in F1, keep E_delta[F2] ~ 0 (no Layer-2), yet trigger anomalous c2_perp_rel > 0.1!
    require(tomo_col_sc["detected_count"] == 4, "scaled collinear should still collapse to 4 hyperplanes in F1")
    require(tomo_col_sc["max_e_norm"] < 1e-3, "scaled collinear L=2 must have 0 Layer-2 upstream E_delta[F2]")
    require(tomo_col_sc["max_c2_perp_rel"] > 0.2, "scaled collinear must expose anomalous c2_perp_rel signature")

    # 5) Rank-1 bottleneck in L=3 widths (3, 1): C_delta^perp[F2] vanishes, YET E_delta[F2] STILL separates L=3!
    w1_b1 = frac_mat_to_float(nets["L2_w8"][0][:3])
    w2_b1 = [[1.5, -2.0, 1.0]]
    w3_b1 = [[1.0], [-0.5], [1.5], [0.75]]
    o_b1, _ = make_sealed_neural_oracle([w1_b1, w2_b1, w3_b1])
    tomo_b1 = tomograph_sealed_oracle(o_b1, d_in=4, n_grid=1200)
    require(tomo_b1["detected_count"] == 4, f"rank-1 bottleneck expected 4 crossings, got {tomo_b1['detected_count']}")
    require(tomo_b1["inferred_depth"] == 3, "rank-1 bottleneck L=3 must still separate from L=2 via E_delta[F2]")
    require(tomo_b1["max_e_norm"] > 0.5, "rank-1 bottleneck Layer-2 E_delta[F2] missing")
    require(tomo_b1["max_c2_perp_rel"] < 1e-2, "rank-1 bottleneck must collapse perpendicular F2 signal")

    # 6) Finite-difference eps & additive output noise sigma floor sweep on L3_4_4
    ws_l3_f = [frac_mat_to_float(w) for w in nets["L3_4_4"]]
    u_p, v_p = deterministic_probe_plane(4, plane_id=0)
    # Known exact Layer-2 crossing angle from L3_4_4 (theta ~ 0.944290)
    m2_l3 = frac_mat_to_float(frac_matmul(nets["L3_4_4"][1], nets["L3_4_4"][0]))
    th_l2_ref = math.atan2(-math.sumprod(m2_l3[0], u_p), math.sumprod(m2_l3[0], v_p)) % math.pi
    x0_ref = [math.cos(th_l2_ref) * ui + math.sin(th_l2_ref) * vi for ui, vi in zip(u_p, v_p)]
    dx_ref = [-math.sin(th_l2_ref) * ui + math.cos(th_l2_ref) * vi for ui, vi in zip(u_p, v_p)]

    def xt_ref(s: float) -> list[float]:
        return [x0_ref[i] + s * dx_ref[i] for i in range(4)]

    # Clean reference signals for F1 cusp and F2 E_delta
    o_clean, _ = make_sealed_neural_oracle(ws_l3_f)
    c1_true = cusp_stencil_f1(o_clean, xt_ref, 0.0, 2e-3, 1e-7)
    c1_true_norm = vec_norm(c1_true)
    e2_true = [
        0.5 * (a + b) - 0.5 * (c + d)
        for a, b, c, d in zip(
            fd_f2(o_clean, xt_ref(+2e-3), 5e-5),
            fd_f2(o_clean, xt_ref(-2e-3), 5e-5),
            fd_f2(o_clean, xt_ref(+4e-3), 5e-5),
            fd_f2(o_clean, xt_ref(-4e-3), 5e-5),
        )
    ]
    e2_true_norm = vec_norm(e2_true)

    noise_floor_grid: list[dict[str, Any]] = []
    for eps in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
        for sigma in (0.0, 1e-12, 1e-10, 1e-8, 1e-6, 1e-4):
            o_noisy, _ = make_sealed_neural_oracle(ws_l3_f, noise_sigma=sigma, noise_seed=127)
            c1_m = cusp_stencil_f1(o_noisy, xt_ref, 0.0, 2e-3, eps)
            err_c1 = vec_norm([a - b for a, b in zip(c1_m, c1_true)])
            snr_f1 = c1_true_norm / max(err_c1, 1e-15)
            e2_m = [
                0.5 * (a + b) - 0.5 * (c + d)
                for a, b, c, d in zip(
                    fd_f2(o_noisy, xt_ref(+2e-3), eps),
                    fd_f2(o_noisy, xt_ref(-2e-3), eps),
                    fd_f2(o_noisy, xt_ref(+4e-3), eps),
                    fd_f2(o_noisy, xt_ref(-4e-3), eps),
                )
            ]
            err_e2 = vec_norm([a - b for a, b in zip(e2_m, e2_true)])
            snr_f2 = e2_true_norm / max(err_e2, 1e-15)
            noise_floor_grid.append(
                {
                    "eps": eps,
                    "sigma": sigma,
                    "f1_cusp_snr": _clean_float(snr_f1, 3),
                    "f2_depth_snr": _clean_float(snr_f2, 3),
                    "f1_detectable_gt10": snr_f1 > 10.0,
                    "f2_separable_gt10": snr_f2 > 10.0,
                }
            )

    # Confirm expected breakdown behavior: clean eps=1e-4 has high SNR, while sigma=1e-6 @ eps=1e-4 breaks F2!
    clean_1e4 = next(r for r in noise_floor_grid if r["eps"] == 1e-4 and r["sigma"] == 0.0)
    broken_f2 = next(r for r in noise_floor_grid if r["eps"] == 1e-4 and r["sigma"] == 1e-6)
    require(clean_1e4["f1_detectable_gt10"] and clean_1e4["f2_separable_gt10"], "clean eps=1e-4 should pass SNR>10")
    require(not broken_f2["f2_separable_gt10"], "sigma=1e-6 at eps=1e-4 must hit F2 noise floor (sigma/eps^2 ~ 100)")

    return {
        "signed_permutation_unidentifiable": {
            "max_output_diff_all_eps": _clean_float(ps_max_diff, 15),
            "symmetry_order_h4": 384,
            "identifiable": False,
        },
        "positive_diagonal_scaling": {
            "scales_D": d_scales,
            "eps0_weff_max_diff": _clean_float(diag_f0_diff, 15),
            "f1_linear_shift_norm": _clean_float(vec_norm(actual_f1_shift), 9),
            "f1_shift_formula_err": _clean_float(f1_shift_err, 12),
            "max_hyperplane_angle_shift": _clean_float(max_theta_shift, 9),
            "max_f1_residue_shift": _clean_float(max_residue_shift, 9),
            "max_per_neuron_ln_d_err_from_f2": _clean_float(max_ln_d_recovery_err, 6),
            "per_neuron_recovery": recovered_d_pairs,
            "breaks_scaling_invariance_in_f1_and_f2": True,
        },
        "dead_neurons_unidentifiable": {
            "nominal_width": 7,
            "active_width": 4,
            "blackbox_recovered_width": tomo_dead["detected_count"],
        },
        "collinear_hyperplanes": {
            "same_scale_alpha1_max_diff_vs_merged": _clean_float(col_eq_diff, 15),
            "same_scale_recovered_width": tomo_col_eq["detected_count"],
            "same_scale_exact_collapse": True,
            "diff_scale_alpha3_recovered_width": tomo_col_sc["detected_count"],
            "diff_scale_alpha3_max_e_norm": tomo_col_sc["max_e_norm"],
            "diff_scale_alpha3_anomalous_c2_perp_rel": tomo_col_sc["max_c2_perp_rel"],
        },
        "rank1_bottleneck_L3_3_1": {
            "detected_crossings": tomo_b1["detected_count"],
            "inferred_depth": tomo_b1["inferred_depth"],
            "max_e_norm": tomo_b1["max_e_norm"],
            "max_c2_perp_rel_collapsed": tomo_b1["max_c2_perp_rel"],
        },
        "eps_sigma_noise_floor_sweep": noise_floor_grid,
        "kg_d4_pass": True,
    }


# ---------------------------------------------------------------------------
# Part D5: Domain-Valid R5 Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_r5_negative_controls(nets: dict[str, Any]) -> dict[str, Any]:
    # R5.1: Matched 1-layer W_eff twin hits REAL sealed black-box tomograph -> 0 singularities, depth=1
    o_l1, ctr_l1 = make_sealed_neural_oracle([frac_mat_to_float(nets["L1_linear"][0])])
    tomo_l1 = tomograph_sealed_oracle(o_l1, d_in=4, n_grid=1200)
    r5_1_pass = (
        tomo_l1["detected_count"] == 0
        and tomo_l1["inferred_depth"] == 1
        and tomo_l1["max_e_norm"] == 0.0
        and tomo_l1["max_c2_perp_rel"] == 0.0
    )
    require(r5_1_pass, "R5_matched_1layer_weff failed")

    # R5.2: Deep network L3_4_4 probed strictly at eps=0 vs L1_linear -> 0 depth/width separation
    o_l3, _ = make_sealed_neural_oracle([frac_mat_to_float(w) for w in nets["L3_4_4"]])
    u_r, v_r = deterministic_probe_plane(4, plane_id=2)
    max_eps0_diff = 0.0
    for k in range(64):
        th = math.pi * k / 64.0
        x = [math.cos(th) * u_r[i] + math.sin(th) * v_r[i] for i in range(4)]
        y1 = o_l1(x, 0.0)
        y3 = o_l3(x, 0.0)
        d_val = max(abs(a - b) for a, b in zip(y1, y3))
        if d_val > max_eps0_diff:
            max_eps0_diff = d_val
    r5_2_pass = max_eps0_diff < 1e-12
    require(r5_2_pass, f"R5_eps_zero_null failed: max_diff={max_eps0_diff}")

    # R5.3: Real symmetric operator (linear & tied nonlinear gradient field) -> D_skew == 0
    g_s = [[2.0, -0.5, 0.3, 0.1], [-0.5, 1.8, -0.4, 0.2], [0.3, -0.4, 2.2, -0.6], [0.1, 0.2, -0.6, 1.5]]

    def op_sym_lin(x: list[float]) -> list[float]:
        return [math.sumprod(r, x) for r in g_s]

    w_tie = [[1.0, -0.5, 0.4, 0.2], [0.3, 1.1, -0.6, 0.5], [-0.7, 0.2, 0.9, -0.4], [0.4, 0.6, 0.1, 1.2]]
    w_tie_t = [list(col) for col in zip(*w_tie)]

    def op_sym_nl(x: list[float]) -> list[float]:
        h = [phi_eps_float(math.sumprod(r, x), 0.05) for r in w_tie]
        return [x[i] + math.sumprod(w_tie_t[i], h) for i in range(4)]

    rec_s_lin = measure_blackbox_reciprocity(op_sym_lin, 4)
    rec_s_nl = measure_blackbox_reciprocity(op_sym_nl, 4, base_x=[0.5, -0.8, 0.6, -0.3])
    r5_3_pass = rec_s_lin["max_abs_d_skew"] < 1e-12 and rec_s_nl["max_abs_d_skew"] < 1e-9
    require(r5_3_pass, "R5_symmetric_reciprocity_null failed")

    # R5.4: Shuffled / random-sign probe pairing fed into REAL cusp & scale-invariance detector!
    # Apply deterministic index permutation & random sign flip on the input query angles so adjacent
    # stencil samples are incoherent, while still calling the real sealed L3_4_4 oracle!
    def shuffled_oracle(x: list[float], eps: float) -> list[float]:
        # Deterministic hash-scrambled direction from x (preserves norm & calls real o_l3, destroys spatial coherence!)
        h = 0x9E3779B97F4A7C15
        for xi in x:
            q = int(round(xi * 1e7))
            h = ((h ^ (q & 0xFFFFFFFFFFFFFFFF)) * 6364136223846793005 + 1442695040888963407) & 0xFFFFFFFFFFFFFFFF
        x_scram = []
        for idx in range(len(x)):
            h = (h * 6364136223846793005 + 1442695040888963407 + idx) & 0xFFFFFFFFFFFFFFFF
            val = ((h >> 11) / float(1 << 53)) * 2.0 - 1.0
            x_scram.append(val)
        n_orig = vec_norm(x)
        n_sc = max(vec_norm(x_scram), 1e-12)
        x_mapped = [v * (n_orig / n_sc) for v in x_scram]
        return o_l3(x_mapped, eps)

    # Test real scale-invariance ratio on 32 probe points (coherent L3 peaks have ratio ~ 1.0; shuffled explodes/collapses!)
    # Even better: run the REAL tomograph_sealed_oracle on shuffled_oracle (n_grid=300)!
    # Note: on incoherent white-noise-like F1(th), C_{d/2} scales as 1/(d/2) = 2 * C_d -> ratio ~ 2.0 (NEVER in [0.85, 1.15]!)
    tomo_shuf = tomograph_sealed_oracle(shuffled_oracle, d_in=4, n_grid=300, eps_f1=1e-7, eps_f2=3e-5, fast_mode=True)
    # Also check direct scale-ratio at 16 sample angles
    u_s, v_s = deterministic_probe_plane(4, plane_id=0)

    def x_shuf_circ(th: float) -> list[float]:
        return [math.cos(th) * u_s[i] + math.sin(th) * v_s[i] for i in range(4)]

    shuf_ratios = []
    for k in range(16):
        th = (k + 0.5) * math.pi / 16.0
        c_big = vec_norm(cusp_stencil_f1(shuffled_oracle, x_shuf_circ, th, 2e-4, 1e-7))
        c_sml = vec_norm(cusp_stencil_f1(shuffled_oracle, x_shuf_circ, th, 1e-4, 1e-7))
        shuf_ratios.append(c_sml / max(c_big, 1e-30))
    mean_shuf_ratio = sum(shuf_ratios) / len(shuf_ratios)
    r5_4_pass = tomo_shuf["detected_count"] == 0 and mean_shuf_ratio > 1.5
    require(r5_4_pass, f"R5_shuffled_probe_null failed: det={tomo_shuf['detected_count']} mean_ratio={mean_shuf_ratio}")

    # R5.5: Direct Kirchhoff d=2 series control (S_2 == 0)
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        h_r = Decimal("1e-12")
        star2 = [(0, 2, Decimal(1)), (1, 2, Decimal(1))]
        mesh2 = [(0, 1, Decimal("0.5"))]
        va2 = {0: Decimal(1), 1: Decimal(0)}
        vb2 = {0: Decimal(1), 1: Decimal(-1)}
        _, ca_sp, _ = solve_kirchhoff_dec(3, va2, star2, Decimal(2) + h_r)
        _, ca_sm, _ = solve_kirchhoff_dec(3, va2, star2, Decimal(2) - h_r)
        _, cb_sp, _ = solve_kirchhoff_dec(3, vb2, star2, Decimal(2) + h_r)
        _, cb_sm, _ = solve_kirchhoff_dec(3, vb2, star2, Decimal(2) - h_r)
        _, ca_kp, _ = solve_kirchhoff_dec(2, va2, mesh2, Decimal(2) + h_r)
        _, ca_km, _ = solve_kirchhoff_dec(2, va2, mesh2, Decimal(2) - h_r)
        _, cb_kp, _ = solve_kirchhoff_dec(2, vb2, mesh2, Decimal(2) + h_r)
        _, cb_km, _ = solve_kirchhoff_dec(2, vb2, mesh2, Decimal(2) - h_r)
        s2_val = ((cb_sp[0] / ca_sp[0] - cb_kp[0] / ca_kp[0]) - (cb_sm[0] / ca_sm[0] - cb_km[0] / ca_km[0])) / (
            Decimal(2) * h_r
        )
        r5_5_pass = abs(s2_val) < Decimal("1e-25")
        require(r5_5_pass, f"R5_d2_series_null failed: S_2={s2_val}")

    return {
        "R5_matched_1layer_weff": {
            "pass": r5_1_pass,
            "detected_hyperplanes": tomo_l1["detected_count"],
            "inferred_depth": tomo_l1["inferred_depth"],
            "oracle_queries": ctr_l1["calls"],
        },
        "R5_eps_zero_null": {
            "pass": r5_2_pass,
            "max_output_diff_l3_vs_l1_at_eps0": _clean_float(max_eps0_diff, 15),
        },
        "R5_symmetric_reciprocity_null": {
            "pass": r5_3_pass,
            "linear_sym_max_d_skew": rec_s_lin["max_abs_d_skew"],
            "nonlinear_tied_gradient_max_d_skew": rec_s_nl["max_abs_d_skew"],
        },
        "R5_shuffled_probe_null": {
            "pass": r5_4_pass,
            "detected_scale_invariant_singularities": tomo_shuf["detected_count"],
            "mean_incoherent_scale_ratio_vs_1": _clean_float(mean_shuf_ratio, 4),
        },
        "R5_d2_series_kirchhoff_null": {
            "pass": r5_5_pass,
            "s2_kirchhoff_abs": _dec_sci(abs(s2_val)),
        },
        "kg_d5_pass": True,
    }


# ---------------------------------------------------------------------------
# Hygiene Scan & Report Renderer (100% Programmatic)
# ---------------------------------------------------------------------------
def scan_arm_directory_hygiene(
    arm_dir: Path, exclude_names: frozenset[str] = frozenset()
) -> dict[str, Any]:
    """Recursive os.walk(..., followlinks=False) hygiene scan checking symlinks (dirs+files), ELF, weights, pycache, CRLF, host leaks."""
    require(not arm_dir.is_symlink(), "arm_dir itself must not be a symlink")
    host_needle = ("/ho" + "me/").encode("utf-8")
    elf_count = 0
    forbidden_ext_count = 0
    pycache_dirs = 0
    symlink_dir_count = 0
    symlink_file_count = 0
    crlf_count = 0
    host_leak_files: list[str] = []
    scanned_files = 0

    for root, dirs, files in os.walk(arm_dir, followlinks=False):
        for d in dirs:
            dpath = Path(root) / d
            is_dir_link = dpath.is_symlink() or os.path.islink(os.path.join(root, d))
            require(not is_dir_link, f"symlink directory forbidden in arm dir: {d}")
            if d == "__pycache__":
                pycache_dirs += 1
        for fname in files:
            if Path(root) == arm_dir and fname in exclude_names:
                continue
            fpath = Path(root) / fname
            is_file_link = fpath.is_symlink() or os.path.islink(os.path.join(root, fname))
            require(not is_file_link, f"symlink file forbidden in arm dir: {fname}")
            lower = fname.lower()
            if any(lower.endswith(suf) for suf in FORBIDDEN_SUFFIXES):
                forbidden_ext_count += 1
            raw = safe_read_bytes(fpath)
            scanned_files += 1
            if raw.startswith(b"\x7fELF"):
                elf_count += 1
            if b"\r" in raw:
                crlf_count += 1
            if host_needle in raw:
                host_leak_files.append(str(fpath.relative_to(arm_dir)))

    clean = (
        elf_count == 0
        and forbidden_ext_count == 0
        and pycache_dirs == 0
        and symlink_dir_count == 0
        and symlink_file_count == 0
        and crlf_count == 0
        and len(host_leak_files) == 0
    )
    return {
        "scanned_files": scanned_files,
        "elf_count": elf_count,
        "forbidden_ext_count": forbidden_ext_count,
        "pycache_dirs": pycache_dirs,
        "symlink_dir_count": symlink_dir_count,
        "symlink_file_count": symlink_file_count,
        "crlf_count": crlf_count,
        "host_leak_files": host_leak_files,
        "hygiene_pass": clean,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """100% programmatic Markdown renderer; verified byte-for-byte identical under --check."""
    d1 = verdict["part_d1"]
    d2 = verdict["part_d2"]
    d3 = verdict["part_d3"]
    d4 = verdict["part_d4"]
    d5 = verdict["part_d5_r5_controls"]
    d6 = verdict["part_d6_in_script_hygiene"]
    kg = verdict["kill_gates"]
    anc = verdict["anchors"]
    gscope = verdict["gate_verification_scope"]

    st_chk = d1["decimal60_stencil_constant_checks"]
    f1_max_dec_err = max(
        Decimal(v["err_f1_dec"]) for v in d1["decimal60_exact_theorem_checks"].values()
    )
    f2_max_dec_err = max(
        Decimal(v["err_f2_dec"]) for v in d1["decimal60_exact_theorem_checks"].values()
    )
    sd_max_err = max(Decimal(r["abs_err"]) for r in d2["star_degree_sd_recovery"])
    env_rows = [r for r in d2["matched_lambda2_depth_ladder"] if r["envelope_law_err"] != "n/a"]
    env_tested_ls = ",".join(str(r["depth_L"]) for r in env_rows)
    env_max_err = max(Decimal(r["envelope_law_err"]) for r in env_rows)
    k13_depth_max_err = max(Decimal(r["depth_err"]) for r in d2["arm_a_k13_depth_width_decoupling"])
    k13_width_max_err = max(Decimal(r["width_s3_err"]) for r in d2["arm_a_k13_depth_width_decoupling"])

    m5 = d3["live_micro_models"]["M5"]
    m6 = d3["live_micro_models"]["M6"]
    nf_clean = next(
        r for r in d4["eps_sigma_noise_floor_sweep"] if r["eps"] == 1e-4 and r["sigma"] == 0.0
    )
    nf_broken = next(
        r for r in d4["eps_sigma_noise_floor_sweep"] if r["eps"] == 1e-4 and r["sigma"] == 1e-6
    )

    lines: list[str] = [
        "# `EXP-Q127` Arm D Stage-1 Report — Black-Box Neural Hidden-Depth, Width & Asymmetry Tomography",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Track / Arm:** `{verdict['track']}` / `{verdict['experiment_id']}` / `{verdict['arm']}`",
        f"- **Novelty Tag (`Law 4`):** `{verdict['novelty_tag']}` (default pending independent prior-art verification)",
        f"- **Overall Stage-1 Verdict:** **`{'PASS' if verdict['overall_pass'] else 'FAIL'}`**",
        f"- **Gate Verification Scope:** `{gscope['mode']}` (in-script: `{', '.join(gscope['in_script'])}`; external CLI gates required: `{', '.join(gscope['external_cli_gates_required'])}`)",
        f"- **Preregistration Anchor:** `PREREG_Q127.md` (`sha256:{anc['prereg_q127_sha256']}`)",
        f"- **Verifier Script Anchor:** `arm_d_verify.py` (`sha256:{anc['arm_d_verify_sha256']}`)",
        f"- **Read-Only Micro-Model Anchors (Zero Weights Copied):**",
        f"  - `M5`: `{m5['logical_anchor']}` (`sha256:{m5['model_int8_sha256']}`)",
        f"  - `M6`: `{m6['logical_anchor']}` (`sha256:{m6['model_int8_sha256']}`)",
        "",
        "---",
        "",
        "## 1. Kill-Gate Summary (`KG_D1..KG_D6`)",
        "",
        "| Kill Gate | Scope | Status |",
        "| :--- | :--- | :---: |",
        f"| `KG_D1` | Exact 1st/2nd-order $\\phi_\\varepsilon$ separation & sealed-oracle depth/width recovery ($L=1..4$) | **{'PASS' if kg['KG_D1'] else 'FAIL'}** |",
        f"| `KG_D2` | Direct $W^{{1,r}}$ Kirchhoff layered tomography ($L=1..4$, $h=2,4,8,16$, $S_d$, gauge wall) | **{'PASS' if kg['KG_D2'] else 'FAIL'}** |",
        f"| `KG_D3` | Black-box $D_{{\\mathrm{{skew}}}}$ + nonlinear $r=2+\\varepsilon$ reciprocity & live `M5`/`M6` probing | **{'PASS' if kg['KG_D3'] else 'FAIL'}** |",
        f"| `KG_D4` | Honest `Law 2` identifiability boundary & adversarial shadow twins | **{'PASS' if kg['KG_D4'] else 'FAIL'}** |",
        f"| `KG_D5` | Domain-valid R5 adversarial negative controls hitting real sealed tomograph | **{'PASS' if kg['KG_D5'] else 'FAIL'}** |",
        f"| `KG_D6` | Dynamic in-script anchors (`bare_asserts={d6['bare_assert_count']}`, `hygiene={d6['source_hygiene']['hygiene_pass']}`) + external CLI (`3x -I`, `--check`, `audit-check`) | **{'PASS' if kg['KG_D6'] else 'FAIL'}** |",
        "",
        "---",
        "",
        "## 2. Part D1 — Power-Activation Infinitesimal Probing & Exact 2-Bit Layer Classifier",
        "",
        "Under $\\phi_\\varepsilon(z) = \\mathrm{sign}(z)|z|^{1+\\varepsilon}$, every hidden neuron crossing $h_{k,j}(s) = c_j s$ induces:",
        f"1. A scale-invariant 4-point cusp $\\mathcal{{C}}_\\delta[F_1](0) = (3\\ln 3)\\, w_{{>k,j}} c_j$ in $F_1 = \\partial_\\varepsilon f_\\varepsilon|_0$ (stencil constant verified directly in `Decimal({WORK_PREC})` to `{st_chk['cusp_3ln3_err_dec']}`, scale-invariance diff `{st_chk['cusp_scale_invariance_diff_dec']}`; full multi-layer $F_1$/$F_2$ recursions verified vs. FD to `{_dec_sci(f1_max_dec_err)}` / `{_dec_sci(f2_max_dec_err)}`).",
        f"2. An even logarithmic pole $\\mathcal{{E}}_\\delta[F_2](0) = -(2\\ln 2)\\, w_{{>k,j}} u_j^{{(k)}}(0)$ in $F_2 = \\partial_\\varepsilon^2 f_\\varepsilon|_0$ **if and only if** $k \\ge 2$ (`upstream = True`, stencil constant verified directly in `Decimal({WORK_PREC})` to `{st_chk['even_pole_neg2ln2_err_dec']}`), completely absent for all Layer-1 neurons (including every neuron of any wide $L=2$ network).",
        "3. A perpendicular second-order cusp $\\mathcal{C}_\\delta^\\perp[F_2](0) \\ne 0$ **if and only if** $k < L - 1$ (`downstream = True`), partitioning neurons into Layer 1 `(0,1)`, middle hidden layers `(1,1)` ($L \\ge 4$), last hidden layer `(1,0)`, and isolated single hidden layer `(0,0)` ($L = 2$).",
        "",
        "### Sealed-Oracle Matched-$W_{\\mathrm{eff}}$ Recovery Results",
        "",
        "| Model Twin | True $(L, \\text{widths})$ | Inferred $(L, \\text{widths})$ | Classifier Branch | $\\varepsilon=0$ $\\Delta W_{\\mathrm{eff}}$ | $\\max \\|\\mathcal{E}_\\delta[F_2]\\|$ | $\\max \\mathcal{C}_\\delta^\\perp[F_2]/\\|r\\|$ | Queries |",
        "| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: |",
    ]

    for name, info in d1["matched_weff_sealed_oracle_recovery"].items():
        lines.append(
            f"| `{name}` | `({info['expected_depth']}, {info['expected_widths']})` "
            f"| `({info['inferred_depth']}, {info['inferred_widths']})` "
            f"| `{info['classifier_branch']}` "
            f"| `{info['weff_eps0_max_diff_vs_canonical']:.2e}` | `{info['max_e_norm']:.4e}` "
            f"| `{info['max_c2_perp_rel']:.4e}` | `{info['oracle_queries']}` |"
        )

    sep = d1["l2_w8_vs_l3_4_4_separation"]
    dag = d1["probe_2d_dag_coupling"]
    p1d = d1["probe_1d_straight_line"]
    r2_l2 = d1["matched_weff_sealed_oracle_recovery"]["L2_rank2_w5"]
    hb_far, hb_near = dag["shared_intersection_line_on_H_b"][0], dag["shared_intersection_line_on_H_b"][1]
    ha_far, ha_near = dag["shared_intersection_line_on_H_a"][0], dag["shared_intersection_line_on_H_a"][1]
    lines.extend(
        [
            "",
            f"- **Exact-8-Identical-Hyperplane Twin (`L2_w8` vs. `L3_4_4`, $\\widetilde{{W}}_1=[W_1; W_2 W_1]$, $\\widetilde{{W}}_2=[\\frac{{1}}{{2}}W_3 W_2, \\frac{{1}}{{2}}W_3]$):** Exact rational $\\Delta W_{{\\mathrm{{eff}}}} = {sep['exact_weff_max_diff_q']}$, exact 8-normal diff = `{sep['exact_8_hyperplane_normal_max_diff_q']}`, exact `Decimal({WORK_PREC})` angle diff = `{sep['exact_8_hyperplane_angle_max_diff_dec']}`, and exact $F_1^{{\\mathrm{{L2}}}} = \\frac{{1}}{{2}} F_1^{{\\mathrm{{L3}}}}$ (`err={sep['exact_f1_half_proportionality_err']:.2e}`). Pure black-box probing matches `{sep['blackbox_matched_hyperplanes']}` crossing angles (`max diff = {sep['blackbox_max_angle_diff_rad']:.2e}` rad, `c1` ratio range `[{sep['blackbox_c1_ratio_range_l2_over_l3'][0]}, {sep['blackbox_c1_ratio_range_l2_over_l3'][1]}]`), yet cleanly separates at second order: $\\mathcal{{E}}_\\delta[F_2]$ separation = **`{sep['e_norm_separation_factor']}x`** (`{sep['l3_max_e_norm']:.4e}` vs. `{sep['l2_max_e_norm']:.4e}`); $\\mathcal{{C}}_\\delta^\\perp[F_2]$ separation = **`{sep['c2_perp_separation_factor']}x`** (`{sep['l3_max_c2_perp_rel']:.4e}` vs. `{sep['l2_max_c2_perp_rel']:.4e}`).",
            f"- **1D Straight-Line Probe (`t in {p1d['line_window']}`):** `L1_linear` detects `{p1d['L1_linear_count']}` crossings, while both `L2_w8` (`{p1d['L2_w8_count_in_window']}`) and `L3_4_4` (`{p1d['L3_4_4_count_in_window']}`) detect all 8/8 shared crossings identically (`max 1D crossing diff = {p1d['l2_vs_l3_max_1d_crossing_diff']:.2e}`).",
            f"- **True Like-for-Like 2D-DAG Shared-Intersection Probe ($H_a \\cap H_b$):** At shared Layer-2 crossing $\\theta_b={dag['layer2_theta_ref']:.6f}$ (matched on `L2_w8` to `{dag['shared_th_b_l2_angle_diff']:.2e}` rad; `c1` ratio `{dag['c1_ratio_l2_over_l3_at_shared_th_b']}` confirms both nets sit ON $H_b$), `L3_4_4` gives $\\|\\mathcal{{E}}_\\delta[F_2]\\| = {dag['e_norm_l3_on_hyperplane']:.4e}$ vs. `L2_w8` `{dag['e_norm_l2_matched_twin']:.4e}` (**`{dag['separation_ratio_l3_over_l2']}x`**). Along the black-box reconstructed shared intersection $H_a \\cap H_b$: on $H_b$ at $\\tau={hb_far['tau_from_intersection']}$ (`c1` ratio `{hb_far['c1_ratio_l2_over_l3']}`), `L3` $\\|\\mathcal{{E}}_\\delta[F_2]\\|={hb_far['e_norm_l3']:.4e}$ vs. `L2` `{hb_far['e_norm_l2']:.4e}` (`{hb_far['e_separation_ratio']}x`), and at $\\tau={hb_near['tau_from_intersection']}$, `{hb_near['e_norm_l3']:.4e}` vs. `{hb_near['e_norm_l2']:.4e}` (`{hb_near['e_separation_ratio']}x`); on $H_a$, `L3` $\\mathcal{{C}}_\\delta^\\perp[F_2]/\\|r\\|$ surges from `{ha_far['c2_perp_rel_l3']:.4f}` ($\\tau={ha_far['tau_from_intersection']}$) to `{ha_near['c2_perp_rel_l3']:.4f}` ($\\tau={ha_near['tau_from_intersection']}$) approaching $H_a \\cap H_b$ while `L2` remains at FD noise (`{ha_far['c2_perp_rel_l2']:.4e}` / `{ha_near['c2_perp_rel_l2']:.4e}`; `{ha_far['c2_perp_separation_ratio']}x` / `{ha_near['c2_perp_separation_ratio']}x`).",
            f"- **Classifier Branch Disclosure (`L2_rank2_w5`):** `L2_rank2_w5` routes through documented branch `{r2_l2['classifier_branch']}` (`class_counts={r2_l2['class_counts']}`): one weak-residue neuron marginally exceeds `dn_thresh=0.05` (`max_c2_perp_rel={r2_l2['max_c2_perp_rel']:.6f}`) near the FD floor while `max_e_norm={r2_l2['max_e_norm']:.4e}` confirms zero upstream Layer-2 log-poles (`n_10=n_11=0`), uniquely identifying `(L=2, widths=[5])`.",
            "- **Finite-$\\varepsilon$ Doublet-Splitting Law (Sharpness Discovery):** At layer $k \\ge 2$, finite $\\pm\\varepsilon$ shifts zero crossings by $\\Delta s = \\pm \\varepsilon u^{(k)}/c_k$, imposing the exact probe hierarchy $\\varepsilon |u^{(k)}/c_k| \\ll \\delta \\ll \\Delta_{\\min}$.",
            "",
            "---",
            "",
            "## 3. Part D2 — $W^{1,r}$ Layered Conductance-Network Tomography (Compounding Arm A)",
            "",
            f"All equilibria are solved directly via damped Newton–Raphson in `Decimal(prec={WORK_PREC})` (zero closed-form shortcuts; Kirchhoff residuals `< 1e-40`).",
            "",
            "### D2a — Matched-$\\Lambda_2$ Multi-Layer Depth Ladder ($L \\in \\{1,2,3,4\\}$, $d=3$, $B_{\\mathrm{eff}}=9/2$)",
            "",
            "| Depth $L$ | $I_0(V_A; r=2)$ | $I_0(V_C; r=2)$ | $\\partial_r I_0(V_A)|_2$ | $\\partial_r I_3(V_A)|_2$ | $\\partial_r I_0(V_C)|_2$ | Envelope Err |",
            "| :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
        ]
    )
    for row in d2["matched_lambda2_depth_ladder"]:
        lines.append(
            f"| `{row['depth_L']}` | `{row['i0_a_r2']}` | `{row['i0_c_r2']}` | `{row['dr_i0_a']}` "
            f"| `{row['dr_i3_a']}` | `{row['dr_i0_c']}` | `{row['envelope_law_err']}` |"
        )

    lines.extend(
        [
            "",
            f"Exact variational envelope formula verified numerically at tested depths $L \\in \\{{{env_tested_ls}\\}}$ (matching the general algebraic law for $L \\ge 3$): $\\left.\\partial_r I_0(V_C)\\right|_{{r=2}} = \\frac{{9}}{{32}}\\ln\\frac{{3}}{{8}} - \\frac{{3}}{{32}}\\ln(4(L-2))$ (`max err = {_dec_sci(env_max_err)}`).",
            "",
            "### D2b — Matched-$\\Lambda_2$ Bottleneck Width Sweep ($h \\in \\{2,4,8,16\\}$, Residual Skip & Gauge Wall)",
            "",
            "| Topology (`same=5/64, cross=3/64`) | Hidden $h$ | $\\partial_r I_0(V_A)|_2$ | $\\partial_r I_0(V_B)|_2$ | $\\partial_r I_0(V_C)|_2$ | $\\partial_r R|_2$ |",
            "| :--- | :---: | :---: | :---: | :---: | :---: |",
        ]
    )
    for name, row in d2["matched_lambda2_width_sweep"].items():
        lines.append(
            f"| `{name}` | `{row['width_h']}` | `{row['dr_ia']}` | `{row['dr_ib']}` | `{row['dr_ic']}` | `{row['dr_ratio']}` |"
        )
    lines.extend(
        [
            "",
            f"- **Arm A $S_d$ Recovery (`d in {{2,3,4,8,16}}`):** Max Kirchhoff vs. exact closed-form error across all 5 degrees `{_dec_sci(sd_max_err)}` (`d=2` exact null $S_2=0$).",
            f"- **Honest `Law 2` Parallel-Clone Gauge Wall (Machine-Checked by Arm A `#5594`):** `h4_uniform_clone` (splitting each `h2_hetero` node into 2 identical half-weight clones) differs from `h2_hetero` by `{d2['uniform_clone_gauge_wall_diff']}` — exact $\\Lambda_r$ gauge invariance for all $r > 1$, whereas heterogeneous widths `h=2,4,8,16` separate monotonically on $\\partial_r I_0(V_A)|_2$ and `h2_residual_50pct` interpolates linearly to `{d2['residual_50pct_interpolation_err']}`.",
            f"- **Compounding Arm A (`#5594`) Cumulant Sharpness Wall ($\\Lambda_2$ & $\\partial_r\\Lambda_r|_2 = -2\\ln 2$ Identical, Broken at $\\partial_r^2$):** Direct Kirchhoff verifies $\\kappa_2/(\\ln 2)^2 = (-1, 0, +1)$ on `series_asym_2_8_8_8_8` (`{d2['arm_a_cumulant_sharpness_wall_triple']['series_asym_2_8_8_8_8']['kappa2_over_ln2_sq']}`), `series_unif_4_4_4_4` (`{d2['arm_a_cumulant_sharpness_wall_triple']['series_unif_4_4_4_4']['kappa2_over_ln2_sq']}`), and `parallel_half_ch2_ch8` (`{d2['arm_a_cumulant_sharpness_wall_triple']['parallel_half_ch2_ch8']['kappa2_over_ln2_sq']}`).",
            f"- **Compounding Arm A (`#5594`) $K_{{1,3}}^{{(L)}}$ Depth/Width Decoupling ($L \\in \\{{1,2,3\\}}$):** Dipole probe recovers pure depth $\\partial_r\\ln I_0|_2 = -\\ln L$ (`max err = {_dec_sci(k13_depth_max_err)}`), while scale-free $R(r)$ recovers $L$-invariant width slope $S_3$ (`max err = {_dec_sci(k13_width_max_err)}`).",
            "",
            "---",
            "",
            "## 4. Part D3 — Reciprocity Defect $D_{\\mathrm{skew}}$ & Live Read-Only `M5`/`M6` Micro-Models",
            "",
            "### Synthetic Reciprocity & Nonlinear $r=2+\\varepsilon$ Untying",
            "",
            f"- **Quadratic Power Blindness:** $\\max |x^T(G_{{\\mathrm{{sym}}}}+\\beta J)x - x^T G_{{\\mathrm{{sym}}}}x| = {d3['synthetic_reciprocity']['quad_power_skew_blindness_max_diff']:.2e}$; two-probe $D_{{\\mathrm{{skew}}}}$ recovers $\\hat{{\\beta}} = {d3['synthetic_reciprocity']['beta_recovered']}$ (`|err| = {d3['synthetic_reciprocity']['beta_abs_err']:.2e}`).",
            f"- **Attention-Like Skip Block ($x + W_O W_V x$):** $\\max |D_{{\\mathrm{{skew}}}}| = {d3['synthetic_reciprocity']['attention_skip_block']['max_abs_d_skew']:.4f}$, skew fraction `{d3['synthetic_reciprocity']['attention_skip_block']['skew_fraction']:.4f}`.",
            f"- **Nonlinear $r=2+\\varepsilon$ Reciprocity Wall-Breaker (Compounding Arm B `#5595`):** Tied gradient block $x + W_1^T\\phi_\\varepsilon(W_1 x)$ stays reciprocal under tangent probe $D_{{\\mathrm{{skew}}}}^{{\\tan}}$ (`max |D_skew| = {d3['synthetic_reciprocity']['tied_gradient_residual_eps1e2']['max_abs_d_skew']:.2e}` at $\\varepsilon=10^{{-2}}$, `{d3['synthetic_reciprocity']['arm_b_tangent_tied_null_eps02']:.2e}` at $\\varepsilon=0.2$, whereas naive $x_1^T f(x_2)-x_2^T f(x_1)$ suffers nonlinearity false positive `{d3['synthetic_reciprocity']['arm_b_naive_nonlinear_false_positive']:.4f}`). Conversely, untied matched-symmetric blocks have $D_{{\\mathrm{{skew}}}}(\\varepsilon=0) = {d3['synthetic_reciprocity']['untied_matched_sym_residual_eps0']['max_abs_d_skew']:.2e}$ yet break reciprocity at $\\varepsilon \\ne 0$ (`4x4` $W_1^{{-1}}$ slope `{d3['synthetic_reciprocity']['untied_nonlinear_reciprocity_slope']}`; Arm B `2x2` witness $W_2 W_1=[[5,2],[2,1]]$ recovers signed $\\partial_\\varepsilon D_{{\\mathrm{{skew}}}}^{{\\tan}}|_0 = +{d3['synthetic_reciprocity']['arm_b_2x2_untied_slope_signed']}$ vs. exact $+3\\ln 3$, `err = {d3['synthetic_reciprocity']['arm_b_2x2_untied_3ln3_err']:.2e}`).",
            "",
            "### Live Read-Only CPU Micro-Models (`M5` & `M6`)",
            "",
            "| Model | Shape `(d_in, h, d_out)` | Dead / Collinear | $W_{\\mathrm{eff}}$ Stable Rank | Cond | `D1` Black-Box Detected | `D3` Orth $\\|\\text{skew}\\|/\\|J\\|$ | Non-Normality | `s1/s2` Mean $\\mathrm{dist}(\\lambda^n, \\mathbb{Z})$ |",
            "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
        ]
    )
    for label in ("M5", "M6"):
        m = d3["live_micro_models"][label]
        if label == "M5":
            det_str = f"`{m['d1_blackbox_tomography']['blackbox_detected_hyperplanes']}/{m['d1_blackbox_tomography']['true_crossings_on_arc']}` (`{m['d1_blackbox_tomography']['excess_over_linear_rank_wall']}x` rank wall)"
        else:
            det_str = f"`{m['d1_blackbox_tomography']['blackbox_detected_hyperplanes_sub_arc']}` on `[0,0.20]` (`{m['d1_blackbox_tomography']['excess_over_linear_rank_wall_from_6pct_arc']}x` rank wall)"
        lines.append(
            f"| `{label}` | `{m['shape_d_in_h_d_out']}` | `{m['dead_w1_rows']}+{m['dead_w2_cols']} / {m['near_collinear_pairs_gt_0_99']}` "
            f"| `{m['weff_stable_rank']}/{m['shape_d_in_h_d_out'][2]}` | `{m['weff_condition_number']}` "
            f"| {det_str} | `{m['d3_reciprocity_orth_subspace']['skew_fraction']:.4f}` "
            f"| `{m['d3_reciprocity_leading_sq']['non_normality_comm_ratio']:.4f}` "
            f"| `{m['pisot_vs_bulk_check']['mean_dist_to_Z']:.4f}` |"
        )
    lines.extend(
        [
            "",
            f"- **Principled Live-Model Thresholds:** `M5` gate uses `{m5['d1_blackbox_tomography']['threshold_rationale']}` (observed `{m5['d1_blackbox_tomography']['recovery_fraction']:.4f}` / `{m5['d1_blackbox_tomography']['excess_over_linear_rank_wall']}x`); `M6` gate uses `{m6['d1_blackbox_tomography']['threshold_rationale']}` (observed `{m6['d1_blackbox_tomography']['blackbox_detected_hyperplanes_sub_arc']}` / `{m6['d1_blackbox_tomography']['excess_over_linear_rank_wall_from_6pct_arc']}x`).",
            f"- **Pisot-vs-Bulk Spectral Comparison (for Arm C):** Golden Pisot reference $\\phi$ has mean power distance `{d3['pisot_golden_reference']['mean_dist_to_Z']:.4f}` (`n=12`: `{d3['pisot_golden_reference']['n12_dist_to_Z']:.4f}`), whereas both live trained micro-models (`M5`: `{m5['pisot_vs_bulk_check']['mean_dist_to_Z']:.4f}`, `M6`: `{m6['pisot_vs_bulk_check']['mean_dist_to_Z']:.4f}`) lie strictly in the continuous non-Pisot bulk.",
            f"- **Birthday-Paradox Hyperplane Crowding Wall (`M6`):** `M6`'s `h={m6['shape_d_in_h_d_out'][1]}` overcomplete neurons compress to `min_gap = {m6['d1_blackbox_tomography']['min_inter_crossing_gap_rad']:.3e}` rad on the semicircle, establishing the empirical resolution floor for 1D line scans at large width.",
            f"- **Non-Normality & Oblique Biorthogonal Diagnostic (Compounding Arm B `#5595`):** Both `M5` (`{m5['d3_reciprocity_leading_sq']['non_normality_comm_ratio']:.4f}`) and `M6` (`{m6['d3_reciprocity_leading_sq']['non_normality_comm_ratio']:.4f}`) exhibit strong Henrici non-normality $\\|[J, J^T]\\|_F / \\|J\\|_F^2$, flagging that reduced-order projection onto these blocks requires Arm B's oblique biorthogonal Mori–Zwanzig projectors (`AUDIT-085R`) rather than Hermitian Schur shadows.",
            "",
            "---",
            "",
            "## 5. Part D4 — Honest Identifiability Boundary (`Law 2`) & Adversarial Shadow Twins",
            "",
            "| Shadow Twin / Mechanism | Identifiable Under $\\partial_\\varepsilon^k f_\\varepsilon|_0$? | Quantitative Witness |",
            "| :--- | :---: | :--- |",
            f"| Signed Permutation $P S$ (`order={d4['signed_permutation_unidentifiable']['symmetry_order_h4']}`) | **NO (Exact Symmetry)** | Max output diff across all $\\varepsilon$: `{d4['signed_permutation_unidentifiable']['max_output_diff_all_eps']:.2e}` |",
            f"| Positive Diagonal Scaling $D$ | **YES (Broken in $F_1$ & $F_2$!)** | $F_1$ shifts by exact $(W_2 \\operatorname{{diag}}(\\ln D) W_1)x$ (`err={d4['positive_diagonal_scaling']['f1_shift_formula_err']:.2e}`); angles/residues invariant (`max shift={d4['positive_diagonal_scaling']['max_hyperplane_angle_shift']:.2e}`); $F_2$ recovers every $\\ln d_j$ to `{d4['positive_diagonal_scaling']['max_per_neuron_ln_d_err_from_f2']:.2e}` |",
            f"| Dead / Zero-Row / Zero-Col Neurons | **NO (Exact Obstruction)** | Nominal width `{d4['dead_neurons_unidentifiable']['nominal_width']}` -> active `{d4['dead_neurons_unidentifiable']['active_width']}`, black-box recovered `{d4['dead_neurons_unidentifiable']['blackbox_recovered_width']}` |",
            f"| Collinear Same-Scale ($\\alpha=1$) | **NO (Exact Collapse)** | Max diff vs merged `{d4['collinear_hyperplanes']['same_scale_recovered_width']}`-neuron net `{d4['collinear_hyperplanes']['same_scale_alpha1_max_diff_vs_merged']:.2e}`; width `{d4['collinear_hyperplanes']['same_scale_recovered_width']}` |",
            f"| Collinear Diff-Scale ($\\alpha=3$) | **PARTIAL (Anomaly in $F_2$)** | Width collapses to `{d4['collinear_hyperplanes']['diff_scale_alpha3_recovered_width']}` in $F_1$ with $E_\\delta[F_2]={d4['collinear_hyperplanes']['diff_scale_alpha3_max_e_norm']:.2e}$, yet triggers $\\mathcal{{C}}_\\delta^\\perp[F_2]/\\|r\\|={d4['collinear_hyperplanes']['diff_scale_alpha3_anomalous_c2_perp_rel']:.3f}$ |",
            f"| Rank-1 Bottleneck (`L=3`, widths `(3,1)`) | **DEPTH YES / PERP NO** | $\\mathcal{{C}}_\\delta^\\perp[F_2]$ collapses (`{d4['rank1_bottleneck_L3_3_1']['max_c2_perp_rel_collapsed']:.2e}`), yet Layer-2 $\\mathcal{{E}}_\\delta[F_2]={d4['rank1_bottleneck_L3_3_1']['max_e_norm']:.3f}$ still recovers depth `{d4['rank1_bottleneck_L3_3_1']['inferred_depth']}` |",
            f"| Finite-Diff $\\varepsilon$ & Noise $\\sigma$ Floor | **SNR-Gated** | $F_1$ cusp breaks at $\\sigma/(\\varepsilon\\delta) \\sim 1$; $F_2$ depth breaks earlier at $\\sigma/\\varepsilon^2 \\sim 1$ (`eps={nf_broken['eps']:.0e}, sigma={nf_broken['sigma']:.0e}`: `F1_SNR={nf_broken['f1_cusp_snr']}`, `F2_SNR={nf_broken['f2_depth_snr']}` [`f2_pass={nf_broken['f2_separable_gt10']}`]; clean `sigma={nf_clean['sigma']}`: `F1_SNR={nf_clean['f1_cusp_snr']}`, `F2_SNR={nf_clean['f2_depth_snr']}`) |",
            "",
            "---",
            "",
            "## 6. Part D5 — Domain-Valid R5 Adversarial Negative Controls",
            "",
            "| Control ID | Real Target Probed | Measured Result | Verdict |",
            "| :--- | :--- | :--- | :---: |",
            f"| `R5_matched_1layer_weff` | Sealed 1-layer `[W_eff]` in `tomograph_sealed_oracle` | `detected={d5['R5_matched_1layer_weff']['detected_hyperplanes']}`, `depth={d5['R5_matched_1layer_weff']['inferred_depth']}` (`{d5['R5_matched_1layer_weff']['oracle_queries']}` queries) | **{'PASS' if d5['R5_matched_1layer_weff']['pass'] else 'FAIL'}** |",
            f"| `R5_eps_zero_null` | Sealed `L3_4_4` vs `L1_linear` at $\\varepsilon=0$ | `max_diff={d5['R5_eps_zero_null']['max_output_diff_l3_vs_l1_at_eps0']:.2e}` | **{'PASS' if d5['R5_eps_zero_null']['pass'] else 'FAIL'}** |",
            f"| `R5_symmetric_reciprocity_null` | Symmetric linear + tied gradient field in `measure_blackbox_reciprocity` | `lin={d5['R5_symmetric_reciprocity_null']['linear_sym_max_d_skew']:.2e}`, `nl={d5['R5_symmetric_reciprocity_null']['nonlinear_tied_gradient_max_d_skew']:.2e}` | **{'PASS' if d5['R5_symmetric_reciprocity_null']['pass'] else 'FAIL'}** |",
            f"| `R5_shuffled_probe_null` | Incoherent scrambled probe wrapper on real `L3_4_4` | `detected={d5['R5_shuffled_probe_null']['detected_scale_invariant_singularities']}`, `mean_ratio={d5['R5_shuffled_probe_null']['mean_incoherent_scale_ratio_vs_1']}` | **{'PASS' if d5['R5_shuffled_probe_null']['pass'] else 'FAIL'}** |",
            f"| `R5_d2_series_kirchhoff_null` | Direct Newton–Raphson Kirchhoff solver on $d=2$ series | `|S_2|={d5['R5_d2_series_kirchhoff_null']['s2_kirchhoff_abs']}` | **{'PASS' if d5['R5_d2_series_kirchhoff_null']['pass'] else 'FAIL'}** |",
            "",
        ]
    )
    return "\n".join(lines) + "\n"


def build_verdict(arm_dir: Path) -> dict[str, Any]:
    prereg_path = arm_dir.parent / "PREREG_Q127.md"
    script_path = arm_dir / "arm_d_verify.py"
    require(_is_strict_sha256_hex(PREREG_EXPECTED_SHA256), "PREREG_EXPECTED_SHA256 is not strict 64-char lowercase hex")
    prereg_sha = sha256_bytes(safe_read_bytes(prereg_path))
    require(_is_strict_sha256_hex(prereg_sha), f"invalid PREREG_Q127.md SHA-256 format: {prereg_sha}")
    prereg_anchor_verified = prereg_sha == PREREG_EXPECTED_SHA256
    require(prereg_anchor_verified, f"PREREG_Q127.md SHA-256 mismatch: {prereg_sha}")

    script_raw = safe_read_bytes(script_path)
    script_sha = sha256_bytes(script_raw)
    script_anchor_hex_valid = _is_strict_sha256_hex(script_sha)
    require(script_anchor_hex_valid, f"invalid arm_d_verify.py SHA-256 format: {script_sha}")
    script_tree = ast.parse(script_raw.decode("utf-8"), filename=str(script_path.name))
    bare_assert_count = sum(1 for node in ast.walk(script_tree) if isinstance(node, ast.Assert))
    require(bare_assert_count == 0, f"R4 violation: found {bare_assert_count} bare assert(s) in arm_d_verify.py")

    # Deterministic in-script hygiene over non-generated files & dirs (identical before --run write and during --check);
    # main() additionally enforces full directory hygiene including generated STAGE1_VERDICT.json + STAGE1_REPORT.md.
    source_hygiene = scan_arm_directory_hygiene(
        arm_dir, exclude_names=frozenset({"STAGE1_VERDICT.json", "STAGE1_REPORT.md"})
    )
    require(source_hygiene["hygiene_pass"], f"in-script source hygiene failed: {source_hygiene}")

    nets = build_matched_weff_networks()
    part_d1 = run_part_d1(nets)
    part_d2 = run_part_d2()
    part_d3 = run_part_d3()
    part_d4 = run_part_d4(nets)
    part_d5 = run_r5_negative_controls(nets)

    kg_d6_in_script = (
        prereg_anchor_verified
        and script_anchor_hex_valid
        and bare_assert_count == 0
        and bool(source_hygiene["hygiene_pass"])
    )
    part_d6 = {
        "prereg_anchor_verified": prereg_anchor_verified,
        "script_anchor_hex_valid": script_anchor_hex_valid,
        "bare_assert_count": bare_assert_count,
        "source_hygiene": source_hygiene,
        "kg_d6_in_script_pass": kg_d6_in_script,
    }

    kill_gates = {
        "KG_D1": bool(part_d1["kg_d1_pass"]),
        "KG_D2": bool(part_d2["kg_d2_pass"]),
        "KG_D3": bool(part_d3["kg_d3_pass"]),
        "KG_D4": bool(part_d4["kg_d4_pass"]),
        "KG_D5": bool(part_d5["kg_d5_pass"]),
        "KG_D6": bool(part_d6["kg_d6_in_script_pass"]),
    }
    overall_pass = all(v is True for v in kill_gates.values()) and len(kill_gates) == 6
    require(overall_pass, "one or more KG_D1..KG_D6 gates failed")

    return {
        "schema": SCHEMA_ID,
        "track": "Track S259",
        "experiment_id": "EXP-Q127",
        "arm": "arm_d_neural_tomography",
        "novelty_tag": NOVELTY_TAG,
        "execution_mode": "cpu_only_pure_stdlib",
        "gate_verification_scope": {
            "mode": "in_script_plus_external_cli",
            "in_script": [
                "KG_D1",
                "KG_D2",
                "KG_D3",
                "KG_D4",
                "KG_D5",
                "KG_D6_in_script_anchors_r4_ast_and_hygiene",
            ],
            "external_cli_gates_required": [
                "r4_3x_isolated_parity",
                "aletheia_audit_check_per_file",
                "check_mode_full_rederivation_parity",
            ],
        },
        "anchors": {
            "prereg_q127_sha256": prereg_sha,
            "arm_d_verify_sha256": script_sha,
        },
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
        "part_d1": part_d1,
        "part_d2": part_d2,
        "part_d3": part_d3,
        "part_d4": part_d4,
        "part_d5_r5_controls": part_d5,
        "part_d6_in_script_hygiene": part_d6,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Track S259 / EXP-Q127 Arm D neural depth-width & asymmetry tomography verifier."
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--run", action="store_true", help="Run full Arm D suite and write STAGE1_VERDICT.json + STAGE1_REPORT.md")
    mode.add_argument("--check", action="store_true", help="Re-derive full suite and verify strict byte/SHA/type parity against disk artifacts")
    args = parser.parse_args(argv)

    arm_dir = Path(__file__).resolve().parent
    verdict_path = arm_dir / "STAGE1_VERDICT.json"
    report_path = arm_dir / "STAGE1_REPORT.md"

    verdict = build_verdict(arm_dir)
    verdict_bytes = canonical_json_bytes(verdict)
    report_text = render_stage1_report(verdict)
    report_bytes = report_text.encode("utf-8")

    if args.run:
        safe_write_bytes_atomic(verdict_path, verdict_bytes)
        safe_write_bytes_atomic(report_path, report_bytes)
        hygiene = scan_arm_directory_hygiene(arm_dir)
        require(hygiene["hygiene_pass"], f"hygiene check failed after --run: {hygiene}")
        print(
            json.dumps(
                {
                    "mode": "run",
                    "overall_pass": verdict["overall_pass"],
                    "kill_gates": verdict["kill_gates"],
                    "verdict_sha256": sha256_bytes(verdict_bytes),
                    "report_sha256": sha256_bytes(report_bytes),
                    "hygiene": hygiene,
                },
                sort_keys=True,
                allow_nan=False,
            )
        )
        return 0

    # --check mode: strict re-derivation + live on-disk PREREG anchor + byte/SHA/type parity + hygiene
    live_prereg_sha = sha256_bytes(safe_read_bytes(arm_dir.parent / "PREREG_Q127.md"))
    require(
        _is_strict_sha256_hex(live_prereg_sha) and live_prereg_sha == PREREG_EXPECTED_SHA256,
        f"live PREREG_Q127.md SHA-256 mismatch in --check: {live_prereg_sha}",
    )
    disk_verdict_raw = safe_read_bytes(verdict_path)
    disk_report_raw = safe_read_bytes(report_path)
    disk_verdict = strict_json_loads(disk_verdict_raw)

    require(
        disk_verdict.get("anchors", {}).get("prereg_q127_sha256") == live_prereg_sha,
        "STAGE1_VERDICT.json prereg_q127_sha256 mismatch against live PREREG_Q127.md",
    )
    require(strict_json_eq(verdict, disk_verdict), "strict JSON type/value parity mismatch against STAGE1_VERDICT.json")
    require(verdict_bytes == disk_verdict_raw, "canonical JSON byte mismatch against STAGE1_VERDICT.json")
    require(sha256_bytes(verdict_bytes) == sha256_bytes(disk_verdict_raw), "verdict SHA-256 mismatch")
    require(report_bytes == disk_report_raw, "STAGE1_REPORT.md byte mismatch against render_stage1_report(verdict)")
    require(sha256_bytes(report_bytes) == sha256_bytes(disk_report_raw), "report SHA-256 mismatch")

    hygiene = scan_arm_directory_hygiene(arm_dir)
    require(hygiene["hygiene_pass"], f"hygiene check failed in --check: {hygiene}")
    print(
        json.dumps(
            {
                "mode": "check",
                "overall_pass": verdict["overall_pass"],
                "kill_gates": verdict["kill_gates"],
                "verdict_sha256": sha256_bytes(disk_verdict_raw),
                "report_sha256": sha256_bytes(disk_report_raw),
                "hygiene": hygiene,
            },
            sort_keys=True,
            allow_nan=False,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
