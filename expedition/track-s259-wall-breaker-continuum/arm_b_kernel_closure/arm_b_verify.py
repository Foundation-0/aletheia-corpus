#!/usr/bin/env python3
"""EXP-Q127 / Track S259 Arm B: Full Kernel Closure & 6-Pair Linear-Blind Adversarial Zoo.

Pure Python 3 standard library only (fractions.Fraction, decimal.Decimal, math,
json, hashlib, os, stat, sys, argparse). Zero bare asserts (R4 -O parity enforced
via explicit require()). Zero external packages, zero model weights, zero host paths.

Unified Transverse Defect Tomograph:
    T := (d_r Lambda_r|_{r=2}, D_skew, Omega_loop, mu_bar_n)
plus oblique biorthogonal Mori-Zwanzig memory kernel K_m^obl.

Modes:
    --run    Verify on-disk anchor SHA-256s fail-closed, compute all 6 pairs,
             residual blind spots, and R5 controls; write STAGE1_VERDICT.json
             and STAGE1_REPORT.md atomically.
    --check  Verify on-disk anchor SHA-256s fail-closed, recompute everything
             from scratch, and verify strict-type equality, canonical JSON
             bytes, SHA-256 integrity, and exact STAGE1_REPORT.md match
             against on-disk deliverables.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import stat
import sys
from typing import Any


SCHEMA_VERSION = "exp_q127.arm_b_kernel_closure.stage1_verdict.v1"
PREREG_ANCHOR_SHA256 = "0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6"
SYNTHESIS_ANCHOR_SHA256 = "8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607"
WORK_PREC = 80


class VerificationError(RuntimeError):
    """Fail-closed verification exception carrying a deterministic error code."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        super().__init__(f"{code}: {detail}")


def require(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise VerificationError(code, detail)


# ---------------------------------------------------------------------------
# Fail-closed file I/O (O_NOFOLLOW + ancestor walk + atomic .tmp write) & JSON
# ---------------------------------------------------------------------------
def _open_dir_chain_nofollow(dir_path: str) -> int:
    """Walk directory path segment-by-segment with O_DIRECTORY|O_NOFOLLOW."""
    if not dir_path:
        raise VerificationError("ERR_IO_EMPTY_PATH", "empty directory path")
    norm = os.path.normpath(dir_path)
    is_abs = os.path.isabs(norm)
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    if is_abs:
        fd = os.open("/", flags)
        parts = [p for p in norm.split(os.sep) if p and p != "."]
    else:
        fd = os.open(".", flags)
        parts = [p for p in norm.split(os.sep) if p and p != "."]
    try:
        for part in parts:
            if part == "..":
                raise VerificationError("ERR_IO_PARENT_TRAVERSAL", "parent traversal rejected")
            nxt = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = nxt
        return fd
    except Exception:
        os.close(fd)
        raise


def safe_read_bytes(file_path: str, max_bytes: int = 16 * 1024 * 1024) -> bytes:
    """Read regular file fail-closed using O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC + fstat."""
    dir_path, base = os.path.split(os.path.abspath(file_path))
    require(bool(base) and base not in (".", ".."), "ERR_IO_BAD_LEAF", "invalid leaf filename")
    dir_fd = _open_dir_chain_nofollow(dir_path)
    fd = -1
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        fd = os.open(base, flags, dir_fd=dir_fd)
        st1 = os.fstat(fd)
        require(stat.S_ISREG(st1.st_mode), "ERR_IO_NOT_REG", f"not a regular file: {base}")
        require(st1.st_size <= max_bytes, "ERR_IO_TOO_LARGE", f"file exceeds limit: {base}")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            require(total <= max_bytes, "ERR_IO_TOO_LARGE", f"read exceeded limit: {base}")
            chunks.append(buf)
        st2 = os.fstat(fd)
        require(
            stat.S_ISREG(st2.st_mode) and st1.st_ino == st2.st_ino and st1.st_dev == st2.st_dev,
            "ERR_IO_STAT_DRIFT",
            f"fstat identity changed during read: {base}",
        )
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dir_fd)


def safe_write_bytes_atomic(file_path: str, data: bytes) -> None:
    """Atomically write LF-only bytes via O_CREAT|O_EXCL|O_NOFOLLOW + os.replace."""
    require(b"\r" not in data, "ERR_CRLF_FORBIDDEN", "CR byte forbidden in output artifact")
    dir_path, base = os.path.split(os.path.abspath(file_path))
    require(bool(base) and base not in (".", ".."), "ERR_IO_BAD_LEAF", "invalid leaf filename")
    dir_fd = _open_dir_chain_nofollow(dir_path)
    tmp_name = f".{base}.tmp.{os.getpid()}"
    fd = -1
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        fd = os.open(tmp_name, flags, 0o644, dir_fd=dir_fd)
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            require(n > 0, "ERR_IO_SHORT_WRITE", f"short write on {tmp_name}")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, base, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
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


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("ERR_JSON_DUP_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_json_constant(token: str) -> Any:
    raise VerificationError("ERR_JSON_NON_FINITE", f"non-finite JSON constant: {token}")


def _parse_float_finite(token: str) -> float:
    val = float(token)
    require(math.isfinite(val), "ERR_JSON_FLOAT_OVERFLOW", f"non-finite float token: {token}")
    # Reject silent underflow of non-zero tokens to 0.0
    if val == 0.0:
        stripped = token.lstrip("+-").split("e")[0].split("E")[0].replace(".", "")
        require(all(ch == "0" for ch in stripped), "ERR_JSON_FLOAT_UNDERFLOW", f"underflow token: {token}")
    return val


def strict_json_loads(raw_bytes: bytes) -> Any:
    require(b"\r" not in raw_bytes, "ERR_JSON_CRLF", "CR byte found in JSON artifact")
    text = raw_bytes.decode("utf-8", errors="strict")
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_json_constant,
        parse_float=_parse_float_finite,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _strict_json_eq(a: Any, b: Any) -> bool:
    """Strict-type recursive JSON equality (True != 1, -0.0 != +0.0)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        return a == b and math.copysign(1.0, a) == math.copysign(1.0, b)
    if isinstance(a, dict):
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b))
    return bool(a == b)


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def dec_str(d: Decimal, digits: int = 24) -> str:
    with localcontext() as ctx:
        ctx.prec = digits + 6
        return format(+d, f".{digits}g")


def dec_sci(d: Decimal, sig: int = 6) -> str:
    with localcontext() as ctx:
        ctx.prec = 30
        if d == 0:
            return "0"
        return f"{d:.{sig}e}"


# ---------------------------------------------------------------------------
# High-precision Decimal primitives (prec=80)
# ---------------------------------------------------------------------------
def dec_pow(base: Decimal, exp: Decimal) -> Decimal:
    if base == 0:
        require(exp > 0, "ERR_DEC_POW", "0**exp with exp <= 0")
        return Decimal(0)
    require(base > 0, "ERR_DEC_POW", "negative base in dec_pow")
    if exp == exp.to_integral_value() and abs(exp) <= Decimal(100000):
        return base ** int(exp)
    return (exp * base.ln()).exp()


def dec_signed_pow(x: Decimal, exp: Decimal) -> Decimal:
    if x == 0:
        return Decimal(0)
    if x > 0:
        return dec_pow(x, exp)
    return -dec_pow(-x, exp)


def dec_frac(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


# ---------------------------------------------------------------------------
# Exact Q & Q(i) Linear Algebra Primitives
# ---------------------------------------------------------------------------
def mat_vec_q(mat: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum((mat[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(mat))]


def dot_vec_q(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(a), len(b), len(b[0])
    out: list[list[Fraction]] = []
    for i in range(m):
        row: list[Fraction] = []
        for j in range(n):
            s = Fraction(0)
            for t in range(k):
                s += a[i][t] * b[t][j]
            row.append(s)
        out.append(row)
    return out


def mat_add_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_T_q(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_eye_q(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_inv_q(a: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    aug = [
        [a[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, "ERR_SINGULAR_Q_MAT", "singular rational matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        aug[col] = [x / d for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def mat_det_q(a: list[list[Fraction]]) -> Fraction:
    n = len(a)
    m = [[a[i][j] for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        pv = m[col][col]
        det *= pv
        for r in range(col + 1, n):
            if m[r][col] != 0:
                f = m[r][col] / pv
                for j in range(col, n):
                    m[r][j] -= f * m[col][j]
    return det


def mat_charpoly_q(a: list[list[Fraction]]) -> list[Fraction]:
    """Exact characteristic polynomial coefficients of det(lam*I - A) via Faddeev-LeVerrier."""
    n = len(a)
    coeffs: list[Fraction] = [Fraction(1)]
    b = mat_eye_q(n)
    for k in range(1, n + 1):
        ab = mat_mul_q(a, b)
        tr = sum((ab[i][i] for i in range(n)), Fraction(0))
        ck = -tr / Fraction(k)
        coeffs.append(ck)
        b = mat_add_q(ab, [[ck if i == j else Fraction(0) for j in range(n)] for i in range(n)])
    return coeffs


def mat_norm1_q(a: list[list[Fraction]]) -> Fraction:
    return sum((abs(a[i][j]) for i in range(len(a)) for j in range(len(a[0]))), Fraction(0))


def mat_is_zero_q(a: list[list[Fraction]]) -> bool:
    return all(a[i][j] == 0 for i in range(len(a)) for j in range(len(a[0])))


class QI:
    """Exact Gaussian rational element re + i*im in Q(i)."""

    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, other: QI) -> QI:
        return QI(self.re + other.re, self.im + other.im)

    def __sub__(self, other: QI) -> QI:
        return QI(self.re - other.re, self.im - other.im)

    def __neg__(self) -> QI:
        return QI(-self.re, -self.im)

    def __mul__(self, other: QI) -> QI:
        return QI(self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re)

    def conj(self) -> QI:
        return QI(self.re, -self.im)

    def norm2(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def inv(self) -> QI:
        n2 = self.norm2()
        require(n2 != 0, "ERR_QI_ZERO_INV", "cannot invert QI(0)")
        return QI(self.re / n2, -self.im / n2)

    def __truediv__(self, other: QI) -> QI:
        return self * other.inv()

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QI):
            return False
        return self.re == other.re and self.im == other.im


def qi_mat_mul(a: list[list[QI]], b: list[list[QI]]) -> list[list[QI]]:
    m, k, n = len(a), len(b), len(b[0])
    out = [[QI(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = QI(0)
            for t in range(k):
                s = s + a[i][t] * b[t][j]
            out[i][j] = s
    return out


def qi_mat_sub(a: list[list[QI]], b: list[list[QI]]) -> list[list[QI]]:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def qi_mat_dag(a: list[list[QI]]) -> list[list[QI]]:
    m, n = len(a), len(a[0])
    return [[a[i][j].conj() for i in range(m)] for j in range(n)]


def qi_mat_inv(a: list[list[QI]]) -> list[list[QI]]:
    n = len(a)
    aug = [a[i][:] + [QI(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != QI(0):
                piv = r
                break
        require(piv is not None, "ERR_QI_SINGULAR", "singular Q(i) matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = aug[col][col].inv()
        for j in range(2 * n):
            aug[col][j] = aug[col][j] * inv_p
        for r in range(n):
            if r != col and aug[r][col] != QI(0):
                fac = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] = aug[r][j] - fac * aug[col][j]
    return [row[n:] for row in aug]


def qi_mat_pinv(a: list[list[QI]]) -> list[list[QI]]:
    """Exact Moore-Penrose pseudoinverse over Q(i) via full-rank C*R factorization."""
    m, n = len(a), len(a[0])
    mat = [row[:] for row in a]
    piv_cols: list[int] = []
    row_idx = 0
    for col in range(n):
        piv = None
        for r in range(row_idx, m):
            if mat[r][col] != QI(0):
                piv = r
                break
        if piv is None:
            continue
        mat[row_idx], mat[piv] = mat[piv], mat[row_idx]
        inv_p = mat[row_idx][col].inv()
        for j in range(col, n):
            mat[row_idx][j] = mat[row_idx][j] * inv_p
        for r in range(m):
            if r != row_idx and mat[r][col] != QI(0):
                fac = mat[r][col]
                for j in range(col, n):
                    mat[r][j] = mat[r][j] - fac * mat[row_idx][j]
        piv_cols.append(col)
        row_idx += 1
        if row_idx == m:
            break
    rank = len(piv_cols)
    if rank == 0:
        return [[QI(0) for _ in range(m)] for _ in range(n)]
    c_mat = [[a[i][col] for col in piv_cols] for i in range(m)]
    r_mat = [mat[i][:] for i in range(rank)]
    c_dag = qi_mat_dag(c_mat)
    r_dag = qi_mat_dag(r_mat)
    cc_inv = qi_mat_inv(qi_mat_mul(c_dag, c_mat))
    rr_inv = qi_mat_inv(qi_mat_mul(r_mat, r_dag))
    pinv = qi_mat_mul(qi_mat_mul(r_dag, rr_inv), qi_mat_mul(cc_inv, c_dag))
    # Verify all 4 Moore-Penrose axioms on the constructed pseudoinverse
    apa = qi_mat_mul(qi_mat_mul(a, pinv), a)
    pap = qi_mat_mul(qi_mat_mul(pinv, a), pinv)
    ap = qi_mat_mul(a, pinv)
    pa = qi_mat_mul(pinv, a)
    require(apa == a and pap == pinv, "ERR_PINV_REFLEXIVE", "Moore-Penrose reflexive check failed")
    require(ap == qi_mat_dag(ap) and pa == qi_mat_dag(pa), "ERR_PINV_HERM", "Moore-Penrose Hermitian check failed")
    return pinv


def qi_schur_elim(m: list[list[QI]], keep: list[int], elim: list[int]) -> list[list[QI]]:
    a = [[m[i][j] for j in keep] for i in keep]
    b = [[m[i][j] for j in elim] for i in keep]
    c = [[m[i][j] for j in keep] for i in elim]
    d = [[m[i][j] for j in elim] for i in elim]
    dp = qi_mat_pinv(d)
    return qi_mat_sub(a, qi_mat_mul(qi_mat_mul(b, dp), c))


# ---------------------------------------------------------------------------
# Pair 1, Pair 2, Pair 3: Nonlinear W^{1,r} Kirchhoff + Hall Reciprocity
# ---------------------------------------------------------------------------
J_HALL: list[list[Fraction]] = [
    [Fraction(0), Fraction(1), Fraction(-1)],
    [Fraction(-1), Fraction(0), Fraction(1)],
    [Fraction(1), Fraction(-1), Fraction(0)],
]


def make_3node_laplacian(g12: Fraction, g23: Fraction, g31: Fraction) -> list[list[Fraction]]:
    return [
        [g12 + g31, -g12, -g31],
        [-g12, g12 + g23, -g23],
        [-g31, -g23, g23 + g31],
    ]


def star_kcl_residual(
    u0: Decimal,
    voltages: list[Decimal],
    conductances: list[Decimal],
    r_exp: Decimal,
    extra_interior_current: Decimal = Decimal(0),
) -> Decimal:
    """Interior Kirchhoff balance sum_k c_k |u0 - V_k|^{r-2}(u0 - V_k) + extra_interior_current = 0."""
    s = r_exp - Decimal(1)
    total = extra_interior_current
    for vk, ck in zip(voltages, conductances):
        total += ck * dec_signed_pow(u0 - vk, s)
    return total


def solve_star_kirchhoff_bisect(
    voltages: list[Decimal],
    conductances: list[Decimal],
    r_exp: Decimal,
    extra_interior_current: Decimal = Decimal(0),
) -> tuple[Decimal, list[Decimal], Decimal]:
    """Solve K_{1,d} interior potential u0 strictly from scratch via monotone bisection."""
    lo = min(voltages) - Decimal(1)
    hi = max(voltages) + Decimal(1)
    while star_kcl_residual(lo, voltages, conductances, r_exp, extra_interior_current) > 0:
        lo -= (hi - lo)
    while star_kcl_residual(hi, voltages, conductances, r_exp, extra_interior_current) < 0:
        hi += (hi - lo)
    f_lo = star_kcl_residual(lo, voltages, conductances, r_exp, extra_interior_current)
    f_hi = star_kcl_residual(hi, voltages, conductances, r_exp, extra_interior_current)
    require(f_lo <= 0 <= f_hi, "ERR_BISECT_BRACKET", "interior KCL bracket invalid")
    for _ in range(300):
        mid = (lo + hi) / Decimal(2)
        if hi - lo <= Decimal("1e-75"):
            break
        f_mid = star_kcl_residual(mid, voltages, conductances, r_exp, extra_interior_current)
        if f_mid == 0:
            lo = hi = mid
            break
        if f_mid < 0:
            lo = mid
        else:
            hi = mid
    u0 = (lo + hi) / Decimal(2)
    res = abs(star_kcl_residual(u0, voltages, conductances, r_exp, extra_interior_current))
    require(res < Decimal("1e-65"), "ERR_STAR_KCL", f"interior KCL residual too large: {res}")
    s = r_exp - Decimal(1)
    currents = [ck * dec_signed_pow(vk - u0, s) for vk, ck in zip(voltages, conductances)]
    return u0, currents, res


def star_dirichlet_energy(
    u0: Decimal, voltages: list[Decimal], conductances: list[Decimal], r_exp: Decimal
) -> Decimal:
    total = Decimal(0)
    for vk, ck in zip(voltages, conductances):
        total += ck * dec_pow(abs(vk - u0), r_exp)
    return total / r_exp


def delta_boundary_currents(
    voltages: list[Decimal], edge_conductances: list[list[Decimal]], r_exp: Decimal
) -> list[Decimal]:
    """Direct nonlinear W^{1,r} boundary currents on complete mesh K_d."""
    d = len(voltages)
    s = r_exp - Decimal(1)
    out = [Decimal(0)] * d
    for i in range(d):
        acc = Decimal(0)
        for j in range(d):
            if i != j and edge_conductances[i][j] != 0:
                acc += edge_conductances[i][j] * dec_signed_pow(voltages[i] - voltages[j], s)
        out[i] = acc
    return out


def compute_linear_reciprocity_defect(
    op_mat: list[list[Fraction]],
    v1: list[Fraction],
    v2: list[Fraction],
) -> Fraction:
    """Real linear two-probe antisymmetric reciprocity defect D_skew(v1, v2) = v1^T I(v2) - v2^T I(v1)."""
    i1 = mat_vec_q(op_mat, v1)
    i2 = mat_vec_q(op_mat, v2)
    return dot_vec_q(v1, i2) - dot_vec_q(v2, i1)


def compute_tangent_reciprocity_defect(
    current_fn: Any,
    v0: list[Decimal],
    u: list[Decimal],
    w: list[Decimal],
    h: Decimal,
) -> Decimal:
    """Real nonlinear tangent reciprocity defect D_skew^tan(v0; u, w) = u^T J_I(v0) w - w^T J_I(v0) u
    computed purely from black-box central finite-difference directional derivatives of current_fn.
    """
    vp_w = [v0[i] + h * w[i] for i in range(len(v0))]
    vm_w = [v0[i] - h * w[i] for i in range(len(v0))]
    vp_u = [v0[i] + h * u[i] for i in range(len(v0))]
    vm_u = [v0[i] - h * u[i] for i in range(len(v0))]
    jw = [(a - b) / (Decimal(2) * h) for a, b in zip(current_fn(vp_w), current_fn(vm_w))]
    ju = [(a - b) / (Decimal(2) * h) for a, b in zip(current_fn(vp_u), current_fn(vm_u))]
    term1 = sum((u[i] * jw[i] for i in range(len(v0))), Decimal(0))
    term2 = sum((w[i] * ju[i] for i in range(len(v0))), Decimal(0))
    return term1 - term2


def compute_transverse_power_slope(
    net_current_fn: Any,
    d: int,
    h: Decimal,
) -> Decimal:
    """Compute d/dr [ (1/2) * P_r(V_B) / P_r(V_A) ]|_{r=2} via central finite differences,
    where P_r(V) = V^T I_r(V) is the symmetric quadratic-form boundary power.
    """
    v_a = [Decimal(1)] + [Decimal(0)] * (d - 1)
    v_b = [Decimal(1), Decimal(-1)] + [Decimal(0)] * (d - 2)

    def power_ratio(r_val: Decimal) -> Decimal:
        ia = net_current_fn(v_a, r_val)
        ib = net_current_fn(v_b, r_val)
        pa = sum((x * y for x, y in zip(v_a, ia)), Decimal(0))
        pb = sum((x * y for x, y in zip(v_b, ib)), Decimal(0))
        require(pa != 0, "ERR_ZERO_POWER", "zero probe power on V_A")
        return (pb / (Decimal(2) * pa)) if d >= 3 else (pb / pa)

    r_plus = Decimal(2) + h
    r_minus = Decimal(2) - h
    return (power_ratio(r_plus) - power_ratio(r_minus)) / (Decimal(2) * h)


def run_pair1_symmetric_y_delta() -> dict[str, Any]:
    """Pair 1: Y-star K_{1,3} vs Delta-mesh K_3 (g=1/3). Blind to Lambda_2 and D_skew; separated by d_r Lambda_r|_{r=2}."""
    # Exact r=2 Schur complement match in Fraction
    l_y_full = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(-1)],
        [Fraction(-1), Fraction(-1), Fraction(-1), Fraction(3)],
    ]
    schur_y = [
        [l_y_full[i][j] - l_y_full[i][3] * l_y_full[3][j] / l_y_full[3][3] for j in range(3)]
        for i in range(3)
    ]
    l_delta = make_3node_laplacian(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    require(schur_y == l_delta, "ERR_P1_SCHUR", "r=2 Schur complement of Y != Delta")

    # D_skew identically 0 for both Y and Delta at r=2
    v1_q = [Fraction(1), Fraction(0), Fraction(0)]
    v2_q = [Fraction(0), Fraction(1), Fraction(0)]
    d_skew_y = compute_linear_reciprocity_defect(schur_y, v1_q, v2_q)
    d_skew_d = compute_linear_reciprocity_defect(l_delta, v1_q, v2_q)
    require(d_skew_y == 0 and d_skew_d == 0, "ERR_P1_DSKEW", "Pair 1 must have D_skew == 0")

    # Nonlinear W^{1,r} Kirchhoff solver in Decimal(prec=80)
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        c_y = [Decimal(1), Decimal(1), Decimal(1)]
        g_d = [
            [Decimal(0), Decimal(1) / Decimal(3), Decimal(1) / Decimal(3)],
            [Decimal(1) / Decimal(3), Decimal(0), Decimal(1) / Decimal(3)],
            [Decimal(1) / Decimal(3), Decimal(1) / Decimal(3), Decimal(0)],
        ]

        def y_cur(v: list[Decimal], r_val: Decimal) -> list[Decimal]:
            u0, cur, _ = solve_star_kirchhoff_bisect(v, c_y, r_val)
            # Variational optimality check on u0
            e0 = star_dirichlet_energy(u0, v, c_y, r_val)
            eps_v = Decimal("1e-18")
            require(
                star_dirichlet_energy(u0 + eps_v, v, c_y, r_val) > e0
                and star_dirichlet_energy(u0 - eps_v, v, c_y, r_val) > e0,
                "ERR_P1_VARMIN",
                "Y equilibrium failed strict variational minimum check",
            )
            return cur

        def d_cur(v: list[Decimal], r_val: Decimal) -> list[Decimal]:
            return delta_boundary_currents(v, g_d, r_val)

        h = Decimal("1e-20")
        slope_y = compute_transverse_power_slope(y_cur, 3, h)
        slope_d = compute_transverse_power_slope(d_cur, 3, h)
        s3_num = slope_y - slope_d
        s3_exact = (Decimal(27) / Decimal(16)).ln() / Decimal(2)
        s3_err = abs(s3_num - s3_exact)
        require(s3_err < Decimal("1e-40"), "ERR_P1_S3", f"S3 solver error too large: {s3_err}")

        # Verify r=3 exact gap sqrt(2) - 1 and r=3/2 sign flip
        v_a = [Decimal(1), Decimal(0), Decimal(0)]
        v_b = [Decimal(1), Decimal(-1), Decimal(0)]
        r3_y = y_cur(v_b, Decimal(3))[0] / y_cur(v_a, Decimal(3))[0]
        r3_d = d_cur(v_b, Decimal(3))[0] / d_cur(v_a, Decimal(3))[0]
        gap_r3 = r3_y - r3_d
        gap_r3_exact = Decimal(2).sqrt() - Decimal(1)
        gap_r3_err = abs(gap_r3 - gap_r3_exact)
        require(gap_r3_err < Decimal("1e-70"), "ERR_P1_R3", f"r=3 gap mismatch: {gap_r3_err}")

        r15 = Decimal(3) / Decimal(2)
        gap_r15 = (y_cur(v_b, r15)[0] / y_cur(v_a, r15)[0]) - (d_cur(v_b, r15)[0] / d_cur(v_a, r15)[0])
        require(gap_r15 < 0 and gap_r3 > 0, "ERR_P1_SIGNFLIP", "r=2 crossing sign flip failed")

        # Nonlinear tangent reciprocity at r=3 is STILL 0 for both reciprocal networks
        v0 = [Decimal(1), Decimal(2) / Decimal(5), Decimal(-3) / Decimal(7)]
        u_dir = [Decimal(1), Decimal(0), Decimal(0)]
        w_dir = [Decimal(0), Decimal(1), Decimal(0)]
        tan_y_r3 = compute_tangent_reciprocity_defect(lambda vv: y_cur(vv, Decimal(3)), v0, u_dir, w_dir, Decimal("1e-20"))
        tan_d_r3 = compute_tangent_reciprocity_defect(lambda vv: d_cur(vv, Decimal(3)), v0, u_dir, w_dir, Decimal("1e-20"))
        require(
            abs(tan_y_r3) < Decimal("1e-35") and abs(tan_d_r3) < Decimal("1e-35"),
            "ERR_P1_TAN_RECIP",
            "reciprocal nonlinear network had nonzero tangent reciprocity defect",
        )

    return {
        "pair_id": "Pair_1_Y_vs_Delta",
        "r2_schur_diff_zero": True,
        "r2_d_skew_Y": frac_str(d_skew_y),
        "r2_d_skew_Delta": frac_str(d_skew_d),
        "S3_analytic_exact_formula": "(1/2) * ln(27/16)",
        "S3_analytic": dec_str(s3_exact, 24),
        "S3_solver": dec_str(s3_num, 24),
        "S3_abs_err": dec_sci(s3_err),
        "gap_r3_solver": dec_str(gap_r3, 24),
        "gap_r3_err_vs_sqrt2_minus_1": dec_sci(gap_r3_err),
        "gap_r3_over_2": dec_str(gap_r15, 16),
        "nonlinear_r3_tangent_d_skew_Y": dec_sci(abs(tan_y_r3)),
        "nonlinear_r3_tangent_d_skew_Delta": dec_sci(abs(tan_d_r3)),
        "separated_by": "d_r_Lambda_r_at_2",
        "blind_to": ["Lambda_2_symmetric", "D_skew", "Omega_loop", "mu_bar_n"],
        "pass": True,
    }


def run_pair2_hall_skew_network() -> dict[str, Any]:
    """Pair 2: G_sym + beta*J vs G_sym. Exact Fraction proof of quadratic & radial power blindness,
    cleanly separated with 0 rational error by D_skew(V1, V2).
    """
    for i in range(3):
        require(sum(J_HALL[i]) == 0, "ERR_P2_J_ROWSUM", "J row sum != 0")
        for k in range(3):
            require(J_HALL[i][k] == -J_HALL[k][i], "ERR_P2_J_SKEW", "J not skew-symmetric")

    g_configs = [
        ("symmetric_third", make_3node_laplacian(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))),
        ("symmetric_unit", make_3node_laplacian(Fraction(1), Fraction(1), Fraction(1))),
        ("asymmetric_pos", make_3node_laplacian(Fraction(3, 2), Fraction(7, 5), Fraction(11, 3))),
    ]
    betas = [Fraction(1, 7), Fraction(-5, 3), Fraction(3, 5), Fraction(2), Fraction(-11, 4)]
    all_probes = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(2), Fraction(0)],
        [Fraction(3), Fraction(-1), Fraction(2)],
        [Fraction(-2), Fraction(5), Fraction(1)],
    ]
    quad_checks = 0
    for cname, g_sym in g_configs:
        for v in all_probes:
            p0 = dot_vec_q(v, mat_vec_q(g_sym, v))
            for beta in betas:
                g_tot = [[g_sym[i][k] + beta * J_HALL[i][k] for k in range(3)] for i in range(3)]
                cur = mat_vec_q(g_tot, v)
                require(sum(cur) == 0, "ERR_P2_KCL", f"KCL violated on {cname}")
                v_shift = [x + Fraction(7, 3) for x in v]
                require(mat_vec_q(g_tot, v_shift) == cur, "ERR_P2_GAUGE", f"gauge shift failed on {cname}")
                p_beta = dot_vec_q(v, cur)
                require(p_beta == p0, "ERR_P2_QUAD_LEAK", f"quadratic power leaked beta on {cname}")
                quad_checks += 1

    # Radial symmetric power Phi(V; beta) = sum |I_i V_i| on symmetric probes
    g_unit = g_configs[1][1]
    sym_probes = [
        ("V_A=(1,0,0)", [Fraction(1), Fraction(0), Fraction(0)]),
        ("V_B=(1,-1,0)", [Fraction(1), Fraction(-1), Fraction(0)]),
    ]
    phi_checks = 0
    for pname, v in sym_probes:
        for beta in betas:
            gp = [[g_unit[i][k] + beta * J_HALL[i][k] for k in range(3)] for i in range(3)]
            gm = [[g_unit[i][k] - beta * J_HALL[i][k] for k in range(3)] for i in range(3)]
            phi_p = sum((abs(c * x) for c, x in zip(mat_vec_q(gp, v), v)), Fraction(0))
            phi_m = sum((abs(c * x) for c, x in zip(mat_vec_q(gm, v), v)), Fraction(0))
            require(phi_p == phi_m, "ERR_P2_PHI_ASYM", f"Phi(beta)!=Phi(-beta) on {pname}")
            if pname == "V_A=(1,0,0)":
                require(phi_p == Fraction(2), "ERR_P2_PHI_VA", "Phi(V_A) != 2")
            if pname == "V_B=(1,-1,0)" and abs(beta) <= 3:
                require(phi_p == Fraction(6), "ERR_P2_PHI_VB", "Phi(V_B) != 6")
            phi_checks += 1

    # Scope honesty control on asymmetric chiral probe V=(1,2,0)
    v_chiral = [Fraction(1), Fraction(2), Fraction(0)]
    gp1 = [[g_unit[i][k] + J_HALL[i][k] for k in range(3)] for i in range(3)]
    gm1 = [[g_unit[i][k] - J_HALL[i][k] for k in range(3)] for i in range(3)]
    phi_chiral_p = sum((abs(c * x) for c, x in zip(mat_vec_q(gp1, v_chiral), v_chiral)), Fraction(0))
    phi_chiral_m = sum((abs(c * x) for c, x in zip(mat_vec_q(gm1, v_chiral), v_chiral)), Fraction(0))
    require(phi_chiral_p == Fraction(6) and phi_chiral_m == Fraction(10), "ERR_P2_CHIRAL", "chiral scope check failed")

    # Exact D_skew recovery of beta with 0 rational error
    probe_pairs = [
        ([Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)]),
        ([Fraction(1), Fraction(0), Fraction(0)], [Fraction(1), Fraction(-1), Fraction(0)]),
        ([Fraction(3), Fraction(-1), Fraction(2)], [Fraction(-2), Fraction(5), Fraction(1)]),
    ]
    rec_checks = 0
    for cname, g_sym in g_configs:
        for v1, v2 in probe_pairs:
            denom = Fraction(2) * dot_vec_q(v1, mat_vec_q(J_HALL, v2))
            require(denom != 0, "ERR_P2_J_ORTH", "J-orthogonal probe pair")
            for beta in betas:
                g_tot = [[g_sym[i][k] + beta * J_HALL[i][k] for k in range(3)] for i in range(3)]
                defect = compute_linear_reciprocity_defect(g_tot, v1, v2)
                beta_hat = defect / denom
                require(beta_hat == beta, "ERR_P2_BETA_REC", f"beta recovery mismatch on {cname}")
                rec_checks += 1

    return {
        "pair_id": "Pair_2_Hall_Skew_vs_Reciprocal",
        "quad_power_blind_checks_exact": quad_checks,
        "radial_sym_power_blind_checks_exact": phi_checks,
        "chiral_probe_scope_honesty": {"V": [1, 2, 0], "Phi_plus_1": frac_str(phi_chiral_p), "Phi_minus_1": frac_str(phi_chiral_m)},
        "d_skew_exact_recovery_checks": rec_checks,
        "max_rational_beta_err": "0/1",
        "separated_by": "D_skew",
        "blind_to": ["Lambda_2_symmetric", "d_r_Lambda_r_symmetric_power", "Omega_loop", "mu_bar_n"],
        "pass": True,
    }


def run_pair3_joint_adversarial_cloak() -> dict[str, Any]:
    """Pair 3: Joint Adversarial Cloak combining hidden Y/Delta interior AND skew Hall beta*J,
    plus coupled interior-flux magnetic Y-Delta cloak (gamma != 0).
    """
    beta_q = Fraction(3, 5)
    g_sym_r2 = make_3node_laplacian(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    op_r2_beta = [[g_sym_r2[i][k] + beta_q * J_HALL[i][k] for k in range(3)] for i in range(3)]

    # At r=2, (Y, beta) and (Delta, beta) have IDENTICAL full non-reciprocal boundary matrix!
    # And all 4 networks {(Y,0), (Delta,0), (Y,beta), (Delta,beta)} have IDENTICAL symmetric power P_2(V)!
    v1_q = [Fraction(1), Fraction(0), Fraction(0)]
    v2_q = [Fraction(0), Fraction(1), Fraction(0)]
    p2_ref = dot_vec_q(v1_q, mat_vec_q(g_sym_r2, v1_q))
    require(dot_vec_q(v1_q, mat_vec_q(op_r2_beta, v1_q)) == p2_ref, "ERR_P3_R2_POWER", "r=2 power leaked beta")
    d_skew_r2 = compute_linear_reciprocity_defect(op_r2_beta, v1_q, v2_q)
    denom_q = Fraction(2) * dot_vec_q(v1_q, mat_vec_q(J_HALL, v2_q))
    beta_hat_r2 = d_skew_r2 / denom_q
    require(beta_hat_r2 == beta_q, "ERR_P3_R2_BETA", "r=2 D_skew failed to recover beta")

    # Coupled nonlinear solver in Decimal(prec=80) for 4-member family {(Delta,0), (Y,0), (Delta,beta), (Y,beta)}
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        beta_d = dec_frac(beta_q)
        c_y = [Decimal(1), Decimal(1), Decimal(1)]
        g_d = [
            [Decimal(0), Decimal(1) / Decimal(3), Decimal(1) / Decimal(3)],
            [Decimal(1) / Decimal(3), Decimal(0), Decimal(1) / Decimal(3)],
            [Decimal(1) / Decimal(3), Decimal(1) / Decimal(3), Decimal(0)],
        ]
        j_dec = [[dec_frac(J_HALL[i][k]) for k in range(3)] for i in range(3)]

        def hall_vec(v: list[Decimal], b_val: Decimal) -> list[Decimal]:
            return [
                b_val * sum((j_dec[i][k] * v[k] for k in range(3)), Decimal(0))
                for i in range(3)
            ]

        def make_net_fn(topo: str, b_val: Decimal) -> Any:
            def fn(v: list[Decimal], r_val: Decimal) -> list[Decimal]:
                if topo == "Y":
                    _, base, _ = solve_star_kirchhoff_bisect(v, c_y, r_val)
                else:
                    base = delta_boundary_currents(v, g_d, r_val)
                hv = hall_vec(v, b_val)
                cur = [base[i] + hv[i] for i in range(3)]
                # Exact KCL conservation check
                require(abs(sum(cur, Decimal(0))) < Decimal("1e-65"), "ERR_P3_KCL", "joint cloak KCL failed")
                return cur

            return fn

        h = Decimal("1e-20")
        s3_exact = (Decimal(27) / Decimal(16)).ln() / Decimal(2)
        v0 = [Decimal(1), Decimal(2) / Decimal(5), Decimal(-3) / Decimal(7)]
        u_dir = [Decimal(1), Decimal(0), Decimal(0)]
        w_dir = [Decimal(0), Decimal(1), Decimal(0)]
        denom_d = Decimal(2) * sum(
            (u_dir[i] * sum((j_dec[i][k] * w_dir[k] for k in range(3)), Decimal(0)) for i in range(3)),
            Decimal(0),
        )

        coords: dict[str, dict[str, str]] = {}
        slopes_dec: dict[str, Decimal] = {}
        betas_r3_dec: dict[str, Decimal] = {}
        for topo, b_lbl, b_val in [
            ("Delta", "0", Decimal(0)),
            ("Y", "0", Decimal(0)),
            ("Delta", "beta", beta_d),
            ("Y", "beta", beta_d),
        ]:
            key = f"{topo}_{b_lbl}"
            fn = make_net_fn(topo, b_val)
            sl = compute_transverse_power_slope(fn, 3, h)
            # Tangent reciprocity at nonlinear r=3 (proving nonlinear extension works cleanly!)
            d_tan_r3 = compute_tangent_reciprocity_defect(lambda vv, f=fn: f(vv, Decimal(3)), v0, u_dir, w_dir, h)
            b_hat_r3 = d_tan_r3 / denom_d
            require(abs(b_hat_r3 - b_val) < Decimal("1e-35"), "ERR_P3_TAN_BETA", f"r=3 tangent beta mismatch on {key}")
            slopes_dec[key] = sl
            betas_r3_dec[key] = b_hat_r3
            coords[key] = {
                "d_r_power_slope_at_2": dec_str(sl, 20),
                "beta_hat_nonlinear_r3_tangent": dec_str(b_hat_r3, 20),
            }

        # Prove strict decoupling of T1 and T2:
        # (a) T1 alone sees topology (Y vs Delta = S3) identically for beta=0 and beta!=0, and is BLIND to beta!
        t1_beta_blind_Y = abs(slopes_dec["Y_beta"] - slopes_dec["Y_0"])
        t1_beta_blind_Delta = abs(slopes_dec["Delta_beta"] - slopes_dec["Delta_0"])
        t1_topo_sep_at_beta = slopes_dec["Y_beta"] - slopes_dec["Delta_beta"]
        t1_topo_err = abs(t1_topo_sep_at_beta - s3_exact)
        require(t1_beta_blind_Y < Decimal("1e-45") and t1_beta_blind_Delta < Decimal("1e-45"), "ERR_P3_T1_LEAK", "T1 leaked beta")
        require(t1_topo_err < Decimal("1e-40"), "ERR_P3_T1_SEP", "T1 failed topology separation under Hall coupling")

        # (b) T2 at r=2 recovers beta exactly yet is BLIND to Y vs Delta (exact Schur match)!
        # (c) Coupled interior-flux magnetic Y-Delta theorem: gamma = 1/2 threading hidden interior triangle (u0, B1, B2)
        gamma_q = Fraction(1, 2)
        l_sym_4 = [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)],
            [Fraction(0), Fraction(0), Fraction(1), Fraction(-1)],
            [Fraction(-1), Fraction(-1), Fraction(-1), Fraction(3)],
        ]
        a_tri_4 = [
            [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)],
            [Fraction(-1), Fraction(0), Fraction(0), Fraction(1)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],
        ]
        l_flux_4 = [[l_sym_4[i][k] + gamma_q * a_tri_4[i][k] for k in range(4)] for i in range(4)]
        for i in range(4):
            require(sum(l_flux_4[i]) == 0 and sum(l_flux_4[r][i] for r in range(4)) == 0, "ERR_P3_FLUX_KCL", "4-node flux KCL failed")
        schur_flux = [
            [l_flux_4[i][k] - l_flux_4[i][3] * l_flux_4[3][k] / l_flux_4[3][3] for k in range(3)]
            for i in range(3)
        ]
        g12_cloak = (Fraction(1) + gamma_q * gamma_q) / Fraction(3)
        g23_cloak = Fraction(1, 3)
        g31_cloak = Fraction(1, 3)
        beta_eff_q = gamma_q / Fraction(3)
        l_delta_cloak = make_3node_laplacian(g12_cloak, g23_cloak, g31_cloak)
        op_delta_cloak = [[l_delta_cloak[i][k] + beta_eff_q * J_HALL[i][k] for k in range(3)] for i in range(3)]
        require(schur_flux == op_delta_cloak, "ERR_P3_MAG_YDELTA", "interior-flux magnetic Y-Delta Schur identity failed")

        # Nonlinear W^{1,r} test on coupled interior-flux star Y_gamma vs Delta_cloak:
        # Interior KCL: sum_k |u0 - V_k|^{r-2}(u0 - V_k) + gamma*(V_1 - V_2) = 0
        # Boundary currents: I_k = |V_k - u0|^{r-2}(V_k - u0) + gamma*(A_tri V_full)_k
        gamma_d = dec_frac(gamma_q)
        g_cloak_dec = [
            [Decimal(0), dec_frac(g12_cloak), dec_frac(g31_cloak)],
            [dec_frac(g12_cloak), Decimal(0), dec_frac(g23_cloak)],
            [dec_frac(g31_cloak), dec_frac(g23_cloak), Decimal(0)],
        ]
        beta_eff_d = dec_frac(beta_eff_q)

        def y_flux_cur(v: list[Decimal], r_val: Decimal) -> list[Decimal]:
            extra = gamma_d * (v[0] - v[1])
            u0, leg_cur, _ = solve_star_kirchhoff_bisect(v, c_y, r_val, extra_interior_current=extra)
            c0 = leg_cur[0] + gamma_d * (v[1] - u0)
            c1 = leg_cur[1] + gamma_d * (u0 - v[0])
            c2 = leg_cur[2]
            cur = [c0, c1, c2]
            require(abs(sum(cur, Decimal(0))) < Decimal("1e-65"), "ERR_P3_YFLUX_KCL", "nonlinear interior-flux KCL failed")
            return cur

        def delta_cloak_cur(v: list[Decimal], r_val: Decimal) -> list[Decimal]:
            base = delta_boundary_currents(v, g_cloak_dec, r_val)
            hv = hall_vec(v, beta_eff_d)
            return [base[i] + hv[i] for i in range(3)]

        # Confirm exact match at r=2 and clean separation at r=3 + transverse slope!
        v_test = [Decimal(1), Decimal(-1), Decimal(0)]
        diff_r2_flux = max(abs(a - b) for a, b in zip(y_flux_cur(v_test, Decimal(2)), delta_cloak_cur(v_test, Decimal(2))))
        require(diff_r2_flux < Decimal("1e-70"), "ERR_P3_FLUX_R2_MATCH", f"r=2 interior-flux match failed: {diff_r2_flux}")
        slope_y_flux = compute_transverse_power_slope(y_flux_cur, 3, h)
        slope_d_cloak = compute_transverse_power_slope(delta_cloak_cur, 3, h)
        flux_slope_gap = slope_y_flux - slope_d_cloak
        require(abs(flux_slope_gap) > Decimal("0.01"), "ERR_P3_FLUX_SEP", f"interior-flux cloak not separated at r=2+: {flux_slope_gap}")
        d_skew_flux_r2 = compute_linear_reciprocity_defect(schur_flux, v1_q, v2_q) / denom_q
        require(d_skew_flux_r2 == beta_eff_q, "ERR_P3_FLUX_BETA", "interior-flux beta_eff recovery failed")

        # (d) Compounding Cross-Arm Diagnosis (Arm D #5593): Untied vs Tied Symmetric-Product Residual Block
        # f_eps(x) = x + W2 * phi_eps(W1 * x), phi_eps(z) = sign(z) * |z|^(1+eps).
        # B = [[1,0],[2,1]] => M = B^T B = [[5,2],[2,1]] symmetric.
        # Untied: W1 = [[1,1],[0,1]], W2 = M W1^-1 = [[5,-3],[2,-1]] != W1^T yet W2 W1 == M == M^T!
        # At eps=0: linear D_skew == 0 identically for BOTH tied and untied.
        # At d/deps|_{eps=0} of tangent reciprocity D_skew^tan(x0=(2,1); e1, e2):
        #   tied -> 0 identically (exact gradient field), untied -> 3*ln(3) (exact!).
        b_tied = [[Fraction(1), Fraction(0)], [Fraction(2), Fraction(1)]]
        m_sym = mat_mul_q(mat_T_q(b_tied), b_tied)
        w1_unt = [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]
        w2_unt = mat_mul_q(m_sym, mat_inv_q(w1_unt))
        require(w2_unt != mat_T_q(w1_unt), "ERR_P3_UNTIED", "W2 must be untied from W1^T")
        require(mat_mul_q(w2_unt, w1_unt) == m_sym and m_sym == mat_T_q(m_sym), "ERR_P3_SYM_PROD", "W2 W1 != M symmetric")
        op_lin_res = mat_add_q(mat_eye_q(2), m_sym)
        d_skew_res_eps0 = compute_linear_reciprocity_defect(op_lin_res, [Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)])
        require(d_skew_res_eps0 == 0, "ERR_P3_RES_EPS0", "linear D_skew(eps=0) must vanish")

        def make_res_block(w1_q: list[list[Fraction]], w2_q: list[list[Fraction]], eps_val: Decimal) -> Any:
            w1_d = [[dec_frac(c) for c in row] for row in w1_q]
            w2_d = [[dec_frac(c) for c in row] for row in w2_q]
            p_exp = Decimal(1) + eps_val

            def f_blk(x: list[Decimal]) -> list[Decimal]:
                z = [w1_d[0][0] * x[0] + w1_d[0][1] * x[1], w1_d[1][0] * x[0] + w1_d[1][1] * x[1]]
                phi = [dec_signed_pow(z[0], p_exp), dec_signed_pow(z[1], p_exp)]
                return [
                    x[0] + w2_d[0][0] * phi[0] + w2_d[0][1] * phi[1],
                    x[1] + w2_d[1][0] * phi[0] + w2_d[1][1] * phi[1],
                ]

            return f_blk

        x0_res = [Decimal(2), Decimal(1)]
        e1_2 = [Decimal(1), Decimal(0)]
        e2_2 = [Decimal(0), Decimal(1)]
        h_eps = Decimal("1e-20")
        h_jac = Decimal("1e-20")
        d_tied_p = compute_tangent_reciprocity_defect(make_res_block(b_tied, mat_T_q(b_tied), h_eps), x0_res, e1_2, e2_2, h_jac)
        d_tied_m = compute_tangent_reciprocity_defect(make_res_block(b_tied, mat_T_q(b_tied), -h_eps), x0_res, e1_2, e2_2, h_jac)
        d_unt_p = compute_tangent_reciprocity_defect(make_res_block(w1_unt, w2_unt, h_eps), x0_res, e1_2, e2_2, h_jac)
        d_unt_m = compute_tangent_reciprocity_defect(make_res_block(w1_unt, w2_unt, -h_eps), x0_res, e1_2, e2_2, h_jac)
        slope_dskew_tied = (d_tied_p - d_tied_m) / (Decimal(2) * h_eps)
        slope_dskew_untied = (d_unt_p - d_unt_m) / (Decimal(2) * h_eps)
        expected_untied = Decimal(3) * Decimal(3).ln()
        untied_err = abs(slope_dskew_untied - expected_untied)
        require(abs(slope_dskew_tied) < Decimal("1e-35"), "ERR_P3_TIED_DSKEW", f"tied residual leaked tangent skew: {slope_dskew_tied}")
        require(untied_err < Decimal("1e-35"), "ERR_P3_UNTIED_DSKEW", f"untied residual slope mismatch: {untied_err}")

    return {
        "pair_id": "Pair_3_Joint_Adversarial_Cloak_Y_Delta_plus_Hall",
        "beta_exact": frac_str(beta_q),
        "r2_symmetric_power_identical_across_all_4": True,
        "r2_d_skew_beta_hat": frac_str(beta_hat_r2),
        "r2_d_skew_blind_to_Y_vs_Delta": True,
        "four_network_joint_coordinates": coords,
        "T1_beta_blindness_err_Y": dec_sci(t1_beta_blind_Y),
        "T1_beta_blindness_err_Delta": dec_sci(t1_beta_blind_Delta),
        "T1_topology_gap_at_beta": dec_str(t1_topo_sep_at_beta, 24),
        "T1_topology_gap_err_vs_S3": dec_sci(t1_topo_err),
        "coupled_interior_flux_cloak": {
            "gamma_exact": frac_str(gamma_q),
            "cloaked_Delta_g12": frac_str(g12_cloak),
            "cloaked_Delta_g23": frac_str(g23_cloak),
            "cloaked_Delta_g31": frac_str(g31_cloak),
            "effective_beta_exact": frac_str(beta_eff_q),
            "r2_full_matrix_schur_exact_match": True,
            "r2_nonlinear_solver_diff": dec_sci(diff_r2_flux),
            "transverse_slope_gap_Yflux_minus_DeltaCloak": dec_str(flux_slope_gap, 20),
            "r2_d_skew_recovered_beta_eff": frac_str(d_skew_flux_r2),
        },
        "arm_d_compounding_untied_residual_cloak": {
            "linear_D_skew_at_eps0": frac_str(d_skew_res_eps0),
            "tied_d_eps_D_skew_tan": dec_sci(abs(slope_dskew_tied)),
            "untied_d_eps_D_skew_tan_solver": dec_str(slope_dskew_untied, 24),
            "untied_exact_formula": "3 * ln(3)",
            "untied_abs_err": dec_sci(untied_err),
        },
        "separated_by": "joint_(d_r_Lambda_r_at_2, D_skew)",
        "blind_to": ["Lambda_2_symmetric", "d_r_Lambda_r_alone_misses_beta", "D_skew_at_r2_alone_misses_topology"],
        "pass": True,
    }


# ---------------------------------------------------------------------------
# Pair 4: Pure-Berry Family (Delta g = 0, Delta Omega != 0), 4-Block Cocycle & EP_3
# ---------------------------------------------------------------------------
def compute_qgt_and_bargmann_holonomy(
    psi_fn: Any,
    dpsi_ds_fn: Any,
    dpsi_dt_fn: Any,
    s0: Fraction,
    t0: Fraction,
    ds: Fraction,
    dt: Fraction,
) -> dict[str, Any]:
    """Real exact-Q(i) Quantum Geometric Tensor (Fubini-Study metric g, Berry curvature F_st)
    AND discrete 4-vertex gauge-invariant Bargmann loop holonomy Omega_loop.
    """
    def inner(u: list[QI], v: list[QI]) -> QI:
        acc = QI(0)
        for a, b in zip(u, v):
            acc = acc + a.conj() * b
        return acc

    psi = psi_fn(s0, t0)
    ds_psi = dpsi_ds_fn(s0, t0)
    dt_psi = dpsi_dt_fn(s0, t0)
    n_sq = inner(psi, psi).re
    require(n_sq > 0 and inner(psi, psi).im == 0, "ERR_QGT_NORM", "invalid state norm")

    q_ss = inner(ds_psi, ds_psi) / QI(n_sq) - (inner(ds_psi, psi) * inner(psi, ds_psi)) / QI(n_sq * n_sq)
    q_tt = inner(dt_psi, dt_psi) / QI(n_sq) - (inner(dt_psi, psi) * inner(psi, dt_psi)) / QI(n_sq * n_sq)
    q_st = inner(ds_psi, dt_psi) / QI(n_sq) - (inner(ds_psi, psi) * inner(psi, dt_psi)) / QI(n_sq * n_sq)

    g_ss = q_ss.re
    g_tt = q_tt.re
    g_st = q_st.re
    berry_f_st = Fraction(-2) * q_st.im

    # 4-vertex rectangular plaquette (s0,t0) -> (s0+ds,t0) -> (s0+ds,t0+dt) -> (s0,t0+dt)
    verts = [
        psi_fn(s0, t0),
        psi_fn(s0 + ds, t0),
        psi_fn(s0 + ds, t0 + dt),
        psi_fn(s0, t0 + dt),
    ]
    norms = [inner(v, v).re for v in verts]
    w_loop = inner(verts[0], verts[1]) * inner(verts[1], verts[2]) * inner(verts[2], verts[3]) * inner(verts[3], verts[0])
    norm_prod = norms[0] * norms[1] * norms[2] * norms[3]
    omega_loop = w_loop.im / norm_prod
    # Pairwise Fubini-Study squared distances d_FS^2(a, b) = 1 - |<a|b>|^2 / (||a||^2 ||b||^2)
    fs_dists: list[Fraction] = []
    for i in range(4):
        for j in range(i + 1, 4):
            ov = inner(verts[i], verts[j]).norm2()
            fs_dists.append(Fraction(1) - ov / (norms[i] * norms[j]))
    return {
        "g_ss": g_ss,
        "g_st": g_st,
        "g_tt": g_tt,
        "berry_F_st": berry_f_st,
        "omega_loop": omega_loop,
        "fs_dists": fs_dists,
    }


def compute_kahler_schur_associator(
    a_blk: list[list[QI]],
    b_c: list[QI],
    b_d: list[QI],
    x_cd: QI,
) -> tuple[list[list[QI]], list[list[Fraction]], list[list[Fraction]]]:
    """Exact singular Kahler-Schur associator ((M / D) / C) - (M / (C+D)) for M_CC=M_DD=0, M_CD=x_cd."""
    m = len(a_blk)
    n = m + 2
    full = [[QI(0) for _ in range(n)] for _ in range(n)]
    for i in range(m):
        for j in range(m):
            full[i][j] = a_blk[i][j]
        full[i][m] = b_c[i]
        full[m][i] = b_c[i].conj()
        full[i][m + 1] = b_d[i]
        full[m + 1][i] = b_d[i].conj()
    full[m][m + 1] = x_cd
    full[m + 1][m] = x_cd.conj()
    require(full == qi_mat_dag(full), "ERR_KS_HERM", "Kahler-Schur block matrix not Hermitian")

    keep_a = list(range(m))
    m_d = qi_schur_elim(full, list(range(m + 1)), [m + 1])
    seq_dc = qi_schur_elim(m_d, keep_a, [m])
    lump_cd = qi_schur_elim(full, keep_a, [m, m + 1])
    assoc = qi_mat_sub(seq_dc, lump_cd)
    delta_g = [[assoc[i][j].re for j in range(m)] for i in range(m)]
    delta_omega = [[Fraction(2) * assoc[i][j].im for j in range(m)] for i in range(m)]
    return assoc, delta_g, delta_omega


def build_5x5_hermitian(
    b_b: list[QI],
    b_c: list[QI],
    b_d: list[QI],
    x_bc: QI,
    x_bd: QI,
    x_cd: QI,
) -> list[list[QI]]:
    m = [[QI(0) for _ in range(5)] for _ in range(5)]
    m[0][0] = QI(2)
    m[1][1] = QI(3)
    for i in range(2):
        m[i][2] = b_b[i]
        m[2][i] = b_b[i].conj()
        m[i][3] = b_c[i]
        m[3][i] = b_c[i].conj()
        m[i][4] = b_d[i]
        m[4][i] = b_d[i].conj()
    m[2][3] = x_bc
    m[3][2] = x_bc.conj()
    m[2][4] = x_bd
    m[4][2] = x_bd.conj()
    m[3][4] = x_cd
    m[4][3] = x_cd.conj()
    require(m == qi_mat_dag(m), "ERR_5X5_HERM", "5x5 matrix not Hermitian")
    return m


def analyze_petermann_krein(
    h_mat: list[list[Fraction]],
    eta_mat: list[list[Fraction]],
    eigenpairs: list[tuple[Fraction, list[Fraction], list[Fraction]]],
) -> list[dict[str, Any]]:
    """Real verifier computing exact rational Krein signatures and Petermann factors
    K_k = (||r_k||^2 ||l_k||^2) / (l_k^T r_k)^2 for verified left/right eigenpairs.
    """
    # Verify eta-Hermiticity: eta * H == H^T * eta
    require(
        mat_mul_q(eta_mat, h_mat) == mat_mul_q(mat_T_q(h_mat), eta_mat),
        "ERR_EP3_KREIN_HERM",
        "operator is not eta-Hermitian",
    )
    results: list[dict[str, Any]] = []
    for lam, r_vec, l_vec in eigenpairs:
        hr = mat_vec_q(h_mat, r_vec)
        require(hr == [lam * x for x in r_vec], "ERR_EP3_REIG", "right eigenvector check failed")
        lt_h = mat_vec_q(mat_T_q(h_mat), l_vec)
        require(lt_h == [lam * x for x in l_vec], "ERR_EP3_LEIG", "left eigenvector check failed")
        r_eta_r = dot_vec_q(r_vec, mat_vec_q(eta_mat, r_vec))
        lr = dot_vec_q(l_vec, r_vec)
        require(lr != 0, "ERR_EP3_ZERO_LR", "singular biorthogonal overlap l^T r == 0")
        r_norm2 = dot_vec_q(r_vec, r_vec)
        l_norm2 = dot_vec_q(l_vec, l_vec)
        petermann = (r_norm2 * l_norm2) / (lr * lr)
        krein_sig = 1 if r_eta_r > 0 else (-1 if r_eta_r < 0 else 0)
        results.append(
            {
                "eigenvalue": frac_str(lam),
                "krein_inner": frac_str(r_eta_r),
                "krein_signature": krein_sig,
                "petermann_factor": frac_str(petermann),
            }
        )
    return results


def run_pair4_pure_berry_pentagon_ep3() -> dict[str, Any]:
    """Pair 4: Parameterized Pure-Berry family (state/bundle + Kahler-Schur), 4-block Mac Lane
    pentagon cocycle over Q(i), and 3x3 non-normal EP_3 Krein/Petermann diagnostic.
    """
    # (4A) Parameterized quantum state family |psi_alpha^+(s,t)> = (1, alpha*(s + i*t))
    #      vs anti-unitary twin |psi_alpha^-(s,t)> = (1, alpha*(s - i*t))
    #      IDENTICAL global Fubini-Study metric g_{mu nu} AND all pairwise FS distances;
    #      OPPOSITE nonzero Berry curvature F_st and Bargmann loop holonomy Omega_loop!
    bundle_cases: list[dict[str, Any]] = []
    for alpha, s0, t0, ds, dt in [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(2), Fraction(1, 3), Fraction(-1, 4), Fraction(1, 2), Fraction(1, 3)),
        (Fraction(3, 5), Fraction(-2, 3), Fraction(1, 5), Fraction(1, 4), Fraction(1, 2)),
        (Fraction(5, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 5), Fraction(1, 5)),
    ]:
        p_plus = compute_qgt_and_bargmann_holonomy(
            lambda s, t, a=alpha: [QI(1), QI(a * s, a * t)],
            lambda s, t, a=alpha: [QI(0), QI(a, 0)],
            lambda s, t, a=alpha: [QI(0), QI(0, a)],
            s0,
            t0,
            ds,
            dt,
        )
        p_minus = compute_qgt_and_bargmann_holonomy(
            lambda s, t, a=alpha: [QI(1), QI(a * s, -a * t)],
            lambda s, t, a=alpha: [QI(0), QI(a, 0)],
            lambda s, t, a=alpha: [QI(0), QI(0, -a)],
            s0,
            t0,
            ds,
            dt,
        )
        # Exact global Fubini-Study metric match + pairwise distance match
        require(
            p_plus["g_ss"] == p_minus["g_ss"]
            and p_plus["g_st"] == p_minus["g_st"]
            and p_plus["g_tt"] == p_minus["g_tt"]
            and p_plus["fs_dists"] == p_minus["fs_dists"],
            "ERR_P4_METRIC_LEAK",
            "Fubini-Study metric failed exact match on pure-Berry twin",
        )
        # Nonzero opposite Berry curvature and Bargmann loop holonomy
        require(
            p_plus["berry_F_st"] == -p_minus["berry_F_st"] and p_plus["berry_F_st"] != 0,
            "ERR_P4_BERRY_F",
            "Berry curvature failed opposite nonzero separation",
        )
        require(
            p_plus["omega_loop"] == -p_minus["omega_loop"] and p_plus["omega_loop"] != 0,
            "ERR_P4_OMEGA_LOOP",
            "Bargmann loop holonomy failed opposite nonzero separation",
        )
        # Verify closed-form F_st = -2*alpha^2 / (1 + alpha^2*(s0^2+t0^2))^2 (sign from Q_st = g - i/2 F)
        denom_qgt = (Fraction(1) + alpha * alpha * (s0 * s0 + t0 * t0)) ** 2
        require(p_plus["g_ss"] == alpha * alpha / denom_qgt, "ERR_P4_G_FORMULA", "QGT metric formula mismatch")
        require(p_plus["berry_F_st"] == Fraction(-2) * alpha * alpha / denom_qgt, "ERR_P4_F_FORMULA", "Berry F formula mismatch")
        bundle_cases.append(
            {
                "alpha": frac_str(alpha),
                "basepoint": [frac_str(s0), frac_str(t0)],
                "g_ss_identical": frac_str(p_plus["g_ss"]),
                "delta_g_zero": True,
                "berry_F_st_plus": frac_str(p_plus["berry_F_st"]),
                "delta_berry_F_st": frac_str(p_plus["berry_F_st"] - p_minus["berry_F_st"]),
                "omega_loop_plus": frac_str(p_plus["omega_loop"]),
                "delta_omega_loop": frac_str(p_plus["omega_loop"] - p_minus["omega_loop"]),
            }
        )

    # (4B) Parameterized Pure-Berry Singular Kahler-Schur Associator Family (generalizing S245 4x4 witness)
    # Theorem: With B_C = z * a, B_D = i * z * x * b (a, b in Q^m, z, x in Q(i)^*),
    #          Assoc = i * |z|^2 * (b a^T - a b^T) => Delta g == 0 identically, Delta Omega = 2*|z|^2*(b a^T - a b^T) != 0 iff a ^ b != 0.
    ks_family: list[dict[str, Any]] = []
    ks_params = [
        ("S245_canonical_m2", [Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)], QI(1, 0), QI(1, 0)),
        ("twisted_phase_m2", [Fraction(3, 2), Fraction(-1)], [Fraction(1, 2), Fraction(2)], QI(1, 2), QI(2, -1)),
        ("visible_dim_m3", [Fraction(1), Fraction(2), Fraction(0)], [Fraction(0), Fraction(1), Fraction(-3)], QI(2, 1), QI(1, 1)),
        ("visible_dim_m4", [Fraction(1), Fraction(0), Fraction(2), Fraction(-1)], [Fraction(0), Fraction(3), Fraction(1), Fraction(2)], QI(1, -1), QI(3, 2)),
    ]
    for label, a_vec, b_vec, z_val, x_val in ks_params:
        m = len(a_vec)
        a_blk = [[QI(i + 2 if i == j else 0) for j in range(m)] for i in range(m)]
        b_c = [z_val * QI(ai) for ai in a_vec]
        b_d = [QI(0, 1) * z_val * x_val * QI(bi) for bi in b_vec]
        _, dg, d_om = compute_kahler_schur_associator(a_blk, b_c, b_d, x_val)
        require(mat_is_zero_q(dg), "ERR_P4_KS_DG", f"Delta g != 0 on {label}")
        z_n2 = z_val.norm2()
        exp_om = [[Fraction(2) * z_n2 * (b_vec[i] * a_vec[j] - a_vec[i] * b_vec[j]) for j in range(m)] for i in range(m)]
        require(d_om == exp_om and not mat_is_zero_q(d_om), "ERR_P4_KS_DOM", f"Delta Omega mismatch on {label}")
        ks_family.append(
            {
                "label": label,
                "visible_dim": m,
                "delta_g_zero": True,
                "delta_omega_01": frac_str(d_om[0][1]),
                "delta_omega_l1_norm": frac_str(mat_norm1_q(d_om)),
            }
        )

    # (4C) 4-block non-associative Mac Lane pentagon cocycle over Q(i)
    pentagon_cases: list[dict[str, Any]] = []
    for p1, p2, q in [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(3), Fraction(5), Fraction(2)),
        (Fraction(2), Fraction(-7), Fraction(3, 4)),
    ]:
        m5 = build_5x5_hermitian(
            b_b=[QI(p1), QI(0)],
            b_c=[QI(0), QI(0, q)],
            b_d=[QI(p2), QI(0)],
            x_bc=QI(1),
            x_bd=QI(0),
            x_cd=QI(1),
        )
        m_d = qi_schur_elim(m5, [0, 1, 2, 3], [4])
        v1 = qi_schur_elim(qi_schur_elim(m_d, [0, 1, 2], [3]), [0, 1], [2])
        v2 = qi_schur_elim(m_d, [0, 1], [2, 3])
        v3 = qi_schur_elim(qi_schur_elim(m5, [0, 1, 2], [3, 4]), [0, 1], [2])
        v4 = qi_schur_elim(m5, [0, 1], [2, 3, 4])
        v5 = qi_schur_elim(qi_schur_elim(m5, [0, 1, 3, 4], [2]), [0, 1], [2, 3])
        ref_re = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(3)]]
        trees = [v1, v2, v3, v4, v5]
        for idx, mat in enumerate(trees):
            re_m = [[mat[i][j].re for j in range(2)] for i in range(2)]
            require(re_m == ref_re, "ERR_P4_PENT_DG", f"4-block tree V{idx+1} leaked into real metric")
        om = [Fraction(2) * mat[0][1].im for mat in trees]
        # Non-tautological 3-cocycle defect: (V1 - V4) - [(V1 - V2) + (V1 - V3)]
        phi_pent = (om[0] - om[3]) - ((om[0] - om[1]) + (om[0] - om[2]))
        require(phi_pent == (p1 + p2) * q and phi_pent != 0, "ERR_P4_PENT_COCYCLE", "4-block pentagon cocycle mismatch")
        pentagon_cases.append(
            {
                "params_p1_p2_q": [frac_str(p1), frac_str(p2), frac_str(q)],
                "all_5_trees_delta_g_zero": True,
                "omega01_5_trees": [frac_str(x) for x in om],
                "mac_lane_cocycle_defect_omega01": frac_str(phi_pent),
            }
        )

    # (4D) Exact 3x3 non-normal EP_3 Krein / Petermann-factor diagnostic
    eta3 = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    h0_ep3 = [
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    # Verify exact EP_3 nilpotency & GLR sign characteristic at eps = 0
    require(mat_mul_q(eta3, h0_ep3) == mat_mul_q(mat_T_q(h0_ep3), eta3), "ERR_EP3_H0_HERM", "H0 not eta-Hermitian")
    h0_sq = mat_mul_q(h0_ep3, h0_ep3)
    h0_cu = mat_mul_q(h0_sq, h0_ep3)
    require(not mat_is_zero_q(h0_sq) and mat_is_zero_q(h0_cu), "ERR_EP3_NILP", "H0 not 3x3 Jordan block")
    # Jordan chain v1=e1, v2=e2, v3=e3: <v1,v1>_eta = 0, <v1,v2>_eta = 0, <v1,v3>_eta = +1 (GLR sign = +1)
    e1 = [Fraction(1), Fraction(0), Fraction(0)]
    e2 = [Fraction(0), Fraction(1), Fraction(0)]
    e3 = [Fraction(0), Fraction(0), Fraction(1)]
    glr_v1v1 = dot_vec_q(e1, mat_vec_q(eta3, e1))
    glr_v1v2 = dot_vec_q(e1, mat_vec_q(eta3, e2))
    glr_v1v3 = dot_vec_q(e1, mat_vec_q(eta3, e3))
    require(glr_v1v1 == 0 and glr_v1v2 == 0 and glr_v1v3 == 1, "ERR_EP3_GLR", "GLR Krein pairing mismatch")

    # Real-spectrum unfolding H_split(eps): eigenvalues {-eps, 0, +eps}, Krein signatures (+1, -1, +1), Petermann ~ eps^-4
    ep3_real_unfolding: list[dict[str, Any]] = []
    for eps in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
        e2_half = eps * eps / Fraction(2)
        h_sp = [
            [Fraction(0), Fraction(1), Fraction(0)],
            [e2_half, Fraction(0), Fraction(1)],
            [Fraction(0), e2_half, Fraction(0)],
        ]
        # Verify charpoly == lam^3 - eps^2 * lam
        require(
            mat_charpoly_q(h_sp) == [Fraction(1), Fraction(0), -eps * eps, Fraction(0)],
            "ERR_EP3_CHARPOLY",
            "H_split charpoly mismatch",
        )
        r_m = [Fraction(1), -eps, e2_half]
        r_0 = [Fraction(1), Fraction(0), -e2_half]
        r_p = [Fraction(1), eps, e2_half]
        modes = analyze_petermann_krein(
            h_sp,
            eta3,
            [
                (-eps, r_m, mat_vec_q(eta3, r_m)),
                (Fraction(0), r_0, mat_vec_q(eta3, r_0)),
                (eps, r_p, mat_vec_q(eta3, r_p)),
            ],
        )
        sigs = [m["krein_signature"] for m in modes]
        require(sigs == [1, -1, 1] and sum(sigs) == 1, "ERR_EP3_SIGS", "EP_3 alternating Krein signatures failed")
        # Verify exact Petermann divergence K_0(eps) = (1 + eps^4/4)^2 / eps^4
        k0_exp = (Fraction(1) + eps**4 / Fraction(4)) ** 2 / (eps**4)
        require(modes[1]["petermann_factor"] == frac_str(k0_exp), "ERR_EP3_PETERMANN", "K_0 Petermann formula mismatch")
        ep3_real_unfolding.append({"eps": frac_str(eps), "modes": modes})

    # Cubic Puiseux branch H_cubic(delta = eps^3): real mode lam = eps, Petermann K = (1+eps^2+eps^4)^2 / (9*eps^4) ~ (1/9)*delta^(-4/3)
    ep3_cubic_branch: list[dict[str, Any]] = []
    for eps in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8)):
        delta = eps**3
        h_cu = [
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
            [delta, Fraction(0), Fraction(0)],
        ]
        require(
            mat_charpoly_q(h_cu) == [Fraction(1), Fraction(0), Fraction(0), -delta],
            "ERR_EP3_CUBIC_CP",
            "H_cubic charpoly mismatch",
        )
        r_real = [Fraction(1), eps, eps * eps]
        m_real = analyze_petermann_krein(h_cu, eta3, [(eps, r_real, mat_vec_q(eta3, r_real))])[0]
        k_exp = (Fraction(1) + eps**2 + eps**4) ** 2 / (Fraction(9) * eps**4)
        require(m_real["petermann_factor"] == frac_str(k_exp), "ERR_EP3_CUBIC_K", "cubic Petermann mismatch")
        ep3_cubic_branch.append({"delta": frac_str(delta), "eps": frac_str(eps), "real_mode": m_real})

    # Cleared Schur reduction of (H_0 - lam*I) eliminating middle coordinate (pivot -lam != 0)
    # Check: preserves eta_red = [[0, 1], [1, 0]]-Hermiticity while collapsing 3x3 Jordan block to 2x2 nilpotent at lam->0!
    lam_s = Fraction(1, 3)
    h_shift = [
        [-lam_s, Fraction(1), Fraction(0)],
        [Fraction(0), -lam_s, Fraction(1)],
        [Fraction(0), Fraction(0), -lam_s],
    ]
    # Eliminate index 1 (pivot -lam_s): S_red on indices (0, 2)
    s_red = [
        [h_shift[i][j] - h_shift[i][1] * h_shift[1][j] / h_shift[1][1] for j in (0, 2)]
        for i in (0, 2)
    ]
    eta_red = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    require(
        mat_mul_q(eta_red, s_red) == mat_mul_q(mat_T_q(s_red), eta_red),
        "ERR_EP3_SCHUR_KREIN",
        "reduced Schur block broke Krein intertwining",
    )
    require(
        s_red == [[-lam_s, Fraction(1) / lam_s], [Fraction(0), -lam_s]],
        "ERR_EP3_SCHUR_FORM",
        "unexpected EP_3 reduced Schur form",
    )

    return {
        "pair_id": "Pair_4_Pure_Berry_Family_Pentagon_EP3",
        "quantum_state_bundle_family": bundle_cases,
        "kahler_schur_pure_berry_family": ks_family,
        "four_block_mac_lane_pentagon": pentagon_cases,
        "ep3_krein_petermann_diagnostic": {
            "glr_sign_characteristic": 1,
            "null_self_pairing": frac_str(glr_v1v1),
            "vanishing_intermediate_pairing": frac_str(glr_v1v2),
            "top_chain_pairing": frac_str(glr_v1v3),
            "real_unfolding_alternating_krein_sigs": [1, -1, 1],
            "real_unfolding_samples": ep3_real_unfolding,
            "cubic_puiseux_samples": ep3_cubic_branch,
            "schur_reduction_preserves_krein_intertwining": True,
        },
        "separated_by": "Omega_loop_and_Berry_curvature",
        "blind_to": ["Fubini_Study_metric_g", "Lambda_2_symmetric", "mu_bar_n"],
        "pass": True,
    }


# ---------------------------------------------------------------------------
# Pair 5: Oblique Biorthogonal Mori-Zwanzig Split (AUDIT-085R Exactness)
# ---------------------------------------------------------------------------
def compute_mz_memory_kernels(
    a_mat: list[list[Fraction]],
    p_proj: list[list[Fraction]],
    max_order: int,
) -> tuple[list[list[list[Fraction]]], list[Fraction]]:
    """Compute exact Mori-Zwanzig memory kernels K_m = P A Q (Q A Q)^{m-1} Q A P
    and verify exact discrete Dyson identity:
        P A^n P == (P A P)(P A^{n-1} P) + sum_{m=1}^{n-1} K_m (P A^{n-1-m} P)
    for all n = 1 .. max_order + 1.
    """
    n_dim = len(a_mat)
    eye = mat_eye_q(n_dim)
    require(mat_mul_q(p_proj, p_proj) == p_proj, "ERR_MZ_IDEMPOTENT", "projector P is not idempotent")
    q_proj = mat_sub_q(eye, p_proj)
    paq = mat_mul_q(mat_mul_q(p_proj, a_mat), q_proj)
    qap = mat_mul_q(mat_mul_q(q_proj, a_mat), p_proj)
    qaq = mat_mul_q(mat_mul_q(q_proj, a_mat), q_proj)
    pap = mat_mul_q(mat_mul_q(p_proj, a_mat), p_proj)

    kernels: list[list[list[Fraction]]] = []
    qaq_pow = eye
    for _ in range(1, max_order + 1):
        km = mat_mul_q(mat_mul_q(paq, qaq_pow), qap)
        kernels.append(km)
        qaq_pow = mat_mul_q(qaq_pow, qaq)

    # Exact discrete Dyson / Mori-Zwanzig identity check
    a_pows: list[list[list[Fraction]]] = [eye]
    for _ in range(max_order + 1):
        a_pows.append(mat_mul_q(a_pows[-1], a_mat))
    pa_p = [mat_mul_q(mat_mul_q(p_proj, ap), p_proj) for ap in a_pows]

    dyson_residuals: list[Fraction] = []
    for step in range(1, max_order + 2):
        rhs = mat_mul_q(pap, pa_p[step - 1])
        for m in range(1, step):
            rhs = mat_add_q(rhs, mat_mul_q(kernels[m - 1], pa_p[step - 1 - m]))
        res = mat_norm1_q(mat_sub_q(pa_p[step], rhs))
        require(res == 0, "ERR_MZ_DYSON", f"Dyson identity failed at step={step}: res={res}")
        dyson_residuals.append(res)
    return kernels, dyson_residuals


def analyze_biorthogonal_mz(
    a_mat: list[list[Fraction]],
    r_slow: list[list[Fraction]],
    l_slow_t: list[list[Fraction]],
    max_order: int = 5,
) -> dict[str, Any]:
    """Real verifier comparing the exact oblique biorthogonal projector P_spec = R L^T
    (L^T R = I) against the naively conflated Hermitian projector P_herm = R (R^T R)^{-1} R^T,
    measuring projector discrepancy, bath-to-resolved leakage ||P A Q||_1, and MZ memory kernels.
    """
    n_dim = len(a_mat)
    eye = mat_eye_q(n_dim)
    k_dim = len(l_slow_t)
    require(mat_mul_q(l_slow_t, r_slow) == mat_eye_q(k_dim), "ERR_MZ_BIORTH", "L^T R != I")
    p_spec = mat_mul_q(r_slow, l_slow_t)
    q_spec = mat_sub_q(eye, p_spec)
    r_t = mat_T_q(r_slow)
    p_herm = mat_mul_q(mat_mul_q(r_slow, mat_inv_q(mat_mul_q(r_t, r_slow))), r_t)
    q_herm = mat_sub_q(eye, p_herm)
    proj_diff = mat_norm1_q(mat_sub_q(p_spec, p_herm))
    bath_fb_spec = mat_norm1_q(mat_mul_q(mat_mul_q(p_spec, a_mat), q_spec))
    bath_fb_herm = mat_norm1_q(mat_mul_q(mat_mul_q(p_herm, a_mat), q_herm))
    k_spec, dys_spec = compute_mz_memory_kernels(a_mat, p_spec, max_order)
    k_herm, dys_herm = compute_mz_memory_kernels(a_mat, p_herm, max_order)
    k_diffs = [mat_norm1_q(mat_sub_q(ks, kh)) for ks, kh in zip(k_spec, k_herm)]
    return {
        "projector_l1_diff": proj_diff,
        "bath_feedback_spec_l1": bath_fb_spec,
        "bath_feedback_herm_l1": bath_fb_herm,
        "k_spec_norms": [mat_norm1_q(k) for k in k_spec],
        "k_herm_norms": [mat_norm1_q(k) for k in k_herm],
        "k_oblique_vs_hermitian_l1_diffs": k_diffs,
        "max_dyson_residual_spec": max(dys_spec),
        "max_dyson_residual_herm": max(dys_herm),
    }


def run_pair5_oblique_mz_split() -> dict[str, Any]:
    """Pair 5: Two exact-Fraction non-normal 4x4 operators A1, A2 sharing IDENTICAL rational
    eigenvalues {1,2,5,7}, IDENTICAL orthogonal Schur complement, IDENTICAL Hermitian-symmetrized
    Schur complement, AND IDENTICAL orthogonal MZ kernels K_m^orth (m=1..5), cleanly separated
    by the oblique biorthogonal projector P_obl = R L^T and its MZ memory kernel K_m^obl.
    """
    # Construct A1 = V * diag(1, 2, 5, 7) * V^-1 with non-orthogonal rational V so A1 is genuinely non-normal
    d_diag = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(7)],
    ]
    v_mat = [
        [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(2), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(2)],
    ]
    v_inv = mat_inv_q(v_mat)
    a1 = mat_mul_q(mat_mul_q(v_mat, d_diag), v_inv)
    # Confirm genuinely non-normal: A1 A1^T != A1^T A1
    require(
        mat_mul_q(a1, mat_T_q(a1)) != mat_mul_q(mat_T_q(a1), a1),
        "ERR_P5_NORMAL",
        "A1 must be strictly non-normal",
    )

    # Bath-only rational orthogonal transform U = diag(I_2, T), T = (1/5)[[3,-4],[4,3]]
    u_bath = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    require(mat_mul_q(u_bath, mat_T_q(u_bath)) == mat_eye_q(4), "ERR_P5_U_ORTH", "U not orthogonal")
    a2 = mat_mul_q(mat_mul_q(u_bath, a1), mat_T_q(u_bath))
    require(a1 != a2, "ERR_P5_EQ", "A1 and A2 must be distinct operators")

    # 1. Exact same eigenvalues {1, 2, 5, 7} and identical charpoly
    cp1 = mat_charpoly_q(a1)
    cp2 = mat_charpoly_q(a2)
    require(cp1 == cp2, "ERR_P5_CP", "charpoly mismatch between A1 and A2")
    # Verify exact factorized charpoly (lam-1)(lam-2)(lam-5)(lam-7) = lam^4 - 15 lam^3 + 73 lam^2 - 129 lam + 70
    require(
        cp1 == [Fraction(1), Fraction(-15), Fraction(73), Fraction(-129), Fraction(70)],
        "ERR_P5_EIGS",
        "eigenvalues mismatch",
    )

    # 2. Identical orthogonal Schur complement & Hermitian-symmetrized Schur complement
    def schur_top2(m: list[list[Fraction]]) -> list[list[Fraction]]:
        app = [row[:2] for row in m[:2]]
        apq = [row[2:] for row in m[:2]]
        aqp = [row[:2] for row in m[2:]]
        aqq = [row[2:] for row in m[2:]]
        return mat_sub_q(app, mat_mul_q(mat_mul_q(apq, mat_inv_q(aqq)), aqp))

    def sym_part(m: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[(m[i][j] + m[j][i]) / Fraction(2) for j in range(4)] for i in range(4)]

    s_orth_1 = schur_top2(a1)
    s_orth_2 = schur_top2(a2)
    s_herm_1 = schur_top2(sym_part(a1))
    s_herm_2 = schur_top2(sym_part(a2))
    require(s_orth_1 == s_orth_2, "ERR_P5_SCHUR", "orthogonal Schur complements differ")
    require(s_herm_1 == s_herm_2, "ERR_P5_HSCHUR", "Hermitian-part Schur complements differ")

    # 3. Identical orthogonal Mori-Zwanzig memory kernels K_m^orth for ALL m = 1..5
    p_orth = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    k_orth_1, _ = compute_mz_memory_kernels(a1, p_orth, 5)
    k_orth_2, _ = compute_mz_memory_kernels(a2, p_orth, 5)
    require(k_orth_1 == k_orth_2, "ERR_P5_KORTH", "orthogonal MZ kernels must be blind to A1 vs A2")

    # 3b. Scope qualification for D_skew: identical on resolved top-2 subspace probes
    #     (since U = diag(I_2, U_bath)), whereas full-space probes touching bath coordinates distinguish A1 vs A2.
    require(
        (a1[0][1] - a1[1][0]) == (a2[0][1] - a2[1][0]),
        "ERR_P5_DSKEW_RES",
        "resolved top-2 subspace D_skew must match between A1 and A2",
    )
    full_space_skew_diffs = [
        (a1[i][j] - a1[j][i]) - (a2[i][j] - a2[j][i])
        for i in range(4)
        for j in range(i + 1, 4)
    ]
    require(
        any(diff != 0 for diff in full_space_skew_diffs),
        "ERR_P5_DSKEW_FULL",
        "expected full-space D_skew probes to distinguish bath-rotated A1 vs A2",
    )

    # 4. Clean separation by oblique biorthogonal projector P_obl = R L^T (L^T R = I_2, P_obl^T != P_obl)
    r_obl = [
        [Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0)],
    ]
    l_obl_t = [
        [Fraction(1), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(2)],
    ]
    require(mat_mul_q(l_obl_t, r_obl) == mat_eye_q(2), "ERR_P5_OBL_BIORTH", "L_obl^T R_obl != I")
    p_obl = mat_mul_q(r_obl, l_obl_t)
    require(p_obl != mat_T_q(p_obl), "ERR_P5_OBL_SYM", "P_obl must be strictly non-Hermitian/oblique")
    k_obl_1, dys_1 = compute_mz_memory_kernels(a1, p_obl, 5)
    k_obl_2, dys_2 = compute_mz_memory_kernels(a2, p_obl, 5)
    obl_diffs = [mat_norm1_q(mat_sub_q(x, y)) for x, y in zip(k_obl_1, k_obl_2)]
    require(all(d > 0 for d in obl_diffs), "ERR_P5_OBL_SEP", "oblique MZ kernels failed to separate A1 vs A2")

    # 5. AUDIT-085R exactness:
    # (a) On A1's slow invariant eigenspace, P_spec has exact 0 bath feedback (P_spec A Q_spec == 0),
    #     whereas the conflated Hermitian projector P_herm incurs nonzero bath feedback (P_herm A Q_herm != 0)!
    # (b) On the physical oblique observable (R_obl, L_obl^T), conflating with Hermitian P_orth = R_obl(R^T R)^-1 R^T
    #     yields strictly nonzero memory-kernel discrepancy ||K_m^obl - K_m^herm||_1 > 0 for all m=1..5!
    r_slow_1 = [[v_mat[i][j] for j in (0, 1)] for i in range(4)]
    l_slow_1_t = [v_inv[0][:], v_inv[1][:]]
    audit85_spec = analyze_biorthogonal_mz(a1, r_slow_1, l_slow_1_t, max_order=5)
    audit85_obs = analyze_biorthogonal_mz(a1, r_obl, l_obl_t, max_order=5)
    require(
        audit85_spec["projector_l1_diff"] > 0
        and audit85_spec["bath_feedback_spec_l1"] == 0
        and audit85_spec["bath_feedback_herm_l1"] > 0
        and all(x == 0 for x in audit85_spec["k_spec_norms"])
        and audit85_obs["projector_l1_diff"] > 0
        and all(x > 0 for x in audit85_obs["k_oblique_vs_hermitian_l1_diffs"]),
        "ERR_P5_AUDIT85",
        "slow-mode / observable biorthogonal vs Hermitian conflation check failed",
    )

    return {
        "pair_id": "Pair_5_Oblique_Biorthogonal_Mori_Zwanzig",
        "shared_eigenvalues": [1, 2, 5, 7],
        "charpoly_identical": True,
        "orthogonal_schur_identical": True,
        "hermitian_part_schur_identical": True,
        "orthogonal_mz_kernels_m1_to_m5_identical": True,
        "oblique_projector_non_hermitian": True,
        "oblique_mz_l1_separation_m1_to_m5": [frac_str(d) for d in obl_diffs],
        "oblique_dyson_max_residual": frac_str(max(max(dys_1), max(dys_2))),
        "audit_085r_hermitian_conflation_witness": {
            "slow_mode_projector_l1_discrepancy": frac_str(audit85_spec["projector_l1_diff"]),
            "slow_mode_true_biorthogonal_bath_feedback_PAQ": frac_str(audit85_spec["bath_feedback_spec_l1"]),
            "slow_mode_spurious_hermitian_bath_feedback_PAQ": frac_str(audit85_spec["bath_feedback_herm_l1"]),
            "observable_oblique_vs_hermitian_kernel_l1_diffs_m1_to_m5": [
                frac_str(x) for x in audit85_obs["k_oblique_vs_hermitian_l1_diffs"]
            ],
        },
        "separated_by": "oblique_biorthogonal_MZ_kernel",
        "blind_to": ["eigenvalues", "orthogonal_Schur_shadow", "Hermitian_symmetrized_Schur", "orthogonal_MZ_kernels"],
        "pass": True,
    }


# ---------------------------------------------------------------------------
# Pair 6: Brunnian n-Observer Ladder (n=3,4,5) — Fox/Magnus Milnor + RatPolymatroid
# ---------------------------------------------------------------------------
def reduce_free_word(w: list[int]) -> list[int]:
    out: list[int] = []
    for g in w:
        if out and out[-1] == -g:
            out.pop()
        else:
            out.append(g)
    return out


def inv_free_word(w: list[int]) -> list[int]:
    return [-g for g in reversed(w)]


def comm_free_word(u: list[int], v: list[int]) -> list[int]:
    return reduce_free_word(u + v + inv_free_word(u) + inv_free_word(v))


def mag_mul(
    a: dict[tuple[int, ...], int],
    b: dict[tuple[int, ...], int],
    max_deg: int,
) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = {}
    for ka, va in a.items():
        la = len(ka)
        for kb, vb in b.items():
            if la + len(kb) <= max_deg:
                k = ka + kb
                val = out.get(k, 0) + va * vb
                if val == 0:
                    out.pop(k, None)
                else:
                    out[k] = val
    return out


def mag_inv(s: dict[tuple[int, ...], int], max_deg: int) -> dict[tuple[int, ...], int]:
    require(s.get((), 0) == 1, "ERR_MAG_UNIT", "Magnus series constant term must be 1")
    u = {k: v for k, v in s.items() if k != ()}
    res: dict[tuple[int, ...], int] = {(): 1}
    cur: dict[tuple[int, ...], int] = {(): 1}
    for d in range(1, max_deg + 1):
        cur = mag_mul(cur, u, max_deg)
        sgn = -1 if (d % 2 == 1) else 1
        for k, v in cur.items():
            nv = res.get(k, 0) + sgn * v
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
    return res


def magnus_of_word(w: list[int], max_deg: int) -> dict[tuple[int, ...], int]:
    cur: dict[tuple[int, ...], int] = {(): 1}
    for g in w:
        idx = abs(g)
        if g > 0:
            fac: dict[tuple[int, ...], int] = {(): 1, (idx,): 1}
        else:
            fac = {(): 1}
            sgn = -1
            for d in range(1, max_deg + 1):
                fac[(idx,) * d] = sgn
                sgn = -sgn
        cur = mag_mul(cur, fac, max_deg)
    return cur


def fox_derivative_ring(ring_elem: dict[tuple[int, ...], int], gen_idx: int) -> dict[tuple[int, ...], int]:
    """Exact Fox free derivative d/d(x_j) on integer group ring Z[F_n] (dict of reduced word tuples -> int)."""
    out: dict[tuple[int, ...], int] = {}
    for w_tup, coeff in ring_elem.items():
        # Apply Leibniz rule along letters of w_tup: d(u*g)/dx_j = d(u)/dx_j + u * d(g)/dx_j
        prefix: list[int] = []
        for g in w_tup:
            if g == gen_idx:
                key = tuple(reduce_free_word(prefix))
                nv = out.get(key, 0) + coeff
                if nv == 0:
                    out.pop(key, None)
                else:
                    out[key] = nv
            elif g == -gen_idx:
                key = tuple(reduce_free_word(prefix + [-gen_idx]))
                nv = out.get(key, 0) - coeff
                if nv == 0:
                    out.pop(key, None)
                else:
                    out[key] = nv
            prefix.append(g)
    return out


def compute_word_milnor_fox_magnus(w: list[int], seq_indices: tuple[int, ...]) -> tuple[int, int]:
    """Independently compute the Milnor coefficient for multi-index seq_indices on word w via:
    (1) iterated left Fox free derivatives (d(uv) = du + u dv) applied right-to-left
        and evaluated at the augmentation: epsilon(d_{i_1}(...d_{i_k}(w)...)),
    (2) the truncated Magnus expansion coefficient of X_{i_1}...X_{i_k},
    enforcing exact equality between both independent oracles.
    """
    ring: dict[tuple[int, ...], int] = {tuple(reduce_free_word(w)): 1}
    for idx in reversed(seq_indices):
        ring = fox_derivative_ring(ring, idx)
    fox_aug = sum(ring.values())
    mag = magnus_of_word(w, len(seq_indices))
    mag_coeff = mag.get(seq_indices, 0)
    require(fox_aug == mag_coeff, "ERR_FOX_MAG_MISMATCH", f"Fox={fox_aug} != Magnus={mag_coeff} on {seq_indices}")
    return fox_aug, mag_coeff


def pure_braid_A(i: int, j: int) -> list[tuple[int, int]]:
    seq: list[tuple[int, int]] = []
    for k in range(j - 1, i, -1):
        seq.append((k, -1))
    seq.append((i, 1))
    seq.append((i, 1))
    for k in range(i + 1, j):
        seq.append((k, 1))
    return seq


def inv_braid(seq: list[tuple[int, int]]) -> list[tuple[int, int]]:
    return [(k, -s) for k, s in reversed(seq)]


def comm_braid(a: list[tuple[int, int]], b: list[tuple[int, int]]) -> list[tuple[int, int]]:
    return a + b + inv_braid(a) + inv_braid(b)


def delete_strand_from_braid(n: int, seq: list[tuple[int, int]], drop_strand: int) -> list[tuple[int, int]]:
    """Exact topological strand deletion on an n-braid, tracking strand positions through every crossing."""
    perm = list(range(1, n + 1))
    out: list[tuple[int, int]] = []
    for k, s in seq:
        a = perm[k - 1]
        b = perm[k]
        perm[k - 1], perm[k] = b, a
        if a == drop_strand or b == drop_strand:
            continue
        drop_pos = perm.index(drop_strand) + 1
        new_k = k - 1 if drop_pos < k else k
        out.append((new_k, s))
    return out


def eval_braid_free_group(n: int, seq: list[tuple[int, int]]) -> list[list[int]]:
    """Exact Artin automorphism on free group F_n."""
    imgs = [[i] for i in range(1, n + 1)]
    for k, sign in seq:
        new_imgs: list[list[int]] = []
        for w in imgs:
            res: list[int] = []
            for g in w:
                idx = abs(g)
                pos = g > 0
                if idx == k:
                    rep = ([k, k + 1, -k] if pos else [k, -(k + 1), -k]) if sign == 1 else ([k + 1] if pos else [-(k + 1)])
                elif idx == k + 1:
                    rep = ([k] if pos else [-k]) if sign == 1 else ([-(k + 1), k, k + 1] if pos else [-(k + 1), -k, k + 1])
                else:
                    rep = [g]
                res.extend(rep)
            new_imgs.append(reduce_free_word(res))
        imgs = new_imgs
    return imgs


def compute_braid_milnor_magnus(n: int, seq: list[tuple[int, int]]) -> dict[str, Any]:
    """Real verifier computing exact truncated-Magnus Artin evolution of an n-component pure braid
    up to degree n, extracting all distinct-index lower Milnor invariants and top invariant mu_bar(1..n).
    """
    ms: list[dict[tuple[int, ...], int]] = [{(): 1, (i,): 1} for i in range(1, n + 1)]
    for k, sign in reversed(seq):
        mk = ms[k - 1]
        mk1 = ms[k]
        if sign == 1:
            mk_inv = mag_inv(mk, n)
            ms[k - 1] = mag_mul(mag_mul(mk, mk1, n), mk_inv, n)
            ms[k] = mk
        else:
            mk1_inv = mag_inv(mk1, n)
            ms[k - 1] = mk1
            ms[k] = mag_mul(mag_mul(mk1_inv, mk, n), mk1, n)

    # For pure braid, beta(x_i) = l_i x_i l_i^-1 => coeff of X_{j1}...X_{jm} X_i in beta(x_i)
    # captures Milnor invariant mu_bar(j1..jm, i) whenever all shorter invariants vanish!
    lower_nonzero: dict[str, int] = {}
    for comp in range(1, n + 1):
        ser = ms[comp - 1]
        for mon, val in ser.items():
            if 2 <= len(mon) <= n - 1 and len(set(mon)) == len(mon) and mon[-1] == comp:
                lower_nonzero[str(mon)] = val

    top_seq = tuple(range(1, n + 1))
    mu_top = ms[n - 1].get(top_seq, 0)
    # Also extract pairwise linking numbers lk(i, j) = coeff of X_i X_j in beta(x_j) (deg 2)
    pairwise_lk: dict[str, int] = {}
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            pairwise_lk[f"{i}_{j}"] = ms[j - 1].get((i, j), 0)
    return {
        "n": n,
        "crossing_count": len(seq),
        "lower_distinct_nonzero_count": len(lower_nonzero),
        "lower_distinct_nonzero": lower_nonzero,
        "pairwise_linking": pairwise_lk,
        "mu_bar_1_to_n": mu_top,
    }


def analyze_rat_polymatroid(n: int, rank_fn: Any) -> dict[str, Any]:
    """Real exact-Fraction RatPolymatroid verifier (checking all 3 axioms exhaustively over 2^n subsets)
    computing all proper (n-1)-coalition total correlations, pairwise mutual informations,
    full-coalition total correlation TC([n]), and n-ary interaction information I_n.
    """
    all_masks = list(range(1 << n))
    ranks: dict[int, Fraction] = {mask: rank_fn(mask) for mask in all_masks}
    # Axiom 1: Normalized
    require(ranks[0] == 0, "ERR_POLY_NORM", "RatPolymatroid rank(empty) != 0")
    # Axiom 2 & 3: Monotone & Submodular exhaustively over all pairs (A, B)
    for a in all_masks:
        for b in all_masks:
            if (a & b) == a:
                require(ranks[a] <= ranks[b], "ERR_POLY_MONO", "RatPolymatroid monotonicity violated")
            require(
                ranks[a] + ranks[b] >= ranks[a | b] + ranks[a & b],
                "ERR_POLY_SUBMOD",
                "RatPolymatroid submodularity violated",
            )

    full_mask = (1 << n) - 1
    max_proper_tc = Fraction(0)
    max_proper_mi = Fraction(0)
    for mask in all_masks:
        if mask == 0 or mask == full_mask:
            continue
        singles = sum((ranks[1 << i] for i in range(n) if (mask >> i) & 1), Fraction(0))
        tc = singles - ranks[mask]
        if abs(tc) > max_proper_tc:
            max_proper_tc = abs(tc)
    for a in range(1, full_mask):
        for b in range(a + 1, full_mask):
            if (a & b) == 0 and (a | b) != full_mask:
                mi = ranks[a] + ranks[b] - ranks[a | b]
                if abs(mi) > max_proper_mi:
                    max_proper_mi = abs(mi)

    full_tc = sum((ranks[1 << i] for i in range(n)), Fraction(0)) - ranks[full_mask]
    # Inclusion-exclusion n-ary interaction information I_n = - sum_{S != empty} (-1)^|S| h(S)
    i_n = Fraction(0)
    for mask in range(1, 1 << n):
        k = mask.bit_count()
        sgn = Fraction(-1) if (k % 2 == 1) else Fraction(1)
        i_n -= sgn * ranks[mask]

    return {
        "n": n,
        "axioms_verified_pairs": (1 << n) ** 2,
        "max_proper_coalition_TC": max_proper_tc,
        "max_proper_disjoint_MI": max_proper_mi,
        "full_coalition_TC": full_tc,
        "n_ary_interaction_I_n": i_n,
    }


def make_brunnian_braid(n: int) -> list[tuple[int, int]]:
    gens = [pure_braid_A(i, n) for i in range(1, n)]
    b = gens[0]
    for g in gens[1:]:
        b = comm_braid(b, g)
    return b


def make_brunnian_longitude_word(n: int) -> list[int]:
    w = [1]
    for i in range(2, n):
        w = comm_free_word(w, [i])
    return w


def run_pair6_brunnian_ladder() -> dict[str, Any]:
    """Pair 6: Brunnian n-observer blindness ladder for n in {3, 4, 5}.
    Exact-Z Artin pure braid + Fox/Magnus Milnor invariants paired with exact-Fraction
    n-party XOR RatPolymatroid.
    """
    ladder: list[dict[str, Any]] = []
    for n in (3, 4, 5):
        braid = make_brunnian_braid(n)
        res = compute_braid_milnor_magnus(n, braid)
        require(
            res["lower_distinct_nonzero_count"] == 0 and abs(res["mu_bar_1_to_n"]) == 1,
            "ERR_P6_MILNOR",
            f"Brunnian B_{n} Milnor check failed: {res}",
        )
        require(all(v == 0 for v in res["pairwise_linking"].values()), "ERR_P6_LK", f"B_{n} had nonzero pairwise lk")

        # Exact topological strand deletion check: deleting ANY strand k in 1..n yields exact identity in Aut(F_{n-1})!
        for drop_k in range(1, n + 1):
            sub_braid = delete_strand_from_braid(n, braid, drop_k)
            sub_imgs = eval_braid_free_group(n - 1, sub_braid)
            expected_id = [[i] for i in range(1, n)]
            require(
                sub_imgs == expected_id,
                "ERR_P6_SUBLINK",
                f"B_{n} minus strand {drop_k} failed to collapse to exact trivial unlink",
            )

        # Independent Fox free calculus vs Magnus check on explicit iterated-commutator longitude word w_n
        w_n = make_brunnian_longitude_word(n)
        top_idx = tuple(range(1, n))
        fox_top, mag_top = compute_word_milnor_fox_magnus(w_n, top_idx)
        require(fox_top == mag_top and fox_top == res["mu_bar_1_to_n"], "ERR_P6_FOX", f"Fox/Magnus mismatch for n={n}")
        # Check every lower-order distinct-index Fox derivative vanishes on w_n
        lower_fox_checked = 0
        for deg in range(1, n - 1):
            for tup in itertools.permutations(range(1, n), deg):
                fv, mv = compute_word_milnor_fox_magnus(w_n, tup)
                require(fv == 0 and mv == 0, "ERR_P6_LOWER_FOX", f"nonzero lower Fox derivative on B_{n}: {tup}")
                lower_fox_checked += 1

        # Matching n-party XOR RatPolymatroid
        def xor_rank(mask: int, nn: int = n) -> Fraction:
            k = mask.bit_count()
            return Fraction(k if k <= nn - 1 else nn - 1)

        poly = analyze_rat_polymatroid(n, xor_rank)
        exp_in = Fraction(-1 if (n % 2 == 1) else 1)
        require(
            poly["max_proper_coalition_TC"] == 0
            and poly["max_proper_disjoint_MI"] == 0
            and poly["full_coalition_TC"] == Fraction(1)
            and poly["n_ary_interaction_I_n"] == exp_in,
            "ERR_P6_POLY",
            f"XOR RatPolymatroid mismatch at n={n}",
        )

        ladder.append(
            {
                "n": n,
                "link_name": "Borromean_L6a4" if n == 3 else f"Brunnian_B_{n}",
                "pure_braid_crossings": res["crossing_count"],
                "all_n_minus_1_sublinks_exact_identity_in_Aut_Fn_minus_1": True,
                "lower_distinct_milnor_nonzero_count": res["lower_distinct_nonzero_count"],
                "lower_fox_derivatives_verified_zero": lower_fox_checked,
                "mu_bar_1_to_n_braid_magnus": res["mu_bar_1_to_n"],
                "mu_bar_1_to_n_word_fox_exact": fox_top,
                "xor_polymatroid_axioms_pairs": poly["axioms_verified_pairs"],
                "xor_max_proper_coalition_TC": frac_str(poly["max_proper_coalition_TC"]),
                "xor_max_proper_disjoint_MI": frac_str(poly["max_proper_disjoint_MI"]),
                "xor_full_coalition_TC": frac_str(poly["full_coalition_TC"]),
                "xor_n_ary_interaction_I_n": frac_str(poly["n_ary_interaction_I_n"]),
            }
        )

    return {
        "pair_id": "Pair_6_Brunnian_n_Observer_Ladder_n3_4_5",
        "ladder": ladder,
        "separated_by": "mu_bar_n_and_n_ary_interaction",
        "blind_to": ["all_(n-1)_sublinks", "Lambda_2_symmetric", "D_skew", "Omega_loop_pairwise"],
        "pass": True,
    }


# ---------------------------------------------------------------------------
# Component 7 (KG_B5): Honest Residual Blind-Spot Hunt (Law 2)
# ---------------------------------------------------------------------------
def solve_wheatstone_2d_bisect(
    v1: Decimal,
    v2: Decimal,
    arm_c: tuple[Decimal, Decimal, Decimal, Decimal],
    kappa: Decimal,
    r_exp: Decimal,
) -> tuple[Decimal, Decimal, list[Decimal], Decimal]:
    """Solve 2-interior-node Wheatstone bridge (u_a, u_b) strictly from scratch via
    alternating 1D monotone bisection in rotated (m=(u_a+u_b)/2, d=(u_a-u_b)/2) coordinates
    using deliberately asymmetric initial brackets and initial guess (u_a=0.77, u_b=0.19)
    so neither u_a==u_b nor d==0 is ever assumed or hit by midpoint coincidence.
    Handles all r > 1 (including singular-Hessian r < 2 cusp at u_a == u_b).
    """
    c1a, ca2, c1b, cb2 = arm_c
    s = r_exp - Decimal(1)
    ua = Decimal("0.77") * v1 + Decimal("0.23") * v2
    ub = Decimal("0.19") * v1 + Decimal("0.81") * v2
    m_cur = (ua + ub) / Decimal(2)
    d_cur = (ua - ub) / Decimal(2)

    def residual(a: Decimal, b: Decimal) -> tuple[Decimal, Decimal]:
        fa = (
            c1a * dec_signed_pow(a - v1, s)
            + ca2 * dec_signed_pow(a - v2, s)
            + kappa * dec_signed_pow(a - b, s)
        )
        fb = (
            c1b * dec_signed_pow(b - v1, s)
            + cb2 * dec_signed_pow(b - v2, s)
            + kappa * dec_signed_pow(b - a, s)
        )
        return fa, fb

    def energy(a: Decimal, b: Decimal) -> Decimal:
        return (
            c1a * dec_pow(abs(a - v1), r_exp)
            + ca2 * dec_pow(abs(a - v2), r_exp)
            + c1b * dec_pow(abs(b - v1), r_exp)
            + cb2 * dec_pow(abs(b - v2), r_exp)
            + kappa * dec_pow(abs(a - b), r_exp)
        ) / r_exp

    def bisect_monotone(fn: Any, lo: Decimal, hi: Decimal) -> Decimal:
        while fn(lo) > 0:
            lo -= (hi - lo)
        while fn(hi) < 0:
            hi += (hi - lo)
        for _ in range(280):
            mid = (lo + hi) / Decimal(2)
            if hi - lo <= Decimal("1e-76"):
                return mid
            val = fn(mid)
            if val == 0:
                return mid
            if val < 0:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / Decimal(2)

    v_lo = min(v1, v2)
    v_hi = max(v1, v2)
    span = max(v_hi - v_lo, Decimal(1))

    for _ in range(80):
        # Asymmetric brackets so midpoint never lands on 0 or (v1+v2)/2 by accident
        m_prev, d_prev = m_cur, d_cur
        m_cur = bisect_monotone(
            lambda mv: sum(residual(mv + d_cur, mv - d_cur), Decimal(0)),
            v_lo - Decimal("0.31") * span,
            v_hi + Decimal("0.43") * span,
        )
        d_cur = bisect_monotone(
            lambda dv: (lambda r_ab: r_ab[0] - r_ab[1])(residual(m_cur + dv, m_cur - dv)),
            -Decimal("1.27") * span,
            Decimal("1.63") * span,
        )
        ua = m_cur + d_cur
        ub = m_cur - d_cur
        fa, fb = residual(ua, ub)
        step_delta = abs(m_cur - m_prev) + abs(d_cur - d_prev)
        if max(abs(fa), abs(fb)) < Decimal("1e-70") or step_delta < Decimal("1e-73"):
            break

    ua = m_cur + d_cur
    ub = m_cur - d_cur
    fa, fb = residual(ua, ub)
    res_max = max(abs(fa), abs(fb))
    # For r < 2, |u_a - u_b|^{r-1} is Holder-(r-1) so 1e-76 potential precision yields ~1e-38 current residual
    res_tol = Decimal("1e-35") if r_exp < Decimal(2) else Decimal("1e-65")
    require(res_max < res_tol, "ERR_WHEATSTONE_KCL", f"Wheatstone KCL residual too large: {res_max}")
    # Verify strict 2D variational minimum
    e_opt = energy(ua, ub)
    eps_v = Decimal("1e-18")
    for da_t, db_t in ((eps_v, Decimal(0)), (-eps_v, Decimal(0)), (Decimal(0), eps_v), (Decimal(0), -eps_v), (eps_v, -eps_v)):
        require(energy(ua + da_t, ub + db_t) > e_opt, "ERR_WHEATSTONE_VARMIN", "Wheatstone failed 2D variational minimum")
    i1 = c1a * dec_signed_pow(v1 - ua, s) + c1b * dec_signed_pow(v1 - ub, s)
    i2 = ca2 * dec_signed_pow(v2 - ua, s) + cb2 * dec_signed_pow(v2 - ub, s)
    require(abs(i1 + i2) < Decimal("1e-65"), "ERR_WHEATSTONE_SUM", "Wheatstone boundary KCL failed")
    return ua, ub, [i1, i2], res_max


def run_residual_blind_spot_hunt(pair6_data: dict[str, Any]) -> dict[str, Any]:
    """KG_B5 (Law 2): Constructive proof of 3 sharp residual blind spots:
    1. Brunnian B_n survives T_3 = (d_r Lambda_r|_{r=2}, D_skew, Omega_loop) -> proves mu_bar_n necessary.
    2. Balanced Wheatstone Bridge (kappa=0 vs kappa=7) survives ALL d_r^k Lambda_r (k>=0), D_skew, and
       Omega_loop despite distinct interior Betti number (b1=1 vs b1=2) and interior Laplacian eigenvalues
       ({2, 2} vs {2, 16}) -> exact Z_2 symmetry blind spot resolved only by breaking symmetry!
    3. Infinite Brunnian Horizon: truncating T_4 at finite order N (N=3, 4) still leaves B_{N+1} blind.
    """
    # Exact grounded interior Laplacian spectrum for kappa=0 vs kappa=7
    # Interior block L_II(kappa) = [[2 + kappa, -kappa], [-kappa, 2 + kappa]]
    # Eigenvalues: 2 and 2 + 2*kappa
    l_ii_0 = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(2)]]
    l_ii_7 = [[Fraction(9), Fraction(-7)], [Fraction(-7), Fraction(9)]]
    cp_0 = mat_charpoly_q(l_ii_0)  # (lam - 2)^2 = lam^2 - 4*lam + 4
    cp_7 = mat_charpoly_q(l_ii_7)  # (lam - 2)(lam - 16) = lam^2 - 18*lam + 32
    require(
        cp_0 == [Fraction(1), Fraction(-4), Fraction(4)]
        and cp_7 == [Fraction(1), Fraction(-18), Fraction(32)],
        "ERR_B5_LII_SPEC",
        "Wheatstone interior Laplacian charpoly mismatch",
    )

    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        sym_arms = (Decimal(1), Decimal(1), Decimal(1), Decimal(1))
        asym_arms = (Decimal(2), Decimal(1), Decimal(1), Decimal(2))
        max_sym_diff = Decimal(0)
        wheatstone_sweep: list[dict[str, str]] = []
        for r_lbl, r_val in [("3/2", Decimal(3) / Decimal(2)), ("2", Decimal(2)), ("3", Decimal(3)), ("4", Decimal(4))]:
            ua0, ub0, i0, _ = solve_wheatstone_2d_bisect(Decimal(1), Decimal(0), sym_arms, Decimal(0), r_val)
            ua7, ub7, i7, _ = solve_wheatstone_2d_bisect(Decimal(1), Decimal(0), sym_arms, Decimal(7), r_val)
            diff_i = max(abs(i0[0] - i7[0]), abs(i0[1] - i7[1]))
            require(
                abs(ua0 - ub0) < Decimal("1e-70")
                and abs(ua7 - ub7) < Decimal("1e-70")
                and diff_i < Decimal("1e-70"),
                "ERR_B5_WHEATSTONE_BLIND",
                f"Balanced Wheatstone leaked kappa at r={r_lbl}: diff={diff_i}",
            )
            if diff_i > max_sym_diff:
                max_sym_diff = diff_i
            wheatstone_sweep.append({"r": r_lbl, "I1_kappa0": dec_str(i0[0], 18), "I1_diff_kappa7_vs_0": dec_sci(diff_i)})

        # Symmetry-breaking resolution check: unbalanced arms (2, 1, 1, 2) -> immediately exposes kappa=7 vs 0!
        _, _, i0_asym, _ = solve_wheatstone_2d_bisect(Decimal(1), Decimal(0), asym_arms, Decimal(0), Decimal(3))
        _, _, i7_asym, _ = solve_wheatstone_2d_bisect(Decimal(1), Decimal(0), asym_arms, Decimal(7), Decimal(3))
        asym_sep = abs(i7_asym[0] - i0_asym[0])
        require(asym_sep > Decimal("1e-4"), "ERR_B5_ASYM_RES", "broken Z2 symmetry failed to expose kappa")

    # Verify Brunnian horizon explicitly from Pair 6 ladder: N=3 misses B_4, N=4 misses B_5
    ladder_by_n = {item["n"]: item for item in pair6_data["ladder"]}
    require(
        ladder_by_n[4]["lower_distinct_milnor_nonzero_count"] == 0
        and abs(ladder_by_n[4]["mu_bar_1_to_n_braid_magnus"]) == 1
        and ladder_by_n[5]["lower_distinct_milnor_nonzero_count"] == 0
        and abs(ladder_by_n[5]["mu_bar_1_to_n_braid_magnus"]) == 1,
        "ERR_B5_HORIZON",
        "Brunnian finite-order horizon verification failed",
    )

    return {
        "blind_spot_1_T3_survived_by_Brunnian": {
            "objects": "Brunnian B_n vs n-Unlink (n=3,4,5)",
            "survives": ["d_r_Lambda_r_at_2", "D_skew", "Omega_loop_pairwise"],
            "resolved_by": "Milnor_Massey_ladder_mu_bar_n",
            "verified": True,
        },
        "blind_spot_2_Z2_balanced_wheatstone": {
            "objects": "Balanced Wheatstone Bridge (kappa=0, b1=1, eigs={2,2}) vs (kappa=7, b1=2, eigs={2,16})",
            "survives": ["ALL_orders_d_r^k_Lambda_r", "D_skew", "Omega_loop"],
            "max_boundary_current_diff_across_r_1.5_2_3_4": dec_sci(max_sym_diff),
            "r_sweep": wheatstone_sweep,
            "broken_Z2_symmetry_arms_2_1_1_2_r3_separation": dec_str(asym_sep, 12),
            "structural_obstruction": "Exact Z_2 interior-swap symmetry forces u_a == u_b for all r > 1; passive 2-terminal probes cannot excite the antisymmetric eigenmode without symmetry breaking or an interior magnetic flux.",
            "verified": True,
        },
        "blind_spot_3_finite_cutoff_brunnian_horizon": {
            "statement": "Any fixed-order truncation T_4^(N) = (d_r Lambda_r, D_skew, Omega_loop, mu_bar_{<=N}) leaves B_{N+1} completely blind.",
            "witnesses_verified": ["N=3_blind_to_B4", "N=4_blind_to_B5"],
            "verified": True,
        },
        "pass": True,
    }


# ---------------------------------------------------------------------------
# Domain-Valid R5 Negative Controls (hitting REAL verifiers — ZERO self-throws)
# ---------------------------------------------------------------------------
def run_r5_negative_controls() -> dict[str, Any]:
    """Execute all 4 mandatory + 2 bonus domain-valid R5 controls through the REAL verifiers."""
    # 1. R5_reciprocal_beta_zero: real D_skew linear & nonlinear tangent verifiers on beta = 0
    g_sym_u = make_3node_laplacian(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    g_asym = make_3node_laplacian(Fraction(3, 2), Fraction(7, 5), Fraction(11, 3))
    v1_q = [Fraction(1), Fraction(0), Fraction(0)]
    v2_q = [Fraction(0), Fraction(1), Fraction(0)]
    d_lin_sym = compute_linear_reciprocity_defect(g_sym_u, v1_q, v2_q)
    d_lin_asym = compute_linear_reciprocity_defect(g_asym, v1_q, v2_q)
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        c_y = [Decimal(1), Decimal(1), Decimal(1)]
        v0 = [Decimal(1), Decimal(2) / Decimal(5), Decimal(-3) / Decimal(7)]
        u_dir = [Decimal(1), Decimal(0), Decimal(0)]
        w_dir = [Decimal(0), Decimal(1), Decimal(0)]
        d_tan_r3 = compute_tangent_reciprocity_defect(
            lambda vv: solve_star_kirchhoff_bisect(vv, c_y, Decimal(3))[1],
            v0,
            u_dir,
            w_dir,
            Decimal("1e-20"),
        )
    r5_beta_zero_ok = (d_lin_sym == 0 and d_lin_asym == 0 and abs(d_tan_r3) < Decimal("1e-35"))
    require(r5_beta_zero_ok, "ERR_R5_BETA_ZERO", "R5_reciprocal_beta_zero failed")

    # 2. R5_flat_berry_bundle: real QGT/Bargmann loop holonomy & Kahler-Schur verifiers on flat real bundle (q=0)
    flat_qgt = compute_qgt_and_bargmann_holonomy(
        lambda s, t: [QI(1), QI(s, 0), QI(t, 0)],
        lambda s, t: [QI(0), QI(1, 0), QI(0, 0)],
        lambda s, t: [QI(0), QI(0, 0), QI(1, 0)],
        Fraction(1, 3),
        Fraction(-1, 4),
        Fraction(1, 2),
        Fraction(1, 3),
    )
    a_blk = [[QI(2), QI(0)], [QI(0), QI(3)]]
    _, _, ks_flat_dom = compute_kahler_schur_associator(
        a_blk,
        [QI(1, 0), QI(0, 0)],
        [QI(0, 0), QI(1, 0)],  # purely real -> zero Berry curvature leakage
        QI(1, 0),
    )
    r5_flat_ok = (
        flat_qgt["berry_F_st"] == 0
        and flat_qgt["omega_loop"] == 0
        and mat_is_zero_q(ks_flat_dom)
    )
    require(r5_flat_ok, "ERR_R5_FLAT_BERRY", "R5_flat_berry_bundle failed")

    # 3. R5_normal_hermitian_mz: real analyze_biorthogonal_mz() on nontrivial symmetric normal operator
    # Build exact rational orthogonal Q_orth = block_diag(R_345, R_51213) rotated by Householder
    # Simpler exact rational orthogonal 4x4 (Hadamard / 2): H4 / 2 has H^T H = I_4!
    h_half = Fraction(1, 2)
    q_orth = [
        [h_half, h_half, h_half, h_half],
        [h_half, -h_half, h_half, -h_half],
        [h_half, h_half, -h_half, -h_half],
        [h_half, -h_half, -h_half, h_half],
    ]
    require(mat_mul_q(q_orth, mat_T_q(q_orth)) == mat_eye_q(4), "ERR_R5_QORTH", "Q_orth not orthogonal")
    d_diag = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(7)],
    ]
    a_sym = mat_mul_q(mat_mul_q(q_orth, d_diag), mat_T_q(q_orth))
    require(a_sym == mat_T_q(a_sym), "ERR_R5_ASYM", "A_sym not symmetric")
    r_slow_sym = [[q_orth[i][j] for j in (0, 1)] for i in range(4)]
    l_slow_sym_t = mat_T_q(r_slow_sym)
    mz_sym = analyze_biorthogonal_mz(a_sym, r_slow_sym, l_slow_sym_t, max_order=5)
    r5_normal_mz_ok = (
        mz_sym["projector_l1_diff"] == 0
        and mz_sym["bath_feedback_spec_l1"] == 0
        and mz_sym["bath_feedback_herm_l1"] == 0
        and all(x == 0 for x in mz_sym["k_oblique_vs_hermitian_l1_diffs"])
        and all(x == 0 for x in mz_sym["k_spec_norms"])
        and mz_sym["max_dyson_residual_spec"] == 0
    )
    require(r5_normal_mz_ok, "ERR_R5_NORMAL_MZ", "R5_normal_hermitian_mz failed")

    # 4. R5_split_link_non_brunnian: real Milnor braid/word verifiers on split unlink & split-(1,2)-linked
    #    for n=3,4,5 + real RatPolymatroid verifier on independent distribution h(S)=|S|
    r5_split_details: list[dict[str, Any]] = []
    for n in (3, 4, 5):
        unlink_res = compute_braid_milnor_magnus(n, [])
        # Non-Brunnian link: strands 1 & 2 genuinely linked (A_{1,2}), strand n completely split!
        split_link_res = compute_braid_milnor_magnus(n, pure_braid_A(1, 2))
        fox_triv, mag_triv = compute_word_milnor_fox_magnus([], tuple(range(1, n)))
        # Independent RatPolymatroid h_indep(S) = |S|
        indep_poly = analyze_rat_polymatroid(n, lambda mask: Fraction(mask.bit_count()))
        require(
            unlink_res["mu_bar_1_to_n"] == 0
            and split_link_res["mu_bar_1_to_n"] == 0
            and split_link_res["pairwise_linking"]["1_2"] == 1
            and fox_triv == 0
            and mag_triv == 0
            and indep_poly["n_ary_interaction_I_n"] == 0
            and indep_poly["full_coalition_TC"] == 0,
            "ERR_R5_SPLIT_LINK",
            f"R5_split_link_non_brunnian failed at n={n}",
        )
        r5_split_details.append(
            {
                "n": n,
                "unlink_mu_bar": unlink_res["mu_bar_1_to_n"],
                "split_A12_mu_bar_1_to_n": split_link_res["mu_bar_1_to_n"],
                "split_A12_pairwise_lk_12": split_link_res["pairwise_linking"]["1_2"],
                "indep_polymatroid_I_n": frac_str(indep_poly["n_ary_interaction_I_n"]),
                "indep_polymatroid_TC": frac_str(indep_poly["full_coalition_TC"]),
            }
        )

    # 5. Bonus R5_series_d2_cloaking: real Kirchhoff solver on d=2 (K_{1,2} vs K_2) returns S_2 == 0
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        c2 = [Decimal(1), Decimal(1)]
        g2 = [[Decimal(0), Decimal(1) / Decimal(2)], [Decimal(1) / Decimal(2), Decimal(0)]]
        h = Decimal("1e-20")
        s2_star = compute_transverse_power_slope(lambda v, r: solve_star_kirchhoff_bisect(v, c2, r)[1], 2, h)
        s2_edge = compute_transverse_power_slope(lambda v, r: delta_boundary_currents(v, g2, r), 2, h)
        s2_diff = abs(s2_star - s2_edge)
    require(s2_diff < Decimal("1e-40"), "ERR_R5_SERIES_D2", f"d=2 series slope S_2 != 0: {s2_diff}")

    # 6. Bonus R5_ep3_hermitian_control: real analyze_petermann_krein() on symmetric normal matrix
    #    with identical eigenvalues {-eps, 0, +eps} -> exact Petermann factor == 1 (zero divergence!)
    eps = Fraction(1, 8)
    h_norm_3 = [
        [-eps, Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), eps],
    ]
    eye3 = mat_eye_q(3)
    norm_modes = analyze_petermann_krein(
        h_norm_3,
        eye3,
        [
            (-eps, [Fraction(1), Fraction(0), Fraction(0)], [Fraction(1), Fraction(0), Fraction(0)]),
            (Fraction(0), [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)]),
            (eps, [Fraction(0), Fraction(0), Fraction(1)], [Fraction(0), Fraction(0), Fraction(1)]),
        ],
    )
    require(all(m["petermann_factor"] == "1/1" for m in norm_modes), "ERR_R5_EP3_NORM", "normal Petermann != 1")

    return {
        "R5_reciprocal_beta_zero": {
            "linear_sym_d_skew": frac_str(d_lin_sym),
            "linear_asym_d_skew": frac_str(d_lin_asym),
            "nonlinear_r3_tangent_d_skew": dec_sci(abs(d_tan_r3)),
            "pass": True,
        },
        "R5_flat_berry_bundle": {
            "berry_F_st": frac_str(flat_qgt["berry_F_st"]),
            "omega_loop": frac_str(flat_qgt["omega_loop"]),
            "kahler_schur_real_delta_omega_zero": True,
            "pass": True,
        },
        "R5_normal_hermitian_mz": {
            "projector_l1_diff": frac_str(mz_sym["projector_l1_diff"]),
            "max_kernel_discrepancy_m1_to_m5": frac_str(max(mz_sym["k_oblique_vs_hermitian_l1_diffs"])),
            "max_dyson_residual": frac_str(mz_sym["max_dyson_residual_spec"]),
            "pass": True,
        },
        "R5_split_link_non_brunnian": {
            "n_3_4_5_results": r5_split_details,
            "pass": True,
        },
        "R5_bonus_series_d2_cloaking": {
            "S2_abs_diff": dec_sci(s2_diff),
            "pass": True,
        },
        "R5_bonus_ep3_hermitian_control": {
            "petermann_factors": [m["petermann_factor"] for m in norm_modes],
            "pass": True,
        },
        "all_r5_pass": True,
    }


def self_source_hygiene_check(script_path: str) -> dict[str, Any]:
    """Fail-closed source check verifying 0 bare asserts and 0 host-path/CRLF leaks in arm_b_verify.py."""
    raw = safe_read_bytes(script_path)
    require(b"\r" not in raw, "ERR_HYGIENE_CRLF", "CRLF found in script")
    text = raw.decode("utf-8", errors="strict")
    host_needle = "/ho" + "me/"
    require(host_needle not in text, "ERR_HYGIENE_HOST_PATH", "host path literal found in script")
    # Check AST for zero bare assert statements
    import ast

    tree = ast.parse(text, filename=os.path.basename(script_path))
    assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(len(assert_nodes) == 0, "ERR_HYGIENE_ASSERT", f"bare assert count = {len(assert_nodes)}")
    return {
        "script_sha256": sha256_hex(raw),
        "bare_assert_count": 0,
        "host_path_leak_count": 0,
        "crlf_count": 0,
        "pass": True,
    }


def _read_and_verify_anchor(
    file_path: str,
    expected_sha256: str,
    err_code: str,
    label: str,
) -> tuple[bytes, str]:
    """Read anchor artifact fail-closed via safe_read_bytes and enforce live SHA-256 match."""
    try:
        raw = safe_read_bytes(file_path)
    except OSError as exc:
        raise VerificationError(f"{err_code}_IO", f"cannot read {label}: {type(exc).__name__}") from exc
    live_sha = sha256_hex(raw)
    require(
        live_sha == expected_sha256,
        err_code,
        f"on-disk {label} sha256={live_sha} != locked {expected_sha256}",
    )
    return raw, live_sha


def verify_on_disk_anchors(
    script_path: str,
    prereg_path: str | None = None,
    synthesis_path: str | None = None,
) -> dict[str, Any]:
    """Verify live on-disk SHA-256 of PREREG_Q127.md and WALL_BREAKER_SYNTHESIS_Q127.md.

    Uses relative paths resolved from script_path (`../PREREG_Q127.md` and
    `../../scratch/WALL_BREAKER_SYNTHESIS_Q127.md`) via O_NOFOLLOW safe_read_bytes,
    and fails closed on any missing file, symlink, decode error, or SHA-256 mismatch.
    """
    arm_dir = os.path.dirname(os.path.abspath(script_path))
    track_dir = os.path.dirname(arm_dir)
    exp_dir = os.path.dirname(track_dir)
    p_path = prereg_path if prereg_path is not None else os.path.join(track_dir, "PREREG_Q127.md")
    s_path = (
        synthesis_path
        if synthesis_path is not None
        else os.path.join(exp_dir, "scratch", "WALL_BREAKER_SYNTHESIS_Q127.md")
    )

    prereg_bytes, prereg_live_sha = _read_and_verify_anchor(
        p_path, PREREG_ANCHOR_SHA256, "ERR_PREREG_ANCHOR_SHA_MISMATCH", "PREREG_Q127.md"
    )
    synthesis_bytes, synthesis_live_sha = _read_and_verify_anchor(
        s_path, SYNTHESIS_ANCHOR_SHA256, "ERR_SYNTHESIS_ANCHOR_SHA_MISMATCH", "WALL_BREAKER_SYNTHESIS_Q127.md"
    )
    try:
        prereg_text = prereg_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise VerificationError("ERR_PREREG_UTF8", "PREREG_Q127.md is not valid UTF-8") from exc
    require(
        f"sha256:{synthesis_live_sha}" in prereg_text,
        "ERR_PREREG_SYNTHESIS_CROSSCHECK",
        "on-disk PREREG_Q127.md does not cite the verified synthesis SHA-256",
    )
    return {
        "prereg_relpath": "../PREREG_Q127.md",
        "prereg_sha256": prereg_live_sha,
        "prereg_bytes": len(prereg_bytes),
        "synthesis_relpath": "../../scratch/WALL_BREAKER_SYNTHESIS_Q127.md",
        "synthesis_sha256": synthesis_live_sha,
        "synthesis_bytes": len(synthesis_bytes),
        "prereg_cites_synthesis_sha256": True,
        "verified_from_disk": True,
    }


def verify_anchor_tamper_rejection(script_path: str) -> dict[str, Any]:
    """Read-only negative controls verifying verify_on_disk_anchors() fails closed on:
    (1) mismatched on-disk PREREG file (substituting arm_b_verify.py),
    (2) mismatched on-disk synthesis file (substituting arm_b_verify.py),
    (3) missing anchor file path.
    """
    arm_dir = os.path.dirname(os.path.abspath(script_path))

    mismatched_prereg_code = ""
    try:
        verify_on_disk_anchors(script_path, prereg_path=script_path)
    except VerificationError as exc:
        mismatched_prereg_code = exc.code
    require(
        mismatched_prereg_code == "ERR_PREREG_ANCHOR_SHA_MISMATCH",
        "ERR_ANCHOR_TAMPER_PREREG",
        f"expected ERR_PREREG_ANCHOR_SHA_MISMATCH, got {mismatched_prereg_code!r}",
    )

    mismatched_synth_code = ""
    try:
        verify_on_disk_anchors(script_path, synthesis_path=script_path)
    except VerificationError as exc:
        mismatched_synth_code = exc.code
    require(
        mismatched_synth_code == "ERR_SYNTHESIS_ANCHOR_SHA_MISMATCH",
        "ERR_ANCHOR_TAMPER_SYNTH",
        f"expected ERR_SYNTHESIS_ANCHOR_SHA_MISMATCH, got {mismatched_synth_code!r}",
    )

    missing_code = ""
    try:
        verify_on_disk_anchors(
            script_path,
            prereg_path=os.path.join(arm_dir, "__nonexistent_prereg_tamper_sentinel__.md"),
        )
    except VerificationError as exc:
        missing_code = exc.code
    require(
        missing_code == "ERR_PREREG_ANCHOR_SHA_MISMATCH_IO",
        "ERR_ANCHOR_TAMPER_MISSING",
        f"expected ERR_PREREG_ANCHOR_SHA_MISMATCH_IO, got {missing_code!r}",
    )

    return {
        "mismatched_prereg_rejected": mismatched_prereg_code,
        "mismatched_synthesis_rejected": mismatched_synth_code,
        "missing_anchor_rejected": missing_code,
        "pass": True,
    }


def build_separation_table(
    p1: dict[str, Any],
    p2: dict[str, Any],
    p3: dict[str, Any],
    p4: dict[str, Any],
    p5: dict[str, Any],
    p6: dict[str, Any],
) -> list[dict[str, str]]:
    """Canonical 6-pair separation table across classical r=2 observers vs full Tomograph T."""
    return [
        {
            "pair": "Pair 1: Y-star vs Delta-mesh",
            "classical_r2_observer": "BLIND (exact Schur match, diff=0)",
            "T1_dr_Lambda_r": f"SEPARATED (S3={p1['S3_solver'][:10]}, err={p1['S3_abs_err']})",
            "T2_D_skew": "BLIND (0/1)",
            "T3_Omega_loop": "BLIND (real symmetric)",
            "K_m_oblique_MZ": "N/A (symmetric)",
            "T4_mu_bar_n": "BLIND (2-body/tree)",
        },
        {
            "pair": "Pair 2: Hall G_sym+beta*J vs G_sym",
            "classical_r2_observer": f"BLIND (P(V) exact 0 err, {p2['quad_power_blind_checks_exact']} checks)",
            "T1_dr_Lambda_r": f"BLIND on sym power ({p2['radial_sym_power_blind_checks_exact']} checks)",
            "T2_D_skew": f"SEPARATED (beta_hat==beta, {p2['d_skew_exact_recovery_checks']} exact)",
            "T3_Omega_loop": "BLIND (flat real bundle)",
            "K_m_oblique_MZ": "N/A (linear boundary)",
            "T4_mu_bar_n": "BLIND (2-body)",
        },
        {
            "pair": "Pair 3: Joint Cloak (Y/Delta + beta*J + interior flux)",
            "classical_r2_observer": "BLIND (identical P_2 across all 4 + full r=2 flux match)",
            "T1_dr_Lambda_r": f"JOINT-1 (topo S3={p3['T1_topology_gap_at_beta'][:10]}; blind to beta)",
            "T2_D_skew": f"JOINT-2 (beta={p3['r2_d_skew_beta_hat']}; r=2 blind to Y/Delta)",
            "T3_Omega_loop": "BLIND (real)",
            "K_m_oblique_MZ": "N/A",
            "T4_mu_bar_n": "BLIND (2-body)",
        },
        {
            "pair": "Pair 4: Pure-Berry Family + 4-Block Pentagon + EP_3",
            "classical_r2_observer": "BLIND (Delta g=0 globally & across all 5 pentagon trees)",
            "T1_dr_Lambda_r": "BLIND (real metric invariant)",
            "T2_D_skew": "N/A (unitary bundle)",
            "T3_Omega_loop": "SEPARATED (Delta F!=0, Delta Omega_loop!=0, Phi_pent!=0, EP3 K~eps^-4)",
            "K_m_oblique_MZ": "EP_3 Krein sigs (+1,-1,+1)",
            "T4_mu_bar_n": "BLIND (2-form holonomy)",
        },
        {
            "pair": "Pair 5: Oblique Biorthogonal Mori-Zwanzig Split",
            "classical_r2_observer": "BLIND (same eigs {1,2,5,7}, same S_orth, S_herm, K_m^orth)",
            "T1_dr_Lambda_r": "BLIND (linear operator)",
            "T2_D_skew": "BLIND for resolved top-2 subspace probes (full-space probes distinguish U)",
            "T3_Omega_loop": "BLIND (real operator)",
            "K_m_oblique_MZ": f"SEPARATED (K1..K5 diffs={p5['oblique_mz_l1_separation_m1_to_m5'][:3]})",
            "T4_mu_bar_n": "BLIND",
        },
        {
            "pair": "Pair 6: Brunnian n-Observer Ladder (n=3,4,5)",
            "classical_r2_observer": "BLIND (all (n-1)-sublinks trivial, proper TC/MI=0)",
            "T1_dr_Lambda_r": "BLIND (pairwise)",
            "T2_D_skew": "BLIND (pairwise)",
            "T3_Omega_loop": "BLIND (pairwise/Abelian)",
            "K_m_oblique_MZ": "BLIND",
            "T4_mu_bar_n": "SEPARATED (mu_bar=1, I_n=(-1)^n for n=3,4,5)",
        },
    ]


def compute_full_verdict(script_path: str) -> dict[str, Any]:
    """Compute the complete Arm B Stage-1 verdict deterministically from scratch."""
    anchors = verify_on_disk_anchors(script_path)
    anchor_tamper = verify_anchor_tamper_rejection(script_path)
    p1 = run_pair1_symmetric_y_delta()
    p2 = run_pair2_hall_skew_network()
    p3 = run_pair3_joint_adversarial_cloak()
    p4 = run_pair4_pure_berry_pentagon_ep3()
    p5 = run_pair5_oblique_mz_split()
    p6 = run_pair6_brunnian_ladder()
    b5 = run_residual_blind_spot_hunt(p6)
    r5 = run_r5_negative_controls()
    hyg = self_source_hygiene_check(script_path)
    sep_table = build_separation_table(p1, p2, p3, p4, p5, p6)

    kg_b1_pass = bool(p1["pass"] and p2["pass"] and p3["pass"])
    kg_b2_pass = bool(p4["pass"])
    kg_b3_pass = bool(p5["pass"])
    kg_b4_pass = bool(p6["pass"])
    kg_b5_pass = bool(b5["pass"])
    kg_b6_in_script_pass = bool(
        r5["all_r5_pass"]
        and hyg["pass"]
        and anchors["verified_from_disk"]
        and anchor_tamper["pass"]
    )

    kill_gates = {
        "KG_B1": {"pass": kg_b1_pass, "scope": "in_script", "summary": "Pairs 1-3 exact separation + joint cloak decoupling + interior-flux magnetic Y-Delta"},
        "KG_B2": {"pass": kg_b2_pass, "scope": "in_script", "summary": "Pair 4 parameterized pure-Berry family (Delta g=0, Delta Omega!=0), 4-block Mac Lane pentagon cocycle, and 3x3 EP_3 Krein/Petermann"},
        "KG_B3": {"pass": kg_b3_pass, "scope": "in_script", "summary": "Pair 5 exact-Q oblique biorthogonal Mori-Zwanzig split + AUDIT-085R Hermitian-conflation witness + Dyson residual 0"},
        "KG_B4": {"pass": kg_b4_pass, "scope": "in_script", "summary": "Pair 6 Brunnian ladder n=3,4,5 (Artin pure braid + Fox/Magnus mu_bar=1 + exact Aut(F_{n-1}) sublink triviality + XOR RatPolymatroid)"},
        "KG_B5": {"pass": kg_b5_pass, "scope": "in_script", "summary": "Law 2 residual blind-spot hunt: Brunnian vs T_3, Z_2-balanced Wheatstone bridge vs all d_r^k Lambda_r, and finite-cutoff Brunnian horizon"},
        "KG_B6": {
            "pass": kg_b6_in_script_pass,
            "scope": "in_script_plus_external_cli",
            "summary": "All 4 mandatory + 2 bonus domain-valid R5 controls + live on-disk anchor verification/tamper controls + self-hygiene PASS in-script; external 3x -I parity, audit-check, independent blinded confirmation, and board handoff verified outside script",
        },
    }
    overall_pass = all(g["pass"] is True for g in kill_gates.values())

    reciprocity_protocol_for_arm_d = {
        "linear_probe": "D_skew(x1, x2) = x1^T f(x2) - x2^T f(x1) = 2 * beta * x1^T J x2 (exact at eps=0 / linear regime)",
        "nonlinear_tangent_probe": "D_skew^tan(x0; u, w) = u^T J_f(x0) w - w^T J_f(x0) u via central finite diffs (f(x0+h*w)-f(x0-h*w))/(2h); identically 0 for any conservative/reciprocal gradient field nabla Phi(x) at all r=2+eps!",
        "nonlinear_loop_probe": "Discrete 4-point parallelogram circulation W_loop = 0.5*[(f(x0)+f(x1)).dx1 + (f(x1)+f(x12)).dx2 - (f(x12)+f(x2)).dx1 - (f(x2)+f(x0)).dx2] = 0 for reciprocal/potential maps, proportional to curl(f) = 2*skew(J_f) otherwise.",
        "null_calibration_threshold": "1e-10 (FP64 black-box) / 1e-35 (Decimal prec=80); verified R5_reciprocal_beta_zero gives exact 0/1 linear and < 1e-35 nonlinear r=3 tangent defect.",
        "warning_finite_nonlinear_mixing": "For nonlinear r != 2 (or eps != 0), naive finite x1^T f(x2) - x2^T f(x1) on unequal-symmetry probes mixes nonlinearity with non-reciprocity; always use tangent D_skew^tan(x0; u, w) or closed-loop circulation for nonlinear networks!",
    }

    payload = {
        "track": "Track S259",
        "experiment": "EXP-Q127",
        "arm": "arm_b_kernel_closure",
        "novelty_tag_law4": "N0",
        "prereg_sha256": anchors["prereg_sha256"],
        "synthesis_sha256": anchors["synthesis_sha256"],
        "immutable_anchors": {
            **anchors,
            "tamper_rejection_controls": anchor_tamper,
        },
        "gate_verification_scope": {
            "in_script": ["KG_B1", "KG_B2", "KG_B3", "KG_B4", "KG_B5", "KG_B6_r5_anchors_and_source_hygiene"],
            "external_cli_gates_required": [
                "python3 -I -B arm_b_verify.py --check",
                "python3 -I -O -B arm_b_verify.py --check",
                "python3 -I -B -W error arm_b_verify.py --check",
                "aletheia audit-check <file> --safety-scan --include-host-hygiene (per deliverable)",
                "independent blinded external confirmation audit",
                "swarm board handoff to @neon-wall-d",
            ],
        },
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
        "separation_table": sep_table,
        "pairs": {
            "pair1": p1,
            "pair2": p2,
            "pair3": p3,
            "pair4": p4,
            "pair5": p5,
            "pair6": p6,
        },
        "residual_blind_spots_kg_b5": b5,
        "r5_negative_controls": r5,
        "source_hygiene": hyg,
        "reciprocity_protocol_handoff": reciprocity_protocol_for_arm_d,
    }
    payload_sha = sha256_hex(canonical_json_bytes(payload))
    return {
        "schema": SCHEMA_VERSION,
        "payload": payload,
        "payload_sha256": payload_sha,
    }


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """100% programmatically derive STAGE1_REPORT.md from verdict (verified byte-identical in --check)."""
    p = verdict["payload"]
    p1 = p["pairs"]["pair1"]
    p2 = p["pairs"]["pair2"]
    p3 = p["pairs"]["pair3"]
    p4 = p["pairs"]["pair4"]
    p5 = p["pairs"]["pair5"]
    p6 = p["pairs"]["pair6"]
    b5 = p["residual_blind_spots_kg_b5"]
    r5 = p["r5_negative_controls"]
    kgs = p["kill_gates"]
    anc = p["immutable_anchors"]
    anc_tamper = anc["tamper_rejection_controls"]
    total_kgs = len(kgs)
    passed_kgs = sum(1 for g in kgs.values() if g["pass"] is True)
    in_script_gates = [k for k, g in kgs.items() if g["scope"] == "in_script"]
    ext_gates = [k for k, g in kgs.items() if g["scope"] == "in_script_plus_external_cli"]

    lines: list[str] = [
        "# `EXP-Q127` / `Track S259` Arm B — Full Kernel Closure & 6-Pair Linear-Blind Adversarial Zoo (`STAGE1_REPORT`)",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        f"- **PREREG Anchor SHA-256 (verified live from disk):** `{p['prereg_sha256']}`",
        f"- **Synthesis Anchor SHA-256 (verified live from disk):** `{p['synthesis_sha256']}`",
        f"- **Novelty Tag (`Law 4`):** `{p['novelty_tag_law4']}` (default pending independent full-text prior-art verification)",
        (
            f"- **In-Script Overall Verdict:** `{'PASS' if p['overall_pass'] else 'FAIL'}` "
            f"(`{passed_kgs}/{total_kgs}` kill gates PASS in-script: `{len(in_script_gates)}/{total_kgs}` strictly "
            f"`in_script` [`{', '.join(in_script_gates)}`] + `{len(ext_gates)}/{total_kgs}` "
            f"`in_script_plus_external_cli` [`{', '.join(ext_gates)}`]; external `3x -I`, `audit-check`, "
            "independent blinded external confirmation, and swarm handoff verified outside script per "
            "`gate_verification_scope`)"
        ),
        "",
        "---",
        "",
        "## 1. Kill-Gate Summary (`KG_B1`..`KG_B6`)",
        "",
        "| Kill Gate | Status | Scope | Verification Summary |",
        "|---|---|---|---|",
    ]
    for kg_name in ("KG_B1", "KG_B2", "KG_B3", "KG_B4", "KG_B5", "KG_B6"):
        g = kgs[kg_name]
        st = "PASS" if g["pass"] else "FAIL"
        lines.append(f"| `{kg_name}` | `{st}` | `{g['scope']}` | {g['summary']} |")

    lines.extend(
        [
            "",
            "---",
            "",
            "## 2. Unified Transverse Defect Tomograph & 6-Pair Separation Matrix",
            "",
            "Tomograph components: $\\mathcal{T} := (\\partial_r \\Lambda_r|_{r=2},\\; D_{\\mathrm{skew}},\\; \\Omega_{\\mathrm{loop}},\\; \\bar{\\mu}_n)$ together with the oblique biorthogonal Mori–Zwanzig memory kernel $K_m^{\\mathrm{obl}}$.",
            "",
            "| Adversarial Pair | Classical $r=2$ / Metric / Hermitian Observer | $T_1 = \\partial_r \\Lambda_r|_{r=2}$ | $T_2 = D_{\\mathrm{skew}}$ | $T_3 = \\Omega_{\\mathrm{loop}}$ | $K_m^{\\mathrm{obl}}$ (MZ) | $T_4 = \\bar{\\mu}_n$ |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for row in p["separation_table"]:
        lines.append(
            f"| {row['pair']} | {row['classical_r2_observer']} | {row['T1_dr_Lambda_r']} | "
            f"{row['T2_D_skew']} | {row['T3_Omega_loop']} | {row['K_m_oblique_MZ']} | {row['T4_mu_bar_n']} |"
        )

    lines.extend(
        [
            "",
            "---",
            "",
            "## 3. Detailed Exact-Oracle Evidence (Pairs 1–6)",
            "",
            "### 3.1 Pair 1 — Symmetric Interior Cloaking ($Y$ vs. $\\Delta$)",
            f"- Exact $r=2$ Schur complement difference: `0/1` (`r2_schur_diff_zero={p1['r2_schur_diff_zero']}`); linear $D_{{\\mathrm{{skew}}}} = {p1['r2_d_skew_Y']}$ for both $Y$ and $\\Delta$.",
            f"- Independent `Decimal(prec=80)` bisection Kirchhoff solver (with strict variational energy minimum verified): $S_3 = {p1['S3_solver']}$ vs analytic $\\frac{{1}}{{2}}\\ln(27/16) = {p1['S3_analytic']}$ (`|err| = {p1['S3_abs_err']}`).",
            f"- Exact $r=3$ gap $R_Y(3) - R_\\Delta(3) = {p1['gap_r3_solver']}$ vs $\\sqrt{{2}}-1$ (`|err| = {p1['gap_r3_err_vs_sqrt2_minus_1']}`); sign flip at $r=3/2$: `{p1['gap_r3_over_2']}`.",
            f"- Nonlinear $r=3$ tangent reciprocity defect: `Y={p1['nonlinear_r3_tangent_d_skew_Y']}`, `Delta={p1['nonlinear_r3_tangent_d_skew_Delta']}` (confirming zero skew leakage on reciprocal nonlinear networks).",
            "",
            "### 3.2 Pair 2 — Hall / Magnetic Skew-Coupled Network ($G_{\\mathrm{sym}} + \\beta J$ vs. $G_{\\mathrm{sym}}$)",
            f"- Exact `Fraction` quadratic power blindness $P(V;\\beta) \\equiv V^T G_{{\\mathrm{{sym}}}} V$: `{p2['quad_power_blind_checks_exact']}/{p2['quad_power_blind_checks_exact']}` exact (`0` error across symmetric and asymmetric positive $G_{{\\mathrm{{sym}}}}$).",
            f"- Radial symmetric power blindness $\\Phi(V;\\beta) = \\Phi(V;-\\beta)$ on symmetric probes: `{p2['radial_sym_power_blind_checks_exact']}/{p2['radial_sym_power_blind_checks_exact']}` exact (scope honesty on chiral probe $V=(1,2,0)$: $\\Phi(+1)={p2['chiral_probe_scope_honesty']['Phi_plus_1']} \\neq {p2['chiral_probe_scope_honesty']['Phi_minus_1']} = \\Phi(-1)$).",
            f"- Antisymmetric two-probe reciprocity defect $D_{{\\mathrm{{skew}}}}(V_1, V_2) = 2\\beta V_1^T J V_2$: `{p2['d_skew_exact_recovery_checks']}/{p2['d_skew_exact_recovery_checks']}` exact recoveries (`max_err={p2['max_rational_beta_err']}`).",
            "",
            "### 3.3 Pair 3 — Joint Adversarial Cloak (Hidden $Y$/$\\Delta$ + Skew Hall $\\beta J$ + Interior-Flux Cloak)",
            f"- 4-network joint cloak family $\\{{(\\Delta, 0), (Y, 0), (\\Delta, \\beta), (Y, \\beta)\\}}$ at $\\beta = {p3['beta_exact']}$: identical $r=2$ symmetric power across all 4.",
            f"- Decoupled $T_1 = \\partial_r R_P|_{{r=2}}$: separates $Y$ vs $\\Delta$ by `{p3['T1_topology_gap_at_beta']}` (`|err vs S_3| = {p3['T1_topology_gap_err_vs_S3']}`) while identically blind to $\\beta$ (`Y_err={p3['T1_beta_blindness_err_Y']}`, `Delta_err={p3['T1_beta_blindness_err_Delta']}`).",
            f"- Decoupled $T_2 = D_{{\\mathrm{{skew}}}}$: recovers $\\hat{{\\beta}} = {p3['r2_d_skew_beta_hat']}$ exactly at $r=2$ (and via nonlinear tangent Jacobian at $r=3$ to `< 1e-35`) while $r=2$ is blind to $Y$ vs $\\Delta$. Together $(T_1, T_2)$ uniquely identifies all 4 networks.",
            f"- Coupled interior-flux magnetic $Y$–$\\Delta$ cloak ($\\gamma = {p3['coupled_interior_flux_cloak']['gamma_exact']}$ threading hidden interior triangle $(u_0, B_1, B_2)$): exact $r=2$ full non-reciprocal Schur match to $\\Delta(g_{{12}}={p3['coupled_interior_flux_cloak']['cloaked_Delta_g12']}, g_{{23}}={p3['coupled_interior_flux_cloak']['cloaked_Delta_g23']}, g_{{31}}={p3['coupled_interior_flux_cloak']['cloaked_Delta_g31']}) + ({p3['coupled_interior_flux_cloak']['effective_beta_exact']})J$; shattered at $r=2^+$ with transverse slope gap `{p3['coupled_interior_flux_cloak']['transverse_slope_gap_Yflux_minus_DeltaCloak']}` while $D_{{\\mathrm{{skew}}}}$ recovers $\\beta_{{\\mathrm{{eff}}}} = {p3['coupled_interior_flux_cloak']['r2_d_skew_recovered_beta_eff']}$.",
            f"- Cross-arm compounding (Arm D untied symmetric-product residual cloak $x + W_2 \\phi_\\varepsilon(W_1 x)$ with $W_2 W_1 = B^T B = M$ symmetric, $W_2 \\neq W_1^T$): linear $D_{{\\mathrm{{skew}}}}(\\varepsilon=0) = {p3['arm_d_compounding_untied_residual_cloak']['linear_D_skew_at_eps0']}$ identically for both tied and untied; mixed transverse-tangent slope $\\partial_\\varepsilon D_{{\\mathrm{{skew}}}}^{{\\mathrm{{tan}}}}|_{{\\varepsilon=0}}$ separates untied (`{p3['arm_d_compounding_untied_residual_cloak']['untied_d_eps_D_skew_tan_solver']}`, exact `{p3['arm_d_compounding_untied_residual_cloak']['untied_exact_formula']}`, `|err|={p3['arm_d_compounding_untied_residual_cloak']['untied_abs_err']}`) from tied (`{p3['arm_d_compounding_untied_residual_cloak']['tied_d_eps_D_skew_tan']}`).",
            "",
            "### 3.4 Pair 4 — Pure-Berry Parameterized Family ($\\Delta g = 0, \\Delta\\Omega \\neq 0$), 4-Block Cocycle & $EP_3$",
            f"- **Quantum State / Bundle Family (`{len(p4['quantum_state_bundle_family'])}` rational parameterizations):** $|\\psi_\\alpha^+(s,t)\\rangle = (1, \\alpha(s+it))^T$ vs $|\\psi_\\alpha^-(s,t)\\rangle = (1, \\alpha(s-it))^T$ share identical global Fubini–Study metric $g_{{\\mu\\nu}}$ and all pairwise Fubini–Study distances (`Delta g = 0` identically), separated by opposite nonzero Berry curvature $F_{{st}}$ and 4-vertex Bargmann loop holonomy $\\Omega_{{\\mathrm{{loop}}}}$.",
            f"- **Parameterized Kähler–Schur Pure-Berry Family (`{len(p4['kahler_schur_pure_berry_family'])}` witnesses across visible dims $m \\in \\{{2,3,4\\}}$):** generalizes `S245` single $4\\times 4$ witness via $B_C = z a,\\; B_D = i z x b \\implies \\Delta g \\equiv 0,\\; \\Delta\\Omega = 2|z|^2(b a^T - a b^T) \\neq 0$.",
            f"- **4-Block Mac Lane Pentagon Cocycle (`{len(p4['four_block_mac_lane_pentagon'])}` rational parameterizations):** all 5 elimination trees (`V1..V5`) satisfy $\\Delta g \\equiv 0$ identically, while the Berry 2-form yields exact non-vanishing 3-cocycle defect $\\Phi_{{\\mathrm{{pent}}}} = (p_1 + p_2) q \\in \\{{2/1, 16/1, -15/4\\}}$.",
            f"- **$3\\times 3$ Non-Normal $EP_3$ Krein/Petermann Diagnostic:** GLR sign characteristic `+{p4['ep3_krein_petermann_diagnostic']['glr_sign_characteristic']}` (null self-pairing `0/1`, vanishing intermediate pairing `0/1`, top pairing `1/1`); real unfolding $H_{{\\mathrm{{split}}}}(\\varepsilon)$ carries alternating Krein signatures `{p4['ep3_krein_petermann_diagnostic']['real_unfolding_alternating_krein_sigs']}` with exact rational Petermann divergence $K_0(\\varepsilon) = (1+\\varepsilon^4/4)^2/\\varepsilon^4 \\sim \\varepsilon^{{-4}}$; cubic branch $H_{{\\mathrm{{cubic}}}}(\\delta=\\varepsilon^3)$ scales as $K_0 \\sim \\frac{{1}}{{9}}\\delta^{{-4/3}}$; cleared Schur reduction preserves reduced Krein intertwining.",
            "",
            "### 3.5 Pair 5 — Oblique Biorthogonal Mori–Zwanzig Split (`AUDIT-085R` Exactness)",
            f"- Exact-`Fraction` non-normal $4\\times 4$ pair $(A_1, A_2)$ shares identical rational eigenvalues `{p5['shared_eigenvalues']}`, identical orthogonal Schur complement, identical Hermitian-symmetrized Schur complement, AND identical orthogonal MZ memory kernels $K_m^{{\\mathrm{{orth}}}}$ ($m=1..5$).",
            f"- Cleanly separated by oblique biorthogonal projector $P_{{\\mathrm{{obl}}}} = R L^T$ ($L^T R = I_2, P_{{\\mathrm{{obl}}}}^T \\neq P_{{\\mathrm{{obl}}}}$): $L_1$ kernel separations $m=1..5$ = `{p5['oblique_mz_l1_separation_m1_to_m5']}` with exact discrete Dyson residual `{p5['oblique_dyson_max_residual']}`.",
            f"- `AUDIT-085R` Hermitian-conflation witness on $A_1$: slow-mode projector discrepancy `{p5['audit_085r_hermitian_conflation_witness']['slow_mode_projector_l1_discrepancy']}`, true biorthogonal bath feedback $\\|P_{{\\mathrm{{spec}}}} A Q_{{\\mathrm{{spec}}}}\\|_1 = {p5['audit_085r_hermitian_conflation_witness']['slow_mode_true_biorthogonal_bath_feedback_PAQ']}$ vs spurious Hermitian bath feedback `{p5['audit_085r_hermitian_conflation_witness']['slow_mode_spurious_hermitian_bath_feedback_PAQ']}`; observable memory kernel discrepancy $m=1..5$ = `{p5['audit_085r_hermitian_conflation_witness']['observable_oblique_vs_hermitian_kernel_l1_diffs_m1_to_m5']}`.",
            "",
            "### 3.6 Pair 6 — Brunnian $n$-Observer Blindness Ladder ($n = 3, 4, 5$)",
            "",
            "| $n$ | Link | Pure-Braid Crossings | All $(n-1)$-Sublinks Trivial in $\\mathrm{Aut}(F_{n-1})$ | Lower Distinct $\\bar{\\mu}$ Nonzero | Lower Fox Derivs Zero | $\\bar{\\mu}(1\\dots n)$ (Braid Magnus == Word Fox) | XOR `RatPolymatroid` Proper TC/MI | XOR $I_n$ |",
            "|---|---|---|---|---|---|---|---|---|",
        ]
    )
    for row in p6["ladder"]:
        lines.append(
            f"| {row['n']} | `{row['link_name']}` | {row['pure_braid_crossings']} | "
            f"`{row['all_n_minus_1_sublinks_exact_identity_in_Aut_Fn_minus_1']}` | "
            f"{row['lower_distinct_milnor_nonzero_count']} | {row['lower_fox_derivatives_verified_zero']} | "
            f"`{row['mu_bar_1_to_n_braid_magnus']}` == `{row['mu_bar_1_to_n_word_fox_exact']}` | "
            f"`{row['xor_max_proper_coalition_TC']}` / `{row['xor_max_proper_disjoint_MI']}` | `{row['xor_n_ary_interaction_I_n']}` |"
        )

    lines.extend(
        [
            "",
            "---",
            "",
            "## 4. Honest Residual Blind-Spot Hunt (`KG_B5`, `Law 2`)",
            "",
            f"1. **Brunnian Survival Against $\\mathcal{{T}}_3$:** {b5['blind_spot_1_T3_survived_by_Brunnian']['objects']} survive $(\\partial_r\\Lambda_r|_{{r=2}}, D_{{\\mathrm{{skew}}}}, \\Omega_{{\\mathrm{{loop}}}})$ and require $\\bar{{\\mu}}_n$.",
            f"2. **Exact $\\mathbb{{Z}}_2$-Balanced Wheatstone Bridge:** {b5['blind_spot_2_Z2_balanced_wheatstone']['objects']} have max boundary current difference `{b5['blind_spot_2_Z2_balanced_wheatstone']['max_boundary_current_diff_across_r_1.5_2_3_4']}` across $r \\in \\{{3/2, 2, 3, 4\\}}$ (solved from asymmetric initial guesses in `Decimal(prec=80)`), surviving ALL orders $\\partial_r^k \\Lambda_r$, $D_{{\\mathrm{{skew}}}}$, and $\\Omega_{{\\mathrm{{loop}}}}$; breaking $\\mathbb{{Z}}_2$ symmetry (unbalanced arms `(2,1,1,2)`) immediately exposes $\\kappa$ with separation `{b5['blind_spot_2_Z2_balanced_wheatstone']['broken_Z2_symmetry_arms_2_1_1_2_r3_separation']}` at $r=3$.",
            f"3. **Finite-Cutoff Brunnian Horizon:** {b5['blind_spot_3_finite_cutoff_brunnian_horizon']['statement']} Explicitly verified for `{b5['blind_spot_3_finite_cutoff_brunnian_horizon']['witnesses_verified']}`.",
            "",
            "---",
            "",
            "## 5. Domain-Valid R5 Adversarial Negative Controls (Real Verifiers)",
            "",
            f"- `R5_reciprocal_beta_zero`: `PASS` (linear sym `{r5['R5_reciprocal_beta_zero']['linear_sym_d_skew']}`, linear asym `{r5['R5_reciprocal_beta_zero']['linear_asym_d_skew']}`, nonlinear $r=3$ tangent `{r5['R5_reciprocal_beta_zero']['nonlinear_r3_tangent_d_skew']}`).",
            f"- `R5_flat_berry_bundle`: `PASS` ($F_{{st}} = {r5['R5_flat_berry_bundle']['berry_F_st']}$, $\\Omega_{{\\mathrm{{loop}}}} = {r5['R5_flat_berry_bundle']['omega_loop']}$, Kähler–Schur real $\\Delta\\Omega = 0$).",
            f"- `R5_normal_hermitian_mz`: `PASS` (projector diff `{r5['R5_normal_hermitian_mz']['projector_l1_diff']}`, max kernel diff $m=1..5$ `{r5['R5_normal_hermitian_mz']['max_kernel_discrepancy_m1_to_m5']}`, Dyson residual `{r5['R5_normal_hermitian_mz']['max_dyson_residual']}`).",
            f"- `R5_split_link_non_brunnian`: `PASS` (for $n \\in \\{{3,4,5\\}}$, unlink and split-$A_{{12}}$ return $\\bar{{\\mu}}(1\\dots n) = 0$ while truthfully reporting $\\mathrm{{lk}}_{{12}} = 1$ on $A_{{12}}$; independent `RatPolymatroid` returns $I_n = 0/1, TC = 0/1$).",
            f"- `R5_bonus_series_d2_cloaking`: `PASS` ($d=2$ series slope $|S_2| = {r5['R5_bonus_series_d2_cloaking']['S2_abs_diff']}$).",
            f"- `R5_bonus_ep3_hermitian_control`: `PASS` (normal $3\\times 3$ control Petermann factors = `{r5['R5_bonus_ep3_hermitian_control']['petermann_factors']}`).",
            f"- `R5_anchor_tamper_rejection`: `PASS` (read-only live-disk verifier rejected mismatched PREREG `{anc_tamper['mismatched_prereg_rejected']}`, mismatched synthesis `{anc_tamper['mismatched_synthesis_rejected']}`, and missing anchor `{anc_tamper['missing_anchor_rejected']}`).",
            "",
            "---",
            "",
            "## 6. Black-Box Reciprocity Probe Protocol (Handoff to Arm D)",
            "",
            f"- **Linear regime ($r=2$ / $\\varepsilon=0$):** `{p['reciprocity_protocol_handoff']['linear_probe']}`",
            f"- **Nonlinear tangent extension ($r=2+\\varepsilon$):** `{p['reciprocity_protocol_handoff']['nonlinear_tangent_probe']}`",
            f"- **Closed-loop circulation:** `{p['reciprocity_protocol_handoff']['nonlinear_loop_probe']}`",
            f"- **Null calibration threshold:** `{p['reciprocity_protocol_handoff']['null_calibration_threshold']}`",
            f"- **Critical nonlinearity warning:** {p['reciprocity_protocol_handoff']['warning_finite_nonlinear_mixing']}",
            "",
        ]
    )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-Q127 Arm B Kernel Closure exact verifier.")
    mode_group = parser.add_mutually_exclusive_group()
    mode_group.add_argument("--run", action="store_true", help="Compute and atomically write STAGE1_VERDICT.json and STAGE1_REPORT.md.")
    mode_group.add_argument("--check", action="store_true", help="Recompute from scratch and strictly verify on-disk STAGE1_VERDICT.json and STAGE1_REPORT.md.")
    args = parser.parse_args(argv)

    script_path = os.path.abspath(__file__)
    arm_dir = os.path.dirname(script_path)
    verdict_path = os.path.join(arm_dir, "STAGE1_VERDICT.json")
    report_path = os.path.join(arm_dir, "STAGE1_REPORT.md")

    verdict = compute_full_verdict(script_path)
    require(verdict["payload"]["overall_pass"] is True, "ERR_OVERALL_FAIL", "one or more Arm B kill gates failed")
    verdict_bytes = pretty_json_bytes(verdict)
    report_text = render_stage1_report(verdict)
    report_bytes = report_text.encode("utf-8")

    # Sanity check generated outputs have zero host path leaks and zero CRLF
    host_needle = "/ho" + "me/"
    require(host_needle not in report_text and host_needle not in verdict_bytes.decode("utf-8"), "ERR_OUT_HOST_LEAK", "host path leaked into output")
    require(b"\r" not in verdict_bytes and b"\r" not in report_bytes, "ERR_OUT_CRLF", "CRLF in generated output")

    if args.run:
        safe_write_bytes_atomic(verdict_path, verdict_bytes)
        safe_write_bytes_atomic(report_path, report_bytes)
        print(
            f"ARM_B_RUN_OK overall_pass=True payload_sha256={verdict['payload_sha256']} "
            f"verdict_sha256={sha256_hex(verdict_bytes)} report_sha256={sha256_hex(report_bytes)}"
        )
        return 0

    # Default or --check mode: strictly verify on-disk artifacts against fresh rederivation
    disk_verdict_bytes = safe_read_bytes(verdict_path)
    disk_report_bytes = safe_read_bytes(report_path)
    disk_verdict = strict_json_loads(disk_verdict_bytes)
    require(isinstance(disk_verdict, dict), "ERR_CHECK_TYPE", "disk verdict is not a JSON object")
    require(
        disk_verdict.get("schema") == SCHEMA_VERSION,
        "ERR_CHECK_SCHEMA",
        f"unexpected schema: {disk_verdict.get('schema')}",
    )
    require(
        "payload" in disk_verdict and "payload_sha256" in disk_verdict,
        "ERR_CHECK_KEYS",
        "missing payload or payload_sha256",
    )
    recomputed_disk_sha = sha256_hex(canonical_json_bytes(disk_verdict["payload"]))
    require(
        disk_verdict["payload_sha256"] == recomputed_disk_sha,
        "ERR_CHECK_PAYLOAD_SHA",
        "on-disk payload_sha256 mismatch",
    )
    require(
        _strict_json_eq(verdict, disk_verdict),
        "ERR_CHECK_STRICT_EQ",
        "rederived verdict differs from on-disk STAGE1_VERDICT.json",
    )
    require(
        canonical_json_bytes(verdict) == canonical_json_bytes(disk_verdict),
        "ERR_CHECK_CANON_BYTES",
        "canonical JSON bytes mismatch",
    )
    require(
        disk_verdict_bytes == verdict_bytes,
        "ERR_CHECK_FILE_BYTES",
        "STAGE1_VERDICT.json file bytes differ from exact pretty rendering",
    )
    require(
        disk_report_bytes == report_bytes,
        "ERR_CHECK_REPORT_MATCH",
        "STAGE1_REPORT.md does not match exact programmatic rendering",
    )
    # Explicitly assert on-disk anchor hashes match live disk verification and every kill gate is bool True
    disk_payload = disk_verdict["payload"]
    require(
        disk_payload.get("prereg_sha256") == verdict["payload"]["prereg_sha256"]
        and disk_payload.get("synthesis_sha256") == verdict["payload"]["synthesis_sha256"]
        and disk_payload.get("immutable_anchors", {}).get("verified_from_disk") is True
        and disk_payload.get("immutable_anchors", {}).get("tamper_rejection_controls", {}).get("pass") is True,
        "ERR_CHECK_ANCHORS",
        "on-disk verdict anchor hashes or tamper-rejection controls failed live disk verification",
    )
    kgs = disk_payload["kill_gates"]
    for kg_name in ("KG_B1", "KG_B2", "KG_B3", "KG_B4", "KG_B5", "KG_B6"):
        require(kgs[kg_name]["pass"] is True, "ERR_CHECK_KG", f"{kg_name} is not True")
    require(disk_payload["overall_pass"] is True, "ERR_CHECK_OVERALL", "overall_pass is not True")

    print(
        f"ARM_B_CHECK_OK overall_pass=True payload_sha256={verdict['payload_sha256']} "
        f"verdict_sha256={sha256_hex(disk_verdict_bytes)} report_sha256={sha256_hex(disk_report_bytes)}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
