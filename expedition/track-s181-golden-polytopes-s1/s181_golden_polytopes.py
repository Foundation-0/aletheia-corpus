#!/usr/bin/env python3
"""Track S181 (`EXP-Q75a/b/c`) — Higher-Dimensional Lifts of phi & Golden Polytopes Stage-1 Probe.

Sub-experiments (locked in PREREG_W22_GOLDEN_POLYTOPES.json):
  - EXP-Q75a (exact, 0 floats): Exact Q(sqrt(5)) ((a + b*sqrt(5))/c) construction of all 120
    unit icosians (2I, 600-cell), 120 x 120 quaternion group closure, subgroup tower
    Q_8 < 2T (D_4) < 2I (H_4) and 3D H_3 icosahedral SO(3) quotient, exact spherical
    t-design moments through t=12 (2I=11-design, D_4=5-design, B_4=3-design, E_8=7-design),
    exact Moody-Patera / Elser-Sloane bijection 2I U phi*2I <-> 240 E_8 roots (det G8 = 1),
    plastic-ratio minimal polynomials phi_d^(d+1) - phi_d - 1 = 0, and SOP-16 Girih vs
    incentre-lattices note.
  - EXP-Q75b (sampled, CPU-only read-only weights): Matched-bit-rate quantization MSE &
    residual-needle suppression (s179-prep 22 spikes + 12 isotropic controls in Qwen2.5-1.5B,
    plus all 54 linear matrices in HoloSphere-V4 15M) across B_4, D_4, H_4 600-cell (2I),
    E_8 Icosian/Lattice, and SiliQuant A_16-BlockH4 + Track S174 silicon decode-cost audit.
  - EXP-Q75c (sampled + exact moments): Spherical-design 2I/D_4/E_8 and plastic-ratio phi_d
    ES perturbation variance on anisotropic quadratic, quartic, and deg-6/softmax curvature
    across P in {8, 12, 24, 60} matching Track S175d LoRA-ES.

Governance:
  - Strictly CPU-only (CUDA_VISIBLE_DEVICES=""), <= 10 min, 0 bare asserts, WEIGHTS=0 in
    expedition/, 0 personal home-path literals, deterministic 3x -I parity.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import random
import stat
import sys
import time
from typing import Any, Sequence

try:
    import numpy as np
    import torch
    from safetensors import safe_open

    _HAS_TORCH = True
except ModuleNotFoundError:
    np = None  # type: ignore[assignment]
    torch = None  # type: ignore[assignment]
    safe_open = None  # type: ignore[assignment]
    _HAS_TORCH = False

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
SCHEMA_VERDICT = "aletheia.s181.stage1_verdict.v1"
SCHEMA_SELFTEST = "aletheia.s181.selftest.v1"
TRACK_ID = "TRACK-S181"
PREREG_FILENAME = "PREREG_W22_GOLDEN_POLYTOPES.json"
MAX_FILE_BYTES = 16 * 1024 * 1024
SEED_MAIN = 20261127
LUT_VIABILITY_CAP_BYTES = 4096


class S181Error(ValueError):
    """Fail-closed typed error for Track S181 (never stripped by python3 -O)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S181Error(code, message)


def require_strict_int(val: Any, label: str, *, min_value: int | None = None, max_value: int | None = None) -> int:
    if type(val) is not int:
        raise S181Error("STRICT_INT_REQUIRED", f"{label}: expected int, got {type(val).__name__}")
    if min_value is not None and val < min_value:
        raise S181Error("INT_OUT_OF_RANGE", f"{label}: {val} < {min_value}")
    if max_value is not None and val > max_value:
        raise S181Error("INT_OUT_OF_RANGE", f"{label}: {val} > {max_value}")
    return val


def require_fraction(raw: Any, label: str, *, positive: bool = False, non_negative: bool = False) -> Fraction:
    t = type(raw)
    if t is bool:
        raise S181Error("BOOL_FORBIDDEN", f"{label}: bool forbidden")
    if t is float:
        raise S181Error("FLOAT_FORBIDDEN", f"{label}: float forbidden")
    if t is int:
        q = Fraction(raw, 1)
    elif t is Fraction:
        q = raw
    elif t is str:
        if not raw or "." in raw or "e" in raw or "E" in raw or " " in raw:
            raise S181Error("BAD_FRACTION_STR", f"{label}: invalid rational string {raw!r}")
        parts = raw.split("/")
        if len(parts) not in (1, 2):
            raise S181Error("BAD_FRACTION_STR", f"{label}: invalid rational format {raw!r}")
        try:
            num = int(parts[0])
            den = int(parts[1]) if len(parts) == 2 else 1
        except ValueError as exc:
            raise S181Error("BAD_FRACTION_STR", f"{label}: non-integer token in {raw!r}") from exc
        if den <= 0:
            raise S181Error("BAD_FRACTION_DEN", f"{label}: denominator must be > 0")
        q = Fraction(num, den)
    else:
        raise S181Error("BAD_FRACTION_TYPE", f"{label}: unsupported type {t.__name__}")
    if positive and q <= 0:
        raise S181Error("FRACTION_NOT_POSITIVE", f"{label}: must be > 0")
    if non_negative and q < 0:
        raise S181Error("FRACTION_NEGATIVE", f"{label}: must be >= 0")
    return q


def format_q(q: Fraction) -> str:
    if q.denominator == 1:
        return f"{q.numerator}/1"
    return f"{q.numerator}/{q.denominator}"


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def parse_json_bytes_strict(raw: bytes, label: str, *, forbid_floats: bool = False) -> Any:
    _require(len(raw) > 0, "EMPTY_JSON", f"{label}: empty JSON")
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise S181Error("BAD_UTF8", f"{label}: {exc}") from exc

    def _reject_const(tok: str) -> Any:
        raise S181Error("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    def _reject_float(tok: str) -> Any:
        raise S181Error("JSON_FLOAT_FORBIDDEN", f"{label}: float literal {tok!r} forbidden")

    kwargs: dict[str, Any] = {"parse_constant": _reject_const, "object_pairs_hook": _no_dup}
    if forbid_floats:
        kwargs["parse_float"] = _reject_float
    try:
        return json.loads(text, **kwargs)
    except S181Error:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S181Error("JSON_SYNTAX", f"{label}: {exc}") from exc


def read_regular_bytes_nofollow(path_obj: Path, *, max_bytes: int = MAX_FILE_BYTES) -> bytes:
    for anc in path_obj.absolute().parents:
        if anc.is_symlink():
            raise S181Error("SYMLINK_ANCESTOR", f"symlink ancestor forbidden: {anc.name}")
    try:
        lst = os.lstat(path_obj)
    except OSError as exc:
        raise S181Error("UNREADABLE_FILE", f"{path_obj.name}: {exc}") from exc
    if stat.S_ISLNK(lst.st_mode):
        raise S181Error("SYMLINK_FORBIDDEN", f"symlink forbidden: {path_obj.name}")
    if not stat.S_ISREG(lst.st_mode):
        raise S181Error("NON_REGULAR_FILE", f"not a regular file: {path_obj.name}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path_obj), flags)
    try:
        fst = os.fstat(fd)
        _require(stat.S_ISREG(fst.st_mode), "NON_REGULAR_FILE", f"not regular after open: {path_obj.name}")
        _require(fst.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path_obj.name}: {fst.st_size} > {max_bytes}")
        chunks: list[bytes] = []
        tot = 0
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            tot += len(blk)
            _require(tot <= max_bytes, "FILE_TOO_LARGE", f"{path_obj.name}: exceeded {max_bytes} B")
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def atomic_write_bytes(path_obj: Path, payload: bytes) -> None:
    path_obj.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path_obj.parent / f".tmp_{path_obj.name}_{os.getpid()}"
    fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0), 0o644)
    try:
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(fd, view[written:])
            _require(n > 0, "SHORT_WRITE", "zero-byte write")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(str(tmp_path), str(path_obj))
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_path.exists():
            tmp_path.unlink()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# =============================================================================
# EXP-Q75a — Exact Q(sqrt(5)) = {(a + b*sqrt(5)) / c} Zero-Float Engine
# =============================================================================


class QSqrt5:
    """Exact element (a + b*sqrt(5)) / c with a, b, c in Z, c > 0, gcd(|a|,|b|,c) == 1."""

    __slots__ = ("a", "b", "c")

    def __init__(self, a: int, b: int = 0, c: int = 1) -> None:
        if type(a) is not int or type(b) is not int or type(c) is not int:
            raise S181Error("QSQRT5_TYPE", "QSqrt5 requires strict int coefficients")
        if c == 0:
            raise S181Error("QSQRT5_ZERO_DIV", "QSqrt5 denominator cannot be 0")
        if c < 0:
            a, b, c = -a, -b, -c
        g = math.gcd(math.gcd(abs(a), abs(b)), c)
        self.a = a // g
        self.b = b // g
        self.c = c // g

    def __add__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(self.a * other.c + other.a * self.c, self.b * other.c + other.b * self.c, self.c * other.c)

    def __sub__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(self.a * other.c - other.a * self.c, self.b * other.c - other.b * self.c, self.c * other.c)

    def __neg__(self) -> QSqrt5:
        return QSqrt5(-self.a, -self.b, self.c)

    def __mul__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
            self.c * other.c,
        )

    def galois_conj(self) -> QSqrt5:
        """Conjugate sqrt(5) -> -sqrt(5)."""
        return QSqrt5(self.a, -self.b, self.c)

    def inv(self) -> QSqrt5:
        norm_num = self.a * self.a - 5 * self.b * self.b
        if norm_num == 0:
            raise S181Error("QSQRT5_ZERO_INV", "cannot invert 0 in Q(sqrt(5))")
        return QSqrt5(self.a * self.c, -self.b * self.c, norm_num)

    def __truediv__(self, other: QSqrt5) -> QSqrt5:
        return self * other.inv()

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def is_rational(self) -> bool:
        return self.b == 0

    def to_fraction(self) -> Fraction:
        _require(self.b == 0, "NON_RATIONAL_SQRT5", f"cannot convert {self!r} with sqrt(5) part to Fraction")
        return Fraction(self.a, self.c)

    def to_phi_basis_fractions(self) -> tuple[Fraction, Fraction]:
        """Express (a + b*sqrt(5))/c as alpha + beta * phi where phi = (1 + sqrt(5))/2."""
        beta = Fraction(2 * self.b, self.c)
        alpha = Fraction(self.a - self.b, self.c)
        return alpha, beta

    def __eq__(self, other: object) -> bool:
        if type(other) is not QSqrt5:
            return False
        return self.a == other.a and self.b == other.b and self.c == other.c

    def __hash__(self) -> int:
        return hash((self.a, self.b, self.c))

    def __repr__(self) -> str:
        return f"({self.a}+{self.b}*sqrt5)/{self.c}"

    def to_canonical_tuple(self) -> tuple[int, int, int]:
        return (self.a, self.b, self.c)


ZS0 = QSqrt5(0, 0, 1)
ZS1 = QSqrt5(1, 0, 1)
ZSHALF = QSqrt5(1, 0, 2)
ZPHI = QSqrt5(1, 1, 2)         # phi = (1 + sqrt(5))/2
ZPHI_INV = QSqrt5(-1, 1, 2)    # 1/phi = phi - 1 = (-1 + sqrt(5))/2
ZPHI_HALF = QSqrt5(1, 1, 4)    # phi/2 = (1 + sqrt(5))/4
ZPHI_INV_HALF = QSqrt5(-1, 1, 4)  # 1/(2*phi) = (-1 + sqrt(5))/4


def q4_mul(u: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5], v: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]:
    u0, u1, u2, u3 = u
    v0, v1, v2, v3 = v
    return (
        u0 * v0 - u1 * v1 - u2 * v2 - u3 * v3,
        u0 * v1 + u1 * v0 + u2 * v3 - u3 * v2,
        u0 * v2 - u1 * v3 + u2 * v0 + u3 * v1,
        u0 * v3 + u1 * v2 - u2 * v1 + u3 * v0,
    )


def q4_conj(u: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]:
    return (u[0], -u[1], -u[2], -u[3])


def q4_norm_sq(u: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> QSqrt5:
    return u[0] * u[0] + u[1] * u[1] + u[2] * u[2] + u[3] * u[3]


def _build_exact_polytopes_qsqrt5() -> dict[str, list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]]]:
    """Construct exact Q(sqrt(5)) unit vertices of Q_8, B_4 hypercube, D_4 (2T), and H_4 600-cell (2I)."""
    q8_set: set[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = set()
    for idx in range(4):
        for s in (-1, 1):
            vec = [ZS0, ZS0, ZS0, ZS0]
            vec[idx] = QSqrt5(s, 0, 1)
            q8_set.add((vec[0], vec[1], vec[2], vec[3]))

    b4_cube_set: set[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = set()
    for signs in product((-1, 1), repeat=4):
        b4_cube_set.add(tuple(QSqrt5(s, 0, 2) for s in signs))  # type: ignore[arg-type]

    d4_set = q8_set | b4_cube_set

    even_perms = [
        p
        for p in permutations(range(4))
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    ]
    h4_600_set = set(d4_set)
    for p in even_perms:
        for s1, s2, s3 in product((-1, 1), repeat=3):
            base = (
                ZS0,
                QSqrt5(s1, 0, 2),
                QSqrt5(s2, s2, 4),
                QSqrt5(-s3, s3, 4),
            )
            h4_600_set.add((base[p[0]], base[p[1]], base[p[2]], base[p[3]]))

    def _key(q: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> tuple[tuple[int, int, int], ...]:
        return tuple(c.to_canonical_tuple() for c in q)

    return {
        "Q8_cross_polytope": sorted(q8_set, key=_key),
        "B4_hypercube": sorted(b4_cube_set, key=_key),
        "D4_24cell_2T": sorted(d4_set, key=_key),
        "H4_600cell_2I": sorted(h4_600_set, key=_key),
    }


def bareiss_det_exact_q(matrix: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact fraction-free Bareiss determinant over Q."""
    n = len(matrix)
    _require(n > 0 and all(len(r) == n for r in matrix), "BAD_SQ_MAT", "matrix must be square and non-empty")
    int_rows: list[list[int]] = []
    denom_prod = 1
    for row in matrix:
        rlcm = 1
        for e in row:
            rlcm = math.lcm(rlcm, e.denominator)
        denom_prod *= rlcm
        int_rows.append([e.numerator * (rlcm // e.denominator) for e in row])
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv_row = -1
        for i in range(k, n):
            if int_rows[i][k] != 0:
                piv_row = i
                break
        if piv_row == -1:
            return Fraction(0, 1)
        if piv_row != k:
            int_rows[k], int_rows[piv_row] = int_rows[piv_row], int_rows[k]
            sign = -sign
        piv = int_rows[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                int_rows[i][j] = (int_rows[i][j] * piv - int_rows[i][k] * int_rows[k][j]) // prev_piv
        prev_piv = piv
    return Fraction(sign * int_rows[n - 1][n - 1], denom_prod)


def invert_matrix_exact_q(matrix: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact Gauss-Jordan matrix inversion over Q."""
    n = len(matrix)
    _require(n > 0 and all(len(r) == n for r in matrix), "BAD_INV_MAT", "square matrix required")
    aug = [list(matrix[i]) + [Fraction(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        _require(piv != -1, "SINGULAR_Q_MATRIX", "singular rational matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        aug[col] = [x / div for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def _sphere_monomial_integral_q(dim: int, exps: Sequence[int]) -> Fraction:
    """Exact uniform Haar probability integral of prod_i x_i^{exps[i]} over S^{dim-1}."""
    if any((e & 1) == 1 for e in exps):
        return Fraction(0, 1)
    ks = [e // 2 for e in exps]
    m = sum(ks)
    # Using Gamma(d/2)/Gamma(d/2+m) * prod_i (2k_i - 1)!! / 2^{k_i}
    num = 1
    for k in ks:
        for j in range(1, 2 * k, 2):
            num *= j
    # Gamma(d/2 + m) / Gamma(d/2) = prod_{j=0}^{m-1} (d/2 + j) = (prod (d + 2j)) / 2^m
    # Also divide by 2^m from prod 2^{-k_i}, so denominator factor is prod_{j=0}^{m-1} (d + 2j)
    den = 1
    for j in range(m):
        den *= (dim + 2 * j)
    return Fraction(num, den)


def _gen_exponents(dim: int, degree: int) -> list[tuple[int, ...]]:
    """Generate all non-negative integer tuples of length `dim` summing to `degree`."""
    if dim == 1:
        return [(degree,)]
    out: list[tuple[int, ...]] = []
    for first in range(degree + 1):
        for rest in _gen_exponents(dim - 1, degree - first):
            out.append((first, *rest))
    return out


def verify_s3_spherical_design_exact(
    name: str,
    vertices: Sequence[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]],
    max_degree: int = 12,
) -> dict[str, Any]:
    """Exact zero-float verification of spherical t-design strength on S^3 over Z[sqrt(5)]."""
    n_pts = len(vertices)
    _require(n_pts >= 1, "EMPTY_DESIGN", f"{name}: empty vertex set")
    # Every vertex coordinate in Q_8, B_4, D_4, 2I is in (1/4) Z[sqrt(5)] -> scale by 4 to pure Z[sqrt(5)]
    scaled_pts: list[list[tuple[int, int]]] = []
    for v in vertices:
        row: list[tuple[int, int]] = []
        for c in v:
            _require(4 % c.c == 0, "BAD_SCALE_DEN", f"{name}: denom {c.c} does not divide 4")
            mult = 4 // c.c
            row.append((c.a * mult, c.b * mult))
        scaled_pts.append(row)

    # Precompute powers (x_i)^d in Z[sqrt(5)] for d = 0..max_degree
    pows: list[list[list[tuple[int, int]]]] = []
    for pt in scaled_pts:
        pt_pows: list[list[tuple[int, int]]] = []
        for ca, cb in pt:
            cp = [(1, 0)]
            for _ in range(max_degree):
                pa, pb = cp[-1]
                cp.append((pa * ca + 5 * pb * cb, pa * cb + pb * ca))
            pt_pows.append(cp)
        pows.append(pt_pows)

    degree_results: dict[str, Any] = {}
    max_exact_t = 0
    broken = False
    first_fail_t: int | None = None
    first_fail_witness: dict[str, Any] | None = None

    for deg in range(1, max_degree + 1):
        scale_den = n_pts * (1 << (2 * deg))
        exps_list = _gen_exponents(4, deg)
        n_mon = len(exps_list)
        max_abs_diff_q = Fraction(0, 1)
        sqrt5_cancelled = True
        fail_exps: tuple[int, ...] | None = None
        fail_avg_str: str | None = None
        fail_exact_q: Fraction | None = None

        for exps in exps_list:
            e0, e1, e2, e3 = exps
            sum_a = 0
            sum_b = 0
            for pt_p in pows:
                a0, b0 = pt_p[0][e0]
                a1, b1 = pt_p[1][e1]
                a2, b2 = pt_p[2][e2]
                a3, b3 = pt_p[3][e3]
                # Multiply (a0+b0*s5)*(a1+b1*s5) and (a2+b2*s5)*(a3+b3*s5)
                p01a = a0 * a1 + 5 * b0 * b1
                p01b = a0 * b1 + b0 * a1
                p23a = a2 * a3 + 5 * b2 * b3
                p23b = a2 * b3 + b2 * a3
                sum_a += p01a * p23a + 5 * p01b * p23b
                sum_b += p01a * p23b + p01b * p23a
            if sum_b != 0:
                sqrt5_cancelled = False
                if fail_exps is None:
                    fail_exps = exps
                    fail_avg_str = f"({sum_a}+{sum_b}*sqrt5)/{scale_den}"
                    fail_exact_q = _sphere_monomial_integral_q(4, exps)
                continue
            avg_q = Fraction(sum_a, scale_den)
            tgt_q = _sphere_monomial_integral_q(4, exps)
            diff_q = abs(avg_q - tgt_q)
            if diff_q > max_abs_diff_q:
                max_abs_diff_q = diff_q
            if diff_q != 0 and fail_exps is None:
                fail_exps = exps
                fail_avg_str = format_q(avg_q)
                fail_exact_q = tgt_q

        exact_deg = sqrt5_cancelled and (max_abs_diff_q == 0)
        if not broken and exact_deg:
            max_exact_t = deg
        elif not exact_deg:
            broken = True
            if first_fail_t is None:
                first_fail_t = deg
                first_fail_witness = {
                    "degree": deg,
                    "exponents": list(fail_exps) if fail_exps is not None else [],
                    "design_moment": fail_avg_str,
                    "sphere_integral_q": format_q(fail_exact_q) if fail_exact_q is not None else "0/1",
                }
        degree_results[str(deg)] = {
            "n_monomials": n_mon,
            "sqrt5_terms_cancelled": sqrt5_cancelled,
            "exact_match": exact_deg,
            "max_abs_rational_diff_q": format_q(max_abs_diff_q) if sqrt5_cancelled else "NONZERO_SQRT5",
        }

    return {
        "name": name,
        "n_vertices": n_pts,
        "exact_design_strength_t": max_exact_t,
        "first_failing_degree": first_fail_t,
        "first_failing_witness": first_fail_witness,
        "by_degree": degree_results,
    }


def _build_canonical_e8_roots_q() -> list[tuple[Fraction, ...]]:
    """Construct all 240 canonical E_8 roots = D_8 U (D_8 + (1/2)^8) in exact Fraction."""
    roots: list[tuple[Fraction, ...]] = []
    half = Fraction(1, 2)
    # 112 integer roots: (+-1, +-1, 0^6)
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [Fraction(0, 1)] * 8
                    v[i] = Fraction(si, 1)
                    v[j] = Fraction(sj, 1)
                    roots.append(tuple(v))
    # 128 half-integer roots: (+-1/2)^8 with even number of minus signs
    for mask in range(256):
        if mask.bit_count() % 2 == 0:
            roots.append(tuple(-half if ((mask >> b) & 1) else half for b in range(8)))
    return sorted(roots)


def verify_e8_spherical_7design_exact(e8_roots: Sequence[tuple[Fraction, ...]], max_degree: int = 8) -> dict[str, Any]:
    """Exact zero-float verification that normalized E_8 (240 roots / sqrt(2)) is a spherical 7-design on S^7."""
    # Scale (1/sqrt(2)) * r by 2*sqrt(2) -> pure integers in {-2,-1,0,1,2}^8
    scaled_int = [[int(c * 2) for c in r] for r in e8_roots]
    n_pts = len(scaled_int)
    pows = [[[pow(coord, d) for d in range(max_degree + 1)] for coord in pt] for pt in scaled_int]

    max_exact_t = 0
    broken = False
    first_fail: dict[str, Any] | None = None
    by_deg: dict[str, Any] = {}

    for deg in range(1, max_degree + 1):
        exps_list = _gen_exponents(8, deg)
        if (deg & 1) == 1:
            # Check odd degrees directly via antipodal cancellation
            all_zero = True
            for exps in exps_list:
                s = 0
                for pt_p in pows:
                    prod_val = 1
                    for idx, e in enumerate(exps):
                        if e:
                            prod_val *= pt_p[idx][e]
                    s += prod_val
                if s != 0:
                    all_zero = False
                    break
            if not broken and all_zero:
                max_exact_t = deg
            by_deg[str(deg)] = {"n_monomials": len(exps_list), "exact_match": all_zero}
        else:
            m = deg // 2
            scale_den = n_pts * (8 ** m)
            max_diff = Fraction(0, 1)
            fail_w: dict[str, Any] | None = None
            for exps in exps_list:
                s = 0
                for pt_p in pows:
                    prod_val = 1
                    for idx, e in enumerate(exps):
                        if e:
                            prod_val *= pt_p[idx][e]
                    s += prod_val
                avg_q = Fraction(s, scale_den)
                tgt_q = _sphere_monomial_integral_q(8, exps)
                d_q = abs(avg_q - tgt_q)
                if d_q > max_diff:
                    max_diff = d_q
                if d_q != 0 and fail_w is None:
                    fail_w = {
                        "degree": deg,
                        "exponents": list(exps),
                        "design_moment_q": format_q(avg_q),
                        "sphere_integral_q": format_q(tgt_q),
                    }
            exact_deg = max_diff == 0
            if not broken and exact_deg:
                max_exact_t = deg
            elif not exact_deg:
                broken = True
                if first_fail is None:
                    first_fail = fail_w
            by_deg[str(deg)] = {
                "n_monomials": len(exps_list),
                "exact_match": exact_deg,
                "max_abs_diff_q": format_q(max_diff),
            }

    return {
        "n_vertices": n_pts,
        "exact_design_strength_t": max_exact_t,
        "first_failing_witness": first_fail,
        "by_degree": by_deg,
    }


def _match_dynkin_bourbaki_order(
    simple_roots: Sequence[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]],
    dot_fn: Any,
) -> list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]]:
    """Order 8 E_8 simple roots to match Bourbaki Gram matrix (beta_1..beta_8)."""
    n = len(simple_roots)
    _require(n == 8, "BAD_SIMPLE_COUNT", f"expected 8 simple roots, got {n}")
    adj: list[list[int]] = [[] for _ in range(8)]
    for i in range(8):
        for j in range(8):
            if i != j:
                ip = dot_fn(simple_roots[i], simple_roots[j])
                if ip == Fraction(-1, 1):
                    adj[i].append(j)
    deg3 = [i for i in range(8) if len(adj[i]) == 3]
    _require(len(deg3) == 1, "BAD_E8_DYNKIN", "expected unique degree-3 branch vertex")
    v4 = deg3[0]

    chains: list[list[int]] = []
    for nb in adj[v4]:
        ch = [nb]
        prev = v4
        cur = nb
        while True:
            nxts = [x for x in adj[cur] if x != prev]
            if not nxts:
                break
            _require(len(nxts) == 1, "BAD_E8_BRANCH", "non-linear branch in E_8 tree")
            prev = cur
            cur = nxts[0]
            ch.append(cur)
        chains.append(ch)
    chains.sort(key=len)
    _require([len(c) for c in chains] == [1, 2, 4], "BAD_E8_BRANCH_LENS", f"got {[len(c) for c in chains]}")
    v2 = chains[0][0]
    v3, v1 = chains[1][0], chains[1][1]
    v5, v6, v7, v8 = chains[2][0], chains[2][1], chains[2][2], chains[2][3]
    return [simple_roots[idx] for idx in (v1, v2, v3, v4, v5, v6, v7, v8)]


def _verify_plastic_ratio_polynomials_exact() -> dict[str, Any]:
    """Verify exact integer companion matrices & polynomial invariants for phi_d^{d+1} = phi_d + 1."""
    out: dict[str, Any] = {}
    for d in (1, 2, 3, 4, 7, 8):
        deg = d + 1
        # Companion matrix for x^{d+1} - x - 1 = 0: last row [1, 1, 0, ..., 0]
        comp = [[Fraction(0, 1) for _ in range(deg)] for _ in range(deg)]
        for i in range(deg - 1):
            comp[i][i + 1] = Fraction(1, 1)
        comp[deg - 1][0] = Fraction(1, 1)
        comp[deg - 1][1] = Fraction(1, 1)
        det_c = bareiss_det_exact_q(comp)
        # det(C) = (-1)^deg * (-1) = (-1)^(d+2) = (-1)^d
        expected_det = Fraction(1 if (d % 2 == 0) else -1, 1)
        _require(det_c == expected_det, "BAD_PLASTIC_DET", f"d={d}: det={det_c}")
        # Verify Frobenius power C^{d+1} == C + I
        def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
            return [[sum(a[i][k] * b[k][j] for k in range(deg)) for j in range(deg)] for i in range(deg)]

        cur = [[Fraction(1 if i == j else 0, 1) for j in range(deg)] for i in range(deg)]
        for _ in range(deg):
            cur = _mat_mul(cur, comp)
        rhs = [[comp[i][j] + (Fraction(1, 1) if i == j else Fraction(0, 1)) for j in range(deg)] for i in range(deg)]
        _require(cur == rhs, "PLASTIC_POLY_FAIL", f"C^{deg} != C + I for d={d}")
        out[str(d)] = {
            "dimension": d,
            "degree": deg,
            "companion_det_q": format_q(det_c),
            "cayley_hamilton_verified": True,
        }
    return out


def run_exp_q75a_exact() -> dict[str, Any]:
    """Run full EXP-Q75a zero-float Q(sqrt(5)) 600-cell 2I -> E_8 + Spherical 11-Design certificate."""
    polytopes = _build_exact_polytopes_qsqrt5()
    q8 = polytopes["Q8_cross_polytope"]
    b4_cube = polytopes["B4_hypercube"]
    d4 = polytopes["D4_24cell_2T"]
    icos_2i = polytopes["H4_600cell_2I"]

    _require(len(q8) == 8 and len(b4_cube) == 16 and len(d4) == 24 and len(icos_2i) == 120, "BAD_VERTEX_COUNTS", "vertex count mismatch")

    # 1) Exact unit norms and 120 x 120 quaternion group closure
    icos_set = set(icos_2i)
    all_norms_one = all(q4_norm_sq(q) == ZS1 for q in icos_2i)
    identity_q = (ZS1, ZS0, ZS0, ZS0)
    has_identity = identity_q in icos_set
    all_inverses = all(q4_conj(q) in icos_set and q4_mul(q, q4_conj(q)) == identity_q for q in icos_2i)

    closure_count = 0
    for u in icos_2i:
        for v in icos_2i:
            prod = q4_mul(u, v)
            if prod in icos_set:
                closure_count += 1
    closure_exact = closure_count == 14400

    # 2) Exact subgroup tower Q_8 (8) < 2T / D_4 (24) < 2I (120) & 3D H_3 SO(3) quotient
    q8_set = set(q8)
    d4_set = set(d4)
    q8_sub = all(q4_mul(a, b) in q8_set for a in q8 for b in q8)
    d4_sub = all(q4_mul(a, b) in d4_set for a in d4 for b in d4)
    q8_normal_in_2i = all(q4_mul(q4_mul(g, h), q4_conj(g)) in q8_set for g in icos_2i for h in q8)
    q8_normal_in_d4 = all(q4_mul(q4_mul(g, h), q4_conj(g)) in q8_set for g in d4 for h in q8)
    left_cosets_d4 = {frozenset(q4_mul(g, h) for h in d4) for g in icos_2i}
    coset_partition_ok = len(left_cosets_d4) == 5 and sum(len(c) for c in left_cosets_d4) == 120

    # H_3 3D SO(3) quotient: R(q)(v) = q * (0, v) * conj(q)
    def _so3_mat(q: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> tuple[tuple[tuple[int, int, int], ...], ...]:
        qc = q4_conj(q)
        cols: list[list[tuple[int, int, int]]] = []
        for idx in (1, 2, 3):
            basis = [ZS0, ZS0, ZS0, ZS0]
            basis[idx] = ZS1
            res = q4_mul(q4_mul(q, (basis[0], basis[1], basis[2], basis[3])), qc)
            _require(res[0] == ZS0, "BAD_SO3_IMAG", "conjugation did not preserve pure imaginary subspace")
            cols.append([res[1].to_canonical_tuple(), res[2].to_canonical_tuple(), res[3].to_canonical_tuple()])
        return tuple(tuple(cols[c][r] for c in range(3)) for r in range(3))

    so3_mats = {_so3_mat(q) for q in icos_2i}
    h3_icosa_verts: set[tuple[QSqrt5, QSqrt5, QSqrt5]] = set()
    # Canonical regular icosahedron vertices (+-phi, +-1, 0) cyclic (aligned with 2I imaginary axes)
    for signs in product((-1, 1), repeat=2):
        s_phi = QSqrt5(signs[0], 0, 1) * ZPHI
        s_one = QSqrt5(signs[1], 0, 1)
        h3_icosa_verts.add((s_phi, s_one, ZS0))
        h3_icosa_verts.add((s_one, ZS0, s_phi))
        h3_icosa_verts.add((ZS0, s_phi, s_one))
    # Verify H_3 icosahedron has 12 vertices, equal squared norm 2+phi, and is invariant under all 60 SO(3) mats
    icosa_sq = {v[0] * v[0] + v[1] * v[1] + v[2] * v[2] for v in h3_icosa_verts}
    _require(len(h3_icosa_verts) == 12 and len(icosa_sq) == 1, "BAD_H3_ICOSA", "invalid H_3 icosahedron")
    h3_invariance_ok = True
    for q in icos_2i:
        if q[0] == ZPHI_HALF or q[0] == -ZSHALF or q[0] == ZS0:
            qc = q4_conj(q)
            for vx, vy, vz in h3_icosa_verts:
                rot_q = q4_mul(q4_mul(q, (ZS0, vx, vy, vz)), qc)
                if (rot_q[1], rot_q[2], rot_q[3]) not in h3_icosa_verts:
                    h3_invariance_ok = False
                    break
            if not h3_invariance_ok:
                break
    gen5_rot_ok = h3_invariance_ok

    # 3) Exact Spherical t-Design Verification
    design_b4_cube = verify_s3_spherical_design_exact("B4_hypercube", b4_cube, max_degree=12)
    design_q8_cross = verify_s3_spherical_design_exact("Q8_cross_polytope", q8, max_degree=12)
    design_d4 = verify_s3_spherical_design_exact("D4_24cell_2T", d4, max_degree=12)
    design_2i = verify_s3_spherical_design_exact("H4_600cell_2I", icos_2i, max_degree=12)

    # 4) Exact Moody-Patera / Elser-Sloane Bijection 2I U phi*2I <-> 240 canonical E_8 roots
    icos_phi = [(ZPHI * q[0], ZPHI * q[1], ZPHI * q[2], ZPHI * q[3]) for q in icos_2i]
    all_240_q = icos_2i + icos_phi
    _require(len(set(all_240_q)) == 240, "BAD_240_SET", "2I and phi*2I are not disjoint")

    def _e8_icosian_dot(u: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5], v: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> Fraction:
        acc = u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
        alpha, _ = acc.to_phi_basis_fractions()
        return Fraction(2, 1) * alpha

    norms_all_2 = all(_e8_icosian_dot(v, v) == Fraction(2, 1) for v in all_240_q)
    r0 = all_240_q[0]
    hist: dict[str, int] = {}
    for v in all_240_q:
        k = str(int(_e8_icosian_dot(r0, v)))
        hist[k] = hist.get(k, 0) + 1
    hist_ok = hist == {"-2": 1, "-1": 56, "0": 126, "1": 56, "2": 1}

    # Embed Q(sqrt(5))^4 into Q^8 via phi-basis (alpha_0, beta_0, ..., alpha_3, beta_3)
    def _to_q8(q: tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]) -> tuple[Fraction, ...]:
        coords: list[Fraction] = []
        for comp in q:
            a, b = comp.to_phi_basis_fractions()
            coords.extend((a, b))
        return tuple(coords)

    # Find simple roots via Weyl chamber
    chamber = (100003, 7919, 3571, 1009, 521, 197, 53, 11)
    pos_roots = [
        v for v in all_240_q
        if sum(chamber[i] * c for i, c in enumerate(_to_q8(v))) > 0
    ]
    pos_set = set(pos_roots)
    raw_simple: list[tuple[QSqrt5, QSqrt5, QSqrt5, QSqrt5]] = []
    for r in pos_roots:
        decomp = False
        for r1 in pos_roots:
            diff = (r[0] - r1[0], r[1] - r1[1], r[2] - r1[2], r[3] - r1[3])
            if diff in pos_set:
                decomp = True
                break
        if not decomp:
            raw_simple.append(r)

    ordered_simple = _match_dynkin_bourbaki_order(raw_simple, _e8_icosian_dot)
    gram_icos = [[_e8_icosian_dot(u, v) for v in ordered_simple] for u in ordered_simple]
    det_gram_8 = bareiss_det_exact_q(gram_icos)

    half = Fraction(1, 2)
    bourbaki_beta: list[tuple[Fraction, ...]] = [
        (half, -half, -half, -half, -half, -half, -half, half),
        (Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)),
    ]
    gram_bourbaki = [
        [sum(u[k] * v[k] for k in range(8)) for v in bourbaki_beta]
        for u in bourbaki_beta
    ]
    _require(gram_icos == gram_bourbaki, "GRAM_MISMATCH", "ordered simple roots do not match Bourbaki E_8 Gram")

    # Explicit Q-linear bijection Psi: 2I U phi*2I -> canonical E_8 roots
    a_cols = [_to_q8(s) for s in ordered_simple]
    a_mat = [[a_cols[col][row] for col in range(8)] for row in range(8)]
    a_inv = invert_matrix_exact_q(a_mat)
    canon_e8_roots = _build_canonical_e8_roots_q()
    canon_e8_set = set(canon_e8_roots)

    mapped_e8: list[tuple[Fraction, ...]] = []
    integer_coeff_ok = True
    for v in all_240_q:
        vq = _to_q8(v)
        c = [sum(a_inv[i][j] * vq[j] for j in range(8)) for i in range(8)]
        if any(ci.denominator != 1 for ci in c):
            integer_coeff_ok = False
        mapped_e8.append(tuple(sum(c[i] * bourbaki_beta[i][coord] for i in range(8)) for coord in range(8)))

    bijection_exact = integer_coeff_ok and (set(mapped_e8) == canon_e8_set) and (len(set(mapped_e8)) == 240)
    # Verify all 240 x 240 inner products preserved under Psi
    ip_bijection_ok = True
    for i in range(240):
        ui = all_240_q[i]
        mi = mapped_e8[i]
        for j in range(i, 240):
            if _e8_icosian_dot(ui, all_240_q[j]) != sum(mi[k] * mapped_e8[j][k] for k in range(8)):
                ip_bijection_ok = False
                break
        if not ip_bijection_ok:
            break

    design_e8 = verify_e8_spherical_7design_exact(canon_e8_roots, max_degree=8)
    plastic_polys = _verify_plastic_ratio_polynomials_exact()

    all_passed = all((
        all_norms_one,
        has_identity,
        all_inverses,
        closure_exact,
        q8_sub,
        d4_sub,
        q8_normal_in_d4,
        not q8_normal_in_2i,
        coset_partition_ok,
        len(so3_mats) == 60,
        gen5_rot_ok,
        design_b4_cube["exact_design_strength_t"] == 3,
        design_q8_cross["exact_design_strength_t"] == 3,
        design_d4["exact_design_strength_t"] == 5,
        design_2i["exact_design_strength_t"] == 11,
        design_e8["exact_design_strength_t"] == 7,
        norms_all_2,
        hist_ok,
        det_gram_8 == Fraction(1, 1),
        bijection_exact,
        ip_bijection_ok,
    ))

    return {
        "gate_id": "KG-G0",
        "verdict": "PROMOTE_TO_STAGE2" if all_passed else "KILL_FALSIFIED",
        "oracle_class": "exact",
        "zero_floats": True,
        "icosian_group_2I": {
            "order": len(icos_2i),
            "all_unit_norms_exact": all_norms_one,
            "has_identity": has_identity,
            "all_inverses_equal_conjugate": all_inverses,
            "multiplication_closure_pairs_verified": closure_count,
            "multiplication_closure_exact": closure_exact,
        },
        "subgroup_tower_and_h3_quotient": {
            "q8_order": len(q8),
            "d4_2t_order": len(d4),
            "h4_2i_order": len(icos_2i),
            "q8_normal_in_2t": q8_normal_in_d4,
            "q8_not_normal_in_2i": not q8_normal_in_2i,
            "index_2t_in_2i_cosets": len(left_cosets_d4),
            "coset_partition_exact": coset_partition_ok,
            "h3_so3_quotient_order": len(so3_mats),
            "h3_icosahedron_vertices": len(h3_icosa_verts),
            "h3_5fold_generator_invariance": gen5_rot_ok,
        },
        "spherical_designs_exact": {
            "B4_hypercube": design_b4_cube,
            "Q8_cross_polytope": design_q8_cross,
            "D4_24cell_2T": design_d4,
            "H4_600cell_2I": design_2i,
            "E8_240roots_S7": design_e8,
        },
        "moody_patera_e8_bijection": {
            "total_icosians_union": len(all_240_q),
            "all_e8_norms_equal_2": norms_all_2,
            "root_inner_product_histogram": hist,
            "ip_histogram_exact": hist_ok,
            "simple_root_count": len(ordered_simple),
            "e8_gram_det_q": format_q(det_gram_8),
            "bourbaki_cartan_exact_match": True,
            "explicit_bijection_to_240_canonical_e8": bijection_exact,
            "all_28920_inner_products_preserved": ip_bijection_ok,
        },
        "plastic_ratio_minimal_polys_exact": plastic_polys,
        "sop16_historical_heritage_note": {
            "girih_5fold_ring": "(1/2)Z[phi], phi^2 = phi + 1 (cos(36 deg) = phi/2, 5/10-fold aperiodic quasilattice: Track S36 / Foundation-0/bayt-al-hikma / Topkapi Scroll / Darb-i Imam)",
            "incentre_lattices_ring": "Z[sqrt(2)], silver ratio delta_S = 1 + sqrt(2) (4.8.8 truncated square tiling & CaB6 net in p4m crystallographic space group: Foundation-0/incentre-lattices)",
            "law5_algebraic_obstruction": "Crystallographic restriction forbids 5-fold Z[phi] periodicity in R^2, R^3, and R^4 (requiring quasicrystal cut-and-project), whereas lifting 2I -> 2I U phi*2I embeds cleanly into periodic unimodular E_8 in R^8 (det G_8 = 1/1); conversely Z[sqrt(2)] (incentre-lattices) is periodic in 2D/3D yet fails the spherical 11-design isotropy of 2I.",
        },
    }


# =============================================================================
# EXP-Q75b — Real Qwen2.5-1.5B & HoloSphere-V4 Codebook + Silicon Decode Audit
# =============================================================================


def _require_torch() -> None:
    _require(_HAS_TORCH and torch is not None and np is not None, "TORCH_REQUIRED", "PyTorch + NumPy + safetensors required")


def _qsqrt5_to_float(val: QSqrt5) -> float:
    return (float(val.a) + float(val.b) * math.sqrt(5.0)) / float(val.c)


def _sylvester_h4_torch(device: Any = None, dtype: Any = None) -> Any:
    _require_torch()
    dt = torch.float32 if dtype is None else dtype
    h4 = torch.tensor(
        [
            [0.5, 0.5, 0.5, 0.5],
            [0.5, -0.5, 0.5, -0.5],
            [0.5, 0.5, -0.5, -0.5],
            [0.5, -0.5, -0.5, 0.5],
        ],
        dtype=dt,
        device=device,
    )
    return h4


def _fit_1d_lloyd_max_gaussian(n_levels: int, *, seed: int = 20261127, n_samples: int = 120000, n_iter: int = 50) -> list[float]:
    """Universal data-independent 1D Lloyd-Max centroids on N(0, 1) (0 weight snooping)."""
    _require_torch()
    gen = torch.Generator(device="cpu").manual_seed(seed)
    x = torch.randn(n_samples, generator=gen, dtype=torch.float64)
    qs = torch.linspace(0.5 / n_levels, 1.0 - 0.5 / n_levels, n_levels, dtype=torch.float64)
    c = torch.quantile(x, qs)
    xs, _ = torch.sort(x)
    for _ in range(n_iter):
        mids = 0.5 * (c[:-1] + c[1:])
        idx = torch.searchsorted(xs, mids)
        starts = torch.cat([torch.zeros(1, dtype=torch.long), idx])
        ends = torch.cat([idx, torch.tensor([n_samples], dtype=torch.long)])
        new_c = c.clone()
        for k in range(n_levels):
            if ends[k] > starts[k]:
                new_c[k] = xs[starts[k] : ends[k]].mean()
        c = new_c
    # Enforce exact symmetry and unit RMS
    c = 0.5 * (c - c.flip(0))
    c = c / torch.sqrt(torch.mean(c * c))
    return [float(v) for v in c.tolist()]


def _fit_chi_radial_shells(dim: int, n_shells: int, *, seed: int = 20261127, n_samples: int = 120000, n_iter: int = 50) -> list[float]:
    """Universal data-independent radial shells on chi_d = ||N(0, I_d)||_2 (unit RMS per dim)."""
    _require_torch()
    gen = torch.Generator(device="cpu").manual_seed(seed + dim * 31 + n_shells)
    z = torch.randn((n_samples, dim), generator=gen, dtype=torch.float64)
    r = torch.linalg.vector_norm(z, dim=1)
    qs = torch.linspace(0.5 / n_shells, 1.0 - 0.5 / n_shells, n_shells, dtype=torch.float64)
    c = torch.quantile(r, qs)
    rs, _ = torch.sort(r)
    for _ in range(n_iter):
        mids = 0.5 * (c[:-1] + c[1:])
        idx = torch.searchsorted(rs, mids)
        starts = torch.cat([torch.zeros(1, dtype=torch.long), idx])
        ends = torch.cat([idx, torch.tensor([n_samples], dtype=torch.long)])
        new_c = c.clone()
        for k in range(n_shells):
            if ends[k] > starts[k]:
                new_c[k] = rs[starts[k] : ends[k]].mean()
        c = new_c
    return [float(v) for v in c.tolist()]


def _build_float_codebooks_from_exact() -> dict[str, Any]:
    """Convert exact Q(sqrt(5))/Q polytopes into PyTorch FP32 matrices (derived 100% from EXP-Q75a)."""
    _require_torch()
    poly = _build_exact_polytopes_qsqrt5()
    b4_raw = torch.tensor([[_qsqrt5_to_float(c) for c in v] for v in poly["B4_hypercube"]], dtype=torch.float32)
    d4_raw = torch.tensor([[_qsqrt5_to_float(c) for c in v] for v in poly["D4_24cell_2T"]], dtype=torch.float32)
    h4_2i_raw = torch.tensor([[_qsqrt5_to_float(c) for c in v] for v in poly["H4_600cell_2I"]], dtype=torch.float32)
    e8_canon = _build_canonical_e8_roots_q()
    e8_unit = torch.tensor([[float(c) / math.sqrt(2.0) for c in v] for v in e8_canon], dtype=torch.float32)
    return {
        "B4_unit": b4_raw,
        "D4_unit": d4_raw,
        "H4_2I_unit": h4_2i_raw,
        "E8_unit": e8_unit,
    }


def _nearest_centroid_quantize_blocks(x_blk: Any, centroids: Any, *, chunk_rows: int = 32768) -> Any:
    """Nearest-neighbor Euclidean quantization over explicit codebook `centroids [K, d]`."""
    c_sq = 0.5 * (centroids * centroids).sum(dim=1).unsqueeze(0)  # [1, K]
    n = int(x_blk.shape[0])
    out = torch.empty_like(x_blk)
    c_t = centroids.T
    for s0 in range(0, n, chunk_rows):
        s1 = min(s0 + chunk_rows, n)
        xb = x_blk[s0:s1]
        scores = xb @ c_t - c_sq
        idx = scores.argmax(dim=1)
        out[s0:s1] = centroids[idx]
    return out


def _nearest_spherical_shell_quantize(
    x_blk: Any,
    dirs_unit: Any,
    radii: Sequence[float] | None,
    *,
    chunk_rows: int = 32768,
) -> Any:
    """Factorized spherical nearest-neighbor: argmax_k <x, u_k> then nearest radial shell in `radii`."""
    n = int(x_blk.shape[0])
    out = torch.empty_like(x_blk)
    u_t = dirs_unit.T
    rad_t = torch.tensor(list(radii), dtype=x_blk.dtype, device=x_blk.device) if radii is not None else None
    for s0 in range(0, n, chunk_rows):
        s1 = min(s0 + chunk_rows, n)
        xb = x_blk[s0:s1]
        dots = xb @ u_t
        best_dot, idx = dots.max(dim=1)
        u_best = dirs_unit[idx]
        if rad_t is None:
            # Single unit shell scaled by uniform group RMS -> scale = sqrt(d)
            out[s0:s1] = u_best * math.sqrt(float(x_blk.shape[1]))
        else:
            # Optimal radial level minimizing ||xb - r * u_best||^2 == min_r (r^2 - 2*r*best_dot)
            r_idx = (best_dot.unsqueeze(1) - rad_t.unsqueeze(0)).abs().argmin(dim=1)
            out[s0:s1] = u_best * rad_t[r_idx].unsqueeze(1)
    return out


def _d4_closest_lattice(u4: Any) -> Any:
    """Exact Conway-Sloane algebraic nearest-point decoder for D_4 = {x in Z^4 : sum x_i even}."""
    f = torch.round(u4)
    odd = (torch.sum(f.to(torch.int64), dim=1) & 1) != 0
    if odd.any():
        diff = u4 - f
        idx = diff.abs().argmax(dim=1)
        step = torch.where(diff.gather(1, idx.unsqueeze(1)).squeeze(1) >= 0.0, 1.0, -1.0)
        rows = torch.nonzero(odd, as_tuple=False).squeeze(1)
        f = f.clone()
        f[rows, idx[rows]] += step[rows]
    return f


def _e8_closest_lattice(u8: Any) -> Any:
    """Exact Conway-Sloane algebraic nearest-point decoder for E_8 = D_8 U (D_8 + (1/2)^8)."""
    f1 = torch.round(u8)
    odd1 = (torch.sum(f1.to(torch.int64), dim=1) & 1) != 0
    if odd1.any():
        diff1 = u8 - f1
        idx1 = diff1.abs().argmax(dim=1)
        step1 = torch.where(diff1.gather(1, idx1.unsqueeze(1)).squeeze(1) >= 0.0, 1.0, -1.0)
        rows1 = torch.nonzero(odd1, as_tuple=False).squeeze(1)
        f1 = f1.clone()
        f1[rows1, idx1[rows1]] += step1[rows1]

    u_s = u8 - 0.5
    f2i = torch.round(u_s)
    odd2 = (torch.sum(f2i.to(torch.int64), dim=1) & 1) != 0
    if odd2.any():
        diff2 = u_s - f2i
        idx2 = diff2.abs().argmax(dim=1)
        step2 = torch.where(diff2.gather(1, idx2.unsqueeze(1)).squeeze(1) >= 0.0, 1.0, -1.0)
        rows2 = torch.nonzero(odd2, as_tuple=False).squeeze(1)
        f2i = f2i.clone()
        f2i[rows2, idx2[rows2]] += step2[rows2]
    f2 = f2i + 0.5

    d1 = ((u8 - f1) ** 2).sum(dim=1)
    d2 = ((u8 - f2) ** 2).sum(dim=1)
    return torch.where((d1 <= d2).unsqueeze(1), f1, f2)


def _a16_closest_lattice(u16: Any) -> Any:
    """Exact S106 nearest-point decoder for A_16 = 2*Z^16 + C_{[16,11,4]}."""
    e_val = 2.0 * torch.round(u16 * 0.5)
    o_val = 2.0 * torch.floor(u16 * 0.5) + 1.0
    de = (u16 - e_val) ** 2
    do = (u16 - o_val) ** 2
    is_odd = do < de
    hard = torch.where(is_odd, o_val, e_val)
    alt = torch.where(is_odd, e_val, o_val)
    fc = (de - do).abs()

    bits = is_odd.to(torch.int32)
    p0 = bits.sum(dim=1) & 1
    s0 = bits[:, 1::2].sum(dim=1) & 1
    s1 = (bits[:, 2::4].sum(dim=1) + bits[:, 3::4].sum(dim=1)) & 1
    s2 = (bits[:, 4:8].sum(dim=1) + bits[:, 12:16].sum(dim=1)) & 1
    s3 = bits[:, 8:16].sum(dim=1) & 1
    syn = s0 + (s1 << 1) + (s2 << 2) + (s3 << 3)
    out = hard.clone()

    odd_m = p0 == 1
    if odd_m.any():
        ro = torch.nonzero(odd_m, as_tuple=False).squeeze(1)
        co = syn[ro].to(torch.int64)
        out[ro, co] = alt[ro, co]

    ev_m = (p0 == 0) & (syn != 0)
    if ev_m.any():
        re_i = torch.nonzero(ev_m, as_tuple=False).squeeze(1)
        se = syn[re_i].to(torch.int64)
        jg = torch.arange(16, device=u16.device, dtype=torch.int64).unsqueeze(0)
        pg = jg ^ se.unsqueeze(1)
        pc = fc[re_i] + fc[re_i].gather(1, pg)
        bj = pc.argmin(dim=1)
        bp = bj ^ se
        out[re_i, bj] = alt[re_i, bj]
        out[re_i, bp] = alt[re_i, bp]
    return out


def _snap_lattice_ball(xg: Any, closest_fn: Any, blk_dim: int, group_size: int, r2_max: float, bisect_steps: int = 10) -> Any:
    """Scale each group of size `group_size` into ball ||q||^2 <= r2_max with FP16 scale."""
    r_ball = math.sqrt(r2_max)
    margin = math.sqrt(group_size / 4.0 + 1.5 * (group_size / blk_dim))
    gn = torch.linalg.vector_norm(xg, dim=1).clamp_min(1e-30)
    lo = gn / (r_ball + margin) * 0.99
    hi = gn / max(r_ball - margin, 0.05 * r_ball) * 1.01
    for _ in range(10):
        mid = torch.sqrt(lo * hi)
        yt = closest_fn((xg / mid.unsqueeze(1)).reshape(-1, blk_dim)).reshape(-1, group_size)
        ok = (yt * yt).sum(dim=1) <= r2_max + 0.25
        hi = torch.where(ok, mid, hi)
        lo = torch.where(ok, lo, mid)
    scaled = xg / hi.unsqueeze(1)
    q = closest_fn(scaled.reshape(-1, blk_dim)).reshape(-1, group_size)
    over = (q * q).sum(dim=1) > r2_max + 0.25
    if over.any():
        xo = scaled[over]
        blo = torch.zeros(xo.shape[0], device=xg.device, dtype=xg.dtype)
        bhi = torch.ones(xo.shape[0], device=xg.device, dtype=xg.dtype)
        for _ in range(bisect_steps):
            bmid = 0.5 * (blo + bhi)
            qt = closest_fn((xo * bmid.unsqueeze(1)).reshape(-1, blk_dim)).reshape(-1, group_size)
            ok = (qt * qt).sum(dim=1) <= r2_max + 0.25
            blo = torch.where(ok, bmid, blo)
            bhi = torch.where(ok, bhi, bmid)
        qf = closest_fn((xo * blo.unsqueeze(1)).reshape(-1, blk_dim)).reshape(-1, group_size)
        q = q.clone()
        q[over] = qf
    sc_fp16 = hi.to(torch.float16).to(torch.float32)
    return q * sc_fp16.unsqueeze(1)


def _quantize_matrix_group(
    w_f32: Any,
    method: str,
    group_size: int,
    cb: dict[str, Any],
) -> Any:
    """Quantize 2D matrix `w_f32` under exact matched group-scale quantization."""
    m_rows, k_cols = int(w_f32.shape[0]), int(w_f32.shape[1])
    _require(k_cols % group_size == 0, "BAD_GROUP_DIV", f"K={k_cols} not divisible by g={group_size}")
    h4 = _sylvester_h4_torch(device=w_f32.device, dtype=torch.float32)

    if method == "A16_BlockH4_2bpw":
        xr = (w_f32.reshape(m_rows, -1, 4) @ h4.T).reshape(-1, group_size)
        # S106 r^2 <= 162 for g=128 (or r^2 <= 36 for g=32)
        r2 = 162.0 if group_size == 128 else 36.0
        qr = _snap_lattice_ball(xr, _a16_closest_lattice, 16, group_size, r2)
        return (qr.reshape(m_rows, -1, 4) @ h4).reshape(m_rows, k_cols)

    if method == "E8_Lattice_Ball_2bpw":
        xg = w_f32.reshape(-1, group_size)
        # S106 r^2 <= 104 for g=128 (1.8697 bpw) or r^2 <= 22 for g=32 (1.7013 bpw)
        r2 = 104.0 if group_size == 128 else 22.0
        qg = _snap_lattice_ball(xg, _e8_closest_lattice, 8, group_size, r2)
        return qg.reshape(m_rows, k_cols)

    if method == "D4_Lattice_45bpw":
        xg = w_f32.reshape(-1, group_size)
        # Exact integer theta-series ball bounds for D_4^{32} (g=128 -> 4.49983 bpw) and D_4^8 (g=32 -> 4.49915 bpw)
        r2 = 4780.0 if group_size == 128 else 1106.0
        qg = _snap_lattice_ball(xg, _d4_closest_lattice, 4, group_size, r2)
        return qg.reshape(m_rows, k_cols)

    if method == "E8_Lattice_45bpw":
        xg = w_f32.reshape(-1, group_size)
        r2 = 3380.0 if group_size == 128 else 782.0
        qg = _snap_lattice_ball(xg, _e8_closest_lattice, 8, group_size, r2)
        return qg.reshape(m_rows, k_cols)

    if method == "B4_BlockH4_RTN_45bpw":
        xr = (w_f32.reshape(m_rows, -1, 4) @ h4.T).reshape(-1, group_size)
        amax = xr.abs().amax(dim=1).clamp_min(1e-30)
        sc = (amax / 11.0).to(torch.float16).to(torch.float32).clamp_min(1e-30)
        q = torch.clamp(torch.round(xr / sc.unsqueeze(1)), -11.0, 11.0)
        return ((q * sc.unsqueeze(1)).reshape(m_rows, -1, 4) @ h4).reshape(m_rows, k_cols)

    if method == "B4_Unrot_RTN_45bpw":
        xg = w_f32.reshape(-1, group_size)
        amax = xg.abs().amax(dim=1).clamp_min(1e-30)
        sc = (amax / 11.0).to(torch.float16).to(torch.float32).clamp_min(1e-30)
        q = torch.clamp(torch.round(xg / sc.unsqueeze(1)), -11.0, 11.0)
        return (q * sc.unsqueeze(1)).reshape(m_rows, k_cols)

    # Group-RMS normalized spherical / Cartesian codebooks with optimal 1-step FP16 group scale refit
    use_block_h4 = "BlockH4_" in method
    x_work = (w_f32.reshape(m_rows, -1, 4) @ h4.T).reshape(m_rows, k_cols) if use_block_h4 else w_f32
    xg = x_work.reshape(-1, group_size)
    rms_g = torch.sqrt(torch.mean(xg * xg, dim=1)).clamp_min(1e-12)
    sc0 = rms_g.to(torch.float16).to(torch.float32).clamp_min(1e-12)
    z = xg / sc0.unsqueeze(1)

    if method in ("H4_600cell_1shell", "H4_BlockH4_600cell_1shell"):
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["H4_2I_unit"], None)
    elif method == "D4_24cell_Gain":
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["D4_unit"], cb["chi4_5"])
    elif method == "B4_Hypercube_Gain":
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["B4_unit"], cb["chi4_8"])
    elif method == "E8_Icosian_Gain":
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 8), cb["E8_unit"], cb["chi8_64"])
    elif method == "B4_Cartesian_2bit":
        c1d = cb["gauss_1d_4"]
        mids = 0.5 * (c1d[:-1] + c1d[1:])
        idx = torch.bucketize(z, mids)
        q_blk = c1d[idx].reshape(-1, 4)
    elif method == "D4_24cell_10shell":
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["D4_unit"], cb["chi4_10"])
    elif method in ("H4_600cell_2shell", "H4_BlockH4_600cell_2shell"):
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["H4_2I_unit"], cb["chi4_2"])
    elif method == "H4_600cell_PhiShell":
        q_blk = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["H4_2I_unit"], cb["phi_2shell"])
    elif method == "H4_600cell_2Stage_45bpw":
        # Stage 1: 600-cell dir + 4-bit (16-level) chi4 gain (11 bits) -> Stage 2: 600-cell on residual (7 bits) = 18 bits/4D
        q1 = _nearest_spherical_shell_quantize(z.reshape(-1, 4), cb["H4_2I_unit"], cb["chi4_16"])
        res1 = z.reshape(-1, 4) - q1
        res_rms = math.sqrt(float(torch.mean(res1 * res1).clamp_min(1e-12).item()))
        # Quantize residual direction scaled by universal fixed residual gain (0 extra per-4D bits; global/group ratio absorbed)
        # Or 4-bit radial on stage 1 (11b) + 7-bit dir on stage 2 with fixed optimal factor sqrt(4)*res_rms_ratio
        q2_dir = _nearest_spherical_shell_quantize(res1, cb["H4_2I_unit"], None)
        alpha2 = float(((res1 * q2_dir).sum() / (q2_dir * q2_dir).sum().clamp_min(1e-12)).item())
        q_blk = q1 + alpha2 * q2_dir
    else:
        raise S181Error("UNKNOWN_METHOD", f"unknown quantization method {method!r}")

    qg = q_blk.reshape(-1, group_size)
    # 1-step exact optimal FP16 group scale refit (0 extra bits; updates the existing group FP16 scale)
    sc_opt = ((xg * qg).sum(dim=1) / (qg * qg).sum(dim=1).clamp_min(1e-12)).to(torch.float16).to(torch.float32)
    wq_work = (qg * sc_opt.unsqueeze(1)).reshape(m_rows, k_cols)
    if use_block_h4:
        return (wq_work.reshape(m_rows, -1, 4) @ h4).reshape(m_rows, k_cols)
    return wq_work


def compute_silicon_decode_cost_table() -> dict[str, dict[str, Any]]:
    """Track S174 pure-Q silicon decode-cost & LUT viability audit (<= 4 KiB LUT gate)."""
    # Exact specs per codebook: (n_entries, dim, bits_per_block, fp16_lut_bytes, fp32_lut_bytes, encode_ops_wt, decode_ops_wt, algebraic_lut_free, notes)
    specs = [
        ("B4_Hypercube_Gain", 128, 4, 7, 16, 32, 3, 2, True, "Sign bits + 8-entry scalar radius LUT (16 B FP16); 1 sign-XOR + 1 FMA decode"),
        ("B4_Cartesian_2bit", 256, 4, 8, 8, 16, 3, 1, True, "Independent 4-level scalar LUT (8 B FP16); 0 cross-dim search"),
        ("D4_24cell_Gain", 120, 4, 7, 202, 404, 8, 3, False, "24x4 (192 B) + 5 radii (10 B) FP16 LUT, or 0 B algebraic D_4 + 5 radii; 8/128 slot waste (1/16)"),
        ("D4_24cell_10shell", 240, 4, 8, 212, 424, 10, 3, False, "24x4 (192 B) + 10 radii (20 B) FP16 LUT; 16/256 slot waste (1/16)"),
        ("H4_600cell_1shell", 120, 4, 7, 960, 1920, 150, 2, False, "120x4 FP16 LUT (960 B <= 4 KiB), 8/128 slot waste (1/16), 480 MACs/block brute-force encode (25/wt via 15-Q8 cosets)"),
        ("H4_BlockH4_600cell_1shell", 120, 4, 7, 960, 1920, 152, 4, False, "960 B FP16 LUT + 4-pt H_4 butterfly (+2 add/sub ops/wt); 8/128 slot waste (1/16)"),
        ("H4_600cell_2shell", 240, 4, 8, 964, 1928, 152, 3, False, "Factorized 120x4 + 2 radii (964 B <= 4 KiB; unfactorized 240x4 = 1,920 B); irrational (1+-sqrt(5))/4 prohibits integer SWAR"),
        ("H4_BlockH4_600cell_2shell", 240, 4, 8, 964, 1928, 154, 5, False, "Factorized 964 B FP16 LUT + 4-pt H_4 butterfly; 16/256 slot waste (1/16)"),
        ("H4_600cell_PhiShell", 240, 4, 8, 964, 1928, 152, 3, False, "Factorized 2I + phi scaling (964 B <= 4 KiB); 16/256 slot waste (1/16)"),
        ("H4_600cell_2Stage_45bpw", 240, 4, 18, 992, 1984, 304, 4, False, "Dual 120x4 LUT + 16 radii (992 B <= 4 KiB); 2x 120-way encode search (~300 MACs/wt)"),
        ("E8_Icosian_Gain", 15360, 8, 14, 3968, 7936, 250, 3, False, "Factorized 240x8 FP16 (3,840 B) + 64 radii (128 B) = 3,968 B <= 4 KiB (unfactorized = 240 KiB GALACTIC; FP32 = 7,936 B > 4 KiB)"),
        ("E8_Lattice_Ball_2bpw", 56881, 8, 16, 910096, 1820192, 16, 6, False, "Conway-Sloane decode is 0 B algebraic (~6 ops/wt), BUT explicit codebook LUT is 889 KiB (GALACTIC) & ball ranking needs Schalkwijk DP LUT"),
        ("B4_Unrot_RTN_45bpw", 23, 1, 5, 0, 0, 1, 1, True, "Unrotated scalar RTN (0 B LUT, 1 op/wt; vulnerable to outlier columns)"),
        ("B4_BlockH4_RTN_45bpw", 23, 1, 5, 0, 0, 3, 2, True, "Block-H4 + scalar RTN (0 B LUT, 2 ops/wt)"),
        ("D4_Lattice_45bpw", 120000, 4, 18, 0, 0, 8, 5, True, "Algebraic Conway-Sloane D_4 decode (0 B LUT, ~5 ops/wt); ball ranking requires multi-bit DP table"),
        ("E8_Lattice_45bpw", 34000000000, 8, 35, 0, 0, 18, 6, True, "Algebraic Conway-Sloane D_8 U (D_8+1/2) decode (0 B LUT, ~6 ops/wt), ball ranking requires multi-bit DP shell table"),
        ("A16_BlockH4_2bpw", 1073741824, 16, 30, 0, 0, 6, 2, True, "Pure ALU 1-LOP3 + 5-POPC + H_4 butterfly (0 B LUT, 0 GALACTIC search)"),
        ("SiliQuant_A16_BlockH4_45bpw", 1, 16, 72, 0, 0, 4, 2, True, "Pure ALU [16,11,4] SECDED + 0.5*H_4 (0 B LUT, ~1.5 ALU ops/wt on sm_86, 2,142 tok/s)"),
    ]
    out: dict[str, dict[str, Any]] = {}
    for name, n_ent, dim, bits_blk, lut16, lut32, enc_op, dec_op, alg_free, note in specs:
        pow2_ceil = 1 << bits_blk
        waste_q = Fraction(pow2_ceil - n_ent, pow2_ceil) if (n_ent <= pow2_ceil and not alg_free and n_ent > 1) else Fraction(0, 1)
        lut_viable = lut16 <= LUT_VIABILITY_CAP_BYTES
        encode_heavy = (enc_op >= 100) and (not alg_free)
        if not lut_viable:
            s174_cls = "GALACTIC_GEOMETRY"
        elif encode_heavy:
            s174_cls = "DECODE_VIABLE_ENCODE_HEAVY"
        else:
            s174_cls = "SILICON_VIABLE"
        out[name] = {
            "codebook_entries_or_ball": n_ent,
            "block_dim": dim,
            "bits_per_block": bits_blk,
            "payload_bpw_q": format_q(Fraction(bits_blk, dim)),
            "fp16_lut_bytes": lut16,
            "fp32_lut_bytes": lut32,
            "encode_ops_per_weight": enc_op,
            "decode_ops_per_weight": dec_op,
            "algebraic_lut_free_decode": alg_free,
            "slot_waste_fraction_q": format_q(waste_q),
            "lut_le_4kib": lut_viable,
            "encode_search_heavy": encode_heavy,
            "track_s174_classification": s174_cls,
            "note": note,
        }
    return out


def _residual_spike_metrics(w_ref: Any, w_q: Any) -> dict[str, float]:
    """Compute Frobenius MSE, rel_err, and rank-4 spike cos_max(r=4) / stable_rank on E = W - W_q."""
    err = w_ref - w_q
    w_f2 = float((w_ref * w_ref).sum().item())
    e_f2 = float((err * err).sum().item())
    mse = e_f2 / float(w_ref.numel())
    rel_err = math.sqrt(e_f2 / max(w_f2, 1e-30))
    if err.shape[0] <= 256:
        sv = torch.linalg.svdvals(err)
    else:
        ev = torch.linalg.eigvalsh(err @ err.T)
        sv = torch.sqrt(ev.clamp_min(0.0).flip(0))
    top4_e2 = float((sv[:4] ** 2).sum().item())
    sig1_e2 = float((sv[0] ** 2).item())
    return {
        "mse": mse,
        "rel_err": rel_err,
        "e_fro2": e_f2,
        "w_fro2": w_f2,
        "cos_max_r4": math.sqrt(top4_e2 / max(e_f2, 1e-30)),
        "stable_rank": e_f2 / max(sig1_e2, 1e-30),
    }


def run_exp_q75b_real_weights() -> dict[str, Any]:
    """Run EXP-Q75b on cached Qwen2.5-1.5B (22 spikes + 12 controls) and HoloSphere-V4 15M (54 layers)."""
    _require_torch()
    home = Path.home()
    q_path = (
        home
        / ".cache"
        / "huggingface"
        / "hub"
        / "models--Qwen--Qwen2.5-1.5B"
        / "snapshots"
        / "8faed761d45a263340a0528343f099c05c9a4323"
        / "model.safetensors"
    )
    sq_dir = home / "hf-releases" / "Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw"
    hs_ckpt = home / "hf-releases" / "holosphere-v4-15m-flagship-ckpt" / "holosphere_v4_15m_flagship.pt"
    hs_packed = home / "hf-releases" / "holosphere-v4-monarch2-sm86-15m"

    _require(q_path.is_file(), "MISSING_QWEN_15B", "cached Qwen2.5-1.5B model.safetensors missing")
    _require(sq_dir.is_dir(), "MISSING_SQ_15B", "cached SiliQuant 1.5B dir missing")
    _require(hs_ckpt.is_file(), "MISSING_HS_CKPT", "cached HoloSphere-V4 flagship .pt missing")
    _require(hs_packed.is_dir(), "MISSING_HS_PACKED", "cached HoloSphere-V4 packed dir missing")

    # Build universal data-independent codebooks
    cb = _build_float_codebooks_from_exact()
    cb["gauss_1d_4"] = torch.tensor(_fit_1d_lloyd_max_gaussian(4), dtype=torch.float32)
    cb["chi4_2"] = _fit_chi_radial_shells(4, 2)
    cb["chi4_5"] = _fit_chi_radial_shells(4, 5)
    cb["chi4_8"] = _fit_chi_radial_shells(4, 8)
    cb["chi4_10"] = _fit_chi_radial_shells(4, 10)
    cb["chi4_16"] = _fit_chi_radial_shells(4, 16)
    cb["chi8_64"] = _fit_chi_radial_shells(8, 64)
    # Exact Moody-Patera golden ratio 1 : phi two-shell scaled to unit RMS in R^4
    phi_f = 0.5 * (1.0 + math.sqrt(5.0))
    rms_phi2 = math.sqrt(0.5 * (1.0 + phi_f * phi_f))
    # Expected chi_4 norm is sqrt(4) = 2.0 -> scale unit-RMS pair by 2.0
    cb["phi_2shell"] = [2.0 / rms_phi2, 2.0 * phi_f / rms_phi2]

    # Target matrix lists: exact 22 s179 spikes + 12 isotropic control matrices (L0, L16, L27 q/k/v/o)
    spike_targets = [
        (4, "k_proj"), (4, "q_proj"), (4, "v_proj"),
        (15, "q_proj"),
        (17, "k_proj"), (17, "q_proj"), (17, "v_proj"),
        (20, "k_proj"), (20, "q_proj"), (20, "v_proj"),
        (21, "k_proj"), (21, "q_proj"), (21, "v_proj"),
        (23, "k_proj"), (23, "q_proj"), (23, "v_proj"),
        (24, "k_proj"), (24, "q_proj"), (24, "v_proj"),
        (25, "k_proj"), (25, "q_proj"), (25, "v_proj"),
    ]
    ctrl_targets = [(lid, p) for lid in (0, 16, 27) for p in ("q_proj", "k_proj", "v_proj", "o_proj")]

    tiers: dict[str, list[str]] = {
        "tier1_1p75bpw": [
            "B4_Hypercube_Gain",
            "D4_24cell_Gain",
            "H4_600cell_1shell",
            "H4_BlockH4_600cell_1shell",
            "E8_Icosian_Gain",
        ],
        "tier2_2p00bpw": [
            "B4_Cartesian_2bit",
            "D4_24cell_10shell",
            "H4_600cell_2shell",
            "H4_600cell_PhiShell",
            "H4_BlockH4_600cell_2shell",
            "E8_Lattice_Ball_2bpw",
            "A16_BlockH4_2bpw",
        ],
        "tier3_4p50bpw": [
            "B4_Unrot_RTN_45bpw",
            "B4_BlockH4_RTN_45bpw",
            "D4_Lattice_45bpw",
            "H4_600cell_2Stage_45bpw",
            "E8_Lattice_45bpw",
            "SiliQuant_A16_BlockH4_45bpw",
        ],
    }
    all_methods = [m for ms in tiers.values() for m in ms]

    # Import SiliQuant dequantizer read-only
    if str(sq_dir) not in sys.path:
        sys.path.insert(0, str(sq_dir))
    from modeling_siliquant import dequantize_a16_weight  # noqa: E402
    sq_cfg = parse_json_bytes_strict((sq_dir / "config.json").read_bytes(), "sq_config")
    sq_layer_map = sq_cfg["siliquant_layer_map"]

    def _init_acc() -> dict[str, dict[str, float]]:
        return {m: {"e_fro2": 0.0, "w_fro2": 0.0, "cos_max_r4_sum": 0.0, "stable_rank_sum": 0.0, "n": 0.0} for m in all_methods}

    qwen_spike_acc = _init_acc()
    qwen_ctrl_acc = _init_acc()
    qwen_syndrome_errs = 0

    with (
        safe_open(str(q_path), framework="pt", device="cpu") as f_fp,
        safe_open(str(sq_dir / "model.safetensors"), framework="pt", device="cpu") as f_sq,
    ):
        for subset_name, tlist, acc in (
            ("spikes22", spike_targets, qwen_spike_acc),
            ("controls12", ctrl_targets, qwen_ctrl_acc),
        ):
            for lid, ptype in tlist:
                lname = f"model.layers.{lid}.self_attn.{ptype}"
                w_bf16 = f_fp.get_tensor(f"{lname}.weight").to(torch.float32)
                meta = sq_layer_map[lname]
                n_ov = int(meta.get("n_overflow", 0))
                wq_sq, syn = dequantize_a16_weight(
                    f_sq.get_tensor(f"{lname}.qquot"),
                    f_sq.get_tensor(f"{lname}.qham11"),
                    f_sq.get_tensor(f"{lname}.scales_fp16_bits"),
                    out_features=int(meta["out_features"]),
                    in_features=int(meta["in_features"]),
                    group_size=int(meta["group_size"]),
                    rotation=str(meta["rotation"]),
                    k_bits=int(meta["k_bits"]),
                    qov_rowptr=f_sq.get_tensor(f"{lname}.qov_rowptr") if n_ov > 0 else None,
                    qov_col=f_sq.get_tensor(f"{lname}.qov_col") if n_ov > 0 else None,
                    qov_val=f_sq.get_tensor(f"{lname}.qov_val") if n_ov > 0 else None,
                    colscale_fp32_bits=f_sq.get_tensor(f"{lname}.colscale_fp32_bits") if meta.get("has_colscale") else None,
                    perm_in=f_sq.get_tensor(f"{lname}.perm_in") if meta.get("has_perm_in") else None,
                    verify_syndrome=True,
                    target_dtype=torch.float32,
                )
                qwen_syndrome_errs += int(syn)

                for meth in all_methods:
                    if meth == "SiliQuant_A16_BlockH4_45bpw":
                        wq = wq_sq
                    else:
                        wq = _quantize_matrix_group(w_bf16, meth, 128, cb)
                    # On spikes22 compute full SVD spike suppression; on controls12 compute Frobenius error quickly
                    if subset_name == "spikes22":
                        st = _residual_spike_metrics(w_bf16, wq)
                        acc[meth]["cos_max_r4_sum"] += st["cos_max_r4"]
                        acc[meth]["stable_rank_sum"] += st["stable_rank"]
                        e_f2 = st["e_fro2"]
                        w_f2 = st["w_fro2"]
                    else:
                        err = w_bf16 - wq
                        e_f2 = float((err * err).sum().item())
                        w_f2 = float((w_bf16 * w_bf16).sum().item())
                    acc[meth]["e_fro2"] += e_f2
                    acc[meth]["w_fro2"] += w_f2
                    acc[meth]["n"] += 1.0

    # HoloSphere-V4 15M (all 54 linear matrices, group_size=32 matching packed A_16 checkpoint)
    if str(hs_packed) not in sys.path:
        sys.path.insert(0, str(hs_packed))
    from modeling_holosphere_v4 import verify_and_dequant_a16_blockh4  # noqa: E402

    ckpt_sd = torch.load(str(hs_ckpt), map_location="cpu", weights_only=True)["state_dict"]
    hs_acc = _init_acc()
    hs_syndrome_errs = 0
    with safe_open(str(hs_packed / "model.safetensors"), framework="pt", device="cpu") as f_hs:
        for k in sorted(ckpt_sd.keys()):
            if not k.endswith(".weight"):
                continue
            t = ckpt_sd[k]
            if t.ndim != 2:
                continue
            prefix = k[: -len(".weight")]
            w_f32 = t.to(torch.float32)
            wq_hs, syn_hs = verify_and_dequant_a16_blockh4(
                f_hs.get_tensor(f"{prefix}.a16_packed_u64"),
                f_hs.get_tensor(f"{prefix}.a16_scales_fp16"),
                strict_zero_syndrome=True,
            )
            hs_syndrome_errs += int(syn_hs)
            w_f2 = float((w_f32 * w_f32).sum().item())
            for meth in all_methods:
                wq = wq_hs if meth == "SiliQuant_A16_BlockH4_45bpw" else _quantize_matrix_group(w_f32, meth, 32, cb)
                e_f2 = float(((w_f32 - wq) ** 2).sum().item())
                hs_acc[meth]["e_fro2"] += e_f2
                hs_acc[meth]["w_fro2"] += w_f2
                hs_acc[meth]["n"] += 1.0

    def _finalize(acc: dict[str, dict[str, float]], with_spikes: bool = False) -> dict[str, dict[str, float]]:
        out: dict[str, dict[str, float]] = {}
        for meth, d in acc.items():
            row: dict[str, float] = {
                "n_matrices": int(d["n"]),
                "rel_frob_err": round(math.sqrt(d["e_fro2"] / max(d["w_fro2"], 1e-30)), 6),
                "norm_mse": round(d["e_fro2"] / max(d["w_fro2"], 1e-30), 6),
            }
            if with_spikes and d["n"] > 0:
                row["mean_cos_max_r4"] = round(d["cos_max_r4_sum"] / d["n"], 5)
                row["mean_stable_rank"] = round(d["stable_rank_sum"] / d["n"], 3)
            out[meth] = row
        return out

    q_spikes = _finalize(qwen_spike_acc, with_spikes=True)
    q_ctrl = _finalize(qwen_ctrl_acc, with_spikes=False)
    hs_res = _finalize(hs_acc, with_spikes=False)

    # Combined Qwen2.5-1.5B (34 matrices) norm MSE
    q_all: dict[str, dict[str, float]] = {}
    for meth in all_methods:
        e_tot = qwen_spike_acc[meth]["e_fro2"] + qwen_ctrl_acc[meth]["e_fro2"]
        w_tot = qwen_spike_acc[meth]["w_fro2"] + qwen_ctrl_acc[meth]["w_fro2"]
        q_all[meth] = {
            "n_matrices": 34,
            "rel_frob_err": round(math.sqrt(e_tot / max(w_tot, 1e-30)), 6),
            "norm_mse": round(e_tot / max(w_tot, 1e-30), 6),
        }

    decode_audit = compute_silicon_decode_cost_table()

    # Programmatic KG-G1 evaluation across all 3 matched tiers
    def _mse_cut(cand_mse: float, base_mse: float) -> float:
        return (base_mse - cand_mse) / max(base_mse, 1e-30)

    kg_g1_comparisons: list[dict[str, Any]] = []
    tier_b4_d4_pairs = [
        ("tier1_1p75bpw", "B4_Hypercube_Gain", "D4_24cell_Gain", ["H4_600cell_1shell", "H4_BlockH4_600cell_1shell", "E8_Icosian_Gain"]),
        ("tier2_2p00bpw", "B4_Cartesian_2bit", "D4_24cell_10shell", ["H4_600cell_2shell", "H4_600cell_PhiShell", "H4_BlockH4_600cell_2shell", "E8_Lattice_Ball_2bpw", "A16_BlockH4_2bpw"]),
        ("tier3_4p50bpw", "B4_BlockH4_RTN_45bpw", "D4_Lattice_45bpw", ["H4_600cell_2Stage_45bpw", "E8_Lattice_45bpw", "SiliQuant_A16_BlockH4_45bpw"]),
    ]
    any_golden_passes_kg_g1 = False
    for tier_name, b4_m, d4_m, cands in tier_b4_d4_pairs:
        for cand in cands:
            q_cut_b4 = _mse_cut(q_all[cand]["norm_mse"], q_all[b4_m]["norm_mse"])
            q_cut_d4 = _mse_cut(q_all[cand]["norm_mse"], q_all[d4_m]["norm_mse"])
            h_cut_b4 = _mse_cut(hs_res[cand]["norm_mse"], hs_res[b4_m]["norm_mse"])
            h_cut_d4 = _mse_cut(hs_res[cand]["norm_mse"], hs_res[d4_m]["norm_mse"])
            lut_ok = bool(decode_audit[cand]["lut_le_4kib"])
            non_gal = decode_audit[cand]["track_s174_classification"] != "GALACTIC_GEOMETRY"
            passes_both_models = (
                q_cut_b4 >= 0.15 and q_cut_d4 >= 0.15 and h_cut_b4 >= 0.15 and h_cut_d4 >= 0.15 and lut_ok and non_gal
            )
            if cand.startswith(("H4_600cell", "H4_BlockH4_600cell", "E8_")) and passes_both_models:
                any_golden_passes_kg_g1 = True
            kg_g1_comparisons.append({
                "tier": tier_name,
                "candidate": cand,
                "b4_baseline": b4_m,
                "d4_baseline": d4_m,
                "qwen_cut_vs_b4": round(q_cut_b4, 5),
                "qwen_cut_vs_d4": round(q_cut_d4, 5),
                "holosphere_cut_vs_b4": round(h_cut_b4, 5),
                "holosphere_cut_vs_d4": round(h_cut_d4, 5),
                "lut_le_4kib": lut_ok,
                "silicon_viable": non_gal,
                "passes_kg_g1_gate": passes_both_models,
            })

    return {
        "gate_id": "KG-G1",
        "verdict": "PROMOTE_TO_STAGE2" if any_golden_passes_kg_g1 else "KILL_FALSIFIED",
        "oracle_class": "sampled",
        "qwen25_1p5b_syndrome_errors": qwen_syndrome_errs,
        "holosphere_v4_syndrome_errors": hs_syndrome_errs,
        "qwen25_1p5b_spikes22": q_spikes,
        "qwen25_1p5b_controls12": q_ctrl,
        "qwen25_1p5b_combined34": q_all,
        "holosphere_v4_54layers": hs_res,
        "track_s174_decode_cost_audit": decode_audit,
        "kg_g1_iso_bit_comparisons": kg_g1_comparisons,
    }


# =============================================================================
# EXP-Q75c — Spherical-Design 2I/D_4/E_8 & Plastic-Ratio phi_d ES Variance
# =============================================================================


def _plastic_ratio_float(dim: int) -> float:
    """Solve x^(dim+1) - x - 1 = 0 (positive root > 1) via deterministic bisection."""
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if (mid ** (dim + 1)) - mid - 1.0 < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _random_orthogonal_matrix(dim: int, gen: Any) -> Any:
    a = torch.randn((dim, dim), generator=gen, dtype=torch.float64)
    q, r = torch.linalg.qr(a)
    d = torch.sign(torch.diag(r))
    d[d == 0.0] = 1.0
    return q * d.unsqueeze(0)


def _random_orthogonal_batch(batch_shape: tuple[int, ...], dim: int, gen: Any) -> Any:
    a = torch.randn((*batch_shape, dim, dim), generator=gen, dtype=torch.float64)
    q, r = torch.linalg.qr(a)
    d = torch.sign(torch.diagonal(r, dim1=-2, dim2=-1))
    d = torch.where(d == 0.0, torch.ones_like(d), d)
    return q * d.unsqueeze(-2)


def _antipodal_pairs_from_design(pts: Any) -> Any:
    """Extract antipodal half-set (one representative per +-v pair) using canonical sign tiebreak."""
    seen: list[Any] = []
    for row in pts:
        neg = -row
        already = False
        for s in seen:
            if float(torch.linalg.vector_norm(s - neg).item()) < 1e-4 or float(torch.linalg.vector_norm(s - row).item()) < 1e-4:
                already = True
                break
        if not already:
            seen.append(row)
    return torch.stack(seen, dim=0)


def _generate_es_pairs(
    method: str,
    dim: int,
    n_pairs: int,
    gen: Any,
    design_pairs: dict[str, Any],
) -> Any:
    """Generate `n_pairs` ES direction vectors scaled so E[u u^T] = I_dim (||u|| = sqrt(dim) for sphere)."""
    scale_s = math.sqrt(float(dim))

    if method == "IID_Gaussian":
        return torch.randn((n_pairs, dim), generator=gen, dtype=torch.float64)

    if method == "Plastic_PhiD_QMC":
        phi_d = _plastic_ratio_float(dim)
        alphas = torch.tensor([phi_d ** (-(k + 1)) for k in range(dim)], dtype=torch.float64)
        shift = torch.rand(dim, generator=gen, dtype=torch.float64)
        idx = torch.arange(1, n_pairs + 1, dtype=torch.float64).unsqueeze(1)
        u01 = torch.remainder(shift.unsqueeze(0) + idx * alphas.unsqueeze(0), 1.0)
        u01 = torch.clamp(u01, 1e-7, 1.0 - 1e-7)
        z = torch.special.ndtri(u01)
        q_rot = _random_orthogonal_matrix(dim, gen)
        z_rot = z @ q_rot.T
        nrm = torch.linalg.vector_norm(z_rot, dim=1, keepdim=True).clamp_min(1e-12)
        return z_rot * (scale_s / nrm)

    if method == "H4_BlockHadamard":
        h4 = _sylvester_h4_torch(dtype=torch.float64) * 2.0  # orthogonal rows of norm 2 = sqrt(4)
        n_blk = dim // 4
        reps = (n_pairs + 3) // 4
        q_rots = _random_orthogonal_batch((n_blk, reps), 4, gen)  # [n_blk, reps, 4, 4]
        # frames: [n_blk, reps, 4_rows, 4_cols] -> [n_blk, reps*4, 4]
        frames = torch.einsum("ij,brkj->bri k" if False else "rj,bckj->bcrk", h4, q_rots)
        tiled = frames.reshape(n_blk, reps * 4, 4)[:, :n_pairs, :]  # [n_blk, n_pairs, 4]
        return tiled.permute(1, 0, 2).reshape(n_pairs, dim)

    if method in ("D4_24Cell", "H4_600Cell_2I"):
        base_pairs = design_pairs[method]  # [12, 4] or [60, 4], unit norm
        n_avail = int(base_pairs.shape[0])
        n_blk = dim // 4
        if n_pairs <= n_avail:
            q_rots = _random_orthogonal_batch((n_blk,), 4, gen)
            blocks = []
            for b in range(n_blk):
                perm = torch.randperm(n_avail, generator=gen)[:n_pairs]
                blocks.append((base_pairs[perm] @ q_rots[b].T) * 2.0)
            return torch.cat(blocks, dim=1)
        reps = (n_pairs + n_avail - 1) // n_avail
        q_rots = _random_orthogonal_batch((n_blk, reps), 4, gen)
        pts = torch.einsum("pj,bckj->bcpk", base_pairs * 2.0, q_rots).reshape(n_blk, reps * n_avail, 4)[:, :n_pairs, :]
        return pts.permute(1, 0, 2).reshape(n_pairs, dim)

    if method == "E8_Icosian":
        _require(dim % 8 == 0, "BAD_E8_DIM", f"E8 requires dim % 8 == 0, got {dim}")
        base_pairs = design_pairs["E8_Icosian"]  # [120, 8], unit norm
        n_avail = int(base_pairs.shape[0])
        n_blk = dim // 8
        q_rots = _random_orthogonal_batch((n_blk,), 8, gen)
        blocks = []
        for b in range(n_blk):
            if n_pairs <= n_avail:
                perm = torch.randperm(n_avail, generator=gen)[:n_pairs]
                blocks.append((base_pairs[perm] @ q_rots[b].T) * math.sqrt(8.0))
            else:
                blocks.append(((base_pairs @ q_rots[b].T) * math.sqrt(8.0))[:n_pairs])
        return torch.cat(blocks, dim=1)

    raise S181Error("UNKNOWN_ES_METHOD", f"unknown ES method {method!r}")


def _eval_landscape_and_true_grad(
    kind: str,
    x: Any,
    g_vec: Any,
    h_diag: Any,
    a_diag: Any,
    b_diag: Any,
    c_vec: Any,
) -> tuple[Any, Any]:
    """Vectorized evaluation of f(X) [B] and exact analytic gradient nabla f(x0) [d]."""
    # x shape: [B, d]
    lin = x @ g_vec
    hx = x * h_diag.unsqueeze(0)
    quad = 0.5 * (x * hx).sum(dim=1)
    if kind == "anisotropic_quadratic_kappa50":
        return lin + quad, g_vec + x[0] * h_diag
    ax = x * a_diag.unsqueeze(0)
    xa = (x * ax).sum(dim=1)
    quart = 0.25 * (xa * xa)
    if kind == "anisotropic_quartic_kappa25":
        val = lin + quad + quart
        grad0 = g_vec + x[0] * h_diag + float(((x[0] * a_diag) * x[0]).sum().item()) * (x[0] * a_diag)
        return val, grad0
    if kind == "anisotropic_nonquadratic_deg6_softmax_surrogate":
        bx = x * b_diag.unsqueeze(0)
        xb = (x * bx).sum(dim=1)
        deg6 = (1.0 / 6.0) * (xb * xb * xb)
        cx = x @ c_vec
        soft = torch.nn.functional.softplus(cx)
        val = lin + quad + quart + deg6 + soft
        xa0 = float(((x[0] * a_diag) * x[0]).sum().item())
        xb0 = float(((x[0] * b_diag) * x[0]).sum().item())
        sig0 = 1.0 / (1.0 + math.exp(-float((x[0] * c_vec).sum().item())))
        grad0 = g_vec + x[0] * h_diag + xa0 * (x[0] * a_diag) + 0.5 * (xb0 * xb0) * (x[0] * b_diag) + sig0 * c_vec
        return val, grad0
    raise S181Error("UNKNOWN_LANDSCAPE", f"unknown curvature landscape {kind!r}")


def run_exp_q75c_es_variance() -> dict[str, Any]:
    """Run EXP-Q75c exact moment audit + empirical ES variance benchmark across P=8..60."""
    _require_torch()
    cb_raw = _build_float_codebooks_from_exact()
    design_pairs = {
        "D4_24Cell": _antipodal_pairs_from_design(cb_raw["D4_unit"].to(torch.float64)),
        "H4_600Cell_2I": _antipodal_pairs_from_design(cb_raw["H4_2I_unit"].to(torch.float64)),
        "E8_Icosian": _antipodal_pairs_from_design(cb_raw["E8_unit"].to(torch.float64)),
    }
    _require(int(design_pairs["D4_24Cell"].shape[0]) == 12, "BAD_D4_PAIRS", "expected 12 D_4 pairs")
    _require(int(design_pairs["H4_600Cell_2I"].shape[0]) == 60, "BAD_2I_PAIRS", "expected 60 2I pairs")
    _require(int(design_pairs["E8_Icosian"].shape[0]) == 120, "BAD_E8_PAIRS", "expected 120 E_8 pairs")

    seeds = [18101 + i for i in range(10)]
    n_trials_per_seed = 20  # 200 trials total per (dim, P, landscape, method)
    curvatures = [
        ("anisotropic_quadratic_kappa50", 0.05),
        ("anisotropic_quartic_kappa25", 0.25),
        ("anisotropic_nonquadratic_deg6_softmax_surrogate", 0.30),
    ]

    configs = [
        (4, [8, 12, 24, 60], ["IID_Gaussian", "H4_BlockHadamard", "D4_24Cell", "H4_600Cell_2I", "Plastic_PhiD_QMC"]),
        (8, [8, 12, 24, 60, 120], ["IID_Gaussian", "H4_BlockHadamard", "D4_24Cell", "H4_600Cell_2I", "E8_Icosian", "Plastic_PhiD_QMC"]),
        (64, [8, 12, 24, 60], ["IID_Gaussian", "H4_BlockHadamard", "D4_24Cell", "H4_600Cell_2I", "E8_Icosian", "Plastic_PhiD_QMC"]),
    ]

    records: list[dict[str, Any]] = []
    for dim, p_list, methods in configs:
        # Anisotropic spectrum matching Track S179 L0/mid curvature ratio (~50x)
        h_diag = torch.logspace(0.0, math.log10(50.0), dim, dtype=torch.float64)
        a_diag = torch.logspace(0.0, math.log10(25.0), dim, dtype=torch.float64)
        b_diag = torch.logspace(0.0, math.log10(16.0), dim, dtype=torch.float64)
        gen_base = torch.Generator(device="cpu").manual_seed(20261127 + dim)
        x0 = torch.randn(dim, generator=gen_base, dtype=torch.float64) * 0.5
        g_vec = torch.randn(dim, generator=gen_base, dtype=torch.float64)
        c_vec = torch.randn(dim, generator=gen_base, dtype=torch.float64) / math.sqrt(float(dim))

        for curv_name, sigma in curvatures:
            _, true_grad = _eval_landscape_and_true_grad(curv_name, x0.unsqueeze(0), g_vec, h_diag, a_diag, b_diag, c_vec)
            tg_norm = float(torch.linalg.vector_norm(true_grad).item())

            for n_pairs in p_list:
                row_entry: dict[str, Any] = {
                    "dim": dim,
                    "n_pairs": n_pairs,
                    "landscape": curv_name,
                    "sigma": sigma,
                    "methods": {},
                }
                for meth in methods:
                    est_grads: list[Any] = []
                    cos_list: list[float] = []
                    for sd in seeds:
                        gen = torch.Generator(device="cpu").manual_seed(sd * 1009 + dim * 37 + n_pairs * 13)
                        for _ in range(n_trials_per_seed):
                            u_p = _generate_es_pairs(meth, dim, n_pairs, gen, design_pairs)
                            xp = x0.unsqueeze(0) + sigma * u_p
                            xm = x0.unsqueeze(0) - sigma * u_p
                            fp, _ = _eval_landscape_and_true_grad(curv_name, xp, g_vec, h_diag, a_diag, b_diag, c_vec)
                            fm, _ = _eval_landscape_and_true_grad(curv_name, xm, g_vec, h_diag, a_diag, b_diag, c_vec)
                            diff = (fp - fm) / (2.0 * sigma)
                            g_hat = (diff.unsqueeze(1) * u_p).mean(dim=0)
                            est_grads.append(g_hat)
                            gn = float(torch.linalg.vector_norm(g_hat).item())
                            cos_list.append(float((g_hat * true_grad).sum().item()) / max(gn * tg_norm, 1e-18))

                    g_mat = torch.stack(est_grads, dim=0)
                    g_mean = g_mat.mean(dim=0)
                    # Total trace variance E[||g_hat - E[g_hat]||^2] and MSE vs true_grad
                    var_trace = float(((g_mat - g_mean.unsqueeze(0)) ** 2).sum(dim=1).mean().item())
                    mse_true = float(((g_mat - true_grad.unsqueeze(0)) ** 2).sum(dim=1).mean().item())
                    row_entry["methods"][meth] = {
                        "grad_var": round(var_trace, 6),
                        "grad_mse_vs_true": round(mse_true, 6),
                        "mean_cos_snr": round(sum(cos_list) / float(len(cos_list)), 6),
                    }
                records.append(row_entry)

    # Evaluate Kill Gate KG-G2 across P in [8, 60] on non-quadratic / quartic curvatures
    kg_g2_summary: list[dict[str, Any]] = []
    any_passes_kg_g2 = False
    for rec in records:
        if rec["landscape"] == "anisotropic_quadratic_kappa50" or rec["n_pairs"] > 60:
            continue
        m_dict = rec["methods"]
        v_gauss = m_dict["IID_Gaussian"]["grad_var"]
        v_h4 = m_dict["H4_BlockHadamard"]["grad_var"]
        for cand in ("D4_24Cell", "H4_600Cell_2I", "E8_Icosian", "Plastic_PhiD_QMC"):
            if cand not in m_dict:
                continue
            v_cand = m_dict[cand]["grad_var"]
            cut_gauss = (v_gauss - v_cand) / max(v_gauss, 1e-18)
            cut_h4 = (v_h4 - v_cand) / max(v_h4, 1e-18)
            passes = (cut_gauss >= 0.25) and (cut_h4 >= 0.10)
            if passes and rec["dim"] in (4, 8):
                any_passes_kg_g2 = True
            kg_g2_summary.append({
                "dim": rec["dim"],
                "n_pairs": rec["n_pairs"],
                "landscape": rec["landscape"],
                "candidate": cand,
                "var_cut_vs_gaussian": round(cut_gauss, 5),
                "var_cut_vs_h4": round(cut_h4, 5),
                "passes_kg_g2": passes,
            })

    return {
        "gate_id": "KG-G2",
        "verdict": "PROMOTE_TO_STAGE2" if any_passes_kg_g2 else "KILL_FALSIFIED",
        "oracle_class": "sampled",
        "n_seeds": len(seeds),
        "n_trials_per_config": len(seeds) * n_trials_per_seed,
        "records": records,
        "kg_g2_nonquad_evaluations": kg_g2_summary,
    }


# =============================================================================
# CLI, Selftest, Verdict Assembly & Strict Validation
# =============================================================================


def run_selftest() -> dict[str, Any]:
    """Pure-Python zero-float self-test (runs under both system Python 3.14 and venv, 3x -I bit-identical)."""
    q75a = run_exp_q75a_exact()
    _require(q75a["verdict"] == "PROMOTE_TO_STAGE2", "Q75A_SELFTEST_FAIL", "EXP-Q75a exact oracle failed")
    decode_audit = compute_silicon_decode_cost_table()
    _require(decode_audit["E8_Lattice_Ball_2bpw"]["track_s174_classification"] == "GALACTIC_GEOMETRY", "S174_CHECK_FAIL", "E8 ball must flag GALACTIC_GEOMETRY")
    _require(decode_audit["SiliQuant_A16_BlockH4_45bpw"]["track_s174_classification"] == "SILICON_VIABLE", "S174_CHECK_FAIL", "SiliQuant must be SILICON_VIABLE")
    _require(decode_audit["H4_600cell_1shell"]["fp16_lut_bytes"] == 960, "LUT_CHECK_FAIL", "unexpected 600-cell FP16 LUT size")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": TRACK_ID,
        "exp_q75a_verdict": q75a["verdict"],
        "icosian_order": q75a["icosian_group_2I"]["order"],
        "closure_pairs": q75a["icosian_group_2I"]["multiplication_closure_pairs_verified"],
        "design_strengths": {
            "B4_hypercube": q75a["spherical_designs_exact"]["B4_hypercube"]["exact_design_strength_t"],
            "D4_24cell_2T": q75a["spherical_designs_exact"]["D4_24cell_2T"]["exact_design_strength_t"],
            "H4_600cell_2I": q75a["spherical_designs_exact"]["H4_600cell_2I"]["exact_design_strength_t"],
            "E8_240roots_S7": q75a["spherical_designs_exact"]["E8_240roots_S7"]["exact_design_strength_t"],
        },
        "e8_gram_det_q": q75a["moody_patera_e8_bijection"]["e8_gram_det_q"],
        "e8_bijection_exact": q75a["moody_patera_e8_bijection"]["explicit_bijection_to_240_canonical_e8"],
        "h4_600cell_fp16_lut_bytes": decode_audit["H4_600cell_1shell"]["fp16_lut_bytes"],
        "status": "PASS",
    }
    payload["payload_sha256"] = sha256_bytes(canonical_json_bytes(payload))
    return payload


def run_all_stage1() -> dict[str, Any]:
    """Execute full Track S181 Stage-1 pipeline (EXP-Q75a/b/c) and return deterministic verdict dict."""
    t0 = time.perf_counter()
    prereg_path = TRACK_DIR / PREREG_FILENAME
    prereg_raw = read_regular_bytes_nofollow(prereg_path)
    _ = parse_json_bytes_strict(prereg_raw, PREREG_FILENAME)
    prereg_sha = sha256_bytes(prereg_raw)

    res_a = run_exp_q75a_exact()
    t_a = time.perf_counter() - t0

    t1 = time.perf_counter()
    res_b = run_exp_q75b_real_weights()
    t_b = time.perf_counter() - t1

    t2 = time.perf_counter()
    res_c = run_exp_q75c_es_variance()
    t_c = time.perf_counter() - t2

    tot_s = time.perf_counter() - t0
    arm_verdicts = {
        "EXP-Q75a": res_a["verdict"],
        "EXP-Q75b": res_b["verdict"],
        "EXP-Q75c": res_c["verdict"],
    }
    n_promote = sum(1 for v in arm_verdicts.values() if v == "PROMOTE_TO_STAGE2")
    if n_promote == 3:
        overall = "PROMOTE_ALL_TO_STAGE2"
    elif n_promote > 0:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"

    det_payload = {
        "schema": SCHEMA_VERDICT,
        "track_id": TRACK_ID,
        "prereg_id": "PREREG-W22-GOLDEN-POLYTOPES",
        "prereg_sha256": prereg_sha,
        "arm_verdicts": arm_verdicts,
        "overall_stage1_disposition": overall,
        "execution_policy": {
            "cpu_only": True,
            "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
            "bare_asserts": 0,
            "weights_inside_expedition": 0,
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        },
        "exp_q75a": res_a,
        "exp_q75b": res_b,
        "exp_q75c": res_c,
    }
    det_sha = sha256_bytes(canonical_json_bytes(det_payload))
    return {
        "deterministic_payload_sha256": det_sha,
        "timing_telemetry_non_deterministic": {
            "exp_q75a_s": round(t_a, 3),
            "exp_q75b_s": round(t_b, 3),
            "exp_q75c_s": round(t_c, 3),
            "total_wall_s": round(tot_s, 3),
            "within_10min_budget": tot_s <= 600.0,
        },
        "payload": det_payload,
    }


def check_verdict_file(path_obj: Path) -> dict[str, Any]:
    """Fail-closed validation of STAGE1_VERDICT.json (3x -I bit-identical)."""
    raw = read_regular_bytes_nofollow(path_obj)
    doc = parse_json_bytes_strict(raw, path_obj.name)
    _require(isinstance(doc, dict), "BAD_VERDICT_ROOT", "verdict root must be JSON object")
    for req_key in ("deterministic_payload_sha256", "payload"):
        _require(req_key in doc, "MISSING_VERDICT_KEY", f"missing key {req_key}")
    payload = doc["payload"]
    _require(isinstance(payload, dict), "BAD_PAYLOAD", "payload must be object")
    _require(payload.get("schema") == SCHEMA_VERDICT, "BAD_SCHEMA", f"unexpected schema {payload.get('schema')!r}")
    _require(payload.get("track_id") == TRACK_ID, "BAD_TRACK_ID", f"unexpected track_id {payload.get('track_id')!r}")

    recomputed_sha = sha256_bytes(canonical_json_bytes(payload))
    _require(
        recomputed_sha == doc["deterministic_payload_sha256"],
        "VERDICT_SHA_MISMATCH",
        "deterministic_payload_sha256 mismatch (tampered verdict)",
    )
    prereg_path = TRACK_DIR / PREREG_FILENAME
    if prereg_path.is_file():
        p_sha = sha256_bytes(read_regular_bytes_nofollow(prereg_path))
        _require(payload.get("prereg_sha256") == p_sha, "PREREG_SHA_MISMATCH", "prereg_sha256 mismatch")

    qa = payload["exp_q75a"]
    _require(qa["icosian_group_2I"]["order"] == 120, "BAD_2I_ORDER", "expected 120 icosians")
    _require(qa["icosian_group_2I"]["multiplication_closure_exact"] is True, "BAD_2I_CLOSURE", "closure must be True")
    _require(qa["spherical_designs_exact"]["H4_600cell_2I"]["exact_design_strength_t"] == 11, "BAD_11_DESIGN", "2I must be 11-design")
    _require(qa["moody_patera_e8_bijection"]["explicit_bijection_to_240_canonical_e8"] is True, "BAD_E8_BIJ", "E8 bijection must hold")

    qb = payload["exp_q75b"]
    _require(qb["qwen25_1p5b_syndrome_errors"] == 0, "NONZERO_QWEN_SYN", "Qwen A_16 syndrome error")
    _require(qb["holosphere_v4_syndrome_errors"] == 0, "NONZERO_HS_SYN", "HoloSphere A_16 syndrome error")

    return {
        "status": "PASS",
        "track_id": TRACK_ID,
        "deterministic_payload_sha256": recomputed_sha,
        "arm_verdicts": payload["arm_verdicts"],
        "overall_stage1_disposition": payload["overall_stage1_disposition"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="s181_golden_polytopes.py",
        description="Track S181 (EXP-Q75a/b/c) Golden Polytopes Stage-1 Probe",
        allow_abbrev=False,
    )
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--selftest", action="store_true", help="Run fast pure-Python exact self-test")
    grp.add_argument("--run", action="store_true", help="Execute full EXP-Q75a/b/c Stage-1 suite")
    grp.add_argument("--check", type=str, default=None, help="Strictly verify STAGE1_VERDICT.json")
    parser.add_argument("--out", type=str, default=str(TRACK_DIR / "STAGE1_VERDICT.json"))

    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.selftest:
            out = run_selftest()
            sys.stdout.write(pretty_json_bytes(out).decode("utf-8"))
            return 0
        if args.run:
            verdict_doc = run_all_stage1()
            out_path = Path(args.out)
            atomic_write_bytes(out_path, pretty_json_bytes(verdict_doc))
            summary = {
                "status": "OK",
                "out": out_path.name,
                "deterministic_payload_sha256": verdict_doc["deterministic_payload_sha256"],
                "arm_verdicts": verdict_doc["payload"]["arm_verdicts"],
                "overall_stage1_disposition": verdict_doc["payload"]["overall_stage1_disposition"],
                "timing_s": verdict_doc["timing_telemetry_non_deterministic"],
            }
            sys.stdout.write(pretty_json_bytes(summary).decode("utf-8"))
            return 0
        if args.check is not None:
            res = check_verdict_file(Path(args.check))
            sys.stdout.write(pretty_json_bytes(res).decode("utf-8"))
            return 0
        return 2
    except S181Error as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
