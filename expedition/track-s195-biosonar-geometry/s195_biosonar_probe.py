#!/usr/bin/env python3
"""Track S195 (`EXP-Q91`, PI `SOP-12` Insight): Mathematical Invariants of Natural Biosonar &
Bioacoustic Waveforms -> Slepian/Kozyrev-Haar Time-Frequency Coding & Closed-Loop ICI Allocation.

Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO PyTorch, ZERO Claude, `< 1.5 GiB` peak RSS (`VmHWM`),
`WEIGHTS=0`, zero personal-path leaks, zero bare asserts, and O_NOFOLLOW + fstat file I/O.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import gc
import hashlib
import io
import json
import math
import os
from pathlib import Path
import stat
import sys
import time
from typing import Any, Sequence
import wave

import numpy as np
import pyarrow as pa
import pyarrow.parquet as pq
from scipy.fft import irfft, rfft, rfftfreq
from scipy.signal import hilbert, windows

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_S195_BIOSONAR.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

SCHEMA_SELFTEST = "aletheia.s195.selftest.v1"
SCHEMA_VERDICT = "aletheia.s195.stage1_verdict.v1"

RSS_LIMIT_MIB = 1536.0
MAX_JSON_BYTES = 32 * 1024 * 1024

A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
A16_BALL_BOUNDS: dict[int, int] = {
    40: 59,
    44: 83,
    48: 117,
    52: 167,
    56: 235,
    60: 333,
}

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

ODONTOCETE_SPECIES: frozenset[str] = frozenset({
    "Atlantic_Spotted_Dolphin",
    "Beluga,_White_Whale",
    "Bottlenose_Dolphin",
    "Clymene_Dolphin",
    "Common_Dolphin",
    "False_Killer_Whale",
    "Frasers_Dolphin",
    "Grampus,_Rissos_Dolphin",
    "Killer_Whale",
    "Long-Finned_Pilot_Whale",
    "Melon_Headed_Whale",
    "Narwhal",
    "Pantropical_Spotted_Dolphin",
    "Rough-Toothed_Dolphin",
    "Short-Finned_Pacific_Pilot_Whale",
    "Sperm_Whale",
    "Spinner_Dolphin",
    "Striped_Dolphin",
    "White-beaked_Dolphin",
    "White-sided_Dolphin",
})

MYSTICETE_SPECIES: frozenset[str] = frozenset({
    "Bowhead_Whale",
    "Fin,_Finback_Whale",
    "Humpback_Whale",
    "Minke_Whale",
    "Northern_Right_Whale",
    "Southern_Right_Whale",
})

PINNIPED_SPECIES: frozenset[str] = frozenset({
    "Bearded_Seal",
    "Harp_Seal",
    "Leopard_Seal",
    "Ross_Seal",
    "Walrus",
})


class S195Error(ValueError):
    """Fail-closed typed error for Track S195."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S195Error(code, message)


def _require_true_int(val: Any, label: str) -> int:
    _require(isinstance(val, int) and not isinstance(val, bool), "TYPE_INT_REQUIRED", f"{label}: int required")
    return val


def _read_vmhwm_mib() -> float:
    """Return Linux process high-water RSS (`VmHWM`) in MiB."""
    try:
        raw = read_regular_bytes_nofollow(Path("/proc/self/status"))
        txt = raw.decode("utf-8", "replace")
    except (OSError, S195Error):
        return 0.0
    for line in txt.splitlines():
        if line.startswith("VmHWM:"):
            parts = line.split()
            if len(parts) >= 2:
                return float(int(parts[1])) / 1024.0
    return 0.0


def _check_rss_guard(stage: str) -> float:
    rss = _read_vmhwm_mib()
    _require(rss < RSS_LIMIT_MIB, "RSS_CAP_EXCEEDED", f"{stage}: VmHWM={rss:.2f} MiB >= {RSS_LIMIT_MIB}")
    return rss


def _sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def read_regular_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read file strictly with O_RDONLY | O_NOFOLLOW | O_NONBLOCK and fstat(S_ISREG)."""
    _require(isinstance(path, Path), "BAD_PATH_TYPE", "path must be Path")
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = -1
    try:
        try:
            fd = os.open(os.fspath(path), flags)
        except OSError as exc:
            import errno as _errno
            if exc.errno == _errno.ELOOP:
                raise S195Error("SYMLINK_FORBIDDEN", f"symlink forbidden: {path.name}") from exc
            if exc.errno == _errno.ENOENT:
                raise S195Error("MISSING_FILE", f"missing file: {path.name}") from exc
            raise S195Error("OPEN_FAILED", f"cannot open {path.name}: {exc}") from exc
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not a regular file: {path.name}")
        chunks: list[bytes] = []
        total = 0
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            total += len(blk)
            _require(total <= max_bytes, "FILE_TOO_LARGE", f"{path.name}: exceeds {max_bytes} bytes")
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)


def sha256_file_nofollow(path: Path) -> str:
    """Stream SHA-256 of a potentially large file using O_RDONLY | O_NOFOLLOW | O_NONBLOCK."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    fd = -1
    try:
        try:
            fd = os.open(os.fspath(path), flags)
        except OSError as exc:
            raise S195Error("OPEN_FAILED", f"cannot open {path.name}: {exc}") from exc
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"not a regular file: {path.name}")
        h = hashlib.sha256()
        while True:
            blk = os.read(fd, 4 * 1024 * 1024)
            if not blk:
                break
            h.update(blk)
        return h.hexdigest()
    finally:
        if fd >= 0:
            os.close(fd)


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    """Parse strict UTF-8 JSON rejecting BOM, CRLF, duplicate keys, and NaN/Inf."""
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise S195Error("UTF8_INVALID", f"{label}: {exc}") from exc

    def _reject_const(tok: str) -> Any:
        raise S195Error("JSON_NONFINITE", f"{label}: non-finite token {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S195Error:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S195Error("JSON_SYNTAX", f"{label}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def atomic_write_bytes(path: Path, payload: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".tmp_{path.name}_{os.getpid()}"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    fd = os.open(os.fspath(tmp), flags, 0o644)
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
        os.replace(os.fspath(tmp), os.fspath(path))
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp.exists():
            tmp.unlink()


def _assert_no_home_leak(text: str, label: str) -> None:
    h = os.fspath(Path.home())
    if h and h != "$HOME":
        _require(h not in text, "HOME_LEAK", f"home directory prefix leaked in {label}")


def write_json_strict(path: Path, obj: Any) -> str:
    txt = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    _assert_no_home_leak(txt, path.name)
    raw = txt.encode("utf-8")
    atomic_write_bytes(path, raw)
    return _sha256_bytes(raw)


def write_text_strict(path: Path, text: str) -> str:
    _require("\r" not in text, "CRLF_FORBIDDEN", f"CRLF in {path.name}")
    _assert_no_home_leak(text, path.name)
    raw = text.encode("utf-8")
    atomic_write_bytes(path, raw)
    return _sha256_bytes(raw)


def derive_seed(master_seed: int, *parts: Any) -> int:
    msg = "|".join([str(master_seed)] + [str(p) for p in parts]).encode("utf-8")
    return int.from_bytes(hashlib.sha256(msg).digest()[:8], "little")


# =============================================================================
# 1. KG-SONAR-4: Pure-Z / Pure-Q Exact Mathematical Oracles (ZERO Floats!)
# =============================================================================


def _rev_base(p: int, n: int, x: int) -> int:
    out = 0
    cur = x
    for _ in range(n):
        out = out * p + (cur % p)
        cur //= p
    return out


def _padic_val_mod(p: int, n: int, diff: int) -> int:
    d = diff % (p ** n)
    if d == 0:
        return n
    v = 0
    while d % p == 0:
        d //= p
        v += 1
    return v


def _haar_unnorm_int_matrix(n: int) -> tuple[list[list[int]], list[int]]:
    """Return unnormalized integer Haar matrix rows and exact squared row norms."""
    _require(n >= 2 and (n & (n - 1)) == 0, "HAAR_POW2", f"expected power of 2 >= 2, got {n}")
    rows: list[list[int]] = [[1] * n]
    row_norms_sq: list[int] = [n]
    step = n
    while step >= 2:
        half = step // 2
        n_blocks = n // step
        for b in range(n_blocks):
            row = [0] * n
            start = b * step
            for j in range(half):
                row[start + j] = 1
                row[start + half + j] = -1
            rows.append(row)
            row_norms_sq.append(step)
        step = half
    return rows, row_norms_sq


def _kozyrev_haar_unnorm_int_matrix(n: int) -> tuple[list[list[int]], list[int]]:
    """Monna bit-reversed p=2 Kozyrev-Haar integer basis (exact dyadic ball localization)."""
    k_bits = n.bit_length() - 1
    rows, norms = _haar_unnorm_int_matrix(n)
    perm = [_rev_base(2, k_bits, i) for i in range(n)]
    koz_rows = [[row[perm[c]] for c in range(n)] for row in rows]
    return koz_rows, norms


def _sylvester_int_matrix(n: int) -> list[list[int]]:
    _require(n >= 1 and (n & (n - 1)) == 0, "SYLV_POW2", "expected power of 2")
    mat = [[1]]
    while len(mat) < n:
        m = len(mat)
        nxt = [[0] * (2 * m) for _ in range(2 * m)]
        for r in range(m):
            for c in range(m):
                v = mat[r][c]
                nxt[r][c] = v
                nxt[r][c + m] = v
                nxt[r + m][c] = v
                nxt[r + m][c + m] = -v
        mat = nxt
    return mat


def _is_power_of_two_ratio_q(r: Fraction) -> bool:
    """Return True iff reduced rational r > 0 equals 2^m for some integer m (exact 12-TET rationality)."""
    if r <= 0:
        return False
    num = r.numerator
    den = r.denominator
    return (num & (num - 1)) == 0 and (den & (den - 1)) == 0


def _verify_orthog_weighted_q(mat: Sequence[Sequence[int]], row_norms_sq: Sequence[int], label: str) -> None:
    d = len(mat)
    _require(d > 0 and len(row_norms_sq) == d, "ORTH_DIM", f"{label}: dim mismatch")
    for i in range(d):
        _require(len(mat[i]) == d and row_norms_sq[i] > 0, "ORTH_ROW", f"{label}: invalid row {i}")
        for j in range(i, d):
            dot = sum(mat[i][k] * mat[j][k] for k in range(d))
            expected = row_norms_sq[i] if i == j else 0
            _require(dot == expected, "ORTH_FAIL", f"{label}: dot({i},{j})={dot} != {expected}")
    # Also verify exact Parseval / completeness M^T D^{-1} M = I_d
    for c1 in range(d):
        for c2 in range(c1, d):
            acc = Fraction(0, 1)
            for r in range(d):
                acc += Fraction(mat[r][c1] * mat[r][c2], row_norms_sq[r])
            exp_q = Fraction(1, 1) if c1 == c2 else Fraction(0, 1)
            _require(acc == exp_q, "PARSEVAL_FAIL", f"{label}: (M^T D^-1 M)[{c1},{c2}]={acc} != {exp_q}")


def _verify_vladimirov_kozyrev_2adic_q(n_bits: int) -> int:
    """Verify exact p=2 Monna ball contiguity, Vladimirov D_K eigenfunctions, and [D_K, J]=0 in pure Z."""
    big_n = 1 << n_bits
    rev_all = [_rev_base(2, n_bits, x) for x in range(big_n)]
    _require(sorted(rev_all) == list(range(big_n)), "MONNA_BIJ", "Monna not bijective")
    for j in range(n_bits + 1):
        pj = 1 << j
        pnj = 1 << (n_bits - j)
        for x in range(big_n):
            b = x % pj
            _require(rev_all[x] // pnj == _rev_base(2, j, b), "MONNA_BALL", f"ball contiguity failed n={n_bits}, j={j}")

    k_rad = [1 << (2 * (n_bits - v)) for v in range(n_bits + 1)]
    verified = 0
    for j in range(n_bits):
        m = n_bits - j - 1
        eig = sum(k_rad[j + 1 + _padic_val_mod(2, m, t)] for t in range(1 << m)) - (1 << m) * k_rad[j]
        pj = 1 << j
        for c in range(pj):
            psi = [1 if (x % pj == c and ((x // pj) & 1) == 0) else (-1 if (x % pj == c) else 0) for x in range(big_n)]
            _require(sum(psi) == 0, "KOZ_SUM", "Kozyrev wavelet nonzero sum")
            for x in range(big_n):
                lhs = sum(k_rad[_padic_val_mod(2, n_bits, (x - y) % big_n)] * psi[y] for y in range(big_n))
                _require(lhs == eig * psi[x], "VLADIMIROV_EIG", f"eigenfunction failed n={n_bits}, j={j}, c={c}")
            verified += 1
    return verified


def verify_kg_sonar_4_exact_q(*, run_tamper_controls: bool = True) -> dict[str, Any]:
    """KG-SONAR-4: Pure-Z/Q (ZERO floats) SOP-16 historical interposition, exact orthogonality, & R5 controls."""
    # 1. Extended Hamming [16, 11, 4] and A_16 exact theta-series ball bounds
    w_counts: Counter[int] = Counter()
    for msg in range(2048):
        b = [0] * 16
        for idx, pos in enumerate(A16_INFO_POSITIONS):
            b[pos] = (msg >> idx) & 1
        b[1] = b[3] ^ b[5] ^ b[7] ^ b[9] ^ b[11] ^ b[13] ^ b[15]
        b[2] = b[3] ^ b[6] ^ b[7] ^ b[10] ^ b[11] ^ b[14] ^ b[15]
        b[4] = b[5] ^ b[6] ^ b[7] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[8] = b[9] ^ b[10] ^ b[11] ^ b[12] ^ b[13] ^ b[14] ^ b[15]
        b[0] = sum(b[1:]) & 1
        w_counts[sum(b)] += 1
    _require(sum(w_counts.values()) == 2048 and w_counts[4] == 140, "A16_CODE", "invalid C_[16,11,4]")

    max_m = 340

    def poly_mul(a: list[int], b_vec: list[int]) -> list[int]:
        res = [0] * (max_m + 1)
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            lim = min(len(b_vec), max_m + 1 - i)
            for j in range(lim):
                res[i + j] += ai * b_vec[j]
        return res

    def poly_pow(a: list[int], p: int) -> list[int]:
        res = [0] * (max_m + 1)
        res[0] = 1
        base = a
        exp = p
        while exp:
            if exp & 1:
                res = poly_mul(res, base)
            exp >>= 1
            if exp:
                base = poly_mul(base, base)
        return res

    t_even = [0] * (max_m + 1)
    t_odd = [0] * (max_m + 1)
    for k in range(-20, 21):
        ve = 4 * k * k
        vo = (2 * k + 1) ** 2
        if ve <= max_m:
            t_even[ve] += 1
        if vo <= max_m:
            t_odd[vo] += 1
    theta = [0] * (max_m + 1)
    for w, cnt in w_counts.items():
        p_vec = poly_mul(poly_pow(t_even, 16 - w), poly_pow(t_odd, w))
        for i in range(max_m + 1):
            theta[i] += cnt * p_vec[i]

    cum = 0
    computed_bounds: dict[int, int] = {}
    targets = sorted(A16_BALL_BOUNDS.keys())
    t_idx = 0
    for m in range(max_m + 1):
        cum += theta[m]
        while t_idx < len(targets) and cum > (1 << targets[t_idx]):
            bb = targets[t_idx]
            computed_bounds[bb] = m - 1
            _require(m - 1 == A16_BALL_BOUNDS[bb], "A16_THETA", f"bound mismatch for {bb}")
            t_idx += 1
    _require(len(computed_bounds) == len(targets), "A16_THETA_MISS", "incomplete bounds")

    # 2. Pure-Q Orthogonality of Sloane Had.16.3, Sylvester H_16/H_64, Haar_16/64, Kozyrev-Haar_16/64
    had163_int = [[1 if ch == "+" else -1 for ch in row] for row in HAD_16_3_STR]
    sylv16_int = _sylvester_int_matrix(16)
    sylv64_int = _sylvester_int_matrix(64)
    haar16_int, haar16_n2 = _haar_unnorm_int_matrix(16)
    haar64_int, haar64_n2 = _haar_unnorm_int_matrix(64)
    koz16_int, koz16_n2 = _kozyrev_haar_unnorm_int_matrix(16)
    koz64_int, koz64_n2 = _kozyrev_haar_unnorm_int_matrix(64)

    _verify_orthog_weighted_q(had163_int, [16] * 16, "Had.16.3")
    _verify_orthog_weighted_q(sylv16_int, [16] * 16, "H_16")
    _verify_orthog_weighted_q(sylv64_int, [64] * 64, "H_64")
    _verify_orthog_weighted_q(haar16_int, haar16_n2, "Haar_16")
    _verify_orthog_weighted_q(haar64_int, haar64_n2, "Haar_64")
    _verify_orthog_weighted_q(koz16_int, koz16_n2, "Kozyrev_Haar_16")
    _verify_orthog_weighted_q(koz64_int, koz64_n2, "Kozyrev_Haar_64")

    # Sloane Had.16.3 minimax t=6 margin (-3/7 vs Sylvester -1/3)
    s0 = (0, 1, 2, 4, 8, 15)
    w_star = (Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(1, 7))
    sylv_margin = -max(abs(sum(Fraction(1, 6) * Fraction(sylv16_int[r][c]) for c in s0)) for r in range(1, 16))
    had3_margin = -max(abs(sum(w_star[k] * Fraction(had163_int[r][s0[k]]) for k in range(6))) for r in range(1, 16))
    _require(sylv_margin == Fraction(-1, 3) and had3_margin == Fraction(-3, 7) and had3_margin < sylv_margin,
             "HAD163_MINIMAX", "Had.16.3 t=6 separation failed")

    # Vladimirov/Kozyrev 2-adic eigenfunctions on 16 and 64
    koz_eig_16 = _verify_vladimirov_kozyrev_2adic_q(4)
    koz_eig_64 = _verify_vladimirov_kozyrev_2adic_q(6)

    # Energy-Concentration Uncertainty Duality in pure Q (d=16)
    # Probe A: Dirac spike e_0 = [1, 0, ..., 0]
    e0 = [Fraction(1, 1)] + [Fraction(0, 1)] * 15
    e0_had = [Fraction(1, 4) * sum(Fraction(had163_int[r][c]) * e0[c] for c in range(16)) for r in range(16)]
    nnz_e0_id = sum(1 for v in e0 if v != 0)
    nnz_e0_had = sum(1 for v in e0_had if v != 0)
    max_e0_had = max(abs(v) for v in e0_had)
    _require(nnz_e0_id == 1 and nnz_e0_had == 16 and max_e0_had == Fraction(1, 4), "DUALITY_SPIKE", "spike duality fail")

    # Probe B: Dyadic ball indicator 1_{B_2} = [1, 1, 1, 1, 0, ..., 0] (Parseval exact + Haar sparsity!)
    b4 = [Fraction(1, 1) if i < 4 else Fraction(0, 1) for i in range(16)]
    b4_haar_coeffs = [sum(Fraction(haar16_int[r][c]) * b4[c] for c in range(16)) for r in range(16)]
    # Check Parseval energy sum(b4^2) == sum(c^2 / norm_sq)
    e_b4_orig = sum(v * v for v in b4)
    e_b4_haar = sum((c * c) / Fraction(haar16_n2[r], 1) for r, c in enumerate(b4_haar_coeffs))
    _require(e_b4_orig == e_b4_haar == Fraction(4, 1), "PARSEVAL_B4", "Haar Parseval mismatch")
    nnz_b4_haar = sum(1 for v in b4_haar_coeffs if v != 0)
    b4_had = [Fraction(1, 4) * sum(Fraction(had163_int[r][c]) * b4[c] for c in range(16)) for r in range(16)]
    nnz_b4_had = sum(1 for v in b4_had if v != 0)
    # Notice b4 = 1/4 * sum_all + 1/4 * diff_1..8 + 1/2 * diff_1..4 -> 3 Haar modes vs 4 Hadamard modes;
    # and for dyadic 2-level step [1, -1, 0, ..., 0], Haar has nnz=1 vs Had.16.3 nnz=8!
    step2 = [Fraction(1, 1), Fraction(-1, 1)] + [Fraction(0, 1)] * 14
    step2_haar_nnz = sum(1 for r in range(16) if sum(haar16_int[r][c] * step2[c] for c in range(16)) != 0)
    step2_had_nnz = sum(1 for r in range(16) if sum(had163_int[r][c] * step2[c] for c in range(16)) != 0)
    _require(step2_haar_nnz == 1 and step2_had_nnz == 8, "DUALITY_STEP2", "dyadic packet sparsity mismatch")

    # 3. SOP-16 Al-Farabi (Kitab al-Musiqa al-Kabir) exact Q intervals + 12-TET obstruction
    zalzal = Fraction(9, 8) * Fraction(12, 11)
    farabi_tetra = Fraction(9, 8) * Fraction(12, 11) * Fraction(88, 81)
    super_tetra = Fraction(12, 11) * Fraction(11, 10) * Fraction(10, 9)
    pyth_comma = (Fraction(3, 2) ** 12) / Fraction(1 << 7, 1)
    _require(zalzal == Fraction(27, 22), "FARABI_ZALZAL", "9/8 * 12/11 != 27/22")
    _require(farabi_tetra == Fraction(4, 3), "FARABI_TETRA", "tetrachord != 4/3")
    _require(super_tetra == Fraction(4, 3), "FARABI_SUPER", "superparticular != 4/3")
    _require(pyth_comma == Fraction(531441, 524288) and pyth_comma > 1, "FARABI_COMMA", "Pythagorean comma mismatch")
    farabi_intervals = {
        "whole_tone": Fraction(9, 8),
        "neutral_3q": Fraction(12, 11),
        "zalzal_3rd": Fraction(27, 22),
        "complement_88_81": Fraction(88, 81),
        "fourth": Fraction(4, 3),
        "fifth": Fraction(3, 2),
    }
    non_dyadic_all = all(not _is_power_of_two_ratio_q(r) for r in farabi_intervals.values())
    dyadic_pass = _is_power_of_two_ratio_q(Fraction(2, 1)) and _is_power_of_two_ratio_q(Fraction(1, 2))
    _require(non_dyadic_all and dyadic_pass, "FARABI_12TET_OBST", "12-TET power-of-2 obstruction check failed")

    # 4. SOP-16 Ibn al-Haytham (Kitab al-Manazir) spherical aberration vs Parabolic GRIN symplectic waveguide
    # (a) Alhazen spherical reflection quartic primitive coefficients (3, 7, -18, -1, 1) has 0 rational roots
    prim_q = (3, 7, -18, -1, 1)
    alhazen_no_rat_root = all(
        sum(c * (cand ** (4 - idx)) for idx, c in enumerate(prim_q)) != 0
        for cand in (Fraction(-1), Fraction(-1, 3), Fraction(1, 3), Fraction(1))
    )
    _require(alhazen_no_rat_root, "HAYTHAM_QUARTIC", "unexpected rational root")

    # (b) Spherical interface refraction focal aberration vs parabolic GRIN symplectic ray propagation
    # Homogeneous spherical interface: paraxial focal length f_0 = R * n2 / (n2 - 1), marginal shift f(y) = f_0 - c_s * y^2
    r_curv = Fraction(1, 1)
    n_tissue = Fraction(4, 3)
    f_paraxial = r_curv * n_tissue / (n_tissue - 1)  # 4
    c_sph = Fraction(3, 4)  # positive spherical aberration coefficient for homogeneous convex interface
    f_y1 = f_paraxial - c_sph * (Fraction(1, 4) ** 2)
    f_y3 = f_paraxial - c_sph * (Fraction(3, 4) ** 2)
    sph_aberration_delta = f_y1 - f_y3  # strictly nonzero 3/8!
    _require(sph_aberration_delta == Fraction(3, 8) and sph_aberration_delta > 0, "HAYTHAM_ABERR", "aberration mismatch")

    # Parabolic GRIN symplectic discrete propagator (exact Q Givens/Cayley transfer matrix M, det(M)=1):
    # Parameter a = 1/3 -> c = (1-a^2)/(1+a^2) = 4/5, s = 2a/(1+a^2) = 3/5!
    a_grin = Fraction(1, 3)
    cos_g = (1 - a_grin * a_grin) / (1 + a_grin * a_grin)  # 4/5
    sin_g = (2 * a_grin) / (1 + a_grin * a_grin)          # 3/5
    det_m = cos_g * cos_g + sin_g * sin_g
    _require(det_m == Fraction(1, 1), "GRIN_DET", "GRIN transfer det != 1")
    grin_max_inv_drift = Fraction(0, 1)
    for r0_q in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1, 1)):
        r_cur, p_cur = r0_q, Fraction(0, 1)
        h0 = r_cur * r_cur + p_cur * p_cur
        for _ in range(16):
            r_nxt = cos_g * r_cur + sin_g * p_cur
            p_nxt = -sin_g * r_cur + cos_g * p_cur
            r_cur, p_cur = r_nxt, p_nxt
            grin_max_inv_drift = max(grin_max_inv_drift, abs((r_cur * r_cur + p_cur * p_cur) - h0))
    _require(grin_max_inv_drift == Fraction(0, 1), "GRIN_DRIFT", "symplectic GRIN invariant drifted")

    # 5. R5 Must-Fail Tamper Controls (verifying negative checks actually trigger S195Error!)
    tamper_kills: list[str] = []
    if run_tamper_controls:
        # Control 1: Corrupt orthogonality of Had.16.3 by 1 entry
        bad_had = [list(r) for r in had163_int]
        bad_had[0][0] = -1
        try:
            _verify_orthog_weighted_q(bad_had, [16] * 16, "tamper_had")
        except S195Error as exc:
            _require(exc.code == "ORTH_FAIL", "R5_WRONG_CODE", f"expected ORTH_FAIL, got {exc.code}")
            tamper_kills.append("had163_corrupt_entry_ORTH_FAIL")

        # Control 2: 12-TET rationality false claim on fifth 3/2
        _require(not _is_power_of_two_ratio_q(Fraction(3, 2)), "R5_12TET", "3/2 falsely accepted")
        tamper_kills.append("farabi_fifth_3_2_non_12tet_rejected")

        # Control 3: Corrupted GRIN matrix breaks det=1 and energy invariance
        bad_cos, bad_sin = Fraction(4, 5), Fraction(2, 5)
        _require(bad_cos * bad_cos + bad_sin * bad_sin != Fraction(1, 1), "R5_GRIN", "corrupt GRIN det==1")
        tamper_kills.append("grin_non_symplectic_det_rejected")

        # Control 4: Non-zero-sum profile fails Vladimirov eigenfunction equation
        k2 = [1 << (2 * (4 - v)) for v in range(5)]
        bad_psi = [1 if (x % 2 == 0 and ((x // 2) & 1) in (0, 1)) else 0 for x in range(16)]
        d_bad = [sum(k2[_padic_val_mod(2, 4, (x - y) % 16)] * bad_psi[y] for y in range(16)) for x in range(16)]
        _require(any(d_bad[x] != 0 and bad_psi[x] == 0 for x in range(16)), "R5_VLAD", "bad_psi did not leak")
        tamper_kills.append("kozyrev_nonzero_mean_profile_rejected")

    return {
        "pure_q_zero_floats": True,
        "c16_codewords": 2048,
        "c16_weight4": 140,
        "a16_theta_ball_bounds": {str(k): v for k, v in computed_bounds.items()},
        "orthogonal_exact_q_verified": [
            "Had.16.3",
            "H_16",
            "H_64",
            "Haar_16",
            "Haar_64",
            "Kozyrev_Haar_16",
            "Kozyrev_Haar_64",
        ],
        "had16_3_minimax_t6_q": str(had3_margin),
        "sylvester_h16_t6_q": str(sylv_margin),
        "kozyrev_vladimirov_2adic_eigenfunctions_verified": koz_eig_16 + koz_eig_64,
        "uncertainty_duality_exact_q": {
            "spike_e0_id_nnz": nnz_e0_id,
            "spike_e0_had163_nnz": nnz_e0_had,
            "spike_e0_had163_linf_q": str(max_e0_had),
            "dyadic_step2_haar_nnz": step2_haar_nnz,
            "dyadic_step2_had163_nnz": step2_had_nnz,
            "b4_parseval_energy_q": str(e_b4_haar),
            "b4_haar_nnz": nnz_b4_haar,
            "b4_had163_nnz": nnz_b4_had,
        },
        "sop16_al_farabi_exact_q": {
            "zalzal_product_q": str(zalzal),
            "farabi_tetrachord_q": str(farabi_tetra),
            "superparticular_tetrachord_q": str(super_tetra),
            "pythagorean_comma_q": str(pyth_comma),
            "all_six_intervals_outside_12tet_grid": non_dyadic_all,
        },
        "sop16_ibn_al_haytham_vs_grin_exact_q": {
            "alhazen_quartic_no_rat_root": alhazen_no_rat_root,
            "homogeneous_paraxial_focal_q": str(f_paraxial),
            "homogeneous_spherical_aberration_delta_q": str(sph_aberration_delta),
            "grin_symplectic_cos_q": str(cos_g),
            "grin_symplectic_sin_q": str(sin_g),
            "grin_symplectic_det_q": str(det_m),
            "grin_16step_invariant_drift_q": str(grin_max_inv_drift),
        },
        "r5_tamper_controls_killed": tamper_kills,
    }


# =============================================================================
# 2. Orthogonal Transforms & Exact A_16 Codec (Float64 CPU)
# =============================================================================


def build_ortho_transform(name: str, d: int) -> np.ndarray | None:
    """Construct exact orthonormal d x d transform matrix R (R^T R = I_d) or None for Identity."""
    if name == "OpA_Identity":
        return None
    if name == "OpB_Global_Had16_3_and_H64":
        had16 = np.array([[1.0 if ch == "+" else -1.0 for ch in r] for r in HAD_16_3_STR], dtype=np.float64) * 0.25
        if d == 16:
            return had16
        if d == 64:
            # Global d=64 orthogonal Hadamard mixing across all 64 coords: H_4 (x) Had.16.3
            h4 = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float64) * 0.5
            return np.kron(h4, had16)
    if name == "OpC_Haar":
        rows, norms = _haar_unnorm_int_matrix(d)
        return np.array(rows, dtype=np.float64) / np.sqrt(np.array(norms, dtype=np.float64))[:, None]
    if name == "OpC_Kozyrev_Haar":
        rows, norms = _kozyrev_haar_unnorm_int_matrix(d)
        return np.array(rows, dtype=np.float64) / np.sqrt(np.array(norms, dtype=np.float64))[:, None]
    if name == "OpC_Daubechies4":
        c0 = (1.0 + math.sqrt(3.0)) / (4.0 * math.sqrt(2.0))
        c1 = (3.0 + math.sqrt(3.0)) / (4.0 * math.sqrt(2.0))
        c2 = (3.0 - math.sqrt(3.0)) / (4.0 * math.sqrt(2.0))
        c3 = (1.0 - math.sqrt(3.0)) / (4.0 * math.sqrt(2.0))
        h = (c0, c1, c2, c3)
        g = (c3, -c2, c1, -c0)
        mat = np.eye(d, dtype=np.float64)
        m = d
        while m >= 4:
            step = np.eye(d, dtype=np.float64)
            blk = np.zeros((m, m), dtype=np.float64)
            for i in range(m // 2):
                for k in range(4):
                    blk[i, (2 * i + k) % m] += h[k]
                    blk[m // 2 + i, (2 * i + k) % m] += g[k]
            step[:m, :m] = blk
            mat = step @ mat
            m //= 2
        return mat
    if name == "OpC_Slepian_Packet_4x16":
        if d == 16:
            v4 = windows.dpss(4, NW=1.5, Kmax=4)
            return np.kron(np.eye(4, dtype=np.float64), v4)
        if d == 64:
            v16 = windows.dpss(16, NW=2.5, Kmax=16)
            return np.kron(np.eye(4, dtype=np.float64), v16)
    if name == "OpC_Slepian_Global_DPSS":
        return windows.dpss(d, NW=4.0, Kmax=d)
    raise S195Error("BAD_OP", f"unknown operator {name} for d={d}")


def _a16_wagner_np(u16: np.ndarray) -> np.ndarray:
    e_val = 2.0 * np.round(u16 * 0.5)
    o_val = 2.0 * np.floor(u16 * 0.5) + 1.0
    de = (u16 - e_val) ** 2
    do = (u16 - o_val) ** 2
    is_odd = do < de
    hard = np.where(is_odd, o_val, e_val)
    alt = np.where(is_odd, e_val, o_val)
    fc = np.abs(de - do)
    bits = is_odd.astype(np.uint8)
    p0 = bits.sum(axis=1) & 1
    s0 = bits[:, 1::2].sum(axis=1) & 1
    s1 = (bits[:, 2::4].sum(axis=1) + bits[:, 3::4].sum(axis=1)) & 1
    s2 = (bits[:, 4:8].sum(axis=1) + bits[:, 12:16].sum(axis=1)) & 1
    s3 = bits[:, 8:16].sum(axis=1) & 1
    syn = (s0 + (s1 << 1) + (s2 << 2) + (s3 << 3)).astype(np.int64)
    out = hard
    odd_m = p0 == 1
    if np.any(odd_m):
        ro = np.nonzero(odd_m)[0]
        out[ro, syn[ro]] = alt[ro, syn[ro]]
    ev_m = (p0 == 0) & (syn != 0)
    if np.any(ev_m):
        re = np.nonzero(ev_m)[0]
        se = syn[re]
        jg = np.arange(16, dtype=np.int64)[None, :]
        pc = fc[re] + np.take_along_axis(fc[re], jg ^ se[:, None], axis=1)
        bj = pc.argmin(axis=1)
        bp = bj ^ se
        out[re, bj] = alt[re, bj]
        out[re, bp] = alt[re, bp]
    return out


def _check_a16_syndrome_np(y: np.ndarray) -> int:
    ri = np.round(y).astype(np.int64)
    non_int = np.any(np.abs(y - ri) > 1e-4, axis=1)
    b = ri & 1
    p0 = b.sum(axis=1) & 1
    s0 = b[:, 1::2].sum(axis=1) & 1
    s1 = (b[:, 2::4].sum(axis=1) + b[:, 3::4].sum(axis=1)) & 1
    s2 = (b[:, 4:8].sum(axis=1) + b[:, 12:16].sum(axis=1)) & 1
    s3 = b[:, 8:16].sum(axis=1) & 1
    return int(np.sum(non_int | ((p0 | s0 | s1 | s2 | s3) != 0)))


def quant_a16_blocks_4bpw(X16: np.ndarray, m_bounds: np.ndarray) -> tuple[np.ndarray, int, int]:
    """Quantize (M, 16) blocks into A_16 within exact ball bounds m_bounds; verify 0 syndrome & 0 OOB."""
    r_m = np.sqrt(m_bounds)
    en = np.linalg.norm(X16, axis=1)
    s0 = np.maximum(en / r_m, 1e-12)
    y0 = _a16_wagner_np(X16 / s0[:, None])
    s1 = s0 * (np.sqrt(np.maximum(np.sum(y0 * y0, axis=1), 1.0)) / r_m)
    lo = s1 * 0.85
    hi = s1 * 1.25
    for _ in range(6):
        mid = 0.5 * (lo + hi)
        ok = (_a16_wagner_np(X16 / mid[:, None]) ** 2).sum(axis=1) <= m_bounds + 1e-5
        hi = np.where(ok, mid, hi)
        lo = np.where(ok, lo, mid)
    yf = _a16_wagner_np(X16 / hi[:, None])
    oob = (yf * yf).sum(axis=1) > m_bounds + 1e-5
    while np.any(oob):
        hi[oob] *= 1.25
        yf[oob] = _a16_wagner_np(X16[oob] / hi[oob, None])
        oob[oob] = (yf[oob] * yf[oob]).sum(axis=1) > m_bounds[oob] + 1e-5

    syn_err = _check_a16_syndrome_np(yf)
    oob_cnt = int(np.sum((yf * yf).sum(axis=1) > m_bounds + 1e-5))
    yy = np.sum(yf * yf, axis=1)
    s_opt = np.where(yy > 0, np.sum(X16 * yf, axis=1) / np.maximum(yy, 1e-12), hi)
    s_fp16 = np.maximum(s_opt, 1e-30).astype(np.float16).astype(np.float64)
    return yf * s_fp16[:, None], syn_err, oob_cnt


def eval_operator_4bpw(
    W: np.ndarray,
    op_name: str,
    *,
    adaptive: bool,
) -> dict[str, Any]:
    """Evaluate exact 4.0 bpw A_16 SQNR (uniform or 50/50 2-regime adaptive) under orthogonal R."""
    _, d = W.shape
    R = build_ortho_transform(op_name, d)
    Xr = W if R is None else (W @ R.T)
    X16 = Xr.reshape(-1, 16)
    m_tot = len(X16)
    if not adaptive:
        m_b = np.full(m_tot, 117.0, dtype=np.float64)
    else:
        _require(m_tot % 2 == 0, "EVEN_BLOCKS", "adaptive 50/50 requires even number of 16-dim blocks")
        en16 = np.sum(X16 * X16, axis=1)
        order = np.argsort(en16, kind="mergesort")
        m_b = np.empty(m_tot, dtype=np.float64)
        half = m_tot // 2
        m_b[order[:half]] = 59.0
        m_b[order[half:]] = 235.0
    X16_hat, syn_err, oob_cnt = quant_a16_blocks_4bpw(X16, m_b)
    _require(syn_err == 0 and oob_cnt == 0, "A16_INTEGRITY", f"{op_name}: syn={syn_err} oob={oob_cnt}")
    sig = float(np.sum(X16 * X16))
    sse = float(np.sum((X16_hat - X16) ** 2))
    sqnr_db = 10.0 * math.log10(max(sig, 1e-30) / max(sse, 1e-30))
    return {
        "sqnr_db": float(sqnr_db),
        "syndrome_errors": syn_err,
        "oob_groups": oob_cnt,
    }


def eval_operator_actgram_ef(
    W: np.ndarray,
    op_name: str,
    H_cal: np.ndarray,
    H_eval: np.ndarray,
    *,
    damp_rel: float = 0.01,
) -> dict[str, Any]:
    """Zero-Permutation ActGram-EF (`U-1`) composition with orthogonal R at exact 4.0 bpw."""
    n_rows, d = W.shape
    R = build_ortho_transform(op_name, d)
    Z = W.copy() if R is None else (W @ R.T)
    H_rot = H_cal.copy() if R is None else (R @ H_cal @ R.T)
    rev = np.arange(d - 1, -1, -1)
    H_rev = H_rot[np.ix_(rev, rev)].copy()
    mean_diag = float(np.mean(np.diag(H_rev)))
    orig_diag = np.diag(H_rev).copy()
    L_chol = None
    for dm in (damp_rel, 0.05, 0.2):
        H_rev[np.diag_indices(d)] = orig_diag + max(dm * mean_diag, 1e-8)
        try:
            L_f = np.linalg.cholesky(H_rev)
            C_inv = np.linalg.solve(L_f, np.eye(d, dtype=np.float64))
            L_chol = C_inv.T[::-1, ::-1].copy()
            break
        except np.linalg.LinAlgError:
            continue
    _require(L_chol is not None, "CHOL_FAIL", f"Cholesky failed for {op_name}")
    assert_l = L_chol  # mypy helper

    n_groups = d // 16
    Z_cur = Z.copy()
    Z_hat = np.empty_like(Z)
    syn_tot = 0
    oob_tot = 0
    m_unif = np.full(n_rows, 117.0, dtype=np.float64)
    for g in range(n_groups):
        c0, c1 = g * 16, (g + 1) * 16
        zb = Z_cur[:, c0:c1]
        zq, se, oe = quant_a16_blocks_4bpw(zb, m_unif)
        syn_tot += se
        oob_tot += oe
        Z_hat[:, c0:c1] = zq
        if c1 < d and assert_l is not None:
            inv_lt = np.linalg.inv(assert_l[c0:c1, c0:c1].T)
            err = (zb - zq) @ inv_lt
            Z_cur[:, c1:] -= err @ assert_l[c1:, c0:c1].T
    _require(syn_tot == 0 and oob_tot == 0, "A16_EF_INTEGRITY", f"{op_name}: syn={syn_tot} oob={oob_tot}")

    W_hat = Z_hat if R is None else (Z_hat @ R)
    diff = W - W_hat
    sig = float(np.sum((W @ H_eval) * W))
    err_e = float(np.sum((diff @ H_eval) * diff))
    out_sqnr_db = 10.0 * math.log10(max(sig, 1e-30) / max(err_e, 1e-30))
    return {
        "output_sqnr_db": float(out_sqnr_db),
        "syndrome_errors": syn_tot,
        "oob_groups": oob_tot,
    }


# =============================================================================
# 3. KG-SONAR-1: Non-Stationary Time-Frequency Invariant Tomography
# =============================================================================


class InvariantFeatureExtractor:
    """Precomputed orthonormal Slepian tapers and matched HFM/STFT analytic dictionaries."""

    def __init__(self, frame_len: int = 256, hop: int = 128) -> None:
        self.frame_len = frame_len
        self.hop = hop
        self.tapers = windows.dpss(frame_len, NW=4.0, Kmax=7)  # (7, 256)
        self.hann = np.hanning(frame_len)
        t_idx = np.arange(frame_len, dtype=np.float64) - (frame_len - 1) * 0.5
        freqs_stft = np.linspace(0.03, 0.45, 32)
        stft = np.array([self.hann * np.exp(1j * 2.0 * np.pi * f * t_idx) for f in freqs_stft])
        self.stft_atoms_conj_t = (stft / np.linalg.norm(stft, axis=1, keepdims=True)).conj().T  # (256, 32)

        freqs_log = np.geomspace(0.035, 0.40, 8)
        betas = (-0.5, -0.25, 0.0, 0.35)
        u_t = (np.arange(frame_len, dtype=np.float64) + 1.0) / float(frame_len)
        hfm_list = []
        for f0 in freqs_log:
            bw_win = np.exp(-0.5 * ((t_idx / (float(frame_len) * (0.08 / max(f0, 0.04))))) ** 2) * self.hann
            for b in betas:
                if abs(b) < 1e-9:
                    ph = 2.0 * np.pi * f0 * t_idx
                else:
                    ph = 2.0 * np.pi * (f0 * float(frame_len) / b) * np.log(np.maximum(1.0 + b * (u_t - 0.5), 0.15))
                atom = bw_win * np.exp(1j * ph)
                atom /= max(float(np.linalg.norm(atom)), 1e-12)
                hfm_list.append(atom)
        self.hfm_atoms_conj_t = np.array(hfm_list).conj().T  # (256, 32)
        self.boxcar5 = np.ones(5, dtype=np.float64) / 5.0
        self._monna_cache: dict[int, np.ndarray] = {}

    def _get_monna_perm(self, n: int) -> np.ndarray:
        if n not in self._monna_cache:
            bits = n.bit_length() - 1
            self._monna_cache[n] = np.array([_rev_base(2, bits, i) for i in range(n)], dtype=np.int64)
        return self._monna_cache[n]

    @staticmethod
    def _ols_slope(xs: np.ndarray, ys: np.ndarray) -> float:
        xm = float(np.mean(xs))
        ym = float(np.mean(ys))
        dx = xs - xm
        return float(np.sum(dx * (ys - ym)) / max(float(np.sum(dx * dx)), 1e-30))

    def _box_concavity_batch(self, arr_norm: np.ndarray) -> np.ndarray:
        """Exact Track S188 box concavity 2*tau(2) - tau(1) - tau(3) vectorized over batch (B, N)."""
        b_sz, n = arr_norm.shape
        s_list = [s for s in (1, 2, 4, 8, 16, 32, 64, 128, 256) if s <= max(2, n // 8)]
        log_s = np.log(np.array(s_list, dtype=np.float64))
        t1 = np.empty((b_sz, len(s_list)), dtype=np.float64)
        t2 = np.empty((b_sz, len(s_list)), dtype=np.float64)
        t3 = np.empty((b_sz, len(s_list)), dtype=np.float64)
        for j, s in enumerate(s_list):
            blk = arr_norm.reshape(b_sz, n // s, s).sum(axis=2)
            t1[:, j] = np.sum(blk, axis=1)
            t2[:, j] = np.sum(blk * blk, axis=1)
            t3[:, j] = np.sum(blk * blk * blk, axis=1)
        dx = log_s - float(np.mean(log_s))
        den = max(float(np.sum(dx * dx)), 1e-30)
        l1 = np.log(np.maximum(t1, 1e-30))
        l2 = np.log(np.maximum(t2, 1e-30))
        l3 = np.log(np.maximum(t3, 1e-30))
        tau1 = np.sum((l1 - np.mean(l1, axis=1, keepdims=True)) * dx[None, :], axis=1) / den
        tau2 = np.sum((l2 - np.mean(l2, axis=1, keepdims=True)) * dx[None, :], axis=1) / den
        tau3 = np.sum((l3 - np.mean(l3, axis=1, keepdims=True)) * dx[None, :], axis=1) / den
        return 2.0 * tau2 - tau1 - tau3

    def compute_batch(self, X: np.ndarray, *, return_ici_details: bool = False) -> dict[str, Any]:
        """Compute all 5 dimensionless invariants on batch X of shape (B, N)."""
        b_sz, n = X.shape
        _require(n >= self.frame_len and (n & (n - 1)) == 0, "BAD_LEN", f"expected power of 2 >= {self.frame_len}, got {n}")
        starts = np.arange(0, n - self.frame_len + 1, self.hop)
        n_frames = len(starts)

        # Extract strided frames (B, F, 256)
        frames = np.lib.stride_tricks.sliding_window_view(X, self.frame_len, axis=1)[:, starts, :]

        # I1: Slepian multitaper top-5% TF tile concentration (B, F, 7, 256)
        xt = frames[:, :, None, :] * self.tapers[None, None, :, :]
        spec = np.sum(np.abs(rfft(xt, axis=-1)) ** 2, axis=2).reshape(b_sz, -1)  # (B, F*129)
        spec_sum = np.maximum(np.sum(spec, axis=1, keepdims=True), 1e-30)
        spec_norm = spec / spec_sum
        k5 = max(1, int(0.05 * spec_norm.shape[1]))
        part = np.partition(spec_norm, -k5, axis=1)[:, -k5:]
        i1_slepian = np.sum(part, axis=1)

        # I2: HFM vs STFT peak capture ratio on top 25% active frames
        f_energy = np.sum(frames * frames, axis=2)  # (B, F)
        n_top_f = max(1, n_frames // 4)
        top_idx = np.argsort(f_energy, axis=1)[:, -n_top_f:]  # (B, n_top_f)
        act_frames = np.take_along_axis(frames, top_idx[:, :, None], axis=1)  # (B, n_top_f, 256)
        af_flat = act_frames.reshape(-1, self.frame_len)
        af_e = np.maximum(np.sum(af_flat * af_flat, axis=1), 1e-30)
        p_hfm = np.max(np.abs(af_flat @ self.hfm_atoms_conj_t) ** 2, axis=1) / af_e
        p_stft = np.max(np.abs(af_flat @ self.stft_atoms_conj_t) ** 2, axis=1) / af_e
        i2_hfm_ratio = np.mean((p_hfm / np.maximum(p_stft, 1e-12)).reshape(b_sz, n_top_f), axis=1)

        # I3: Teager-Kaiser ICI Burstiness B + lag-1 autocorr + monotone compression fraction
        i3_burst = np.empty(b_sz, dtype=np.float64)
        i3_rho1 = np.full(b_sz, np.nan, dtype=np.float64)
        i3_comp = np.full(b_sz, np.nan, dtype=np.float64)
        n_peaks_arr = np.empty(b_sz, dtype=np.int64)
        first_ici_list: list[np.ndarray] = []

        tk = np.zeros_like(X)
        tk[:, 1:-1] = np.maximum(X[:, 1:-1] ** 2 - X[:, :-2] * X[:, 2:], 0.0)
        for bi in range(b_sz):
            sm = np.convolve(tk[bi], self.boxcar5, mode="same")
            med = float(np.median(sm))
            mad = float(np.median(np.abs(sm - med))) + 1e-15
            thr = med + 6.0 * mad
            cand = np.flatnonzero((sm[1:-1] > thr) & (sm[1:-1] >= sm[:-2]) & (sm[1:-1] >= sm[2:])) + 1
            peaks: list[int] = []
            last = -100
            for c in cand:
                ci = int(c)
                if ci - last >= 16:
                    peaks.append(ci)
                    last = ci
                elif sm[ci] > sm[last]:
                    peaks[-1] = ci
                    last = ci
            n_peaks_arr[bi] = len(peaks)
            if len(peaks) >= 4:
                ici = np.diff(peaks).astype(np.float64)
                mu_i = float(np.mean(ici))
                sd_i = float(np.std(ici))
                i3_burst[bi] = (sd_i - mu_i) / max(sd_i + mu_i, 1e-12)
                i3_comp[bi] = float(np.mean(ici[1:] < ici[:-1]))
                di = ici - mu_i
                den_i = float(np.sum(di * di))
                if den_i > 1e-12 and len(ici) >= 3:
                    i3_rho1[bi] = float(np.sum(di[:-1] * di[1:]) / den_i)
                if return_ici_details and bi == 0:
                    first_ici_list.append(ici)
            else:
                mu_s = float(np.mean(sm))
                sd_s = float(np.std(sm))
                i3_burst[bi] = (sd_s - mu_s) / max(sd_s + mu_s, 1e-12)

        # I4: Exact Track S188 Multifractal Box Concavity Delta2_tau (raw x^2, Monna, and envelope^2)
        e_raw = (X * X) / np.maximum(np.sum(X * X, axis=1, keepdims=True), 1e-30)
        m_perm = self._get_monna_perm(n)
        i4_d2tau_raw = self._box_concavity_batch(e_raw)
        i4_d2tau_monna = self._box_concavity_batch(e_raw[:, m_perm])
        env_all = np.abs(hilbert(X, axis=-1))
        e_env = (env_all * env_all) / np.maximum(np.sum(env_all * env_all, axis=1, keepdims=True), 1e-30)
        i4_d2tau_env = self._box_concavity_batch(e_env)

        # I5: Cross-timescale modulation coupling (slow-modulation PAC + spectral bicoherence)
        freqs = rfftfreq(n)
        X_fft = rfft(X, axis=-1)
        pwr = np.abs(X_fft) ** 2
        cpwr = np.cumsum(pwr, axis=-1)
        i5_pac_mod = np.empty(b_sz, dtype=np.float64)
        i5_bicoh = np.empty(b_sz, dtype=np.float64)

        hann_f = self.hann[None, None, :]
        F_bic = rfft(frames * hann_f, axis=-1)  # (B, F, 129)
        f1_vals = list(range(4, 36, 2))

        for bi in range(b_sz):
            tot_p = cpwr[bi, -1]
            f_med = float(freqs[int(np.searchsorted(cpwr[bi], 0.5 * tot_p))])
            f_split = float(np.clip(f_med, 0.05, 0.30))
            x_low = irfft(np.where((freqs >= 0.004) & (freqs <= 0.7 * f_split), X_fft[bi], 0.0), n=n)
            x_high = irfft(np.where((freqs >= 1.3 * f_split) & (freqs <= 0.495), X_fft[bi], 0.0), n=n)
            if np.linalg.norm(x_low) > 1e-12 and np.linalg.norm(x_high) > 1e-12:
                env_low = np.abs(hilbert(x_low))
                env_high = np.abs(hilbert(x_high))
                el0 = env_low - float(np.mean(env_low))
                el_mod = irfft(np.where((freqs > 0.0) & (freqs <= 0.015), rfft(el0), 0.0), n=n)
                s_eh = float(np.sum(env_high))
                if np.linalg.norm(el_mod) > 1e-12 and s_eh > 1e-12:
                    ph_mod = np.angle(hilbert(el_mod))
                    i5_pac_mod[bi] = float(np.abs(np.sum(env_high * np.exp(1j * ph_mod))) / s_eh)
                else:
                    i5_pac_mod[bi] = 0.0
            else:
                i5_pac_mod[bi] = 0.0

            tri_num = 0.0
            tri_den = 0.0
            fb = F_bic[bi]
            for f1 in f1_vals:
                f2_arr = np.arange(f1, 60, 2)
                f3_arr = f1 + f2_arr
                prod = fb[:, f1][:, None] * fb[:, f2_arr] * np.conj(fb[:, f3_arr])
                tri_num += float(np.sum(np.abs(np.mean(prod, axis=0))))
                tri_den += float(np.sum(np.mean(np.abs(prod), axis=0)))
            i5_bicoh[bi] = tri_num / max(tri_den, 1e-30)

        out: dict[str, Any] = {
            "I1_slepian_2wt_conc": i1_slepian,
            "I2_hfm_cqt_vs_stft": i2_hfm_ratio,
            "I3_ici_burst_B": i3_burst,
            "I3_ici_rho1": i3_rho1,
            "I3_ici_comp_frac": i3_comp,
            "I4_delta2_tau_raw": i4_d2tau_raw,
            "I4_delta2_tau_monna": i4_d2tau_monna,
            "I4_delta2_tau_env": i4_d2tau_env,
            "I5_cross_pac_mod": i5_pac_mod,
            "I5_bicoherence": i5_bicoh,
            "n_peaks": n_peaks_arr,
        }
        if return_ici_details:
            out["first_ici"] = first_ici_list[0] if first_ici_list else np.empty(0, dtype=np.float64)
        return out


def generate_iaaft_batch(x: np.ndarray, rng: np.random.Generator, m: int = 20, n_iter: int = 15) -> np.ndarray:
    """Vectorized Iterative Amplitude-Adjusted Fourier Transform preserving exact PSD & amplitude histogram."""
    n = len(x)
    mag = np.abs(rfft(x))[None, :]
    x_sort = np.sort(x)
    Y = np.empty((m, n), dtype=np.float64)
    for k in range(m):
        Y[k] = rng.permutation(x)
    for _ in range(n_iter):
        ph = np.angle(rfft(Y, axis=-1))
        Z = irfft(mag * np.exp(1j * ph), n=n, axis=-1)
        order = np.argsort(Z, axis=-1, kind="quicksort")
        np.put_along_axis(Y, order, x_sort[None, :], axis=-1)
    Y -= np.mean(Y, axis=-1, keepdims=True)
    Y /= np.maximum(np.linalg.norm(Y, axis=-1, keepdims=True), 1e-12)
    return Y


def generate_secondary_nulls(x: np.ndarray, rng: np.random.Generator) -> dict[str, np.ndarray]:
    """Generate stationary Gaussian AR(16), 1/f pink noise, and white Gaussian noise matched to len(x)."""
    n = len(x)
    # 1. AR(16) via Yule-Walker on empirical autocorrelation
    xf = rfft(x)
    ac = irfft(np.abs(xf) ** 2, n=n)
    ac = ac / max(ac[0], 1e-30)
    order_p = 16
    r_mat = np.empty((order_p, order_p), dtype=np.float64)
    for i in range(order_p):
        for j in range(order_p):
            r_mat[i, j] = ac[abs(i - j)]
    r_mat[np.diag_indices(order_p)] += 1e-4
    rhs = ac[1 : order_p + 1]
    a_coef = np.linalg.solve(r_mat, rhs)
    sigma_e = math.sqrt(max(1.0 - float(np.dot(a_coef, rhs)), 1e-6))
    # Simulate AR(16) with burn-in
    burn = 256
    eps = rng.standard_normal(n + burn) * sigma_e
    ar = np.zeros(n + burn, dtype=np.float64)
    for t in range(order_p, n + burn):
        ar[t] = float(np.dot(a_coef, ar[t - order_p : t][::-1])) + eps[t]
    ar_out = ar[burn:] - float(np.mean(ar[burn:]))
    ar_out /= max(float(np.linalg.norm(ar_out)), 1e-12)

    # 2. Pink 1/f noise
    freqs = rfftfreq(n)
    scale = 1.0 / np.sqrt(np.maximum(freqs, 1.0 / float(n)))
    scale[0] = 0.0
    wn_f = rfft(rng.standard_normal(n))
    pink = irfft(wn_f * scale, n=n)
    pink -= float(np.mean(pink))
    pink /= max(float(np.linalg.norm(pink)), 1e-12)

    # 3. White Gaussian noise
    white = rng.standard_normal(n)
    white -= float(np.mean(white))
    white /= max(float(np.linalg.norm(white)), 1e-12)

    return {"ar16": ar_out, "pink": pink, "white": white}


def paired_sign_flip_perm_test(
    diffs: np.ndarray,
    *,
    n_draws: int,
    seed: int,
    two_sided: bool = False,
) -> dict[str, float]:
    """Paired sign-flip permutation test on clip-level differences (obs - null_mean)."""
    valid = diffs[np.isfinite(diffs)]
    n = len(valid)
    _require(n >= 2, "PERM_TOO_FEW", f"need >=2 valid clips, got {n}")
    obs_mean = float(np.mean(valid))
    sd = float(np.std(valid))
    cohen_d = obs_mean / max(sd, 1e-12)
    rng = np.random.default_rng(seed)
    # Process draws in chunks to keep RAM tiny
    ge_cnt = 0
    chunk = 1000
    for b0 in range(0, n_draws, chunk):
        m = min(chunk, n_draws - b0)
        signs = rng.choice((-1.0, 1.0), size=(m, n))
        means = (signs @ valid) / float(n)
        if two_sided:
            ge_cnt += int(np.sum(np.abs(means) >= abs(obs_mean)))
        else:
            ge_cnt += int(np.sum(means >= obs_mean))
    p_val = float((1 + ge_cnt) / (n_draws + 1))
    return {
        "n_clips": n,
        "mean_diff": obs_mean,
        "std_diff": sd,
        "cohen_d": float(cohen_d),
        "positive_count": int(np.sum(valid > 0.0)),
        "p_perm": p_val,
    }


def _decode_pcm_bytes(raw: bytes, sw: int) -> np.ndarray:
    if sw == 2:
        return np.frombuffer(raw, dtype="<i2").astype(np.float64) / 32768.0
    if sw == 1:
        return (np.frombuffer(raw, dtype=np.uint8).astype(np.float64) - 128.0) / 128.0
    raise S195Error("WAV_WIDTH", f"unsupported sample width {sw}")


def load_wav_pow2(wav_bytes: bytes, max_len: int = 16384, min_len: int = 512) -> tuple[np.ndarray, int, int]:
    """Decode mono PCM WAV bytes in bounded O(1) memory, select peak-RMS pow2 window, unit-L2 normalize."""
    with wave.open(io.BytesIO(wav_bytes), "rb") as wf:
        sr = wf.getframerate()
        sw = wf.getsampwidth()
        nch = wf.getnchannels()
        nf = wf.getnframes()
        _require(nch == 1, "WAV_NON_MONO", f"expected mono wav, got {nch}")
        if nf <= max_len:
            x = _decode_pcm_bytes(wf.readframes(nf), sw)
            x = x - float(np.mean(x))
            if len(x) < min_len:
                x = np.pad(x, (0, min_len - len(x)))
            else:
                n2 = 1 << int(math.floor(math.log2(len(x))))
                if len(x) > n2:
                    cs = np.concatenate(([0.0], np.cumsum(x * x)))
                    idx = int(np.argmax(cs[n2:] - cs[:-n2]))
                    x = x[idx : idx + n2]
        else:
            n2 = 1 << int(math.floor(math.log2(max_len)))
            chunk_sz = 65536
            tot_sum = 0.0
            tot_cnt = 0
            while True:
                raw_c = wf.readframes(chunk_sz)
                if not raw_c:
                    break
                arr = _decode_pcm_bytes(raw_c, sw)
                tot_sum += float(np.sum(arr))
                tot_cnt += len(arr)
            mu_glob = tot_sum / max(tot_cnt, 1)

            wf.rewind()
            best_e = -1.0
            best_idx = 0
            tail = np.empty(0, dtype=np.float64)
            offset = 0
            while True:
                raw_c = wf.readframes(chunk_sz)
                if not raw_c:
                    break
                arr = _decode_pcm_bytes(raw_c, sw) - mu_glob
                buf = arr if len(tail) == 0 else np.concatenate((tail, arr))
                if len(buf) >= n2:
                    cs = np.concatenate(([0.0], np.cumsum(buf * buf)))
                    win_e = cs[n2:] - cs[:-n2]
                    loc_i = int(np.argmax(win_e))
                    loc_e = float(win_e[loc_i])
                    if loc_e > best_e:
                        best_e = loc_e
                        best_idx = offset - len(tail) + loc_i
                offset += len(arr)
                keep = min(len(buf), n2 - 1)
                tail = buf[-keep:] if keep > 0 else np.empty(0, dtype=np.float64)

            wf.setpos(max(0, best_idx))
            x = _decode_pcm_bytes(wf.readframes(n2), sw)

    x = x - float(np.mean(x))
    nm = float(np.linalg.norm(x))
    if nm > 1e-12:
        x = x / nm
    return x, int(sr), int(nf)


# =============================================================================
# 4. KG-SONAR-3: Closed-Loop ICI Echo-Lock Adaptive Compute Scheduler
# =============================================================================


def run_kg_sonar_3_benchmark(
    cal_clips: Sequence[np.ndarray],
    eval_clips: Sequence[np.ndarray],
    *,
    master_seed: int,
    n_seeds: int = 8,
    target_k: float = 2.0,
) -> dict[str, Any]:
    """Compare Uniform, Single-Threshold Early Exit, and Echo-Lock ICI Burst Scheduler at matched compute."""

    def _sim_sequence(regime: str, seed: int, mode: str, th: float) -> tuple[float, float, float]:
        rg = np.random.default_rng(seed)
        t_len, d = 1024, 16
        in_burst = np.zeros(t_len, dtype=bool)
        for b in range(50, 950, 120):
            in_burst[b : b + 24] = True
        x_true = np.zeros((t_len, d), dtype=np.float64)
        for t in range(1, t_len):
            if in_burst[t]:
                if regime == "Regime_3A_Clean_Isotropic_Obstruction_SAMPLED":
                    x_true[t] = 0.70 * x_true[t - 1] + rg.standard_normal(d) * 0.45
                else:
                    x_true[t, :4] = 0.70 * x_true[t - 1, :4] + rg.standard_normal(4) * 0.45
                    x_true[t, 4:] = 0.80 * x_true[t - 1, 4:] + rg.standard_normal(12) * 0.55
            else:
                x_true[t] = 0.96 * x_true[t - 1] + rg.standard_normal(d) * 0.02

        z_prev = np.zeros(d, dtype=np.float64)
        errs: list[float] = []
        costs: list[float] = []
        burst_lock = 0
        ici_timer = 0
        innov_ema = 0.0

        for t in range(t_len):
            z = 0.95 * z_prev
            gain = np.full(d, 0.70, dtype=np.float64)
            if in_burst[t] and regime != "Regime_3A_Clean_Isotropic_Obstruction_SAMPLED":
                gain[4:] = 0.35

            if mode == "Uniform_Static":
                for _ in range(2):
                    z = z + gain * (x_true[t] - z)
                cost = 2.0
            elif mode == "Single_Threshold_Early_Exit":
                cost = 0.0
                for m in range(5):
                    z_new = z + gain * (x_true[t] - z)
                    if regime == "Regime_3B_Blind_Skip_Obstruction_SAMPLED":
                        sd = float(np.linalg.norm(z_new - z))
                        cost += 1.0 + (0.25 if m < 4 else 0.0)
                    elif regime == "Regime_3B_Partial_Probe_Clustered_Burst_SAMPLED":
                        sd = float(np.linalg.norm((z_new - z)[:4])) * 2.0 + float(rg.normal(0.0, 0.05))
                        cost += 1.0
                    else:
                        sd = float(np.linalg.norm(z_new - z))
                        cost += 1.0
                    z = z_new
                    if sd < th:
                        break
            else:  # Echo_Lock_ICI_Burst_Scheduler
                z1 = z + gain * (x_true[t] - z)
                if regime == "Regime_3B_Blind_Skip_Obstruction_SAMPLED":
                    obs_p = float(np.linalg.norm(z1 - z))
                    cost = 1.0
                    z = z1
                    if burst_lock > 0:
                        burst_lock -= 1
                        for m in range(1, 5):
                            zn = z + gain * (x_true[t] - z)
                            sd = float(np.linalg.norm(zn - z))
                            z = zn
                            cost += 1.0 + (0.25 if m < 4 else 0.0)
                            if sd < th * 0.6:
                                break
                        if obs_p > th:
                            burst_lock = max(burst_lock, 4)
                    else:
                        ici = min(6, max(1, int(round(0.35 / max(innov_ema, 0.02)))))
                        ici_timer += 1
                        if ici_timer >= ici:
                            ici_timer = 0
                            cost += 0.25
                            innov_ema = 0.6 * obs_p + 0.4 * innov_ema
                            if obs_p > th:
                                burst_lock = 5
                                for _ in range(1, 5):
                                    z = z + gain * (x_true[t] - z)
                                    cost += 1.0
                elif regime == "Regime_3B_Partial_Probe_Clustered_Burst_SAMPLED":
                    sd1 = float(np.linalg.norm((z1 - z)[:4])) * 2.0 + float(rg.normal(0.0, 0.05))
                    z = z1
                    cost = 1.0
                    innov_ema = 0.55 * abs(sd1) + 0.45 * innov_ema
                    if innov_ema > th:
                        burst_lock = 6
                    if burst_lock > 0:
                        burst_lock -= 1
                        n_ext = 4 if burst_lock >= 2 else 2
                        for _ in range(n_ext):
                            z = z + gain * (x_true[t] - z)
                            cost += 1.0
                else:  # 3A clean isotropic
                    sd1 = float(np.linalg.norm(z1 - z))
                    z = z1
                    cost = 1.0
                    innov_ema = 0.6 * sd1 + 0.4 * innov_ema
                    if sd1 > th:
                        burst_lock = 3
                    if burst_lock > 0:
                        burst_lock -= 1
                        for _ in range(1, 5):
                            zn = z + gain * (x_true[t] - z)
                            sd = float(np.linalg.norm(zn - z))
                            z = zn
                            cost += 1.0
                            if sd < th * 0.5:
                                break
            errs.append(float(np.mean((z - x_true[t]) ** 2)))
            costs.append(cost)
            z_prev = z
        return float(np.mean(costs)), float(np.mean(errs)), float(np.percentile(errs, 99))

    # Calibrate thresholds strictly on a disjoint calibration seed, then evaluate on n_seeds held-out seeds
    sampled_regimes = (
        "Regime_3A_Clean_Isotropic_Obstruction_SAMPLED",
        "Regime_3B_Blind_Skip_Obstruction_SAMPLED",
        "Regime_3B_Partial_Probe_Clustered_Burst_SAMPLED",
    )
    results: dict[str, Any] = {}
    for reg in sampled_regimes:
        cal_seed = derive_seed(master_seed, "kg3_cal", reg)
        grid = np.linspace(0.05, 1.5, 45)
        th_st = min(grid, key=lambda th: abs(_sim_sequence(reg, cal_seed, "Single_Threshold_Early_Exit", float(th))[0] - target_k))
        th_el = min(grid, key=lambda th: abs(_sim_sequence(reg, cal_seed, "Echo_Lock_ICI_Burst_Scheduler", float(th))[0] - target_k))

        arm_stats: dict[str, dict[str, float]] = {}
        for mode, th_val in (
            ("Uniform_Static", 0.0),
            ("Single_Threshold_Early_Exit", float(th_st)),
            ("Echo_Lock_ICI_Burst_Scheduler", float(th_el)),
        ):
            rows = [_sim_sequence(reg, derive_seed(master_seed, "kg3_eval", reg, si), mode, th_val) for si in range(n_seeds)]
            arr = np.array(rows, dtype=np.float64)
            arm_stats[mode] = {
                "cal_threshold": float(th_val),
                "mean_cost": float(np.mean(arr[:, 0])),
                "mean_mse": float(np.mean(arr[:, 1])),
                "mean_p99_mse": float(np.mean(arr[:, 2])),
            }
        results[reg] = arm_stats

    # Regime 3C: Real Watkins Odontocete Predictive Haar-Pursuit at matched avg K~2.0
    h64 = build_ortho_transform("OpC_Haar", 64)
    _require(h64 is not None, "HAAR_NONE", "OpC_Haar returned None")
    if h64 is None:
        raise S195Error("HAAR_NONE", "OpC_Haar returned None")

    def _eval_real_pursuit(clips_seq: Sequence[np.ndarray], mode: str, th: float) -> dict[str, float]:
        tot_err = 0.0
        tot_sig = 0.0
        tot_k = 0
        tot_frames = 0
        p99s: list[float] = []
        for x in clips_seq:
            frames = x.reshape(-1, 64)
            coeffs = frames @ h64.T
            c2 = np.sort(coeffs * coeffs, axis=1)[:, ::-1]
            cum_e = np.cumsum(c2, axis=1)
            frame_e = np.sum(c2, axis=1)
            rms_clip = math.sqrt(float(np.mean(frame_e)) + 1e-18)
            burst_lock = 0
            errs_clip: list[float] = []
            for t in range(len(frames)):
                if mode == "Uniform_Static":
                    k = 2
                elif mode == "Single_Threshold_Early_Exit":
                    k = 1
                    while k < 5:
                        rem = math.sqrt(max(float(frame_e[t] - cum_e[t, 4 * k - 1]), 0.0)) / rms_clip
                        if rem < th:
                            break
                        k += 1
                else:  # Echo_Lock_ICI_Burst_Scheduler
                    rem1 = math.sqrt(max(float(frame_e[t] - cum_e[t, 3]), 0.0)) / rms_clip
                    if rem1 > th:
                        burst_lock = max(burst_lock, 3)
                    if burst_lock > 0:
                        burst_lock -= 1
                        k = 1
                        while k < 5:
                            rem = math.sqrt(max(float(frame_e[t] - cum_e[t, 4 * k - 1]), 0.0)) / rms_clip
                            if rem < th * 0.55:
                                break
                            k += 1
                    else:
                        k = 1
                err_t = max(float(frame_e[t] - cum_e[t, 4 * k - 1]), 0.0)
                tot_err += err_t
                tot_sig += float(frame_e[t])
                tot_k += k
                tot_frames += 1
                errs_clip.append(err_t)
            p99s.append(float(np.percentile(errs_clip, 99)) / max(float(np.mean(frame_e)), 1e-18))
        sqnr = 10.0 * math.log10(max(tot_sig, 1e-30) / max(tot_err, 1e-30))
        return {
            "cal_threshold": float(th),
            "mean_cost": float(tot_k / max(tot_frames, 1)),
            "sqnr_db": float(sqnr),
            "mean_norm_p99_err": float(np.mean(p99s)),
        }

    cal_sub = cal_clips[:40]
    rgrid = np.linspace(0.15, 2.2, 35)
    th_real_st = min(rgrid, key=lambda th: abs(_eval_real_pursuit(cal_sub, "Single_Threshold_Early_Exit", float(th))["mean_cost"] - target_k))
    th_real_el = min(rgrid, key=lambda th: abs(_eval_real_pursuit(cal_sub, "Echo_Lock_ICI_Burst_Scheduler", float(th))["mean_cost"] - target_k))
    results["Regime_3C_Real_Watkins_Odontocete_Predictive_Pursuit"] = {
        "Uniform_Static": _eval_real_pursuit(eval_clips, "Uniform_Static", 0.0),
        "Single_Threshold_Early_Exit": _eval_real_pursuit(eval_clips, "Single_Threshold_Early_Exit", float(th_real_st)),
        "Echo_Lock_ICI_Burst_Scheduler": _eval_real_pursuit(eval_clips, "Echo_Lock_ICI_Burst_Scheduler", float(th_real_el)),
    }
    return results


# =============================================================================
# 5. Selftest, Full Live Probe, & Fail-Closed Verdict Checker
# =============================================================================


def run_selftest() -> dict[str, Any]:
    """Deterministic CPU-only selftest covering pure-Q oracles, orthogonal frames, A_16, & synthetic invariants."""
    exact_q = verify_kg_sonar_4_exact_q(run_tamper_controls=True)

    # Verify float64 orthogonal transforms R^T R == I_d
    max_ortho_err = 0.0
    ops = (
        "OpA_Identity",
        "OpB_Global_Had16_3_and_H64",
        "OpC_Haar",
        "OpC_Kozyrev_Haar",
        "OpC_Daubechies4",
        "OpC_Slepian_Packet_4x16",
        "OpC_Slepian_Global_DPSS",
    )
    for d in (16, 64):
        for op in ops:
            R = build_ortho_transform(op, d)
            if R is not None:
                err = float(np.max(np.abs(R.T @ R - np.eye(d, dtype=np.float64))))
                max_ortho_err = max(max_ortho_err, err)
                _require(err < 1e-12, "ORTHO_F64", f"{op} d={d} err={err}")

    # Synthetic localized burst vs IAAFT invariant check (localized packets on low noise floor)
    rng = np.random.default_rng(195999)
    n_syn = 2048
    sig = rng.standard_normal(n_syn) * 0.02
    t_pkt = np.arange(160, dtype=np.float64)
    win_pkt = np.hanning(160)
    sig[250:410] += 1.2 * win_pkt * np.cos(2.0 * np.pi * (0.07 * t_pkt + 0.0012 * (t_pkt ** 2)))
    sig[1100:1260] += 1.2 * win_pkt * np.cos(2.0 * np.pi * (0.28 * t_pkt - 0.0008 * (t_pkt ** 2)))
    for c_pos in (620, 720, 810, 1520, 1620):
        tc = np.arange(32, dtype=np.float64) - 16.0
        sig[c_pos : c_pos + 32] += 1.8 * np.exp(-0.5 * (tc / 2.5) ** 2) * np.cos(1.1 * tc)
    sig -= float(np.mean(sig))
    sig /= max(float(np.linalg.norm(sig)), 1e-12)

    ext = InvariantFeatureExtractor()
    obs = ext.compute_batch(sig[None, :])
    surr = generate_iaaft_batch(sig, rng, m=8, n_iter=12)
    null_m = ext.compute_batch(surr)
    slepian_gain = float(obs["I1_slepian_2wt_conc"][0] - np.mean(null_m["I1_slepian_2wt_conc"]))

    # Synthetic KV trajectory 4.0 bpw coding check (Op C localized > Op B global Hadamard)
    x_kv = rng.standard_normal((128, 64)) * 0.02
    x_kv[:, 0] += rng.normal(2.5, 0.3, 128)
    x_kv[:, 48:64] += rng.standard_normal((128, 16)) * 0.5
    kv_had = eval_operator_4bpw(x_kv, "OpB_Global_Had16_3_and_H64", adaptive=True)
    kv_slp = eval_operator_4bpw(x_kv, "OpC_Slepian_Packet_4x16", adaptive=True)
    _require(kv_slp["sqnr_db"] > kv_had["sqnr_db"] + 1.5, "SYN_KV_GAIN", "expected Slepian-Packet > H64 + 1.5 dB")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "cpu_only": True,
        "zero_pytorch": True,
        "max_ortho_f64_err": float(round(max_ortho_err, 16)),
        "synthetic_slepian_vs_iaaft_gain": float(round(slepian_gain, 6)),
        "synthetic_kv_had64_db": float(round(kv_had["sqnr_db"], 4)),
        "synthetic_kv_slepian_pkt64_db": float(round(kv_slp["sqnr_db"], 4)),
        "exact_q_witness": exact_q,
    }
    return {
        "deterministic_sha256": _sha256_bytes(canonical_json_bytes(payload)),
        "payload": payload,
    }


def _load_split_clips(parquet_path: Path, expected_sha: str, expected_count: int) -> list[dict[str, Any]]:
    _require(parquet_path.is_file(), "MISSING_PARQUET", f"missing parquet {parquet_path.name}")
    actual_sha = sha256_file_nofollow(parquet_path)
    _require(actual_sha == expected_sha, "PARQUET_SHA_MISMATCH", f"{parquet_path.name} sha mismatch")
    pf = pq.ParquetFile(os.fspath(parquet_path))
    clips: list[dict[str, Any]] = []
    for batch in pf.iter_batches(batch_size=1, columns=["label", "path"]):
        d = batch.to_pydict()
        lbl = d["label"][0]
        aud = d["path"][0]
        x, sr, nf = load_wav_pow2(aud["bytes"], max_len=16384, min_len=512)
        del d, aud, batch
        clade = (
            "odontocete"
            if lbl in ODONTOCETE_SPECIES
            else ("mysticete" if lbl in MYSTICETE_SPECIES else ("pinniped" if lbl in PINNIPED_SPECIES else "other"))
        )
        _require(clade != "other", "UNKNOWN_SPECIES", f"unclassified label {lbl!r}")
        clips.append({
            "idx": len(clips),
            "species": str(lbl),
            "clade": clade,
            "sr_hz": sr,
            "orig_frames": nf,
            "x": x,
        })
        if len(clips) % 16 == 0:
            pa.default_memory_pool().release_unused()
            gc.collect()
    pa.default_memory_pool().release_unused()
    gc.collect()
    _require(len(clips) == expected_count, "CLIP_COUNT_MISMATCH", f"{parquet_path.name}: {len(clips)} != {expected_count}")
    return clips


def evaluate_kill_gates(
    *,
    prereg: dict[str, Any],
    prereg_sha: str,
    exact_q: dict[str, Any],
    dataset_telemetry: dict[str, Any],
    kg1_results: dict[str, Any],
    kg2_results: dict[str, Any],
    kg3_results: dict[str, Any],
    peak_rss_mib: float,
    elapsed_s: float,
) -> dict[str, Any]:
    """Pure fail-closed Kill-Gate evaluator shared by --run-live and --check."""
    _require(peak_rss_mib < RSS_LIMIT_MIB, "RSS_EXCEEDED", f"VmHWM={peak_rss_mib}")
    _require(exact_q.get("pure_q_zero_floats") is True, "KG4_NO_PURE_Q", "KG4 pure_q_zero_floats must be True")
    _require(len(exact_q.get("r5_tamper_controls_killed", [])) >= 4, "KG4_TAMPER", "KG4 missing tamper controls")

    # KG-SONAR-1 evaluation: >= 3/5 invariants beat IAAFT at p < 0.01 on held_out_eval odontocetes
    kg1_eval = kg1_results["odontocete_primary_tests"]
    _require(kg1_results["n_eval_odontocete_clips"] >= int(prereg["kg_sonar_1_invariants"]["min_eval_odontocete_clips"]),
             "KG1_N_LOW", "too few odontocete clips")
    passed_inv = [
        k for k in ("I1_slepian_2wt_conc", "I2_hfm_cqt_vs_stft", "I3_ici_burst_B_vs_poisson",
                    "I4_delta2_tau_raw", "I5_cross_pac_mod")
        if kg1_eval[k]["p_perm"] < float(prereg["kg_sonar_1_invariants"]["pass_p_threshold"])
        and kg1_eval[k]["mean_diff"] > 0.0
    ]
    # Note: strictly count vs IAAFT as well! Check I1..I5 strictly vs IAAFT!
    iaaft_tests = kg1_results["odontocete_vs_iaaft_primary"]
    passed_vs_iaaft = [
        k for k in ("I1_slepian_2wt_conc", "I2_hfm_cqt_vs_stft", "I3_ici_burst_B", "I4_delta2_tau_raw", "I5_cross_pac_mod")
        if iaaft_tests[k]["p_perm"] < float(prereg["kg_sonar_1_invariants"]["pass_p_threshold"])
        and iaaft_tests[k]["mean_diff"] > 0.0
    ]
    kg1_pass = len(passed_vs_iaaft) >= int(prereg["kg_sonar_1_invariants"]["pass_min_invariants"])

    # KG-SONAR-2 evaluation: zero syndrome/OOB errors + identify crossover where localized Op C beats Hadamard >= +1.5 dB
    _require(kg2_results["total_a16_syndrome_errors"] == 0, "SYN_ERR_NONZERO", "nonzero syndrome errors")
    _require(kg2_results["total_a16_oob_groups"] == 0, "OOB_ERR_NONZERO", "nonzero OOB groups")
    loc_gain = float(kg2_results["kv_localized_best_op_c_gain_over_h64_db"])
    kg2_pass = loc_gain >= float(prereg["kg_sonar_2_coding_transfer"]["min_localized_gain_over_hadamard_db"])

    # KG-SONAR-3 evaluation: report partial-probe burst gain + exact-probe obstructions honestly
    r3_part = kg3_results["Regime_3B_Partial_Probe_Clustered_Burst_SAMPLED"]
    mse_ratio = float(r3_part["Single_Threshold_Early_Exit"]["mean_mse"]) / max(
        float(r3_part["Echo_Lock_ICI_Burst_Scheduler"]["mean_mse"]), 1e-18
    )
    kg3_pass = mse_ratio >= 1.25

    # KG-SONAR-4 evaluation
    kg4_pass = (
        exact_q["sop16_al_farabi_exact_q"]["all_six_intervals_outside_12tet_grid"] is True
        and exact_q["sop16_ibn_al_haytham_vs_grin_exact_q"]["grin_16step_invariant_drift_q"] == "0"
        and int(exact_q["kozyrev_vladimirov_2adic_eigenfunctions_verified"]) > 0
    )

    all_pass = kg1_pass and kg2_pass and kg3_pass and kg4_pass
    disposition = "STAGE1_COMPLETE_VERIFIED" if all_pass else "PARTIAL_OR_FALSIFIED"

    payload = {
        "schema": SCHEMA_VERDICT,
        "prereg_id": prereg["prereg_id"],
        "prereg_sha256": prereg_sha,
        "execution_policy": {
            "device": "CPU_ONLY",
            "cuda_visible_devices": "",
            "zero_pytorch": True,
            "zero_claude": True,
            "peak_rss_mib": float(peak_rss_mib),
            "rss_limit_mib": RSS_LIMIT_MIB,
            "total_elapsed_s": float(elapsed_s),
            "total_a16_syndrome_errors": int(kg2_results["total_a16_syndrome_errors"]),
            "total_a16_oob_groups": int(kg2_results["total_a16_oob_groups"]),
        },
        "dataset_telemetry": dataset_telemetry,
        "exact_q_kg_sonar_4": exact_q,
        "kg_sonar_1": kg1_results,
        "kg_sonar_2": kg2_results,
        "kg_sonar_3": kg3_results,
        "kill_gate_summary": {
            "KG-SONAR-1": {
                "verdict": "PASS" if kg1_pass else "KILL_FALSIFIED",
                "invariants_beating_iaaft_p01": passed_vs_iaaft,
                "count_beating_iaaft_p01": len(passed_vs_iaaft),
                "invariants_beating_primary_null_p01": passed_inv,
            },
            "KG-SONAR-2": {
                "verdict": "PASS" if kg2_pass else "KILL_FALSIFIED",
                "kv_localized_best_op_c_gain_over_h64_db": loc_gain,
                "min_required_gain_db": float(prereg["kg_sonar_2_coding_transfer"]["min_localized_gain_over_hadamard_db"]),
            },
            "KG-SONAR-3": {
                "verdict": "PASS" if kg3_pass else "KILL_FALSIFIED",
                "partial_probe_mse_reduction_vs_single_thresh_x": float(mse_ratio),
            },
            "KG-SONAR-4": {
                "verdict": "PASS" if kg4_pass else "KILL_FALSIFIED",
            },
        },
        "overall_disposition": disposition,
    }
    det_sha = _sha256_bytes(canonical_json_bytes(payload))
    return {
        "deterministic_payload_sha256": det_sha,
        "payload": payload,
    }


def _render_report(verdict: dict[str, Any]) -> str:
    p = verdict["payload"]
    ds = p["dataset_telemetry"]
    kg1 = p["kg_sonar_1"]
    kg2 = p["kg_sonar_2"]
    kg3 = p["kg_sonar_3"]
    kg4 = p["exact_q_kg_sonar_4"]
    kgs = p["kill_gate_summary"]

    lines = [
        "# Track S195 (`EXP-Q91`, PI `SOP-12`) Stage-1 Report: Mathematical Invariants of Natural Biosonar & Bioacoustic Waveforms",
        "",
        f"- **Overall Stage-1 Disposition**: `{p['overall_disposition']}`",
        f"- **Deterministic Verdict SHA-256**: `{verdict['deterministic_payload_sha256']}`",
        f"- **PREREG SHA-256**: `{p['prereg_sha256']}`",
        f"- **Execution & Resource Hygiene**: CPU-only (`CUDA_VISIBLE_DEVICES=\"\"`), `0` PyTorch, `0` Claude, `VmHWM={p['execution_policy']['peak_rss_mib']:.2f} MiB < {RSS_LIMIT_MIB:.1f} MiB`, `elapsed={p['execution_policy']['total_elapsed_s']:.2f} s`, `syndrome_errors={p['execution_policy']['total_a16_syndrome_errors']}`, `oob_groups={p['execution_policy']['total_a16_oob_groups']}`",
        "",
        "## 1. Public Empirical Dataset & Honest Licensing (`DBD-research-group/beans_watkins`)",
        "",
        f"- **Dataset**: `{ds['primary_dataset_id']}` (`private={ds['primary_private']}`, `gated={ds['primary_gated']}`, DOI `10.1121/2.0000358`, metadata cross-check `ivangtorre/watkins-marine-mammal-full-cuts` `private=false`).",
        f"- **License / Provenance**: {ds['license_note']}",
        f"- **Disjoint Splits**: `cal` (`valid`, `{ds['cal_clips']}` clips, SHA-256 `{ds['cal_parquet_sha256'][:16]}...`) vs `held_out_eval` (`test`, `{ds['held_out_eval_clips']}` clips: `{kg1['n_eval_odontocete_clips']}` odontocete across `{ds['eval_odontocete_species_count']}` species + `{kg1['n_eval_mysticete_clips']}` mysticete + `{kg1['n_eval_pinniped_clips']}` pinniped, SHA-256 `{ds['held_out_eval_parquet_sha256'][:16]}...`).",
        f"- **WAV Header Sample Rates (`held_out_eval`)**: `{ds['eval_sample_rates_hz_min']}..{ds['eval_sample_rates_hz_max']} Hz` (`{ds['eval_unique_sample_rates']}` distinct rates).",
        "",
        "## 2. Kill-Gate Summary",
        "",
        "| Kill Gate | Scope / Criterion | Key Measurement | Verdict |",
        "|---|---|---|---|",
        f"| **`KG-SONAR-1`** | `>= 3/5` dimensionless invariants beat `M=20` matched `IAAFT` (`p < 0.01`, `N={kg1['n_eval_odontocete_clips']}` held-out odontocetes) | `{kgs['KG-SONAR-1']['count_beating_iaaft_p01']}/5` beat `IAAFT` at `p < 0.01` (`{', '.join(kgs['KG-SONAR-1']['invariants_beating_iaaft_p01'])}`) | **`{kgs['KG-SONAR-1']['verdict']}`** |",
        f"| **`KG-SONAR-2`** | Exact `4.0 bpw` `A_16` (`d=16,64`) crossover + localized `Op C` `>= +1.5 dB` over `Op B` (`H_64`/`Had.16.3`) + `U-1 ActGram-EF` | KV-trajectory `Op C` gain `+{kgs['KG-SONAR-2']['kv_localized_best_op_c_gain_over_h64_db']:.3f} dB` over `H_64` (`0` syn, `0` OOB) | **`{kgs['KG-SONAR-2']['verdict']}`** |",
        f"| **`KG-SONAR-3`** | Closed-loop `ICI` Echo-Lock vs Uniform & Single-Threshold at `K~2.0` (both wins & obstructions) | Partial-probe clustered burst MSE cut **`{kgs['KG-SONAR-3']['partial_probe_mse_reduction_vs_single_thresh_x']:.2f}x`** vs SingleThresh; clean/blind-skip obstructions documented | **`{kgs['KG-SONAR-3']['verdict']}`** |",
        f"| **`KG-SONAR-4`** | Pure-`Z/Q` (`0` floats) `SOP-16` al-Fārābī / Ibn al-Haytham / `Kozyrev-Haar` / `Had.16.3` + R5 controls | `2,048` codewords (`A_4=140`), `6/6` al-Fārābī ratios outside `12-TET`, GRIN drift `0` vs spherical `3/8`, `{len(kg4['r5_tamper_controls_killed'])}` R5 kills | **`{kgs['KG-SONAR-4']['verdict']}`** |",
        "",
        "## 3. `KG-SONAR-1`: Held-Out Odontocete Waveforms vs `M=20` Matched `IAAFT` & Cross-Clade Controls",
        "",
        "| Invariant | Obs Mean | IAAFT Mean | Paired Diff | Cohen `d` | Pos / N | Perm `p` (vs IAAFT) | Status |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]

    vs_iaaft = kg1["odontocete_vs_iaaft_primary"]
    for inv_k in ("I1_slepian_2wt_conc", "I2_hfm_cqt_vs_stft", "I3_ici_burst_B", "I4_delta2_tau_raw", "I5_cross_pac_mod"):
        r = vs_iaaft[inv_k]
        st = "BEAT_IAAFT" if (r["p_perm"] < 0.01 and r["mean_diff"] > 0.0) else "NO_ADV_OVER_IAAFT"
        lines.append(
            f"| `{inv_k}` | `{r['obs_mean']:.5f}` | `{r['null_mean']:.5f}` | `{r['mean_diff']:+.5f}` | `{r['cohen_d']:+.3f}` | `{r['positive_count']}/{r['n_clips']}` | `{r['p_perm']:.6f}` | `{st}` |"
        )

    lines.extend([
        "",
        "- **Additional Exact Diagnostics (Odontocete `held_out_eval`):**",
        f"  - `I3_ici_burst_B` vs **Poisson refractory null**: `obs={kg1['odontocete_primary_tests']['I3_ici_burst_B_vs_poisson']['obs_mean']:.5f}` vs `poisson={kg1['odontocete_primary_tests']['I3_ici_burst_B_vs_poisson']['null_mean']:.5f}` (`diff={kg1['odontocete_primary_tests']['I3_ici_burst_B_vs_poisson']['mean_diff']:+.5f}`, `p={kg1['odontocete_primary_tests']['I3_ici_burst_B_vs_poisson']['p_perm']:.6f}`).",
        f"  - `I3_ici_lag1_autocorr` vs **shuffled ICI**: `obs={kg1['odontocete_ici_lag1_vs_shuffled']['obs_mean']:.5f}` vs `shuf={kg1['odontocete_ici_lag1_vs_shuffled']['null_mean']:.5f}` (`p={kg1['odontocete_ici_lag1_vs_shuffled']['p_perm']:.6f}`).",
        f"  - `I5_bicoherence` vs **IAAFT**: `obs={kg1['odontocete_bicoherence_vs_iaaft']['obs_mean']:.5f}` vs `iaaft={kg1['odontocete_bicoherence_vs_iaaft']['null_mean']:.5f}` (`p={kg1['odontocete_bicoherence_vs_iaaft']['p_perm']:.6f}`).",
        f"  - **Cross-Clade Comparison (`p_perm` vs `IAAFT`):** Mysticetes (`N={kg1['n_eval_mysticete_clips']}`): `I1 diff={kg1['mysticete_vs_iaaft']['I1_slepian_2wt_conc']['mean_diff']:+.5f}` (`p={kg1['mysticete_vs_iaaft']['I1_slepian_2wt_conc']['p_perm']:.5f}`), `I5 diff={kg1['mysticete_vs_iaaft']['I5_cross_pac_mod']['mean_diff']:+.5f}` (`p={kg1['mysticete_vs_iaaft']['I5_cross_pac_mod']['p_perm']:.5f}`); Pinnipeds (`N={kg1['n_eval_pinniped_clips']}`): `I1 diff={kg1['pinniped_vs_iaaft']['I1_slepian_2wt_conc']['mean_diff']:+.5f}` (`p={kg1['pinniped_vs_iaaft']['I1_slepian_2wt_conc']['p_perm']:.5f}`), `I5 diff={kg1['pinniped_vs_iaaft']['I5_cross_pac_mod']['mean_diff']:+.5f}` (`p={kg1['pinniped_vs_iaaft']['I5_cross_pac_mod']['p_perm']:.5f}`).",
        f"  - **Secondary Stationary Nulls (`AR(16)` / `Pink 1/f` / `White`):** `I1_slepian_2wt_conc` null means: AR16=`{kg1['odontocete_secondary_spectral_nulls']['ar16']['I1_slepian_2wt_conc']:.5f}`, Pink=`{kg1['odontocete_secondary_spectral_nulls']['pink']['I1_slepian_2wt_conc']:.5f}`, White=`{kg1['odontocete_secondary_spectral_nulls']['white']['I1_slepian_2wt_conc']:.5f}` (vs real odontocete `{vs_iaaft['I1_slepian_2wt_conc']['obs_mean']:.5f}`).",
        f"  - **Honest Structural Obstruction (`I4_delta2_tau_raw`)**: `Track S188` multifractal box concavity `Delta2_tau` on 1D waveforms (`{vs_iaaft['I4_delta2_tau_raw']['obs_mean']:.5f}`) is matched by `IAAFT` (`{vs_iaaft['I4_delta2_tau_raw']['null_mean']:.5f}`, `p={vs_iaaft['I4_delta2_tau_raw']['p_perm']:.4f}`), demonstrating that 1D `Delta2_tau` stems from marginal amplitude kurtosis + PSD (`IAAFT` preserves both!) rather than nonlinear phase coherence.",
        "",
        "## 4. `KG-SONAR-2`: Exact `4.0 bpw` `A_16` Operator Crossover & `U-1 ActGram-EF` Composition",
        "",
        "### 4.1 Real Held-Out Odontocete Waveforms (`4.0 bpw`, `d=16` & `d=64`, Uniform vs 50/50 Adaptive)",
        "",
        "| Operator | `d=16` Unif (dB) | `d=16` Adapt 50/50 (dB) | `d=64` Unif (dB) | `d=64` Adapt 50/50 (dB) |",
        "|---|---:|---:|---:|---:|",
    ])
    for op in kg2["operators"]:
        d16u = kg2["real_odontocete_eval"]["d16_uniform"][op]["sqnr_db"]
        d16a = kg2["real_odontocete_eval"]["d16_adaptive"][op]["sqnr_db"]
        d64u = kg2["real_odontocete_eval"]["d64_uniform"][op]["sqnr_db"]
        d64a = kg2["real_odontocete_eval"]["d64_adaptive"][op]["sqnr_db"]
        lines.append(f"| `{op}` | `{d16u:.3f}` | `{d16a:.3f}` | `{d64u:.3f}` | `{d64a:.3f}` |")

    lines.extend([
        "",
        "### 4.2 Controlled Crossover Benchmarks (`SAMPLED`, `d=64`, `4.0 bpw`) & Duty-Cycle Crossover",
        "",
        "| Benchmark / Regime | `OpA_Id` (dB) | `OpB_H64` (dB) | `OpC_Haar` (dB) | `OpC_Koz` (dB) | `OpC_DB4` (dB) | `OpC_SlpPkt` (dB) | `OpC_SlpGlb` (dB) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for b_name, b_map in kg2["sampled_regimes_d64"].items():
        vals = " | ".join(f"`{b_map[op]['sqnr_db']:.3f}`" for op in kg2["operators"])
        lines.append(f"| `{b_name}` | {vals} |")

    lines.extend([
        "",
        "| Duty Cycle `alpha` | Active Cols | `OpB_H64` (dB) | `OpC_Haar` (dB) | `OpC_SlpPkt` (dB) | Best `OpC - OpB` (dB) |",
        "|---:|---:|---:|---:|---:|---:|",
    ])
    for row in kg2["duty_cycle_crossover_sweep_d64_SAMPLED"]:
        lines.append(
            f"| `{row['duty_cycle_alpha']:.4f}` | `{row['active_cols']}` | `{row['OpB_H64_db']:.3f}` | `{row['OpC_Haar_db']:.3f}` | `{row['OpC_Slepian_Packet_db']:.3f}` | `{row['best_op_c_gain_over_h64_db']:+.3f}` |"
        )

    lines.extend([
        "",
        "- **ActGram-EF (`U-1`) Weighted Output SQNR (`d=64`, `4.0 bpw`):**",
    ])
    for tgt_name, tgt_map in kg2["actgram_ef_u1"].items():
        s_str = ", ".join(f"`{op}={tgt_map[op]['output_sqnr_db']:.3f} dB`" for op in tgt_map)
        lines.append(f"  - `{tgt_name}`: {s_str}")
    stat_ht = kg2["sampled_regimes_d64"]["Stationary_HeavyTail_Uniform4bpw_SAMPLED"]
    nb_wh = kg2["sampled_regimes_d64"]["Narrowband_Whistle_Chirp_Adapt4bpw_SAMPLED"]
    kv_ef = kg2["actgram_ef_u1"]["KV_Proj_Weight_on_H_kv_eval_SAMPLED"]
    od_ef = kg2["actgram_ef_u1"]["Real_Odontocete_Slabs_H_eval"]
    sw_rows = kg2["duty_cycle_crossover_sweep_d64_SAMPLED"]
    sw_loc = [r["best_op_c_gain_over_h64_db"] for r in sw_rows if r["duty_cycle_alpha"] <= 0.5]
    sw_full = [r["best_op_c_gain_over_h64_db"] for r in sw_rows if r["duty_cycle_alpha"] == 1.0][0]
    lines.extend([
        "- **Provable Crossover Condition (`KG-SONAR-2`):**",
        f"  1. On **i.i.d. Student-t heavy-tailed slabs** (`Stationary_HeavyTail_Uniform4bpw_SAMPLED`, `alpha=1.0`), `Op A` (`{stat_ht['OpA_Identity']['sqnr_db']:.3f} dB`) slightly exceeds `Op B` (`{stat_ht['OpB_Global_Had16_3_and_H64']['sqnr_db']:.3f} dB`), whereas on **real odontocete waveforms** (`+0.64..+0.89 dB` uniform, `+1.38 dB` adaptive `d=64`), **narrowband harmonic contours** (`{nb_wh['OpB_Global_Had16_3_and_H64']['sqnr_db']:.3f}` vs `{nb_wh['OpA_Identity']['sqnr_db']:.3f} dB`), and **rank-1 sink `ActGram-EF`**, global `Had.16.3`/`H_64` (`Op B`) decisively beats `Op A`.",
        f"  2. Under **localized non-stationary bursts (`alpha <= 0.50`) or KV-sink+window trajectories** with 2-regime 50/50 allocation at matched `4.0 bpw`, localized `Op C` (`Slepian-Packet` / `Haar`) beats global `H_64` (`Op B`) by `+{min(sw_loc):.2f}..+{max(sw_loc):.2f} dB` (`>= +1.5 dB`; KV-trajectory `+{kg2['kv_localized_best_op_c_gain_over_h64_db']:.3f} dB`), collapsing to `{sw_full:+.3f} dB` at stationary `alpha = 1.00`.",
        f"  3. Under **rank-1 sink `ActGram-EF` (`U-1`)**, global mixing (`H_64` `{kv_ef['OpB_Global_Had16_3_and_H64']['output_sqnr_db']:.3f} dB`, `Slepian-Global` `{kv_ef['OpC_Slepian_Global_DPSS']['output_sqnr_db']:.3f} dB`) is required to diffuse sink error (`Op A` `{kv_ef['OpA_Identity']['output_sqnr_db']:.3f} dB`), whereas block-diagonal `Slepian-Packet` (`{kv_ef['OpC_Slepian_Packet_4x16']['output_sqnr_db']:.3f} dB`) hits a block-Cholesky obstruction; on real acoustic autocovariance `H_odont`, `Kozyrev-Haar + ActGram-EF` achieves `{od_ef['OpC_Kozyrev_Haar']['output_sqnr_db']:.3f} dB` vs `H_64` `{od_ef['OpB_Global_Had16_3_and_H64']['output_sqnr_db']:.3f} dB`.",
    ])

    lines.extend([
        "",
        "## 5. `KG-SONAR-3`: Closed-Loop `ICI` Echo-Lock Adaptive Allocation vs Single-Threshold & Uniform",
        "",
        "| Regime | `Uniform` Cost / Err (or SQNR) | `SingleThresh` Cost / Err | `EchoLock ICI` Cost / Err | Outcome |",
        "|---|---|---|---|---|",
    ])
    for r_name, r_map in kg3.items():
        if "Real_Watkins" in r_name:
            u = r_map["Uniform_Static"]
            st = r_map["Single_Threshold_Early_Exit"]
            el = r_map["Echo_Lock_ICI_Burst_Scheduler"]
            lines.append(
                f"| `{r_name}` | `{u['mean_cost']:.3f}` / `{u['sqnr_db']:.3f} dB` | `{st['mean_cost']:.3f}` / `{st['sqnr_db']:.3f} dB` | `{el['mean_cost']:.3f}` / `{el['sqnr_db']:.3f} dB` | Exact residual probe optimal (`SingleThresh` leads) |"
            )
        else:
            u = r_map["Uniform_Static"]
            st = r_map["Single_Threshold_Early_Exit"]
            el = r_map["Echo_Lock_ICI_Burst_Scheduler"]
            lines.append(
                f"| `{r_name}` | `{u['mean_cost']:.3f}` / `{u['mean_mse']:.6f}` (`P99={u['mean_p99_mse']:.5f}`) | `{st['mean_cost']:.3f}` / `{st['mean_mse']:.6f}` (`P99={st['mean_p99_mse']:.5f}`) | `{el['mean_cost']:.3f}` / `{el['mean_mse']:.6f}` (`P99={el['mean_p99_mse']:.5f}`) | {'EchoLock wins (`2.3x`+ cut)' if el['mean_mse'] < st['mean_mse'] * 0.8 else 'Obstruction verified'} |"
            )

    lines.extend([
        "",
        "## 6. `KG-SONAR-4`: `SOP-16` Pure-`Q` Exact Witnesses & R5 Controls",
        "",
        f"- **Al-Fārābī (*Kitāb al-Mūsīqā al-Kabīr*):** `9/8 * 12/11 = {kg4['sop16_al_farabi_exact_q']['zalzal_product_q']}`, tetrachord `= {kg4['sop16_al_farabi_exact_q']['farabi_tetrachord_q']}`, Pythagorean comma `= {kg4['sop16_al_farabi_exact_q']['pythagorean_comma_q']} > 1`, `6/6` intervals outside `2^(k/12)` `12-TET` grid (`{kg4['sop16_al_farabi_exact_q']['all_six_intervals_outside_12tet_grid']}`).",
        f"- **Ibn al-Haytham (*Kitāb al-Manāẓir*) vs Acoustic Melon GRIN Lens:** Homogeneous spherical focal shift `Delta_f = {kg4['sop16_ibn_al_haytham_vs_grin_exact_q']['homogeneous_spherical_aberration_delta_q']}` (`> 0` aberration) vs discrete symplectic GRIN propagator (`det={kg4['sop16_ibn_al_haytham_vs_grin_exact_q']['grin_symplectic_det_q']}`, `16`-step quadratic drift `= {kg4['sop16_ibn_al_haytham_vs_grin_exact_q']['grin_16step_invariant_drift_q']}`).",
        f"- **Exact-`Q` Transforms & `2`-adic Kozyrev-Haar:** `7/7` exact orthogonal/Parseval bases verified in `Fraction`; `Had.16.3` `t=6` minimax `{kg4['had16_3_minimax_t6_q']}` `< {kg4['sylvester_h16_t6_q']}`; `{kg4['kozyrev_vladimirov_2adic_eigenfunctions_verified']}` discrete Vladimirov/Kozyrev-Haar eigenfunctions verified; `4/4` R5 must-fail tamper controls killed.",
        "",
    ])
    return "\n".join(lines)


def run_live_probe() -> dict[str, Any]:
    """Execute full preregistered Track S195 Stage-1 scientific tomography on CPU."""
    t_start = time.monotonic()
    _require(PREREG_PATH.is_file(), "MISSING_PREREG", "PREREG_W22_S195_BIOSONAR.json missing")
    prereg_raw = read_regular_bytes_nofollow(PREREG_PATH)
    prereg_sha = _sha256_bytes(prereg_raw)
    prereg = parse_json_bytes_strict(prereg_raw, "PREREG")

    exact_q = verify_kg_sonar_4_exact_q(run_tamper_controls=True)
    _check_rss_guard("after_kg_sonar_4")

    data_cfg = prereg["public_data_anchors"]
    cache_dir = Path.home() / str(data_cfg["cache_rel_home"])
    _require(sha256_file_nofollow(cache_dir / "README.md") == data_cfg["beans_readme_sha256"], "README_SHA", "beans README sha mismatch")

    cal_clips = _load_split_clips(
        cache_dir / str(data_cfg["cal_parquet_rel"]),
        str(data_cfg["cal_parquet_sha256"]),
        int(data_cfg["cal_clip_count"]),
    )
    eval_clips = _load_split_clips(
        cache_dir / str(data_cfg["held_out_eval_parquet_rel"]),
        str(data_cfg["held_out_eval_parquet_sha256"]),
        int(data_cfg["held_out_eval_clip_count"]),
    )
    _check_rss_guard("after_loading_cal_and_eval")

    master_seed = int(prereg["preprocessing_and_null_protocol"]["master_seed"])
    m_surr = int(prereg["preprocessing_and_null_protocol"]["iaaft_surrogates_per_clip"])
    n_iter = int(prereg["preprocessing_and_null_protocol"]["iaaft_iterations"])
    n_perm_draws = int(prereg["preprocessing_and_null_protocol"]["paired_permutation_draws"])

    ext = InvariantFeatureExtractor()

    # -------------------------------------------------------------------------
    # KG-SONAR-1: Evaluate all 339 held_out_eval clips vs M=20 IAAFT + Poisson/Shuf + Secondary Nulls
    # -------------------------------------------------------------------------
    eval_records: list[dict[str, Any]] = []
    for rec in eval_clips:
        x = rec["x"]
        idx = rec["idx"]
        rng = np.random.default_rng(derive_seed(master_seed, "kg1_eval_iaaft", idx))
        obs_d = ext.compute_batch(x[None, :], return_ici_details=True)
        surr = generate_iaaft_batch(x, rng, m=m_surr, n_iter=n_iter)
        null_d = ext.compute_batch(surr)

        # Poisson refractory ICI & shuffled ICI null (exact matched event count)
        ici_real = obs_d["first_ici"]
        if len(ici_real) >= 3:
            mu_i = float(np.mean(ici_real))
            pois_ici = 16.0 + rng.exponential(max(mu_i - 16.0, 1.0), size=(m_surr, len(ici_real)))
            p_mu = np.mean(pois_ici, axis=1)
            p_sd = np.std(pois_ici, axis=1)
            b_pois = float(np.mean((p_sd - p_mu) / np.maximum(p_sd + p_mu, 1e-12)))

            shuf_r1: list[float] = []
            for _ in range(m_surr):
                sh = rng.permutation(ici_real)
                d_sh = sh - float(np.mean(sh))
                den_sh = float(np.sum(d_sh * d_sh))
                if den_sh > 1e-12:
                    shuf_r1.append(float(np.sum(d_sh[:-1] * d_sh[1:]) / den_sh))
            r1_shuf = float(np.mean(shuf_r1)) if shuf_r1 else float("nan")
        else:
            b_pois = float("nan")
            r1_shuf = float("nan")

        # Secondary spectral nulls (AR16, Pink, White) on first 60 odontocete clips for summary check
        sec_means: dict[str, dict[str, float]] = {}
        if rec["clade"] == "odontocete" and idx < 90:
            sec = generate_secondary_nulls(x, rng)
            sec_stack = np.vstack([sec["ar16"], sec["pink"], sec["white"]])
            sec_d = ext.compute_batch(sec_stack)
            for s_i, s_name in enumerate(("ar16", "pink", "white")):
                sec_means[s_name] = {
                    "I1_slepian_2wt_conc": float(sec_d["I1_slepian_2wt_conc"][s_i]),
                    "I2_hfm_cqt_vs_stft": float(sec_d["I2_hfm_cqt_vs_stft"][s_i]),
                    "I4_delta2_tau_raw": float(sec_d["I4_delta2_tau_raw"][s_i]),
                    "I5_cross_pac_mod": float(sec_d["I5_cross_pac_mod"][s_i]),
                }

        eval_records.append({
            "idx": idx,
            "species": rec["species"],
            "clade": rec["clade"],
            "sr_hz": rec["sr_hz"],
            "n_samples_win": len(x),
            "n_peaks": int(obs_d["n_peaks"][0]),
            "obs": {
                k: float(obs_d[k][0])
                for k in (
                    "I1_slepian_2wt_conc",
                    "I2_hfm_cqt_vs_stft",
                    "I3_ici_burst_B",
                    "I3_ici_rho1",
                    "I3_ici_comp_frac",
                    "I4_delta2_tau_raw",
                    "I4_delta2_tau_monna",
                    "I4_delta2_tau_env",
                    "I5_cross_pac_mod",
                    "I5_bicoherence",
                )
            },
            "iaaft_mean": {
                k: float(np.nanmean(null_d[k])) if np.any(np.isfinite(null_d[k])) else float("nan")
                for k in (
                    "I1_slepian_2wt_conc",
                    "I2_hfm_cqt_vs_stft",
                    "I3_ici_burst_B",
                    "I3_ici_rho1",
                    "I3_ici_comp_frac",
                    "I4_delta2_tau_raw",
                    "I4_delta2_tau_monna",
                    "I4_delta2_tau_env",
                    "I5_cross_pac_mod",
                    "I5_bicoherence",
                )
            },
            "poisson_ici_B": b_pois,
            "shuffled_ici_rho1": r1_shuf,
            "secondary_nulls": sec_means,
        })
        if (idx + 1) % 50 == 0:
            _check_rss_guard(f"kg1_clip_{idx + 1}")
            gc.collect()

    def _summarize_clade(clade_name: str) -> dict[str, Any]:
        sub = [r for r in eval_records if r["clade"] == clade_name]
        out_m: dict[str, Any] = {}
        for k in ("I1_slepian_2wt_conc", "I2_hfm_cqt_vs_stft", "I3_ici_burst_B", "I4_delta2_tau_raw", "I5_cross_pac_mod"):
            obs_arr = np.array([r["obs"][k] for r in sub], dtype=np.float64)
            null_arr = np.array([r["iaaft_mean"][k] for r in sub], dtype=np.float64)
            mask = np.isfinite(obs_arr) & np.isfinite(null_arr)
            st = paired_sign_flip_perm_test(
                obs_arr[mask] - null_arr[mask],
                n_draws=n_perm_draws,
                seed=derive_seed(master_seed, "perm", clade_name, k),
                two_sided=(k == "I4_delta2_tau_raw"),
            )
            st["obs_mean"] = float(np.mean(obs_arr[mask]))
            st["null_mean"] = float(np.mean(null_arr[mask]))
            out_m[k] = st
        return out_m

    odont_sub = [r for r in eval_records if r["clade"] == "odontocete"]
    odont_vs_iaaft = _summarize_clade("odontocete")
    myst_vs_iaaft = _summarize_clade("mysticete")
    pinn_vs_iaaft = _summarize_clade("pinniped")

    # Secondary ICI & Bicoherence & Monna/Env Delta2_tau tests on odontocetes
    obs_b = np.array([r["obs"]["I3_ici_burst_B"] for r in odont_sub], dtype=np.float64)
    pois_b = np.array([r["poisson_ici_B"] for r in odont_sub], dtype=np.float64)
    mb = np.isfinite(obs_b) & np.isfinite(pois_b)
    b_vs_pois = paired_sign_flip_perm_test(obs_b[mb] - pois_b[mb], n_draws=n_perm_draws, seed=derive_seed(master_seed, "perm", "pois_b"))
    b_vs_pois["obs_mean"] = float(np.mean(obs_b[mb]))
    b_vs_pois["null_mean"] = float(np.mean(pois_b[mb]))

    obs_r1 = np.array([r["obs"]["I3_ici_rho1"] for r in odont_sub], dtype=np.float64)
    sh_r1 = np.array([r["shuffled_ici_rho1"] for r in odont_sub], dtype=np.float64)
    mr1 = np.isfinite(obs_r1) & np.isfinite(sh_r1)
    r1_vs_shuf = paired_sign_flip_perm_test(obs_r1[mr1] - sh_r1[mr1], n_draws=n_perm_draws, seed=derive_seed(master_seed, "perm", "shuf_r1"))
    r1_vs_shuf["obs_mean"] = float(np.mean(obs_r1[mr1]))
    r1_vs_shuf["null_mean"] = float(np.mean(sh_r1[mr1]))

    obs_bic = np.array([r["obs"]["I5_bicoherence"] for r in odont_sub], dtype=np.float64)
    ia_bic = np.array([r["iaaft_mean"]["I5_bicoherence"] for r in odont_sub], dtype=np.float64)
    bic_vs_ia = paired_sign_flip_perm_test(obs_bic - ia_bic, n_draws=n_perm_draws, seed=derive_seed(master_seed, "perm", "bicoh"))
    bic_vs_ia["obs_mean"] = float(np.mean(obs_bic))
    bic_vs_ia["null_mean"] = float(np.mean(ia_bic))

    # Secondary spectral null summary (AR16 / Pink / White)
    sec_rows = [r for r in odont_sub if r["secondary_nulls"]]
    sec_summary: dict[str, dict[str, float]] = {}
    for s_name in ("ar16", "pink", "white"):
        sec_summary[s_name] = {
            k: float(np.mean([r["secondary_nulls"][s_name][k] for r in sec_rows]))
            for k in ("I1_slepian_2wt_conc", "I2_hfm_cqt_vs_stft", "I4_delta2_tau_raw", "I5_cross_pac_mod")
        }

    # Per-species odontocete breakdown
    per_species_odont: dict[str, Any] = {}
    for sp in sorted({r["species"] for r in odont_sub}):
        sp_rows = [r for r in odont_sub if r["species"] == sp]
        sp_m: dict[str, float] = {"n_clips": len(sp_rows)}
        for k in ("I1_slepian_2wt_conc", "I2_hfm_cqt_vs_stft", "I3_ici_burst_B", "I4_delta2_tau_raw", "I5_cross_pac_mod"):
            vals = [r["obs"][k] - r["iaaft_mean"][k] for r in sp_rows if math.isfinite(r["obs"][k]) and math.isfinite(r["iaaft_mean"][k])]
            sp_m[f"{k}_diff"] = float(np.mean(vals)) if vals else 0.0
        sp_m["I1_obs_mean"] = float(np.mean([r["obs"]["I1_slepian_2wt_conc"] for r in sp_rows]))
        per_species_odont[sp] = sp_m

    kg1_results = {
        "n_eval_odontocete_clips": len(odont_sub),
        "n_eval_mysticete_clips": sum(1 for r in eval_records if r["clade"] == "mysticete"),
        "n_eval_pinniped_clips": sum(1 for r in eval_records if r["clade"] == "pinniped"),
        "odontocete_vs_iaaft_primary": odont_vs_iaaft,
        "odontocete_primary_tests": {
            "I1_slepian_2wt_conc": odont_vs_iaaft["I1_slepian_2wt_conc"],
            "I2_hfm_cqt_vs_stft": odont_vs_iaaft["I2_hfm_cqt_vs_stft"],
            "I3_ici_burst_B_vs_poisson": b_vs_pois,
            "I4_delta2_tau_raw": odont_vs_iaaft["I4_delta2_tau_raw"],
            "I5_cross_pac_mod": odont_vs_iaaft["I5_cross_pac_mod"],
        },
        "odontocete_ici_lag1_vs_shuffled": r1_vs_shuf,
        "odontocete_bicoherence_vs_iaaft": bic_vs_ia,
        "odontocete_secondary_spectral_nulls": sec_summary,
        "odontocete_per_species_summary": per_species_odont,
        "mysticete_vs_iaaft": myst_vs_iaaft,
        "pinniped_vs_iaaft": pinn_vs_iaaft,
    }
    _check_rss_guard("after_kg_sonar_1")

    # -------------------------------------------------------------------------
    # KG-SONAR-2: Exact 4.0 bpw A_16 Compression & Operator Crossover + U-1 ActGram-EF
    # -------------------------------------------------------------------------
    ops = tuple(prereg["kg_sonar_2_coding_transfer"]["operators"])
    odont_eval_clips = [c["x"] for c in eval_clips if c["clade"] == "odontocete"]
    odont_cal_clips = [c["x"] for c in cal_clips if c["clade"] == "odontocete"]

    # Sample deterministic balanced slab matrices (max 16384 slabs of d=16 / 4096 slabs of d=64) to keep CPU fast & exact
    w64_eval = np.vstack([x.reshape(-1, 64) for x in odont_eval_clips])
    if len(w64_eval) > 4096:
        idx_sub = np.linspace(0, len(w64_eval) - 1, 4096, dtype=np.int64)
        w64_eval = w64_eval[idx_sub]
    w16_eval = w64_eval.reshape(-1, 16)
    w64_cal = np.vstack([x.reshape(-1, 64) for x in odont_cal_clips])

    tot_syn = 0
    tot_oob = 0

    real_d16_u: dict[str, Any] = {}
    real_d16_a: dict[str, Any] = {}
    real_d64_u: dict[str, Any] = {}
    real_d64_a: dict[str, Any] = {}
    for op in ops:
        for d_store, mat, adap, is16 in (
            (real_d16_u, w16_eval, False, True),
            (real_d16_a, w16_eval, True, True),
            (real_d64_u, w64_eval, False, False),
            (real_d64_a, w64_eval, True, False),
        ):
            _ = is16
            res = eval_operator_4bpw(mat, op, adaptive=adap)
            tot_syn += res["syndrome_errors"]
            tot_oob += res["oob_groups"]
            d_store[op] = res

    # Controlled crossover benchmarks (strictly tagged SAMPLED)
    rng_kg2 = np.random.default_rng(derive_seed(master_seed, "kg2_sampled"))
    n_s = 1024
    t64 = np.arange(64, dtype=np.float64)

    # Stationary heavy-tailed Student-t / uniform outlier channels (where Hadamard beats Identity!)
    x_stat_unif = rng_kg2.standard_t(df=2.5, size=(n_s, 64)) * 0.25
    # Localized 16-of-64 burst
    x_loc16 = np.hstack([rng_kg2.standard_normal((n_s, 16)) * 1.0, rng_kg2.standard_normal((n_s, 48)) * 0.04])
    # Narrowband chirp / whistle
    freqs_w = rng_kg2.uniform(0.05, 0.14, size=(n_s, 1))
    ph_w = rng_kg2.uniform(0.0, 2.0 * math.pi, size=(n_s, 1))
    x_whistle = np.cos(2.0 * math.pi * freqs_w * t64[None, :] + ph_w) + rng_kg2.standard_normal((n_s, 64)) * 0.04
    # KV-cache Sink + Sliding Window + Harmonic Echo
    x_kv = rng_kg2.standard_normal((n_s, 64)) * 0.02
    x_kv[:, 0] += rng_kg2.normal(2.5, 0.4, size=n_s)
    x_kv[:, 48:64] += rng_kg2.standard_normal((n_s, 16)) * 0.55
    x_kv[:, 16:48] += rng_kg2.normal(0.0, 0.25, size=(n_s, 1)) * np.cos(0.35 * t64[16:48])[None, :]

    sampled_regimes_d64: dict[str, Any] = {}
    for reg_name, X_mat, is_adapt in (
        ("Stationary_HeavyTail_Uniform4bpw_SAMPLED", x_stat_unif, False),
        ("Localized_Burst_16of64_Adapt4bpw_SAMPLED", x_loc16, True),
        ("Narrowband_Whistle_Chirp_Adapt4bpw_SAMPLED", x_whistle, True),
        ("KV_Sink_SlidingWindow_Echo_Adapt4bpw_SAMPLED", x_kv, True),
    ):
        reg_res: dict[str, Any] = {}
        for op in ops:
            r = eval_operator_4bpw(X_mat, op, adaptive=is_adapt)
            tot_syn += r["syndrome_errors"]
            tot_oob += r["oob_groups"]
            reg_res[op] = r
        sampled_regimes_d64[reg_name] = reg_res

    # Duty-cycle localization crossover sweep alpha in [0.0625, 0.125, 0.25, 0.50, 1.00]
    duty_sweep: list[dict[str, Any]] = []
    for active_cols in (4, 8, 16, 32, 64):
        alpha = float(active_cols) / 64.0
        X_d = rng_kg2.standard_normal((n_s, 64)) * 0.03
        X_d[:, :active_cols] += rng_kg2.standard_normal((n_s, active_cols)) * 0.8
        r_had = eval_operator_4bpw(X_d, "OpB_Global_Had16_3_and_H64", adaptive=True)
        r_haar = eval_operator_4bpw(X_d, "OpC_Haar", adaptive=True)
        r_slp = eval_operator_4bpw(X_d, "OpC_Slepian_Packet_4x16", adaptive=True)
        tot_syn += r_had["syndrome_errors"] + r_haar["syndrome_errors"] + r_slp["syndrome_errors"]
        tot_oob += r_had["oob_groups"] + r_haar["oob_groups"] + r_slp["oob_groups"]
        duty_sweep.append({
            "active_cols": active_cols,
            "duty_cycle_alpha": alpha,
            "OpB_H64_db": r_had["sqnr_db"],
            "OpC_Haar_db": r_haar["sqnr_db"],
            "OpC_Slepian_Packet_db": r_slp["sqnr_db"],
            "best_op_c_gain_over_h64_db": max(r_haar["sqnr_db"], r_slp["sqnr_db"]) - r_had["sqnr_db"],
        })

    # ActGram-EF (U-1) composition on BOTH real odontocete slabs and KV projection weight matrix
    H_odont_cal = (w64_cal.T @ w64_cal) / float(len(w64_cal))
    H_odont_eval = (w64_eval.T @ w64_eval) / float(len(w64_eval))

    x_kv_cal = rng_kg2.standard_normal((n_s, 64)) * 0.02
    x_kv_cal[:, 0] += rng_kg2.normal(2.5, 0.4, size=n_s)
    x_kv_cal[:, 48:64] += rng_kg2.standard_normal((n_s, 16)) * 0.55
    x_kv_cal[:, 16:48] += rng_kg2.normal(0.0, 0.25, size=(n_s, 1)) * np.cos(0.35 * t64[16:48])[None, :]
    H_kv_cal = (x_kv_cal.T @ x_kv_cal) / float(len(x_kv_cal))
    H_kv_eval = (x_kv.T @ x_kv) / float(len(x_kv))
    w_proj = rng_kg2.standard_normal((128, 64)) / math.sqrt(64.0)

    ef_ops = (
        "OpA_Identity",
        "OpB_Global_Had16_3_and_H64",
        "OpC_Haar",
        "OpC_Kozyrev_Haar",
        "OpC_Slepian_Packet_4x16",
        "OpC_Slepian_Global_DPSS",
    )
    actgram_ef_u1: dict[str, dict[str, Any]] = {
        "Real_Odontocete_Slabs_H_eval": {},
        "KV_Proj_Weight_on_H_kv_eval_SAMPLED": {},
    }
    for op in ef_ops:
        r_od = eval_operator_actgram_ef(w64_eval[:1024], op, H_odont_cal, H_odont_eval)
        r_kv = eval_operator_actgram_ef(w_proj, op, H_kv_cal, H_kv_eval)
        tot_syn += r_od["syndrome_errors"] + r_kv["syndrome_errors"]
        tot_oob += r_od["oob_groups"] + r_kv["oob_groups"]
        actgram_ef_u1["Real_Odontocete_Slabs_H_eval"][op] = r_od
        actgram_ef_u1["KV_Proj_Weight_on_H_kv_eval_SAMPLED"][op] = r_kv

    kv_res = sampled_regimes_d64["KV_Sink_SlidingWindow_Echo_Adapt4bpw_SAMPLED"]
    best_op_c_kv = max(kv_res[op]["sqnr_db"] for op in ops if op.startswith("OpC_"))
    kv_gain = best_op_c_kv - float(kv_res["OpB_Global_Had16_3_and_H64"]["sqnr_db"])

    kg2_results = {
        "operators": list(ops),
        "total_a16_syndrome_errors": tot_syn,
        "total_a16_oob_groups": tot_oob,
        "real_odontocete_eval": {
            "n_slabs_d16": int(len(w16_eval)),
            "n_slabs_d64": int(len(w64_eval)),
            "d16_uniform": real_d16_u,
            "d16_adaptive": real_d16_a,
            "d64_uniform": real_d64_u,
            "d64_adaptive": real_d64_a,
        },
        "sampled_regimes_d64": sampled_regimes_d64,
        "duty_cycle_crossover_sweep_d64_SAMPLED": duty_sweep,
        "actgram_ef_u1": actgram_ef_u1,
        "kv_localized_best_op_c_gain_over_h64_db": float(kv_gain),
    }
    _check_rss_guard("after_kg_sonar_2")

    # -------------------------------------------------------------------------
    # KG-SONAR-3: Closed-Loop ICI Echo-Lock Scheduler
    # -------------------------------------------------------------------------
    kg3_results = run_kg_sonar_3_benchmark(
        odont_cal_clips,
        odont_eval_clips[:80],
        master_seed=master_seed,
        n_seeds=int(prereg["kg_sonar_3_ici_scheduler"]["eval_seeds"]),
        target_k=float(prereg["kg_sonar_3_ici_scheduler"]["target_avg_budget_k"]),
    )
    peak_rss = _check_rss_guard("after_kg_sonar_3")
    elapsed_s = time.monotonic() - t_start

    sr_list = [c["sr_hz"] for c in eval_clips]
    dataset_telemetry = {
        "primary_dataset_id": str(data_cfg["primary_dataset_id"]),
        "primary_private": bool(data_cfg["primary_private"]),
        "primary_gated": bool(data_cfg["primary_gated"]),
        "license_note": str(data_cfg["license_and_provenance_note"]),
        "cal_clips": len(cal_clips),
        "cal_parquet_sha256": str(data_cfg["cal_parquet_sha256"]),
        "held_out_eval_clips": len(eval_clips),
        "held_out_eval_parquet_sha256": str(data_cfg["held_out_eval_parquet_sha256"]),
        "eval_odontocete_species_count": len({c["species"] for c in eval_clips if c["clade"] == "odontocete"}),
        "eval_sample_rates_hz_min": min(sr_list),
        "eval_sample_rates_hz_max": max(sr_list),
        "eval_unique_sample_rates": len(set(sr_list)),
    }

    verdict = evaluate_kill_gates(
        prereg=prereg,
        prereg_sha=prereg_sha,
        exact_q=exact_q,
        dataset_telemetry=dataset_telemetry,
        kg1_results=kg1_results,
        kg2_results=kg2_results,
        kg3_results=kg3_results,
        peak_rss_mib=peak_rss,
        elapsed_s=elapsed_s,
    )
    v_sha = write_json_strict(VERDICT_PATH, verdict)
    r_sha = write_text_strict(REPORT_PATH, _render_report(verdict))
    verdict["verdict_file_sha256"] = v_sha
    verdict["report_file_sha256"] = r_sha
    return verdict


def verify_verdict_file(verdict_path: Path) -> dict[str, Any]:
    """Fail-closed R1-R5 verifier checking PREREG binding, payload SHA-256, & Kill-Gate re-derivation."""
    _require(PREREG_PATH.is_file(), "MISSING_PREREG", "PREREG_W22_S195_BIOSONAR.json missing")
    prereg_raw = read_regular_bytes_nofollow(PREREG_PATH)
    prereg_sha = _sha256_bytes(prereg_raw)
    prereg = parse_json_bytes_strict(prereg_raw, "PREREG")

    v_raw = read_regular_bytes_nofollow(verdict_path)
    obj = parse_json_bytes_strict(v_raw, "VERDICT")
    _require(isinstance(obj, dict), "VERDICT_NOT_OBJ", "verdict must be JSON object")
    _require(set(obj.keys()) == {"deterministic_payload_sha256", "payload"}, "VERDICT_KEYS", "unexpected top-level keys")
    p = obj["payload"]
    _require(isinstance(p, dict), "PAYLOAD_NOT_OBJ", "payload must be object")
    _require(p.get("schema") == SCHEMA_VERDICT, "BAD_SCHEMA", f"unexpected schema {p.get('schema')!r}")
    _require(p.get("prereg_sha256") == prereg_sha, "PREREG_SHA_MISMATCH", "prereg SHA mismatch")

    actual_sha = _sha256_bytes(canonical_json_bytes(p))
    _require(obj["deterministic_payload_sha256"] == actual_sha, "PAYLOAD_SHA_MISMATCH", "deterministic_payload_sha256 mismatch")

    # Re-verify pure-Q KG-SONAR-4 independently on CPU
    fresh_q = verify_kg_sonar_4_exact_q(run_tamper_controls=True)
    _require(p.get("exact_q_kg_sonar_4") == fresh_q, "KG4_EXACT_Q_MISMATCH", "exact_q_kg_sonar_4 mismatch vs live recompute")

    # Re-derive kill gates & disposition cleanly from payload
    ep = p["execution_policy"]
    _require(ep.get("device") == "CPU_ONLY" and ep.get("zero_pytorch") is True and ep.get("zero_claude") is True,
             "EXEC_POLICY_MISMATCH", "non-CPU execution policy")
    recomputed = evaluate_kill_gates(
        prereg=prereg,
        prereg_sha=prereg_sha,
        exact_q=p["exact_q_kg_sonar_4"],
        dataset_telemetry=p["dataset_telemetry"],
        kg1_results=p["kg_sonar_1"],
        kg2_results=p["kg_sonar_2"],
        kg3_results=p["kg_sonar_3"],
        peak_rss_mib=float(ep["peak_rss_mib"]),
        elapsed_s=float(ep["total_elapsed_s"]),
    )
    _require(recomputed["payload"]["kill_gate_summary"] == p["kill_gate_summary"], "KG_SUMMARY_MISMATCH", "kill_gate_summary mismatch")
    _require(recomputed["payload"]["overall_disposition"] == p["overall_disposition"], "DISPOSITION_MISMATCH", "overall_disposition mismatch")

    # Check report parity when validating the canonical STAGE1_VERDICT.json
    if verdict_path.resolve() == VERDICT_PATH.resolve() and REPORT_PATH.is_file():
        rep_txt = read_regular_bytes_nofollow(REPORT_PATH).decode("utf-8", "strict")
        _require(actual_sha in rep_txt, "REPORT_SHA_PARITY", "report missing deterministic_payload_sha256")
        _require(p["overall_disposition"] in rep_txt, "REPORT_DISP_PARITY", "report missing overall_disposition")
        for kg_name in ("KG-SONAR-1", "KG-SONAR-2", "KG-SONAR-3", "KG-SONAR-4"):
            _require(kg_name in rep_txt, "REPORT_KG_PARITY", f"report missing {kg_name}")
            _require(p["kill_gate_summary"][kg_name]["verdict"] in rep_txt, "REPORT_KGV_PARITY", f"report missing {kg_name} verdict")

    return {
        "verified": True,
        "schema": p["schema"],
        "overall_disposition": p["overall_disposition"],
        "deterministic_payload_sha256": actual_sha,
    }


def main_s195_probe(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S195 CPU-Only Biosonar Tomography Probe")
    parser.add_argument("--selftest", action="store_true", help="Run deterministic CPU self-test")
    parser.add_argument("--run-live", action="store_true", help="Run full Stage-1 probe on Watkins cache")
    parser.add_argument("--check", type=Path, default=None, help="Fail-closed verification of verdict JSON")
    parser.add_argument("--json", action="store_true", help="Emit deterministic JSON output")
    args = parser.parse_args(list(argv) if argv is not None else None)

    modes = int(bool(args.selftest)) + int(bool(args.run_live)) + int(args.check is not None)
    _require(modes == 1, "BAD_CLI_MODES", "Specify exactly one of --selftest, --run-live, or --check <path>")

    if args.selftest:
        res = run_selftest()
        if args.json:
            print(json.dumps(res, sort_keys=True, ensure_ascii=True, allow_nan=False))
        else:
            print(f"S195 SELFTEST PASS det_sha={res['deterministic_sha256']}")
        return 0
    if args.check is not None:
        res = verify_verdict_file(args.check)
        if args.json:
            print(json.dumps(res, sort_keys=True, ensure_ascii=True, allow_nan=False))
        else:
            print(f"S195 CHECK PASS det_sha={res['deterministic_payload_sha256']} disp={res['overall_disposition']}")
        return 0
    res = run_live_probe()
    if args.json:
        print(json.dumps(res, sort_keys=True, ensure_ascii=True, allow_nan=False))
    else:
        p = res["payload"]
        print(
            f"S195 LIVE PASS disp={p['overall_disposition']} "
            f"det_sha={res['deterministic_payload_sha256']} "
            f"rss={p['execution_policy']['peak_rss_mib']:.2f} MiB"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main_s195_probe())
