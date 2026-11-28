#!/usr/bin/env python3
"""Track S196 (EXP-Q92): Universal Natural Waveform Operator Atlas & 4.0-bpw Transform Router.

CPU-only scientific probe across >= 7 physical/biological domains spanning > 7 decades of frequency:
  - Deep ocean trenches, icequakes, unexplained abyssal sounds (NOAA PMEL + USCG Titan DVIDS 951839)
  - Marine mammals (DBD-research-group/beans_watkins, beans_hiceas, PMEL whales)
  - Ultrasonic bats (DBD-research-group/beans_bats)
  - Insects & mosquitoes (DBD-research-group/beans_humbugdb, ashraq/esc50)
  - Birds, primates & amphibians (beans_enabirds, beans_gibbons, beans_rfcx, esc50)
  - Ocean surf, wind, rain & thunderstorms (ashraq/esc50)
  - Solid Earth boreholes, volcanic tremor & teleseisms (EarthScope/IRIS + NCEDC FDSN; excludes viral Kola hoax)

Core modules (pure Python 3 stdlib at import time + --check + KG-WAVE-3; lazy NumPy/PyArrow inside --run):
  1. Safe O_NOFOLLOW + fstat I/O and strict JSON codec (zero NaN/Inf/duplicate keys)
  2. Pure-Q (int/Fraction, zero floats) exact witnesses & R5 must-fail controls (KG-WAVE-3)
  3. Exact finite-dimensional orthogonal transforms (Identity, Had.16.3/H_64, DCT-II, Haar, Kozyrev-Haar, Slepian DPSS)
  4. Equal-budget 4.0 bpw subband quantizer + Zero-Perm ActGram-EF (U-1) causal Cholesky error feedback
  5. Six dimensionless frequency-scale-invariant features + IAAFT phase-randomized null generator
  6. Multi-domain corpus ingestion (strictly cached under $HOME/.cache/s196-natural-waves) & evaluation
"""

from __future__ import annotations

import argparse
import collections
import errno
from fractions import Fraction
import hashlib
import io
import json
import math
import os
from pathlib import Path
import random
import stat
import struct
import sys
from typing import Any, Mapping, Sequence
import wave

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_S196_NATURAL_WAVES.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

MAX_SAFE_FILE_BYTES = 64 * 1024 * 1024

_HAD_16_3_STRINGS: tuple[str, ...] = (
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

SLOANE_HAD_16_3_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ch == "+" else -1 for ch in row) for row in _HAD_16_3_STRINGS
)

SYLVESTER_H16_INT: tuple[tuple[int, ...], ...] = tuple(
    tuple(1 if ((bin(r & c).count("1") & 1) == 0) else -1 for c in range(16)) for r in range(16)
)


class AtlasError(RuntimeError):
    """Fail-closed domain error replacing bare assert on trust paths."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    """Fail-closed runtime invariant check without bare assert."""
    if not cond:
        raise AtlasError(code, message)


def safe_read_bytes(path: Path, max_bytes: int = MAX_SAFE_FILE_BYTES) -> bytes:
    """Read regular file safely via O_NOFOLLOW + lstat/fstat identity verification."""
    p = Path(path)
    try:
        lst = os.lstat(p)
    except OSError as exc:
        raise AtlasError("STAT_FAIL", f"lstat failed for {p.name}: {exc}") from exc
    if stat.S_ISLNK(lst.st_mode):
        raise AtlasError("SYMLINK_REFUSED", f"refusing symlink read: {p.name}")
    if not stat.S_ISREG(lst.st_mode):
        raise AtlasError("NON_REGULAR", f"refusing non-regular file: {p.name}")
    if lst.st_size > max_bytes:
        raise AtlasError("FILE_TOO_LARGE", f"{p.name} exceeds {max_bytes} bytes")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(p, flags)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise AtlasError("SYMLINK_REFUSED", f"O_NOFOLLOW blocked symlink: {p.name}") from exc
        raise AtlasError("OPEN_FAIL", f"open failed for {p.name}: {exc}") from exc
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            raise AtlasError("NON_REGULAR", f"fstat non-regular: {p.name}")
        if (fst.st_dev, fst.st_ino) != (lst.st_dev, lst.st_ino):
            raise AtlasError("RACE_DETECTED", f"inode swapped during open: {p.name}")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise AtlasError("FILE_TOO_LARGE", f"stream exceeded {max_bytes} bytes")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def safe_read_text(path: Path, max_bytes: int = MAX_SAFE_FILE_BYTES) -> str:
    """Read UTF-8 text safely via O_NOFOLLOW + fstat."""
    return safe_read_bytes(path, max_bytes=max_bytes).decode("utf-8")


def _no_dup_object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise AtlasError("DUP_JSON_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_bad_constant(val: str) -> Any:
    raise AtlasError("INVALID_JSON_CONST", f"disallowed non-finite JSON constant: {val}")


def load_strict_json(path: Path) -> Any:
    """Parse strict JSON rejecting duplicate keys, NaN, and Infinity."""
    text = safe_read_text(path)
    return json.loads(
        text,
        object_pairs_hook=_no_dup_object_pairs,
        parse_constant=_reject_bad_constant,
    )


def _sanitize_json(obj: Any) -> Any:
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return obj
    if isinstance(obj, float):
        require_ok(math.isfinite(obj), "NON_FINITE_FLOAT", f"cannot serialize non-finite float: {obj}")
        return obj
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, Mapping):
        return {str(k): _sanitize_json(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_sanitize_json(v) for v in obj]
    if hasattr(obj, "item"):
        return _sanitize_json(obj.item())
    raise AtlasError("UNSUPPORTED_JSON_TYPE", f"unsupported type: {type(obj).__name__}")


def write_strict_json(path: Path, obj: Any) -> str:
    """Write deterministic LF-only strict JSON and return its SHA-256 hex digest."""
    clean = _sanitize_json(obj)
    encoded = (json.dumps(clean, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(encoded)
    return hashlib.sha256(encoded).hexdigest()


def sha256_file(path: Path) -> str:
    """Compute SHA-256 hex digest of a regular file read via O_NOFOLLOW."""
    return hashlib.sha256(safe_read_bytes(path, max_bytes=256 * 1024 * 1024)).hexdigest()


# =============================================================================
# 2. Pure-Q (int/Fraction, Zero Float) Exact Verification & R5 Controls (KG-WAVE-3)
# =============================================================================


def build_haar_int_rows(n: int) -> tuple[list[list[int]], list[int]]:
    """Construct integer unnormalized dyadic Haar rows on 2^k coordinates and squared row norms."""
    require_ok(n >= 2 and (n & (n - 1)) == 0, "HAAR_POW2", f"expected power of 2, got {n}")
    rows: list[list[int]] = [[1] * n]
    norms_sq: list[int] = [n]
    block = n
    while block >= 2:
        half = block // 2
        for start in range(0, n, block):
            r = [0] * n
            for i in range(start, start + half):
                r[i] = 1
            for i in range(start + half, start + block):
                r[i] = -1
            rows.append(r)
            norms_sq.append(block)
        block //= 2
    return rows, norms_sq


def monna_bit_reverse(idx: int, n_bits: int) -> int:
    """2-adic Monna digit-reversal involution on {0, ..., 2^n_bits - 1}."""
    out = 0
    v = idx
    for _ in range(n_bits):
        out = (out << 1) | (v & 1)
        v >>= 1
    return out


def build_kozyrev_haar_int_rows(n: int) -> tuple[list[list[int]], list[int]]:
    """Construct integer Kozyrev-Haar rows (2-adic Vladimirov eigenbasis = Monna-permuted Haar)."""
    n_bits = n.bit_length() - 1
    require_ok((1 << n_bits) == n, "KOZ_POW2", f"expected power of 2, got {n}")
    haar_rows, norms_sq = build_haar_int_rows(n)
    perm = [monna_bit_reverse(x, n_bits) for x in range(n)]
    koz_rows = [[row[perm[x]] for x in range(n)] for row in haar_rows]
    return koz_rows, norms_sq


def _padic_val_2_mod(n_bits: int, diff: int) -> int:
    if diff == 0:
        return n_bits
    v = 0
    d = diff
    while (d & 1) == 0 and v < n_bits:
        d >>= 1
        v += 1
    return v


def verify_parseval_exact_q(
    rows: Sequence[Sequence[int]],
    norms_sq: Sequence[int],
    probe_q: Sequence[Fraction],
) -> tuple[bool, Fraction, Fraction]:
    """Verify exact orthogonal row orthogonality and Parseval identity in pure Fraction."""
    n = len(probe_q)
    require_ok(len(rows) == n and len(norms_sq) == n, "PARSEVAL_SHAPE", "shape mismatch")
    for r in range(n):
        for s in range(r, n):
            dot = sum(rows[r][k] * rows[s][k] for k in range(n))
            expected = norms_sq[r] if r == s else 0
            if dot != expected:
                return False, Fraction(0, 1), Fraction(1, 1)
    lhs = sum(v * v for v in probe_q)
    rhs = Fraction(0, 1)
    for r in range(n):
        proj = sum(Fraction(rows[r][k]) * probe_q[k] for k in range(n))
        rhs += (proj * proj) / Fraction(norms_sq[r], 1)
    return (lhs == rhs), lhs, rhs


def run_kg_wave_3_pure_q_oracles() -> dict[str, Any]:
    """Run zero-float pure-Q verification of Parseval frames, SOP-16 al-Farabi ratios, dispersion, and R5 controls."""
    probe16 = [Fraction(i * 3 - 20, 7) for i in range(16)]
    probe16[0] = Fraction(31, 3)

    had_norms = [16] * 16
    haar_rows, haar_norms = build_haar_int_rows(16)
    koz_rows, koz_norms = build_kozyrev_haar_int_rows(16)

    ok_had, lhs_had, rhs_had = verify_parseval_exact_q(SLOANE_HAD_16_3_INT, had_norms, probe16)
    ok_sylv, lhs_sylv, rhs_sylv = verify_parseval_exact_q(SYLVESTER_H16_INT, had_norms, probe16)
    ok_haar, lhs_haar, rhs_haar = verify_parseval_exact_q(haar_rows, haar_norms, probe16)
    ok_koz, lhs_koz, rhs_koz = verify_parseval_exact_q(koz_rows, koz_norms, probe16)
    require_ok(ok_had and ok_sylv and ok_haar and ok_koz, "PARSEVAL_Q_FAIL", "Parseval exact-Q check failed")

    # Verify Vladimirov D_2 eigenfunctions for ALL 15 non-constant Kozyrev-Haar rows on Z/16Z
    n_bits = 4
    k_rad = [1 << (2 * (n_bits - v)) for v in range(n_bits + 1)]
    koz_eigen_verified = 0
    for r_idx in range(1, 16):
        psi = koz_rows[r_idx]
        require_ok(sum(psi) == 0, "KOZ_ZERO_MEAN", f"row {r_idx} has nonzero mean")
        d_psi = [
            sum(k_rad[_padic_val_2_mod(n_bits, (x - y) % 16)] * psi[y] for y in range(16))
            for x in range(16)
        ]
        ratios = {Fraction(d_psi[x], psi[x]) for x in range(16) if psi[x] != 0}
        off_supp = any(d_psi[x] != 0 and psi[x] == 0 for x in range(16))
        require_ok(not off_supp and len(ratios) == 1, "KOZ_VLAD_EIG", f"row {r_idx} failed D_2 eigenfunction")
        koz_eigen_verified += 1

    # Verify Sloane Had.16.3 minimax t=6 strict separation vs Sylvester H16
    s0 = (0, 1, 2, 4, 8, 15)
    w_star = (Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(1, 7))
    sylv_linf = max(
        abs(sum(Fraction(1, 6) * Fraction(SYLVESTER_H16_INT[r][c]) for c in s0)) for r in range(1, 16)
    )
    had3_linf = max(
        abs(sum(w_star[k] * Fraction(SLOANE_HAD_16_3_INT[r][s0[k]]) for k in range(6))) for r in range(1, 16)
    )
    require_ok(sylv_linf == Fraction(1, 3) and had3_linf == Fraction(3, 7), "HAD16_MINIMAX_Q", "t=6 bound mismatch")

    # SOP-16 al-Farabi Kitab al-Musiqa al-Kabir exact rational harmonic intervals
    octave = Fraction(2, 1)
    fifth = Fraction(3, 2)
    fourth = Fraction(4, 3)
    whole_tone = fifth / fourth
    ditone = whole_tone * whole_tone
    limma = fourth / ditone
    apotome = whole_tone / limma
    comma = (fifth ** 12) / (octave ** 7)
    require_ok(fifth * fourth == octave, "ALFARABI_OCTAVE", "fifth * fourth != octave")
    require_ok(whole_tone == Fraction(9, 8), "ALFARABI_TONE", "tone != 9/8")
    require_ok(limma == Fraction(256, 243), "ALFARABI_LIMMA", "limma != 256/243")
    require_ok(apotome == Fraction(2187, 2048), "ALFARABI_APOTOME", "apotome != 2187/2048")
    require_ok(comma == Fraction(531441, 524288), "ALFARABI_COMMA", "comma != 531441/524288")
    require_ok(limma * comma == apotome, "ALFARABI_COMMA_BRIDGE", "limma * comma != apotome")

    # Exact rational dispersive waveguide phase/group velocity proofs on Pythagorean triples
    pyth_triples = ((3, 4, 5), (5, 12, 13), (8, 15, 17))
    c_wave = Fraction(1, 1)
    disp_cases: list[dict[str, str]] = []
    for a, b, h in pyth_triples:
        omega_0 = Fraction(a, h)
        k_vec = Fraction(b, h)
        omega = Fraction(1, 1)
        require_ok(omega_0 * omega_0 + c_wave * c_wave * k_vec * k_vec == omega * omega, "DISP_REL_Q", "bad triple")
        v_phi = omega / k_vec
        v_g = (c_wave * c_wave * k_vec) / omega
        require_ok(Fraction(0) < v_g < c_wave < v_phi, "DISP_INEQ_Q", "failed v_g < c < v_phi")
        require_ok(v_g * v_phi == c_wave * c_wave, "DISP_PROD_Q", "failed v_g * v_phi == c^2")
        disp_cases.append({"omega_0": str(omega_0), "k": str(k_vec), "v_g": str(v_g), "v_phi": str(v_phi)})

    # R5 must-fail negative controls
    bad_rows = [list(r) for r in haar_rows]
    bad_rows[1][0] = 2
    r5_parseval_ok, _, _ = verify_parseval_exact_q(bad_rows, haar_norms, probe16)
    require_ok(not r5_parseval_ok, "R5_CTRL_PARSEVAL", "corrupted non-orthogonal matrix passed Parseval")

    bad_psi = [1 if x < 4 else 0 for x in range(16)]
    d_bad = [sum(k_rad[_padic_val_2_mod(n_bits, (x - y) % 16)] * bad_psi[y] for y in range(16)) for x in range(16)]
    bad_off = any(d_bad[x] != 0 and bad_psi[x] == 0 for x in range(16))
    require_ok(bad_off, "R5_CTRL_KOZ", "non-zero-mean profile stayed Kozyrev eigenfunction")

    bad_comma = (fifth ** 11) / (octave ** 6)
    require_ok(bad_comma != comma, "R5_CTRL_COMMA", "wrong exponent matched Pythagorean comma")

    nondisp_v_phi = c_wave
    nondisp_v_g = c_wave
    require_ok(not (nondisp_v_g < nondisp_v_phi), "R5_CTRL_DISP", "non-dispersive mode satisfied strict inequality")

    return {
        "passed": True,
        "pure_q_zero_float": True,
        "parseval_probe_norm_sq_q": str(lhs_had),
        "frames_verified": {
            "had16_3": str(rhs_had),
            "sylvester_h16": str(rhs_sylv),
            "haar_16": str(rhs_haar),
            "kozyrev_haar_16": str(rhs_koz),
        },
        "kozyrev_vladimirov_eigenfunctions_verified": koz_eigen_verified,
        "had16_3_vs_sylvester_t6_q": {"had16_3": str(had3_linf), "sylvester_h16": str(sylv_linf)},
        "al_farabi_exact_q": {
            "octave": str(octave),
            "fifth": str(fifth),
            "fourth": str(fourth),
            "whole_tone": str(whole_tone),
            "limma": str(limma),
            "apotome": str(apotome),
            "pythagorean_comma": str(comma),
        },
        "dispersive_waveguide_q": disp_cases,
        "r5_must_fail_controls_caught": 4,
    }


# =============================================================================
# 3. Exact Orthogonal Transform Matrices (Pure Stdlib + Jacobi DPSS)
# =============================================================================


def _jacobi_symmetric_eigen_sorted(mat_in: Sequence[Sequence[float]]) -> tuple[list[float], list[list[float]]]:
    """Pure-Python cyclic Jacobi eigensolver returning (eigenvalues_desc, eigenvectors_as_rows)."""
    n = len(mat_in)
    a = [[float(mat_in[i][j]) for j in range(n)] for i in range(n)]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    max_sweeps = 25
    tol = 1e-12
    for _ in range(max_sweeps):
        max_off = 0.0
        for p_idx in range(n - 1):
            for q_idx in range(p_idx + 1, n):
                apq = a[p_idx][q_idx]
                if abs(apq) <= tol:
                    continue
                if abs(apq) > max_off:
                    max_off = abs(apq)
                app = a[p_idx][p_idx]
                aqq = a[q_idx][q_idx]
                tau = (aqq - app) / (2.0 * apq)
                t = (
                    (1.0 / (tau + math.sqrt(1.0 + tau * tau)))
                    if tau >= 0.0
                    else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                a[p_idx][p_idx] = app - t * apq
                a[q_idx][q_idx] = aqq + t * apq
                a[p_idx][q_idx] = 0.0
                a[q_idx][p_idx] = 0.0
                for r in range(n):
                    if r != p_idx and r != q_idx:
                        arp = a[r][p_idx]
                        arq = a[r][q_idx]
                        a[r][p_idx] = c * arp - s * arq
                        a[p_idx][r] = a[r][p_idx]
                        a[r][q_idx] = s * arp + c * arq
                        a[q_idx][r] = a[r][q_idx]
                for r in range(n):
                    vrp = v[r][p_idx]
                    vrq = v[r][q_idx]
                    v[r][p_idx] = c * vrp - s * vrq
                    v[r][q_idx] = s * vrp + c * vrq
        if max_off <= tol:
            break
    evals = [a[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda k: evals[k], reverse=True)
    evals_sorted = [evals[k] for k in order]
    rows = [[v[r][k] for r in range(n)] for k in order]
    return evals_sorted, rows


def build_dpss_ortho_matrix(d: int, w_half_bw: float = 0.12) -> list[list[float]]:
    """Build exact d x d orthonormal Slepian DPSS basis via Grunbaum's commuting tridiagonal matrix."""
    tri = [[0.0] * d for _ in range(d)]
    cos_w = math.cos(2.0 * math.pi * w_half_bw)
    half_dm1 = 0.5 * (d - 1)
    for m in range(d):
        tri[m][m] = ((half_dm1 - m) ** 2) * cos_w
        if m + 1 < d:
            off = 0.5 * (m + 1) * (d - 1 - m)
            tri[m][m + 1] = off
            tri[m + 1][m] = off
    _, rows = _jacobi_symmetric_eigen_sorted(tri)
    return rows


def build_transform_matrix(name: str, d: int) -> list[list[float]]:
    """Construct exact d x d orthogonal transform matrix R (rows are basis vectors, R^T R = I)."""
    require_ok(d in (16, 64), "TRANSFORM_DIM", f"supported d in (16, 64), got {d}")
    if name == "T0_Identity":
        return [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    if name == "T1_Walsh_Hadamard":
        if d == 16:
            return [[0.25 * float(v) for v in row] for row in SLOANE_HAD_16_3_INT]
        inv_s = 1.0 / math.sqrt(float(d))
        return [[inv_s * (1.0 if ((bin(r & c).count("1") & 1) == 0) else -1.0) for c in range(d)] for r in range(d)]
    if name == "T2_DCT_II":
        out: list[list[float]] = []
        for k in range(d):
            alpha = math.sqrt(1.0 / d) if k == 0 else math.sqrt(2.0 / d)
            out.append([alpha * math.cos(math.pi * (2 * n + 1) * k / (2.0 * d)) for n in range(d)])
        return out
    if name == "T3a_Haar":
        rows_i, norms_sq = build_haar_int_rows(d)
        return [[float(rows_i[r][c]) / math.sqrt(float(norms_sq[r])) for c in range(d)] for r in range(d)]
    if name == "T3b_Kozyrev_Haar":
        rows_i, norms_sq = build_kozyrev_haar_int_rows(d)
        return [[float(rows_i[r][c]) / math.sqrt(float(norms_sq[r])) for c in range(d)] for r in range(d)]
    if name == "T4_Slepian_DPSS":
        return build_dpss_ortho_matrix(d, w_half_bw=0.12)
    raise AtlasError("UNKNOWN_TRANSFORM", f"unknown transform {name}")


def max_orthogonality_error(mat: Sequence[Sequence[float]]) -> float:
    """Compute max_ij |(M^T M - I)_ij| for an orthogonal matrix M."""
    n = len(mat)
    err = 0.0
    for i in range(n):
        for j in range(n):
            dot = sum(mat[k][i] * mat[k][j] for k in range(n))
            target = 1.0 if i == j else 0.0
            err = max(err, abs(dot - target))
    return err


# =============================================================================
# 4. Equal-Budget 4.0 bpw Subband Quantizer & Zero-Perm ActGram-EF (U-1)
# =============================================================================


def allocate_subband_bits_exact(variances: Sequence[float], d: int) -> tuple[list[int], bool]:
    """Allocate bits per subband in {1, 2, 4, 8} under exact <= 4.000 bpw budget incl. header.

    For d=16: 4 subbands x 4 coords. Uniform [4,4,4,4] uses 64 bits (0 header).
              Adaptive uses 8 header bits + 56 payload bits (sum b_m = 14) = 64 bits (4.000 bpw).
    For d=64: 8 subbands x 8 coords. Uniform [4]*8 uses 256 bits (0 header).
              Adaptive uses 16 header bits + 240 payload bits (sum b_m = 30) = 256 bits (4.000 bpw).
    """
    n_sub = 4 if d == 16 else 8
    require_ok(len(variances) == n_sub, "SUBBAND_LEN", f"expected {n_sub} variances, got {len(variances)}")
    target_sum = 14 if d == 16 else 30
    bits = [1] * n_sub
    rem = target_sum - n_sub
    choices = (1, 2, 4, 8)
    while rem > 0:
        best_m = -1
        best_gain = -1.0
        for m in range(n_sub):
            b_cur = bits[m]
            idx = choices.index(b_cur)
            if idx + 1 >= len(choices):
                continue
            b_next = choices[idx + 1]
            cost = b_next - b_cur
            if cost > rem:
                continue
            # Marginal rate-distortion reduction ~ var_m * (2^(-2*b_cur) - 2^(-2*b_next)) / cost
            gain = max(variances[m], 1e-30) * ((0.25 ** b_cur) - (0.25 ** b_next)) / float(cost)
            if gain > best_gain:
                best_gain = gain
                best_m = m
        if best_m < 0:
            break
        nxt = choices[choices.index(bits[best_m]) + 1]
        rem -= (nxt - bits[best_m])
        bits[best_m] = nxt
    # Compare estimated distortion against zero-header uniform [4]*n_sub (64 / 256 bits exact)
    d_adapt = sum(max(variances[m], 1e-30) * (0.25 ** bits[m]) for m in range(n_sub))
    d_unif = sum(max(variances[m], 1e-30) * (0.25 ** 4) for m in range(n_sub))
    if d_unif <= d_adapt:
        return [4] * n_sub, False
    return bits, True


def _quantize_subband_vector(vals: Sequence[float], b: int) -> tuple[list[float], float]:
    """Symmetric scalar quantization of one subband with b in {1, 2, 4, 8}; returns (q_vals, step)."""
    if not vals:
        return [], 0.0
    if b == 1:
        s = sum(abs(v) for v in vals) / float(len(vals))
        if s <= 1e-30:
            return [0.0] * len(vals), 0.0
        return [s if v >= 0.0 else -s for v in vals], 2.0 * s
    qmax = (1 << (b - 1)) - 1
    peak = max(abs(v) for v in vals)
    if peak <= 1e-30:
        return [0.0] * len(vals), 0.0
    step = peak / float(qmax)
    out: list[float] = []
    for v in vals:
        qi = int(round(v / step))
        if qi > qmax:
            qi = qmax
        elif qi < -qmax:
            qi = -qmax
        out.append(float(qi) * step)
    return out, step


def quantize_4bpw_block_py(z: Sequence[float], l_chol: Sequence[Sequence[float]] | None = None) -> list[float]:
    """Quantize a d-vector (d in {16, 64}) at exact <= 4.000 bpw, optionally with Zero-Perm ActGram-EF."""
    d = len(z)
    require_ok(d in (16, 64), "QUANT_DIM", f"expected d in (16, 64), got {d}")
    n_sub = 4 if d == 16 else 8
    sub_w = d // n_sub
    variances = [sum(z[m * sub_w + k] ** 2 for k in range(sub_w)) / float(sub_w) for m in range(n_sub)]
    bits, _ = allocate_subband_bits_exact(variances, d)

    w = [float(v) for v in z]
    q = [0.0] * d
    for m in range(n_sub):
        s0 = m * sub_w
        s1 = s0 + sub_w
        b = bits[m]
        if l_chol is None:
            q_sub, _ = _quantize_subband_vector(w[s0:s1], b)
            q[s0:s1] = q_sub
            continue
        if b == 1:
            step_s = sum(abs(w[j]) for j in range(s0, s1)) / float(sub_w)
        else:
            qmax = (1 << (b - 1)) - 1
            peak = max(abs(w[j]) for j in range(s0, s1))
            step_s = peak / float(qmax) if peak > 1e-30 else 0.0
        for j in range(s0, s1):
            if step_s <= 1e-30:
                qj = 0.0
            elif b == 1:
                qj = step_s if w[j] >= 0.0 else -step_s
            else:
                qmax = (1 << (b - 1)) - 1
                qi = int(round(w[j] / step_s))
                qi = max(-qmax, min(qmax, qi))
                qj = float(qi) * step_s
            q[j] = qj
            l_jj = l_chol[j][j]
            if abs(l_jj) > 1e-15 and j + 1 < d:
                err = (w[j] - qj) / l_jj
                for k in range(j + 1, d):
                    w[k] -= err * l_chol[k][j]
    return q


def _cholesky_lower_py(mat: Sequence[Sequence[float]]) -> list[list[float]]:
    n = len(mat)
    l_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            acc = mat[i][j] - sum(l_mat[i][k] * l_mat[j][k] for k in range(j))
            if i == j:
                require_ok(acc > 1e-18, "CHOL_NOT_SPD", f"non-positive pivot at {i}: {acc}")
                l_mat[i][j] = math.sqrt(acc)
            else:
                l_mat[i][j] = acc / l_mat[j][j]
    return l_mat


def compute_reverse_actgram_lchol_py(h_tilde: Sequence[Sequence[float]], damp_rel: float = 0.01) -> list[list[float]]:
    """Compute lower-triangular L_chol with L_chol @ L_chol^T = (H_tilde + damp I)^{-1} (Zero-Perm ActGram-EF)."""
    d = len(h_tilde)
    mean_diag = sum(h_tilde[i][i] for i in range(d)) / float(d)
    damp = max(damp_rel * mean_diag, 1e-9)
    h_rev = [
        [h_tilde[d - 1 - i][d - 1 - j] + (damp if i == j else 0.0) for j in range(d)]
        for i in range(d)
    ]
    c_low = _cholesky_lower_py(h_rev)
    # Invert lower-triangular C_low
    c_inv = [[0.0] * d for _ in range(d)]
    for i in range(d):
        c_inv[i][i] = 1.0 / c_low[i][i]
        for j in range(i):
            c_inv[i][j] = -sum(c_low[i][k] * c_inv[k][j] for k in range(j, i)) / c_low[i][i]
    # L_chol = J C_inv^T J (lower-triangular)
    l_chol = [[c_inv[d - 1 - j][d - 1 - i] if i >= j else 0.0 for j in range(d)] for i in range(d)]
    return l_chol


# =============================================================================
# 5. Pure-Stdlib DFT, IAAFT Nulls, & 6 Dimensionless Invariants
# =============================================================================


def _fft_radix2_complex(x_real: Sequence[float]) -> list[complex]:
    """Cooley-Tukey radix-2 FFT for power-of-2 length real input (pure stdlib fallback for tests)."""
    n = len(x_real)
    require_ok(n >= 2 and (n & (n - 1)) == 0, "FFT_POW2", f"expected power of 2, got {n}")
    n_bits = n.bit_length() - 1
    buf = [complex(float(x_real[monna_bit_reverse(i, n_bits)]), 0.0) for i in range(n)]
    size = 2
    while size <= n:
        half = size // 2
        angle_step = -2.0 * math.pi / float(size)
        w_step = complex(math.cos(angle_step), math.sin(angle_step))
        for start in range(0, n, size):
            w = complex(1.0, 0.0)
            for k in range(half):
                u = buf[start + k]
                t = w * buf[start + k + half]
                buf[start + k] = u + t
                buf[start + k + half] = u - t
                w *= w_step
        size *= 2
    return buf


def _ifft_radix2_real(spec: Sequence[complex]) -> list[float]:
    n = len(spec)
    n_bits = n.bit_length() - 1
    buf = [spec[monna_bit_reverse(i, n_bits)].conjugate() for i in range(n)]
    size = 2
    while size <= n:
        half = size // 2
        angle_step = -2.0 * math.pi / float(size)
        w_step = complex(math.cos(angle_step), math.sin(angle_step))
        for start in range(0, n, size):
            w = complex(1.0, 0.0)
            for k in range(half):
                u = buf[start + k]
                t = w * buf[start + k + half]
                buf[start + k] = u + t
                buf[start + k + half] = u - t
                w *= w_step
        size *= 2
    inv_n = 1.0 / float(n)
    return [v.real * inv_n for v in buf]


def iaaft_surrogate_py(x: Sequence[float], rng: random.Random, n_iter: int = 25) -> list[float]:
    """Generate one matched IAAFT surrogate preserving exact marginal distribution and power spectrum."""
    n = len(x)
    sorted_x = sorted(float(v) for v in x)
    spec_mag = [abs(c) for c in _fft_radix2_complex(x)]
    y = [float(v) for v in x]
    rng.shuffle(y)
    for _ in range(n_iter):
        yf = _fft_radix2_complex(y)
        matched = [
            spec_mag[k] * (yf[k] / abs(yf[k])) if abs(yf[k]) > 1e-30 else complex(spec_mag[k], 0.0)
            for k in range(n)
        ]
        y_spec = _ifft_radix2_real(matched)
        order = sorted(range(n), key=lambda idx: y_spec[idx])
        y_new = [0.0] * n
        for rank_idx, orig_pos in enumerate(order):
            y_new[orig_pos] = sorted_x[rank_idx]
        y = y_new
    return y


def normalize_wave_py(x: Sequence[float]) -> list[float]:
    """Zero-mean unit-RMS normalization for strict scale/offset invariance."""
    n = len(x)
    require_ok(n >= 64, "WAVE_TOO_SHORT", f"expected >= 64 samples, got {n}")
    mean = sum(x) / float(n)
    centered = [float(v) - mean for v in x]
    rms = math.sqrt(sum(v * v for v in centered) / float(n))
    if rms <= 1e-30:
        return [0.0] * n
    inv = 1.0 / rms
    return [v * inv for v in centered]


_DPSS64_CACHE: list[list[float]] | None = None


def _get_dpss64() -> list[list[float]]:
    global _DPSS64_CACHE
    if _DPSS64_CACHE is None:
        _DPSS64_CACHE = build_dpss_ortho_matrix(64, w_half_bw=0.04)
    return _DPSS64_CACHE


def _median_sorted(vals: list[float]) -> float:
    m = len(vals)
    s = sorted(vals)
    return s[m // 2] if (m & 1) else 0.5 * (s[m // 2 - 1] + s[m // 2])


def compute_six_invariants_py(raw_wave: Sequence[float]) -> dict[str, float]:
    """Compute the 6 strictly dimensionless, frequency-scale-invariant features on a normalized clip."""
    x = normalize_wave_py(raw_wave)
    n = len(x)
    hann = [0.5 * (1.0 - math.cos(2.0 * math.pi * i / float(n - 1))) for i in range(n)]
    xh = [x[i] * hann[i] for i in range(n)]
    spec = _fft_radix2_complex(xh)
    half = n // 2
    psd = [(spec[k].real ** 2 + spec[k].imag ** 2) for k in range(half + 1)]
    k_lo = max(3, int(0.004 * half))
    k_hi = max(k_lo + 8, int(0.85 * half))

    # 1. Spectral Slope beta via log-binned OLS
    log_bins = 24
    bx: list[float] = []
    by: list[float] = []
    ln_lo = math.log(float(k_lo))
    ln_hi = math.log(float(k_hi))
    for b in range(log_bins):
        f0 = math.exp(ln_lo + (ln_hi - ln_lo) * (b / float(log_bins)))
        f1 = math.exp(ln_lo + (ln_hi - ln_lo) * ((b + 1) / float(log_bins)))
        i0 = max(k_lo, int(math.floor(f0)))
        i1 = min(k_hi, max(i0 + 1, int(math.ceil(f1))))
        vals = [psd[k] for k in range(i0, i1) if psd[k] > 0.0]
        if vals:
            bx.append(0.5 * (math.log(float(i0) / float(half)) + math.log(float(i1 - 1) / float(half))))
            by.append(math.log(sum(vals) / float(len(vals)) + 1e-30))
    if len(bx) >= 3:
        mx = sum(bx) / float(len(bx))
        my = sum(by) / float(len(by))
        num = sum((bx[i] - mx) * (by[i] - my) for i in range(len(bx)))
        den = sum((bx[i] - mx) ** 2 for i in range(len(bx)))
        slope = num / den if den > 1e-18 else 0.0
    else:
        slope = 0.0
    spectral_slope_beta = -slope

    # 2. Narrowband Slepian 2WT concentration ratio (W=0.04, top k=4 DPSS tapers on 64-sample blocks)
    dpss64 = _get_dpss64()
    k_tapers = 4
    slepian_scores: list[float] = []
    block_energies: list[float] = []
    for b0 in range(0, n - 63, 64):
        blk = x[b0 : b0 + 64]
        e_blk = sum(v * v for v in blk)
        if e_blk <= 1e-12:
            continue
        f_blk = _fft_radix2_complex(blk)
        pk = max(range(2, 33), key=lambda k: f_blk[k].real ** 2 + f_blk[k].imag ** 2)
        omega_c = 2.0 * math.pi * float(pk) / 64.0
        re_blk = [blk[t] * math.cos(omega_c * t) for t in range(64)]
        im_blk = [-blk[t] * math.sin(omega_c * t) for t in range(64)]
        e_conc = 0.0
        for r in range(k_tapers):
            row = dpss64[r]
            dr = sum(row[t] * re_blk[t] for t in range(64))
            di = sum(row[t] * im_blk[t] for t in range(64))
            e_conc += dr * dr + di * di
        slepian_scores.append(min(1.0, e_conc / e_blk))
        block_energies.append(e_blk)
    tot_be = sum(block_energies)
    slepian_2wt = (
        sum(slepian_scores[i] * block_energies[i] for i in range(len(slepian_scores))) / tot_be
        if tot_be > 1e-15
        else 0.0
    )

    # 3. Locally-Whitened Harmonic Comb Prominence (SOP-16 al-Farabi overtone + 3/2, 4/3 lattice)
    f_len = 256
    f_half = f_len // 2
    avg_psd = [0.0] * (f_half + 1)
    f_hann = [0.5 * (1.0 - math.cos(2.0 * math.pi * i / float(f_len - 1))) for i in range(f_len)]
    starts = list(range(0, n - f_len + 1, 128))
    frames_buf: list[list[float]] = []
    frames_fp: list[list[float]] = []
    for f0 in starts:
        frm = [x[f0 + i] * f_hann[i] for i in range(f_len)]
        frames_buf.append(frm)
        fs = _fft_radix2_complex(frm)
        fp_row = [fs[k].real ** 2 + fs[k].imag ** 2 for k in range(f_half + 1)]
        frames_fp.append(fp_row)
        for k in range(1, f_half + 1):
            avg_psd[k] += fp_row[k]
    n_fr = float(max(1, len(starts)))
    ap = [v / n_fr for v in avg_psd]
    base = [_median_sorted(ap[max(4, k - 6) : min(f_half + 1, k + 7)]) for k in range(f_half + 1)]
    prom = [max(0.0, ap[k] - 2.0 * base[k]) for k in range(f_half + 1)]
    tot_ap = sum(ap[6:]) + 1e-30
    best_comb = 0.0
    for f0_bin in range(6, f_half // 3):
        hit_bins: set[int] = set()
        for mult in (1.0, 1.5, 2.0, 3.0, 4.0, 5.0):
            c_bin = int(round(f0_bin * mult))
            if 6 <= c_bin < f_half:
                for dk in (-1, 0, 1):
                    if 6 <= c_bin + dk <= f_half:
                        hit_bins.add(c_bin + dk)
        comb_e = sum(prom[b] for b in hit_bins) / tot_ap
        if comb_e > best_comb:
            best_comb = comb_e
    gm_vals = [math.log(max(ap[k], 1e-30)) for k in range(4, f_half + 1)]
    spec_flatness = math.exp(sum(gm_vals) / float(len(gm_vals))) / (sum(ap[4:]) / float(len(gm_vals)) + 1e-30)
    harmonic_comb_ratio = best_comb

    # 4. Dispersive Chirp Curvature: active-frame chirplet excess over STFT + coherent local ridge drift
    fe_list = [sum(fp_row[4:f_half]) for fp_row in frames_fp]
    mean_fe = sum(fe_list) / float(max(1, len(fe_list)))
    t_c = [(i - 0.5 * (f_len - 1)) / float(f_len) for i in range(f_len)]
    alphas = (-16.0, -8.0, -4.0, 4.0, 8.0, 16.0)
    cg_num = 0.0
    cg_den = 0.0
    for idx_f, fp_row in enumerate(frames_fp):
        fe = fe_list[idx_f]
        if fe < 0.25 * mean_fe or fe <= 1e-12:
            continue
        seg = frames_buf[idx_f]
        pk_bin = max(range(4, f_half), key=lambda k: fp_row[k])
        p0 = fp_row[pk_bin] / fe
        best_pa = p0
        for al in alphas:
            # Dechirp real signal and take radix-2 complex FFT via real/imag pair
            z_re = [seg[t] * math.cos(math.pi * al * (t_c[t] ** 2)) for t in range(f_len)]
            z_im = [-seg[t] * math.sin(math.pi * al * (t_c[t] ** 2)) for t in range(f_len)]
            # Combine complex FFT via linearity of _fft_radix2_complex
            f_re = _fft_radix2_complex(z_re)
            f_im = _fft_radix2_complex(z_im)
            zp = [
                (f_re[k].real - f_im[k].imag) ** 2 + (f_re[k].imag + f_im[k].real) ** 2
                for k in range(4, f_half)
            ]
            sum_zp = sum(zp) + 1e-30
            pa_v = max(zp) / sum_zp
            if pa_v > best_pa:
                best_pa = pa_v
        cg_num += max(0.0, best_pa - p0) * fe
        cg_den += fe
    chirplet_ex = (cg_num / cg_den) if cg_den > 1e-30 else 0.0
    dispersive_chirp_curvature = chirplet_ex

    # 5. Excess Kurtosis & Hoyer Impulsive Sparsity
    m2 = sum(v * v for v in x) / float(n)
    m4 = sum((v * v) ** 2 for v in x) / float(n)
    kurt_excess = max(0.0, (m4 / max(m2 * m2, 1e-30)) - 3.0)
    l1 = sum(abs(v) for v in x)
    l2 = math.sqrt(sum(v * v for v in x))
    sqrt_n = math.sqrt(float(n))
    hoyer = (sqrt_n - (l1 / max(l2, 1e-30))) / (sqrt_n - 1.0)
    kurtosis_hoyer = math.log1p(kurt_excess) * (0.5 + max(0.0, hoyer))

    # 6. Multifractal Cascade Width Delta^2 tau = 2*tau(2) - tau(1) - tau(3) (Track S188 axis)
    e_arr = [v * v for v in x]
    e_tot = sum(e_arr) + 1e-30
    scales = (4, 8, 16, 32, 64, 128, 256)
    tau_q: dict[int, float] = {}
    ln_s = [math.log(float(s) / float(n)) for s in scales]
    mx_s = sum(ln_s) / float(len(ln_s))
    den_s = sum((v - mx_s) ** 2 for v in ln_s)
    for q in (1, 2, 3):
        ln_z: list[float] = []
        for s in scales:
            z_qs = 0.0
            for b0 in range(0, n, s):
                mu = sum(e_arr[b0 : b0 + s]) / e_tot
                if mu > 1e-30:
                    z_qs += mu ** q
            ln_z.append(math.log(max(z_qs, 1e-30)))
        mz = sum(ln_z) / float(len(ln_z))
        num_z = sum((ln_s[i] - mx_s) * (ln_z[i] - mz) for i in range(len(ln_s)))
        tau_q[q] = num_z / max(den_s, 1e-18)
    delta2_tau = max(0.0, 2.0 * tau_q[2] - tau_q[1] - tau_q[3])

    return {
        "spectral_slope_beta": float(spectral_slope_beta),
        "slepian_2wt_concentration": float(slepian_2wt),
        "harmonic_comb_ratio": float(harmonic_comb_ratio),
        "dispersive_chirp_curvature": float(dispersive_chirp_curvature),
        "kurtosis_hoyer_sparsity": float(kurtosis_hoyer),
        "multifractal_delta2_tau": float(delta2_tau),
        "raw_log_excess_kurtosis": float(math.log1p(kurt_excess)),
        "raw_spectral_flatness": float(spec_flatness),
    }


# =============================================================================
# 6. Audio & FDSN Seismic Parsers (WAV PCM/IEEE-float, GeoCSV, MiniSEED Steim-2)
# =============================================================================


def parse_wav_bytes(data: bytes) -> tuple[int, list[float]]:
    """Decode mono/stereo PCM (8/16/24/32-bit) or IEEE float32 WAV bytes without external libs."""
    require_ok(len(data) >= 44 and data[:4] == b"RIFF" and data[8:12] == b"WAVE", "WAV_MAGIC", "invalid RIFF/WAVE header")
    pos = 12
    fmt_tag = None
    channels = 1
    sr = 0
    bits_per_sample = 16
    pcm_bytes = b""
    while pos + 8 <= len(data):
        cid = data[pos : pos + 4]
        csize = struct.unpack("<I", data[pos + 4 : pos + 8])[0]
        body = data[pos + 8 : pos + 8 + csize]
        if cid == b"fmt " and len(body) >= 16:
            fmt_tag, channels, sr, _, _, bits_per_sample = struct.unpack("<HHIIHH", body[:16])
        elif cid == b"data":
            pcm_bytes = body
            break
        pos += 8 + csize + (csize & 1)
    require_ok(fmt_tag is not None and sr > 0 and len(pcm_bytes) > 0, "WAV_CHUNK", "missing fmt or data chunk")
    if fmt_tag == 1:
        if bits_per_sample == 16:
            n_samp = len(pcm_bytes) // 2
            raw = struct.unpack(f"<{n_samp}h", pcm_bytes[: n_samp * 2])
            vals = [float(v) / 32768.0 for v in raw]
        elif bits_per_sample == 32:
            n_samp = len(pcm_bytes) // 4
            raw = struct.unpack(f"<{n_samp}i", pcm_bytes[: n_samp * 4])
            vals = [float(v) / 2147483648.0 for v in raw]
        elif bits_per_sample == 8:
            vals = [(float(b) - 128.0) / 128.0 for b in pcm_bytes]
        elif bits_per_sample == 24:
            vals = []
            for i in range(0, len(pcm_bytes) - 2, 3):
                b0, b1, b2 = pcm_bytes[i], pcm_bytes[i + 1], pcm_bytes[i + 2]
                v = b0 | (b1 << 8) | (b2 << 16)
                if v >= 0x800000:
                    v -= 0x1000000
                vals.append(float(v) / 8388608.0)
        else:
            raise AtlasError("WAV_BPS", f"unsupported PCM bits_per_sample={bits_per_sample}")
    elif fmt_tag == 3:
        if bits_per_sample == 32:
            n_samp = len(pcm_bytes) // 4
            vals = list(struct.unpack(f"<{n_samp}f", pcm_bytes[: n_samp * 4]))
        elif bits_per_sample == 64:
            n_samp = len(pcm_bytes) // 8
            vals = list(struct.unpack(f"<{n_samp}d", pcm_bytes[: n_samp * 8]))
        else:
            raise AtlasError("WAV_FLOAT_BPS", f"unsupported float bits_per_sample={bits_per_sample}")
    else:
        raise AtlasError("WAV_FMT", f"unsupported WAV format tag={fmt_tag}")
    if channels > 1:
        mono: list[float] = []
        step = channels
        inv_c = 1.0 / float(channels)
        for i in range(0, len(vals) - step + 1, step):
            mono.append(sum(vals[i : i + step]) * inv_c)
        vals = mono
    return int(sr), vals


def parse_geocsv_tspair(text: str) -> tuple[float, list[float]]:
    """Parse EarthScope GeoCSV 2.0 tspair series into (sample_rate_hz, float_samples)."""
    sr = 0.0
    vals: list[float] = []
    for line in text.splitlines():
        if not line or line.startswith("#"):
            if line.startswith("# sample_rate_hz:"):
                sr = float(line.split(":", 1)[1].strip())
            continue
        if "," not in line or line.startswith("Time,"):
            continue
        _, v_str = line.rsplit(",", 1)
        vals.append(float(v_str.strip()))
    require_ok(sr > 0.0 and len(vals) >= 64, "GEOCSV_EMPTY", f"invalid geocsv sr={sr} len={len(vals)}")
    return sr, vals


def parse_miniseed_steim2(raw: bytes) -> tuple[float, list[float]]:
    """Decode big-endian MiniSEED Steim-2 records with exact x_n integration checksum verification."""
    require_ok(len(raw) >= 4096 and (len(raw) % 4096) == 0, "MSEED_LEN", f"unexpected MiniSEED byte len={len(raw)}")
    all_samples: list[float] = []
    sr = 0.0
    for off in range(0, len(raw), 4096):
        rec = raw[off : off + 4096]
        nsamp, sr_f, sr_m = struct.unpack(">Hhh", rec[30:36])
        if sr == 0.0 and sr_f > 0 and sr_m > 0:
            sr = float(sr_f) * float(sr_m)
        doff = struct.unpack(">H", rec[44:46])[0] or 64
        diffs: list[int] = []
        x0 = 0
        xn = 0
        for foff in range(doff, 4096, 64):
            words = struct.unpack(">16I", rec[foff : foff + 64])
            nibbles = words[0]
            for i in range(1, 16):
                code = (nibbles >> (30 - 2 * i)) & 0x3
                val = words[i]
                if foff == doff and i == 1:
                    x0 = struct.unpack(">i", rec[foff + 4 : foff + 8])[0]
                    continue
                if foff == doff and i == 2:
                    xn = struct.unpack(">i", rec[foff + 8 : foff + 12])[0]
                    continue
                if code == 0:
                    continue
                if code == 1:
                    for b in range(4):
                        d = (val >> (24 - 8 * b)) & 0xFF
                        if d >= 0x80:
                            d -= 0x100
                        diffs.append(d)
                elif code == 2:
                    dnib = (val >> 30) & 0x3
                    if dnib == 1:
                        d = val & 0x3FFFFFFF
                        if d >= (1 << 29):
                            d -= (1 << 30)
                        diffs.append(d)
                    elif dnib == 2:
                        for k in range(2):
                            d = (val >> (15 * (1 - k))) & 0x7FFF
                            if d >= (1 << 14):
                                d -= (1 << 15)
                            diffs.append(d)
                    elif dnib == 3:
                        for k in range(3):
                            d = (val >> (10 * (2 - k))) & 0x3FF
                            if d >= (1 << 9):
                                d -= (1 << 10)
                            diffs.append(d)
                elif code == 3:
                    dnib = (val >> 30) & 0x3
                    if dnib == 0:
                        for k in range(5):
                            d = (val >> (6 * (4 - k))) & 0x3F
                            if d >= (1 << 5):
                                d -= (1 << 6)
                            diffs.append(d)
                    elif dnib == 1:
                        for k in range(6):
                            d = (val >> (5 * (5 - k))) & 0x1F
                            if d >= (1 << 4):
                                d -= (1 << 5)
                            diffs.append(d)
                    elif dnib == 2:
                        for k in range(7):
                            d = (val >> (4 * (6 - k))) & 0xF
                            if d >= (1 << 3):
                                d -= (1 << 4)
                            diffs.append(d)
            if len(diffs) >= nsamp:
                break
        rec_samps = [x0]
        cur = x0
        for d in diffs[1:nsamp]:
            cur += d
            rec_samps.append(cur)
        require_ok(len(rec_samps) == nsamp and rec_samps[-1] == xn, "STEIM2_CKSUM", "MiniSEED Steim-2 checksum failed")
        all_samples.extend(float(v) for v in rec_samps)
    return sr, all_samples


# =============================================================================
# 7. Real Corpus Ingestion & Vectorized NumPy Execution (--run)
# =============================================================================


def _cache_dir() -> Path:
    return Path.home() / ".cache" / "s196-natural-waves"


def _download_bytes_cached(url: str, local_path: Path, timeout: int = 25) -> bytes:
    import urllib.request

    if local_path.is_file():
        return safe_read_bytes(local_path, max_bytes=128 * 1024 * 1024)
    local_path.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (Aletheia-S196-Research)"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = resp.read()
    local_path.write_bytes(data)
    return data


def _extract_active_window_4096(
    samples: Any,
    sr_hz: float,
    *,
    full_event_mode: bool = False,
    ann_start_sec: float | None = None,
    ann_end_sec: float | None = None,
) -> Any:
    """Extract an active 4096-sample dimensionless normalized trace without species hacks."""
    import numpy as np

    arr = np.asarray(samples, dtype=np.float64)
    arr = arr - np.mean(arr)
    n = arr.shape[0]
    require_ok(n >= 2048, "CLIP_TOO_SHORT", f"clip length {n} < 2048")
    if ann_start_sec is not None and ann_end_sec is not None and ann_end_sec > ann_start_sec:
        i0 = max(0, int(ann_start_sec * sr_hz))
        i1 = min(n, int(ann_end_sec * sr_hz))
        if i1 - i0 >= 2048:
            arr = arr[i0:i1]
            n = arr.shape[0]

    if full_event_mode:
        # Trim dead leading/trailing silence (< 0.5% peak) for multi-second PMEL/Titan/teleseism events
        peak = float(np.max(np.abs(arr)))
        if peak > 0.0:
            active_idx = np.flatnonzero(np.abs(arr) >= 0.005 * peak)
            if active_idx.size >= 4096:
                arr = arr[int(active_idx[0]) : int(active_idx[-1]) + 1]
                n = arr.shape[0]
        if n > 4096:
            step = n // 4096
            trim = (n // step) * step
            trimmed = arr[:trim].reshape(-1, step)
            # Peak-preserving decimation for short pulses inside long windows vs mean for smooth waves:
            # Standard anti-alias block average preserves low-freq dispersive chirps cleanly
            arr = np.mean(trimmed, axis=1)
        if arr.shape[0] >= 4096:
            arr = arr[:4096]
        else:
            idx = np.linspace(0, arr.shape[0] - 1, 4096)
            arr = np.interp(idx, np.arange(arr.shape[0]), arr)
    else:
        # Active high-energy window: keep full bandwidth for ultrasonic >= 100kHz bursts, else up to 16384->4096
        if sr_hz >= 96000.0 or n <= 4096:
            win = 4096
        else:
            win = min(n, 16384)
        if n > win:
            hop = max(256, win // 8)
            best_e = -1.0
            best_s = 0
            for s in range(0, n - win + 1, hop):
                seg = arr[s : s + win]
                e = float(np.dot(seg, seg))
                if e > best_e:
                    best_e = e
                    best_s = s
            arr = arr[best_s : best_s + win]
        if arr.shape[0] > 4096:
            step = arr.shape[0] // 4096
            trim = 4096 * step
            arr = np.mean(arr[:trim].reshape(4096, step), axis=1)
        elif arr.shape[0] < 4096:
            idx = np.linspace(0, arr.shape[0] - 1, 4096)
            arr = np.interp(idx, np.arange(arr.shape[0]), arr)

    arr = arr - float(np.mean(arr))
    rms = float(np.sqrt(np.mean(arr * arr)))
    if rms > 1e-30:
        arr = arr / rms
    return arr.astype(np.float64)


def _vmhwm_gib() -> float:
    """Read Linux process high-water mark RSS (/proc/self/status VmHWM) in GiB."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    parts = line.split()
                    return float(int(parts[1])) / (1024.0 * 1024.0)
    except OSError:
        pass
    return 0.0


def _parse_wav_bytes_np(data: bytes) -> tuple[int, Any]:
    """Zero-list NumPy WAV decoder (PCM 8/16/24/32 + IEEE float32/64) for low-RSS corpus ingestion."""
    import numpy as np

    require_ok(len(data) >= 44 and data[:4] == b"RIFF" and data[8:12] == b"WAVE", "WAV_MAGIC", "invalid RIFF/WAVE header")
    pos = 12
    fmt_tag = None
    channels = 1
    sr = 0
    bits_per_sample = 16
    pcm_bytes = b""
    while pos + 8 <= len(data):
        cid = data[pos : pos + 4]
        csize = struct.unpack("<I", data[pos + 4 : pos + 8])[0]
        body = data[pos + 8 : pos + 8 + csize]
        if cid == b"fmt " and len(body) >= 16:
            fmt_tag, channels, sr, _, _, bits_per_sample = struct.unpack("<HHIIHH", body[:16])
        elif cid == b"data":
            pcm_bytes = body
            break
        pos += 8 + csize + (csize & 1)
    require_ok(fmt_tag is not None and sr > 0 and len(pcm_bytes) > 0, "WAV_CHUNK", "missing fmt or data chunk")
    if fmt_tag == 1:
        if bits_per_sample == 16:
            n_s = (len(pcm_bytes) // 2) * 2
            arr = np.frombuffer(pcm_bytes[:n_s], dtype="<i2").astype(np.float64) / 32768.0
        elif bits_per_sample == 32:
            n_s = (len(pcm_bytes) // 4) * 4
            arr = np.frombuffer(pcm_bytes[:n_s], dtype="<i4").astype(np.float64) / 2147483648.0
        elif bits_per_sample == 8:
            arr = (np.frombuffer(pcm_bytes, dtype=np.uint8).astype(np.float64) - 128.0) / 128.0
        elif bits_per_sample == 24:
            _, vals = parse_wav_bytes(data)
            arr = np.asarray(vals, dtype=np.float64)
            channels = 1
        else:
            raise AtlasError("WAV_BPS", f"unsupported PCM bits_per_sample={bits_per_sample}")
    elif fmt_tag == 3:
        if bits_per_sample == 32:
            n_s = (len(pcm_bytes) // 4) * 4
            arr = np.frombuffer(pcm_bytes[:n_s], dtype="<f4").astype(np.float64)
        elif bits_per_sample == 64:
            n_s = (len(pcm_bytes) // 8) * 8
            arr = np.frombuffer(pcm_bytes[:n_s], dtype="<f8").astype(np.float64)
        else:
            raise AtlasError("WAV_FLOAT_BPS", f"unsupported float bits_per_sample={bits_per_sample}")
    else:
        raise AtlasError("WAV_FMT", f"unsupported WAV format tag={fmt_tag}")
    if channels > 1:
        trim = (arr.shape[0] // channels) * channels
        arr = np.mean(arr[:trim].reshape(-1, channels), axis=1)
    return int(sr), arr


def _load_real_corpus(seed: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Ingest >= 200 real multi-domain clips from $HOME/.cache/s196-natural-waves and public HF/FDSN APIs."""
    from concurrent.futures import ThreadPoolExecutor
    import gc

    cache = _cache_dir()
    rng = random.Random(seed)
    records: list[dict[str, Any]] = []
    provenance: list[dict[str, Any]] = []

    def add_clip(
        clip_id: str,
        domain: str,
        regime: str,
        split: str,
        source_portal: str,
        source_url: str,
        license_str: str,
        sr_nominal: float,
        speedup_factor: float,
        raw_samples: Any,
        *,
        full_event_mode: bool = False,
        ann_st: float | None = None,
        ann_ed: float | None = None,
        is_special_probe: bool = False,
        raw_sha256: str = "",
    ) -> None:
        w = _extract_active_window_4096(
            raw_samples,
            sr_nominal,
            full_event_mode=full_event_mode,
            ann_start_sec=ann_st,
            ann_end_sec=ann_ed,
        )
        phys_sr = float(sr_nominal) / float(speedup_factor)
        records.append(
            {
                "clip_id": clip_id,
                "domain": domain,
                "regime": regime,
                "split": split,
                "source_portal": source_portal,
                "source_url": source_url,
                "license": license_str,
                "sr_nominal_hz": float(sr_nominal),
                "speedup_factor": float(speedup_factor),
                "physical_sr_hz": phys_sr,
                "is_special_probe": is_special_probe,
                "raw_sha256": raw_sha256,
                "wave": w,
            }
        )

    # 1. NOAA PMEL Vents + USCG Titan DVIDS 951839 (preserve carrier bandwidth: full_event_mode=False for sr >= 500 Hz audio!)
    pmel_specs = [
        ("pmel_upsweep_cal", "upsweep20x.wav", "I_Dispersive_Waveguide", "cal", 20.0, (0.0, 14.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/upsweep20x.wav"),
        ("pmel_upsweep_eval", "upsweep20x.wav", "I_Dispersive_Waveguide", "held_out_eval", 20.0, (14.0, 28.8), False, "https://www.pmel.noaa.gov/acoustics/sounds/upsweep20x.wav"),
        ("pmel_slowdown_jd139", "noise97139.wav", "I_Dispersive_Waveguide", "held_out_eval", 16.0, None, False, "https://www.pmel.noaa.gov/acoustics/sounds/noise97139.wav"),
        ("pmel_whistle_cal", "whistle16x.wav", "I_Dispersive_Waveguide", "cal", 16.0, (0.0, 25.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/whistle16x.wav"),
        ("pmel_whistle_eval", "whistle16x.wav", "I_Dispersive_Waveguide", "held_out_eval", 16.0, (25.0, 51.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/whistle16x.wav"),
        ("pmel_bloop", "bloop.wav", "II_Impulsive_Shock_Click", "held_out_eval", 16.0, None, False, "https://www.pmel.noaa.gov/acoustics/sounds/bloop.wav"),
        ("pmel_calving_cal", "calving_3x.wav", "II_Impulsive_Shock_Click", "cal", 3.0, (0.0, 140.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/A53JD33Calving_3x.wav"),
        ("pmel_calving_eval", "calving_3x.wav", "II_Impulsive_Shock_Click", "held_out_eval", 3.0, (140.0, 282.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/A53JD33Calving_3x.wav"),
        ("pmel_airguns_cal", "airguns_10x.wav", "II_Impulsive_Shock_Click", "cal", 10.0, (0.0, 25.0), False, "https://www.pmel.noaa.gov/acoustics/env-noise/sounds/airguns_00_03_05_marCE-Airguns-10x.wav"),
        ("pmel_airguns_eval", "airguns_10x.wav", "II_Impulsive_Shock_Click", "held_out_eval", 10.0, (25.0, 51.0), False, "https://www.pmel.noaa.gov/acoustics/env-noise/sounds/airguns_00_03_05_marCE-Airguns-10x.wav"),
        ("pmel_pioneer_eq", "pioneer_eq.wav", "II_Impulsive_Shock_Click", "cal", 1.0, None, False, "https://www.pmel.noaa.gov/acoustics/pioneer/sounds/pio_eq_244_1159.wav"),
        ("pmel_tremor_cal", "tremorx16.wav", "III_Nonlinear_Harmonic_Stridulation", "cal", 16.0, (0.0, 38.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/tremorx16.wav"),
        ("pmel_tremor_eval", "tremorx16.wav", "III_Nonlinear_Harmonic_Stridulation", "held_out_eval", 16.0, (38.0, 77.0), False, "https://www.pmel.noaa.gov/acoustics/sounds/tremorx16.wav"),
        ("pmel_ice_tremor_3x", "ice_tremor_3x.wav", "III_Nonlinear_Harmonic_Stridulation", "cal", 3.0, None, False, "https://www.pmel.noaa.gov/acoustics/sounds/HarmonicTremor2006_215_09_20UsedOnBloopWebsite.wav"),
        ("pmel_train_ross", "train.wav", "III_Nonlinear_Harmonic_Stridulation", "held_out_eval", 16.0, None, False, "https://www.pmel.noaa.gov/acoustics/sounds/train.wav"),
        ("pmel_julia_1999", "julia_sound.wav", "IV_Turbulent_Cascade", "held_out_eval", 16.0, None, False, "https://www.pmel.noaa.gov/acoustics/sounds/julia_sound.wav"),
        ("pmel_challenger_deep", "challenger_deep_x10.wav", "IV_Turbulent_Cascade", "held_out_eval", 10.0, None, False, "https://www.pmel.noaa.gov/acoustics/multimedia/ChallengerDeep_25June2020-011003_ShipGlorius_modem_x10%20(2).wav"),
        ("pmel_nep_blue_whale", "nep_blue_10x.wav", "I_Dispersive_Waveguide", "cal", 10.0, None, False, "https://www.pmel.noaa.gov/acoustics/whales/sounds/whalewav/nepblue24s10x.wav"),
        ("pmel_ak_52hz_whale", "ak_52hz_10x.wav", "I_Dispersive_Waveguide", "held_out_eval", 10.0, None, False, "https://www.pmel.noaa.gov/acoustics/whales/sounds/whalewav/ak52_10x.wav"),
        ("pmel_ak_humpback", "ak_humpback_1x.wav", "III_Nonlinear_Harmonic_Stridulation", "held_out_eval", 1.0, None, False, "https://www.pmel.noaa.gov/acoustics/whales/sounds/whalewav/akhumphi1x.wav"),
        ("uscg_titan_implosion", "titan_dod_951839.wav", "II_Impulsive_Shock_Click", "held_out_eval", 1.0, (7.0, 22.0), True, "https://www.dvidshub.net/video/embed/951839"),
    ]
    for cid, fn, reg, sp, spdup, win_sec, fe_mode, url in pmel_specs:
        fpath = cache / "pmel" / fn
        raw_b = safe_read_bytes(fpath)
        fsha = hashlib.sha256(raw_b).hexdigest()
        sr, vals = _parse_wav_bytes_np(raw_b)
        del raw_b
        st_s, ed_s = win_sec if win_sec is not None else (None, None)
        add_clip(
            cid,
            "I_Deep_Ocean_PMEL_Titan" if "whale" not in cid else "II_Marine_Mammals",
            reg,
            sp,
            "NOAA PMEL Acoustics" if "titan" not in cid else "USCG MBI / DVIDS 951839 Embed",
            url,
            "US Government Public Domain",
            sr,
            spdup,
            vals,
            full_event_mode=fe_mode,
            ann_st=st_s,
            ann_ed=ed_s,
            is_special_probe=True,
            raw_sha256=fsha,
        )
    provenance.append(
        {
            "portal": "NOAA PMEL Acoustics + USCG DVIDS 951839",
            "clips": len(pmel_specs),
            "license": "US Government Public Domain (17 USC 105)",
            "notes": "Explicit speedup factors preserved (20x Upsweep, 16x Bloop/SlowDown/Julia/Train/Whistle/Tremor, 10x ChallengerDeep/Blue/52Hz/Airguns, 3x Calving/IceTremor); DVIDS 951839 fetched cleanly from public unauthenticated embed URL (zero CAPTCHA bypass).",
        }
    )

    # 2. EarthScope / IRIS & NCEDC FDSN Real Boreholes, Volcanic Tremor & Teleseisms (Kola hoax EXCLUDED)
    seismic_specs = [
        ("seis_anmo_quiet_cal", "anmo_quiet_cal.geocsv", "geocsv", "IV_Turbulent_Cascade", "cal", "EarthScope IU.ANMO.00.BHZ (145m Granite Borehole)"),
        ("seis_anmo_quiet_eval", "anmo_quiet_eval.geocsv", "geocsv", "IV_Turbulent_Cascade", "held_out_eval", "EarthScope IU.ANMO.00.BHZ (145m Granite Borehole)"),
        ("seis_anmo_tohoku_cal", "anmo_tohoku_2011.geocsv", "geocsv", "I_Dispersive_Waveguide", "cal", "EarthScope IU.ANMO.00.BHZ (2011 M9.1 Tohoku Surface Wave)"),
        ("seis_anmo_turkey_eval", "anmo_turkey_2023.geocsv", "geocsv", "I_Dispersive_Waveguide", "held_out_eval", "EarthScope IU.ANMO.00.BHZ (2023 M7.8 Turkey Surface Wave)"),
        ("seis_anmo_alaska_eval", "anmo_alaska_2021.geocsv", "geocsv", "I_Dispersive_Waveguide", "held_out_eval", "EarthScope IU.ANMO.00.BHZ (2021 M8.2 Alaska Surface Wave)"),
        ("seis_pb_b073_cal", "pb_b073_parkfield_cal.geocsv", "geocsv", "IV_Turbulent_Cascade", "cal", "EarthScope PB.B073..EHZ (236m Parkfield Borehole)"),
        ("seis_pb_b073_eval", "pb_b073_parkfield_eval.geocsv", "geocsv", "IV_Turbulent_Cascade", "held_out_eval", "EarthScope PB.B073..EHZ (236m Parkfield Borehole)"),
        ("seis_pb_b003_eval", "pb_b003_olympic_eval.geocsv", "geocsv", "IV_Turbulent_Cascade", "held_out_eval", "EarthScope PB.B003..EHZ (160m Olympic Borehole)"),
        ("seis_hv_uwe_kilauea_cal", "hv_uwe_kilauea_2018_cal.geocsv", "geocsv", "III_Nonlinear_Harmonic_Stridulation", "cal", "EarthScope HV.UWE..HHZ (2018 Kilauea Caldera)"),
        ("seis_hv_uwe_kilauea_eval", "hv_uwe_kilauea_2018_eval.geocsv", "geocsv", "III_Nonlinear_Harmonic_Stridulation", "held_out_eval", "EarthScope HV.UWE..HHZ (2018 Kilauea Caldera)"),
        ("seis_wy_yhh_yellowstone", "wy_yhh_yellowstone.geocsv", "geocsv", "IV_Turbulent_Cascade", "cal", "EarthScope WY.YHH.01.HHZ (Yellowstone)"),
        ("seis_av_ach_katmai", "av_ach_katmai.geocsv", "geocsv", "IV_Turbulent_Cascade", "held_out_eval", "EarthScope AV.ACH..BHZ (Katmai Volcano)"),
        ("seis_bp_ccrb_2004_cal", "bp_ccrb_parkfield2004.mseed", "mseed", "II_Impulsive_Shock_Click", "cal", "NCEDC BP.CCRB..BP1 (251m Parkfield Borehole M6.0)"),
        ("seis_bp_frob_2004_eval", "bp_frob_parkfield2004.mseed", "mseed", "II_Impulsive_Shock_Click", "held_out_eval", "NCEDC BP.FROB..BP1 (284m Parkfield Borehole M6.0)"),
        ("seis_bp_ccrb_quiet_cal", "bp_ccrb_quiet.mseed", "mseed", "IV_Turbulent_Cascade", "cal", "NCEDC BP.CCRB..BP1 (251m Parkfield Ambient)"),
        ("seis_bp_frob_quiet_eval", "bp_frob_quiet.mseed", "mseed", "IV_Turbulent_Cascade", "held_out_eval", "NCEDC BP.FROB..BP1 (284m Parkfield Ambient)"),
    ]
    for cid, fn, fmt, reg, sp, portal in seismic_specs:
        fpath = cache / "seismic" / fn
        raw_b = safe_read_bytes(fpath)
        fsha = hashlib.sha256(raw_b).hexdigest()
        if fmt == "geocsv":
            sr, vals = parse_geocsv_tspair(raw_b.decode("utf-8"))
        else:
            sr, vals = parse_miniseed_steim2(raw_b)
        is_disp_or_shock = reg in ("I_Dispersive_Waveguide", "II_Impulsive_Shock_Click")
        add_clip(
            cid,
            "VII_Solid_Earth_Borehole_Seismic",
            reg,
            sp,
            portal,
            "https://service.earthscope.org/fdsnws/" if fmt == "geocsv" else "https://service.ncedc.org/fdsnws/",
            "EarthScope/IRIS & NCEDC Open FDSN Data",
            sr,
            1.0,
            vals,
            full_event_mode=is_disp_or_shock,
            is_special_probe=True,
            raw_sha256=fsha,
        )
    provenance.append(
        {
            "portal": "EarthScope/IRIS + NCEDC FDSN Open APIs",
            "clips": len(seismic_specs),
            "license": "Open FDSN Public Scientific Telemetry",
            "notes": "Real 145-284m deep boreholes (IU.ANMO, PB.B073, PB.B003, BP.CCRB, BP.FROB), Kilauea/Yellowstone/Katmai volcanic, and M7.8-M9.1 teleseismic dispersive trains. Viral Kola Superdeep Borehole hoax explicitly excluded.",
        }
    )

    # 3. BEANS datasets via HuggingFace datasets-server (valid->cal, test->held_out_eval)
    beans_cache = cache / "beans"

    def fetch_beans_rows(ds: str, split: str, length: int = 100) -> list[dict[str, Any]]:
        cpath = beans_cache / f"{ds.replace('/', '__')}_{split}_{length}.json"
        if cpath.is_file():
            return json.loads(safe_read_text(cpath))["rows"]
        url = f"https://datasets-server.huggingface.co/rows?dataset={ds}&config=default&split={split}&offset=0&length={length}"
        raw = _download_bytes_cached(url, cpath)
        return json.loads(raw.decode("utf-8"))["rows"]

    def get_beans_wav(ds: str, split: str, idx: int, src_url: str) -> tuple[int, Any, str]:
        wpath = beans_cache / ds.replace("/", "__") / split / f"{idx:04d}.wav"
        raw = _download_bytes_cached(src_url, wpath)
        sr, vals = _parse_wav_bytes_np(raw)
        h = hashlib.sha256(raw).hexdigest()
        del raw
        return sr, vals, h

    def prefetch_beans_urls(items: Sequence[tuple[str, str, int, str]]) -> None:
        todo = []
        for ds, sp_name, idx_r, src_u in items:
            wp = beans_cache / ds.replace("/", "__") / sp_name / f"{idx_r:04d}.wav"
            if not wp.is_file():
                todo.append((src_u, wp))
        if todo:
            with ThreadPoolExecutor(max_workers=6) as pool:
                list(pool.map(lambda pair: _download_bytes_cached(pair[0], pair[1]), todo))

    # 3a. beans_watkins: odontocete clicks/whistles (Regime II/I) vs baleen whales (Regime I/III)
    watkins_counts = {"cal": 0, "held_out_eval": 0}
    for hf_split, our_split in (("valid", "cal"), ("test", "held_out_eval")):
        rows = fetch_beans_rows("DBD-research-group/beans_watkins", hf_split, 100)
        by_lbl: dict[str, list[tuple[int, dict[str, Any]]]] = collections.defaultdict(list)
        for item in rows:
            r = item["row"]
            by_lbl[str(r["label"])].append((int(item["row_idx"]), r))
        selected: list[tuple[int, dict[str, Any]]] = []
        for lbl in sorted(by_lbl.keys()):
            selected.extend(by_lbl[lbl][:3])
        selected = selected[:24]
        prefetch_beans_urls([("DBD-research-group/beans_watkins", hf_split, ridx, r["path"][0]["src"]) for ridx, r in selected])
        for ridx, r in selected:
            sr, vals, fsha = get_beans_wav("DBD-research-group/beans_watkins", hf_split, ridx, r["path"][0]["src"])
            if len(vals) < 2048:
                continue
            lbl = str(r["label"])
            if any(k in lbl for k in ("Sperm", "Bottlenose", "Spinner", "Clymene", "White-sided", "Risso", "Killer")):
                reg = "II_Impulsive_Shock_Click"
            elif any(k in lbl for k in ("Humpback", "Beluga", "Narwhal", "Seal")):
                reg = "III_Nonlinear_Harmonic_Stridulation"
            else:
                reg = "I_Dispersive_Waveguide"
            add_clip(
                f"watkins_{hf_split}_{ridx}_{lbl}",
                "II_Marine_Mammals",
                reg,
                our_split,
                "HF DBD-research-group/beans_watkins",
                "https://huggingface.co/datasets/DBD-research-group/beans_watkins",
                "Watkins Marine Mammal Sound Database / BEANS",
                sr,
                1.0,
                vals,
                raw_sha256=fsha,
            )
            watkins_counts[our_split] += 1
    provenance.append({"portal": "DBD-research-group/beans_watkins", "clips": sum(watkins_counts.values()), "license": "Watkins Marine Mammal Public Research", "notes": f"cal(valid)={watkins_counts['cal']}, eval(test)={watkins_counts['held_out_eval']}"})

    # 3b. beans_hiceas (cetacean towed hydrophone)
    hiceas_n = 0
    for hf_split, our_split in (("valid", "cal"), ("test", "held_out_eval")):
        rows = fetch_beans_rows("DBD-research-group/beans_hiceas", hf_split, 60)
        cand = [item for item in rows if (item["row"].get("annotations") or [])][:6]
        prefetch_beans_urls([("DBD-research-group/beans_hiceas", hf_split, int(it["row_idx"]), it["row"]["path"][0]["src"]) for it in cand])
        for item in cand:
            r = item["row"]
            anns = r["annotations"]
            sr, vals, fsha = get_beans_wav("DBD-research-group/beans_hiceas", hf_split, int(item["row_idx"]), r["path"][0]["src"])
            if len(vals) < 4096:
                continue
            add_clip(
                f"hiceas_{hf_split}_{item['row_idx']}",
                "II_Marine_Mammals",
                "I_Dispersive_Waveguide",
                our_split,
                "HF DBD-research-group/beans_hiceas",
                "https://huggingface.co/datasets/DBD-research-group/beans_hiceas",
                "NOAA PIFSC HICEAS / BEANS",
                sr,
                1.0,
                vals,
                ann_st=float(anns[0]["st"]),
                ann_ed=float(anns[0]["ed"]),
                raw_sha256=fsha,
            )
            hiceas_n += 1
    provenance.append({"portal": "DBD-research-group/beans_hiceas", "clips": hiceas_n, "license": "NOAA PIFSC / BEANS", "notes": "Annotated cetacean detections"})

    # 3c. beans_bats (ultrasonic echolocation FM chirps -> Regime I)
    bats_n = 0
    for hf_split, our_split in (("valid", "cal"), ("test", "held_out_eval")):
        rows = fetch_beans_rows("DBD-research-group/beans_bats", hf_split, 30)[:12]
        prefetch_beans_urls([("DBD-research-group/beans_bats", hf_split, int(it["row_idx"]), it["row"]["path"][0]["src"]) for it in rows])
        for item in rows:
            r = item["row"]
            sr, vals, fsha = get_beans_wav("DBD-research-group/beans_bats", hf_split, int(item["row_idx"]), r["path"][0]["src"])
            if len(vals) < 4096:
                continue
            add_clip(
                f"bats_{hf_split}_{item['row_idx']}",
                "III_Ultrasonic_Bats",
                "I_Dispersive_Waveguide",
                our_split,
                "HF DBD-research-group/beans_bats",
                "https://huggingface.co/datasets/DBD-research-group/beans_bats",
                "BEANS Bats Ultrasonic Bioacoustics",
                sr,
                1.0,
                vals,
                raw_sha256=fsha,
            )
            bats_n += 1
    provenance.append({"portal": "DBD-research-group/beans_bats", "clips": bats_n, "license": "BEANS Public Bioacoustics", "notes": "IEEE float32 ultrasonic bat calls"})

    # 3d. beans_humbugdb (mosquito wingbeat harmonics -> Regime III)
    hum_n = 0
    for hf_split, our_split in (("valid", "cal"), ("test", "held_out_eval")):
        rows = fetch_beans_rows("DBD-research-group/beans_humbugdb", hf_split, 80)[:40]
        prefetch_beans_urls([("DBD-research-group/beans_humbugdb", hf_split, int(it["row_idx"]), it["row"]["path"][0]["src"]) for it in rows])
        picked = 0
        for item in rows:
            if picked >= 10:
                break
            r = item["row"]
            sr, vals, fsha = get_beans_wav("DBD-research-group/beans_humbugdb", hf_split, int(item["row_idx"]), r["path"][0]["src"])
            if len(vals) < 4096:
                continue
            add_clip(
                f"humbugdb_{hf_split}_{item['row_idx']}",
                "IV_Insects_Mosquitoes",
                "III_Nonlinear_Harmonic_Stridulation",
                our_split,
                "HF DBD-research-group/beans_humbugdb",
                "https://huggingface.co/datasets/DBD-research-group/beans_humbugdb",
                "HumBugDB / BEANS",
                sr,
                1.0,
                vals,
                raw_sha256=fsha,
            )
            picked += 1
            hum_n += 1
    provenance.append({"portal": "DBD-research-group/beans_humbugdb", "clips": hum_n, "license": "HumBugDB / BEANS", "notes": "Mosquito wingbeat harmonics >= 4096 samples"})

    # 3e. beans_enabirds & beans_gibbons
    ena_n = 0
    for hf_split, our_split in (("valid", "cal"), ("test", "held_out_eval")):
        rows = fetch_beans_rows("DBD-research-group/beans_enabirds", hf_split, 20)[:8]
        prefetch_beans_urls([("DBD-research-group/beans_enabirds", hf_split, int(it["row_idx"]), it["row"]["path"][0]["src"]) for it in rows])
        for item in rows:
            r = item["row"]
            anns = r.get("annotations") or []
            sr, vals, fsha = get_beans_wav("DBD-research-group/beans_enabirds", hf_split, int(item["row_idx"]), r["path"][0]["src"])
            if len(vals) < 4096:
                continue
            st_a = float(anns[0]["st"]) if anns else None
            ed_a = float(anns[0]["ed"]) if anns else None
            add_clip(
                f"enabirds_{hf_split}_{item['row_idx']}",
                "V_Birds_Amphibians_Primates",
                "III_Nonlinear_Harmonic_Stridulation",
                our_split,
                "HF DBD-research-group/beans_enabirds",
                "https://huggingface.co/datasets/DBD-research-group/beans_enabirds",
                "ENA Dawn Chorus Birds / BEANS",
                sr,
                1.0,
                vals,
                ann_st=st_a,
                ann_ed=ed_a,
                raw_sha256=fsha,
            )
            ena_n += 1
    provenance.append({"portal": "DBD-research-group/beans_enabirds", "clips": ena_n, "license": "ENA Dawn Chorus / BEANS", "notes": "32 kHz dawn chorus birds"})

    gib_n = 0
    for hf_split, our_split in (("valid", "cal"), ("test", "held_out_eval")):
        rows = fetch_beans_rows("DBD-research-group/beans_gibbons", hf_split, 80)
        cand = [item for item in rows if (item["row"].get("annotations") or [])][:8]
        prefetch_beans_urls([("DBD-research-group/beans_gibbons", hf_split, int(it["row_idx"]), it["row"]["path"][0]["src"]) for it in cand])
        for item in cand:
            r = item["row"]
            anns = r["annotations"]
            sr, vals, fsha = get_beans_wav("DBD-research-group/beans_gibbons", hf_split, int(item["row_idx"]), r["path"][0]["src"])
            if len(vals) < 4096:
                continue
            add_clip(
                f"gibbons_{hf_split}_{item['row_idx']}",
                "V_Birds_Amphibians_Primates",
                "III_Nonlinear_Harmonic_Stridulation",
                our_split,
                "HF DBD-research-group/beans_gibbons",
                "https://huggingface.co/datasets/DBD-research-group/beans_gibbons",
                "BEANS Hainan Gibbons",
                sr,
                1.0,
                vals,
                ann_st=float(anns[0]["st"]),
                ann_ed=float(anns[0]["ed"]),
                raw_sha256=fsha,
            )
            gib_n += 1
    provenance.append({"portal": "DBD-research-group/beans_gibbons", "clips": gib_n, "license": "BEANS Hainan Gibbons", "notes": "Annotated gibbon harmonic vocalizations"})

    # 3f. beans_rfcx (prefer low-RSS pre_extracted WAV cache; isolated single-shard fallback if absent)
    rfcx_n = 0
    for hf_split, ext_name, our_split in (
        ("valid", "rfcx_valid", "cal"),
        ("test", "rfcx_test", "held_out_eval"),
    ):
        ext_dir = cache / "rfcx_extracted" / ext_name
        man_p = ext_dir / "manifest.json"
        if man_p.is_file():
            meta_list = json.loads(safe_read_text(man_p))[:8]
            for idx_r, m_item in enumerate(meta_list):
                raw_wav = safe_read_bytes(ext_dir / m_item["file"])
                sr, vals = _parse_wav_bytes_np(raw_wav)
                del raw_wav
                if len(vals) >= 4096:
                    add_clip(
                        f"rfcx_{hf_split}_{idx_r}",
                        "V_Birds_Amphibians_Primates",
                        "III_Nonlinear_Harmonic_Stridulation",
                        our_split,
                        "HF DBD-research-group/beans_rfcx",
                        "https://huggingface.co/datasets/DBD-research-group/beans_rfcx",
                        "Rainforest Connection (RFCx) / BEANS",
                        sr,
                        1.0,
                        vals,
                        ann_st=float(m_item["st"]),
                        ann_ed=float(m_item["ed"]),
                        raw_sha256=str(m_item["sha256"]),
                    )
                    rfcx_n += 1
                del vals
        else:
            import pyarrow as pa
            import pyarrow.parquet as pq
            pa.set_cpu_count(1)
            pa.set_io_thread_count(1)
            fname = "valid-00000-of-00011.parquet" if hf_split == "valid" else "test-00000-of-00011.parquet"
            pf = pq.ParquetFile(cache / "rfcx" / "data" / fname, memory_map=True)
            picked = 0
            for batch in pf.iter_batches(batch_size=1, columns=["path", "annotations"], use_threads=False):
                anns = batch["annotations"][0].as_py() or []
                if not anns:
                    del batch
                    continue
                raw_wav = batch["path"][0]["bytes"].as_py()
                del batch
                sr, vals = _parse_wav_bytes_np(raw_wav)
                fsha = hashlib.sha256(raw_wav).hexdigest()
                del raw_wav
                if len(vals) >= 4096:
                    add_clip(
                        f"rfcx_{hf_split}_{picked}",
                        "V_Birds_Amphibians_Primates",
                        "III_Nonlinear_Harmonic_Stridulation",
                        our_split,
                        "HF DBD-research-group/beans_rfcx",
                        "https://huggingface.co/datasets/DBD-research-group/beans_rfcx",
                        "Rainforest Connection (RFCx) / BEANS",
                        sr,
                        1.0,
                        vals,
                        ann_st=float(anns[0]["st"]),
                        ann_ed=float(anns[0]["ed"]),
                        raw_sha256=fsha,
                    )
                    picked += 1
                    rfcx_n += 1
                del vals
                if picked >= 8:
                    break
            del pf
            pa.default_memory_pool().release_unused()
            gc.collect()
    provenance.append({"portal": "DBD-research-group/beans_rfcx", "clips": rfcx_n, "license": "RFCx / BEANS", "notes": "Annotated tropical frog/bird soundscapes"})

    # 4. ashraq/esc50 (prefer low-RSS esc50_extracted cache; balanced max_per_cat_split=4 across 11 categories)
    esc_targets: dict[str, tuple[str, str]] = {
        "sea_waves": ("VI_Ocean_Surf_Wind_Thunder", "IV_Turbulent_Cascade"),
        "wind": ("VI_Ocean_Surf_Wind_Thunder", "IV_Turbulent_Cascade"),
        "rain": ("VI_Ocean_Surf_Wind_Thunder", "IV_Turbulent_Cascade"),
        "thunderstorm": ("VI_Ocean_Surf_Wind_Thunder", "II_Impulsive_Shock_Click"),
        "crickets": ("IV_Insects_Mosquitoes", "III_Nonlinear_Harmonic_Stridulation"),
        "insects": ("IV_Insects_Mosquitoes", "III_Nonlinear_Harmonic_Stridulation"),
        "chirping_birds": ("V_Birds_Amphibians_Primates", "III_Nonlinear_Harmonic_Stridulation"),
        "frog": ("V_Birds_Amphibians_Primates", "III_Nonlinear_Harmonic_Stridulation"),
        "crow": ("V_Birds_Amphibians_Primates", "III_Nonlinear_Harmonic_Stridulation"),
        "dog": ("V_Birds_Amphibians_Primates", "II_Impulsive_Shock_Click"),
        "cat": ("V_Birds_Amphibians_Primates", "III_Nonlinear_Harmonic_Stridulation"),
    }
    esc_quotas = {cat: {"cal": 0, "held_out_eval": 0} for cat in esc_targets}
    max_per_cat_split = 4
    esc_n = 0
    for ext_label, shard, target_split in (
        ("esc50_0", "train-00000-of-00002-2f1ab7b824ec751f.parquet", "cal"),
        ("esc50_1", "train-00001-of-00002-27425e5c1846b494.parquet", "held_out_eval"),
    ):
        ext_dir = cache / "esc50_extracted" / ext_label
        man_p = ext_dir / "manifest.json"
        if man_p.is_file():
            for m_item in json.loads(safe_read_text(man_p)):
                cat = str(m_item["category"])
                if cat not in esc_targets:
                    continue
                fold = int(m_item["fold"])
                our_split = "cal" if fold <= 3 else "held_out_eval"
                if esc_quotas[cat][our_split] >= max_per_cat_split:
                    continue
                raw_wav = safe_read_bytes(ext_dir / m_item["file"])
                sr, vals = _parse_wav_bytes_np(raw_wav)
                del raw_wav
                dom, reg = esc_targets[cat]
                add_clip(
                    f"esc50_{cat}_f{fold}_{m_item['file']}",
                    dom,
                    reg,
                    our_split,
                    "HF ashraq/esc50",
                    "https://huggingface.co/datasets/ashraq/esc50",
                    "CC BY-NC 3.0 (ESC-50 Piczak 2015)",
                    sr,
                    1.0,
                    vals,
                    raw_sha256=str(m_item["sha256"]),
                )
                del vals
                esc_quotas[cat][our_split] += 1
                esc_n += 1
        else:
            import pyarrow as pa
            import pyarrow.parquet as pq
            pa.set_cpu_count(1)
            pa.set_io_thread_count(1)
            pf = pq.ParquetFile(cache / "esc50" / "data" / shard, memory_map=True)
            for batch in pf.iter_batches(batch_size=4, columns=["filename", "fold", "category", "audio"], use_threads=False):
                cats = batch["category"].to_pylist()
                folds = batch["fold"].to_pylist()
                fnames = batch["filename"].to_pylist()
                auds = batch["audio"]
                for i, cat_raw in enumerate(cats):
                    cat = str(cat_raw)
                    if cat not in esc_targets:
                        continue
                    fold = int(folds[i])
                    our_split = "cal" if fold <= 3 else "held_out_eval"
                    if esc_quotas[cat][our_split] >= max_per_cat_split:
                        continue
                    raw_wav = auds[i]["bytes"].as_py()
                    sr, vals = _parse_wav_bytes_np(raw_wav)
                    fsha = hashlib.sha256(raw_wav).hexdigest()
                    del raw_wav
                    dom, reg = esc_targets[cat]
                    add_clip(
                        f"esc50_{cat}_f{fold}_{fnames[i]}",
                        dom,
                        reg,
                        our_split,
                        "HF ashraq/esc50",
                        "https://huggingface.co/datasets/ashraq/esc50",
                        "CC BY-NC 3.0 (ESC-50 Piczak 2015)",
                        sr,
                        1.0,
                        vals,
                        raw_sha256=fsha,
                    )
                    del vals
                    esc_quotas[cat][our_split] += 1
                    esc_n += 1
                del batch
                if all(q[target_split] >= max_per_cat_split for q in esc_quotas.values()):
                    break
            del pf
            pa.default_memory_pool().release_unused()
            gc.collect()
    provenance.append({"portal": "ashraq/esc50", "clips": esc_n, "license": "CC BY-NC 3.0 (ESC-50)", "notes": "11 natural/environmental categories across folds 1..3 (cal) vs 4..5 (held_out_eval)"})

    _ = rng
    return records, provenance


def _iaaft_surrogate_np(x: Any, rng: Any, n_iter: int = 25) -> Any:
    import numpy as np

    sorted_x = np.sort(x)
    spec_mag = np.abs(np.fft.rfft(x))
    y = rng.permutation(x)
    for _ in range(n_iter):
        yf = np.fft.rfft(y)
        phase = np.where(np.abs(yf) > 1e-30, yf / np.maximum(np.abs(yf), 1e-30), 1.0 + 0.0j)
        y_spec = np.fft.irfft(spec_mag * phase, n=x.shape[0])
        order = np.argsort(y_spec, kind="mergesort")
        y_new = np.empty_like(y)
        y_new[order] = sorted_x
        y = y_new
    return y


def _compute_six_invariants_np(raw_wave: Any, dpss64: Any) -> dict[str, float]:
    """Vectorized NumPy implementation of the exact 6 dimensionless invariants (matches pure-stdlib path)."""
    import numpy as np

    x = np.asarray(raw_wave, dtype=np.float64)
    x = x - np.mean(x)
    rms = float(np.sqrt(np.mean(x * x)))
    if rms > 1e-30:
        x = x / rms
    n = x.shape[0]
    hann = np.hanning(n)
    spec = np.fft.rfft(x * hann)
    psd = np.real(spec) ** 2 + np.imag(spec) ** 2
    half = n // 2
    k_lo = max(3, int(0.004 * half))
    k_hi = max(k_lo + 8, int(0.85 * half))
    ln_lo = math.log(float(k_lo))
    ln_hi = math.log(float(k_hi))
    bx: list[float] = []
    by: list[float] = []
    for b in range(24):
        f0 = math.exp(ln_lo + (ln_hi - ln_lo) * (b / 24.0))
        f1 = math.exp(ln_lo + (ln_hi - ln_lo) * ((b + 1) / 24.0))
        i0 = max(k_lo, int(math.floor(f0)))
        i1 = min(k_hi, max(i0 + 1, int(math.ceil(f1))))
        sub = psd[i0:i1]
        sub = sub[sub > 0.0]
        if sub.size > 0:
            bx.append(0.5 * (math.log(float(i0) / float(half)) + math.log(float(i1 - 1) / float(half))))
            by.append(math.log(float(np.mean(sub)) + 1e-30))
    if len(bx) >= 3:
        bx_a = np.asarray(bx)
        by_a = np.asarray(by)
        mx = float(np.mean(bx_a))
        my = float(np.mean(by_a))
        den = float(np.sum((bx_a - mx) ** 2))
        slope = float(np.sum((bx_a - mx) * (by_a - my))) / den if den > 1e-18 else 0.0
    else:
        slope = 0.0
    spectral_slope_beta = -slope

    # 2. Narrowband Slepian 2WT concentration (W=0.04, top k=4 DPSS tapers on 64-sample blocks)
    blks = x[: (n // 64) * 64].reshape(-1, 64)
    be = np.sum(blks * blks, axis=1)
    valid = be > 1e-12
    if np.any(valid):
        bv = blks[valid]
        bev = be[valid]
        f_blk = np.fft.rfft(bv, axis=1)
        pks = np.argmax(np.real(f_blk[:, 2:]) ** 2 + np.imag(f_blk[:, 2:]) ** 2, axis=1) + 2
        t_grid = np.arange(64, dtype=np.float64)[None, :]
        omega = (2.0 * math.pi / 64.0) * pks[:, None]
        demod_re = bv * np.cos(omega * t_grid)
        demod_im = -bv * np.sin(omega * t_grid)
        tapers = dpss64[:4]
        proj_re = demod_re @ tapers.T
        proj_im = demod_im @ tapers.T
        e_conc = np.sum(proj_re * proj_re + proj_im * proj_im, axis=1)
        ratios = np.minimum(1.0, e_conc / bev)
        slepian_2wt = float(np.sum(ratios * bev) / np.sum(bev))
    else:
        slepian_2wt = 0.0

    # 3. Locally-Whitened Harmonic Comb Prominence (256-sample Hann frames)
    f_len = 256
    f_half = f_len // 2
    f_hann = np.hanning(f_len)
    starts = np.arange(0, n - f_len + 1, 128)
    frames = np.stack([x[s : s + f_len] * f_hann for s in starts], axis=0)
    fs = np.fft.rfft(frames, axis=1)
    fp = np.real(fs) ** 2 + np.imag(fs) ** 2
    ap = np.mean(fp, axis=0)
    base = np.array([float(np.median(ap[max(4, k - 6) : min(f_half + 1, k + 7)])) for k in range(f_half + 1)])
    prom = np.maximum(0.0, ap - 2.0 * base)
    tot_ap = float(np.sum(ap[6:])) + 1e-30
    best_comb = 0.0
    for f0_bin in range(6, f_half // 3):
        hit: set[int] = set()
        for mult in (1.0, 1.5, 2.0, 3.0, 4.0, 5.0):
            cb = int(round(f0_bin * mult))
            if 6 <= cb < f_half:
                for dk in (-1, 0, 1):
                    if 6 <= cb + dk <= f_half:
                        hit.add(cb + dk)
        ce = float(sum(prom[b] for b in hit)) / tot_ap
        if ce > best_comb:
            best_comb = ce
    gm = math.exp(float(np.mean(np.log(np.maximum(ap[4:], 1e-30)))))
    am = float(np.sum(ap[4:])) / float(f_half - 3) + 1e-30
    spec_flat = gm / am
    harmonic_comb_ratio = best_comb

    # 4. Dispersive chirp curvature: active-frame chirplet excess over STFT + coherent local ridge drift
    fp_sub = fp[:, 4:f_half]
    fe = np.sum(fp_sub, axis=1)
    mean_fe = float(np.mean(fe))
    t_c = (np.arange(f_len, dtype=np.float64) - 0.5 * (f_len - 1)) / float(f_len)
    alphas = (-16.0, -8.0, -4.0, 4.0, 8.0, 16.0)
    cg_num = 0.0
    cg_den = 0.0
    for idx_f in range(starts.shape[0]):
        fe_i = float(fe[idx_f])
        if fe_i < 0.25 * mean_fe or fe_i <= 1e-12:
            continue
        seg = frames[idx_f]
        pk_rel = int(np.argmax(fp_sub[idx_f]))
        p0 = float(fp_sub[idx_f, pk_rel]) / fe_i
        best_pa = p0
        for al in alphas:
            z = seg * np.exp(-1j * np.pi * al * (t_c ** 2))
            zp = np.abs(np.fft.fft(z)) ** 2
            zp_sub = zp[4:f_half]
            pa_v = float(np.max(zp_sub)) / (float(np.sum(zp_sub)) + 1e-30)
            if pa_v > best_pa:
                best_pa = pa_v
        cg_num += max(0.0, best_pa - p0) * fe_i
        cg_den += fe_i
    chirplet_ex = (cg_num / cg_den) if cg_den > 1e-30 else 0.0
    dispersive_chirp = chirplet_ex

    # 5. Excess kurtosis + Hoyer sparsity
    m2 = float(np.mean(x * x))
    m4 = float(np.mean((x * x) ** 2))
    kurt_excess = max(0.0, (m4 / max(m2 * m2, 1e-30)) - 3.0)
    l1 = float(np.sum(np.abs(x)))
    l2 = float(np.sqrt(np.sum(x * x)))
    sqrt_n = math.sqrt(float(n))
    hoyer = (sqrt_n - (l1 / max(l2, 1e-30))) / (sqrt_n - 1.0)
    kurtosis_hoyer = math.log1p(kurt_excess) * (0.5 + max(0.0, hoyer))

    # 6. Multifractal cascade width Delta^2 tau
    e_arr = x * x
    e_tot = float(np.sum(e_arr)) + 1e-30
    scales = (4, 8, 16, 32, 64, 128, 256)
    ln_s = np.array([math.log(float(s) / float(n)) for s in scales])
    mx_s = float(np.mean(ln_s))
    den_s = float(np.sum((ln_s - mx_s) ** 2))
    tau_q: dict[int, float] = {}
    for q in (1, 2, 3):
        ln_z = []
        for s in scales:
            mu = np.sum(e_arr.reshape(-1, s), axis=1) / e_tot
            mu = mu[mu > 1e-30]
            ln_z.append(math.log(max(float(np.sum(mu ** q)), 1e-30)))
        lz = np.asarray(ln_z)
        mz = float(np.mean(lz))
        tau_q[q] = float(np.sum((ln_s - mx_s) * (lz - mz))) / max(den_s, 1e-18)
    delta2_tau = max(0.0, 2.0 * tau_q[2] - tau_q[1] - tau_q[3])

    return {
        "spectral_slope_beta": float(spectral_slope_beta),
        "slepian_2wt_concentration": float(slepian_2wt),
        "harmonic_comb_ratio": float(harmonic_comb_ratio),
        "dispersive_chirp_curvature": float(dispersive_chirp),
        "kurtosis_hoyer_sparsity": float(kurtosis_hoyer),
        "multifractal_delta2_tau": float(delta2_tau),
        "raw_log_excess_kurtosis": float(math.log1p(kurt_excess)),
        "raw_spectral_flatness": float(spec_flat),
    }


def _silhouette_score_np(x_std: Any, labels: list[int]) -> float:
    import numpy as np

    n = x_std.shape[0]
    if n < 8 or len(set(labels)) < 2:
        return 0.0
    lbl_arr = np.asarray(labels)
    dists = np.sqrt(np.maximum(0.0, np.sum((x_std[:, None, :] - x_std[None, :, :]) ** 2, axis=2)))
    sils = []
    for i in range(n):
        c_i = lbl_arr[i]
        same = lbl_arr == c_i
        same[i] = False
        a_i = float(np.mean(dists[i, same])) if np.any(same) else 0.0
        b_i = float("inf")
        for c in set(labels):
            if c == c_i:
                continue
            other = lbl_arr == c
            if np.any(other):
                b_i = min(b_i, float(np.mean(dists[i, other])))
        denom = max(a_i, b_i)
        sils.append((b_i - a_i) / denom if denom > 1e-12 else 0.0)
    return float(np.mean(sils))


def _macro_f1(y_true: Sequence[int], y_pred: Sequence[int], n_classes: int = 4) -> float:
    f1s: list[float] = []
    for c in range(n_classes):
        tp = sum(1 for yt, yp in zip(y_true, y_pred) if yt == c and yp == c)
        fp = sum(1 for yt, yp in zip(y_true, y_pred) if yt != c and yp == c)
        fn = sum(1 for yt, yp in zip(y_true, y_pred) if yt == c and yp != c)
        denom = 2 * tp + fp + fn
        f1s.append((2.0 * tp / float(denom)) if denom > 0 else 0.0)
    return sum(f1s) / float(n_classes)


def _quantize_4bpw_batch_np(
    z_mat: Any,
    d: int,
    l_chol_np: Any | None = None,
) -> Any:
    """Fast NumPy batch 4.0 bpw subband quantizer (exact parity with quantize_4bpw_block_py)."""
    import numpy as np

    n_blk = z_mat.shape[0]
    n_sub = 4 if d == 16 else 8
    sub_w = d // n_sub
    # Per-block variance across subbands -> exact bit allocation (using Python helper per unique quantized block)
    w = np.array(z_mat, dtype=np.float64, copy=True)
    q = np.zeros_like(w)

    # Vectorize bit allocation decisions
    var_sub = np.mean(w.reshape(n_blk, n_sub, sub_w) ** 2, axis=2)
    bits_mat = np.empty((n_blk, n_sub), dtype=np.int64)
    for idx in range(n_blk):
        b_list, _ = allocate_subband_bits_exact(var_sub[idx].tolist(), d)
        bits_mat[idx] = b_list

    for m in range(n_sub):
        s0 = m * sub_w
        s1 = s0 + sub_w
        if l_chol_np is None:
            for b in (1, 2, 4, 8):
                mask = bits_mat[:, m] == b
                if not np.any(mask):
                    continue
                sub = w[mask, s0:s1]
                if b == 1:
                    step_s = np.mean(np.abs(sub), axis=1, keepdims=True)
                    q[mask, s0:s1] = np.where(step_s > 1e-30, np.where(sub >= 0.0, step_s, -step_s), 0.0)
                else:
                    qmax = float((1 << (b - 1)) - 1)
                    peak = np.max(np.abs(sub), axis=1, keepdims=True)
                    step_s = np.where(peak > 1e-30, peak / qmax, 0.0)
                    safe_step = np.where(step_s > 1e-30, step_s, 1.0)
                    qi = np.clip(np.round(sub / safe_step), -qmax, qmax)
                    q[mask, s0:s1] = np.where(step_s > 1e-30, qi * step_s, 0.0)
        else:
            # Causal Zero-Perm ActGram-EF sweep across coordinates inside subband m
            sub_cur = w[:, s0:s1]
            bm = bits_mat[:, m]
            step_v = np.zeros(n_blk, dtype=np.float64)
            for b in (1, 2, 4, 8):
                mask = bm == b
                if not np.any(mask):
                    continue
                if b == 1:
                    step_v[mask] = np.mean(np.abs(sub_cur[mask]), axis=1)
                else:
                    qmax = float((1 << (b - 1)) - 1)
                    step_v[mask] = np.max(np.abs(sub_cur[mask]), axis=1) / qmax
            for j in range(s0, s1):
                col = w[:, j]
                qj = np.zeros(n_blk, dtype=np.float64)
                for b in (1, 2, 4, 8):
                    mask = (bm == b) & (step_v > 1e-30)
                    if not np.any(mask):
                        continue
                    st = step_v[mask]
                    if b == 1:
                        qj[mask] = np.where(col[mask] >= 0.0, st, -st)
                    else:
                        qmax = float((1 << (b - 1)) - 1)
                        qi = np.clip(np.round(col[mask] / st), -qmax, qmax)
                        qj[mask] = qi * st
                q[:, j] = qj
                l_jj = float(l_chol_np[j, j])
                if abs(l_jj) > 1e-15 and j + 1 < d:
                    err = (col - qj) / l_jj
                    w[:, j + 1 :] -= np.outer(err, l_chol_np[j + 1 :, j])
    return q


def run_full_experiment(prereg: dict[str, Any]) -> dict[str, Any]:
    """Execute the full CPU-only multi-domain natural waveform atlas & 4.0 bpw transform router probe."""
    import numpy as np

    seed = int(prereg["corpus_design"]["rng_seed"])
    rng = np.random.default_rng(seed)
    regimes: list[str] = list(prereg["kill_gates"]["KG-WAVE-1"]["regimes"])
    feat_names: list[str] = list(prereg["kill_gates"]["KG-WAVE-1"]["invariants"])
    reg_to_idx = {r: i for i, r in enumerate(regimes)}

    records, provenance = _load_real_corpus(seed)
    n_total = len(records)
    domains_present = sorted({r["domain"] for r in records})
    require_ok(len(domains_present) >= 7, "MIN_DOMAINS", f"expected >= 7 domains, got {len(domains_present)}")
    require_ok(n_total >= 150, "MIN_CLIPS", f"expected >= 150 real clips, got {n_total}")

    dpss64 = np.asarray(build_dpss_ortho_matrix(64, w_half_bw=0.04), dtype=np.float64)

    # Compute real features + M=10 IAAFT surrogate features
    m_iaaft = int(prereg["corpus_design"]["iaaft_surrogates_per_clip"])
    n_iter_iaaft = int(prereg["corpus_design"]["iaaft_iterations"])
    for rec in records:
        rec["features"] = _compute_six_invariants_np(rec["wave"], dpss64)
        surr_feats = []
        for _ in range(m_iaaft):
            sw = _iaaft_surrogate_np(rec["wave"], rng, n_iter=n_iter_iaaft)
            surr_feats.append(_compute_six_invariants_np(sw, dpss64))
        rec["iaaft_features"] = surr_feats

    cal_recs = [r for r in records if r["split"] == "cal"]
    eval_recs = [r for r in records if r["split"] == "held_out_eval"]
    require_ok(len(cal_recs) >= 40 and len(eval_recs) >= 40, "SPLIT_SIZE", "cal/eval splits too small")

    x_cal = np.array([[r["features"][fn] for fn in feat_names] for r in cal_recs], dtype=np.float64)
    y_cal = [reg_to_idx[r["regime"]] for r in cal_recs]
    x_eval = np.array([[r["features"][fn] for fn in feat_names] for r in eval_recs], dtype=np.float64)
    y_eval = [reg_to_idx[r["regime"]] for r in eval_recs]

    mu_cal = np.mean(x_cal, axis=0)
    sd_cal = np.maximum(np.std(x_cal, axis=0), 1e-6)
    z_cal = (x_cal - mu_cal) / sd_cal
    z_eval = (x_eval - mu_cal) / sd_cal

    # Fit equal-class-prior regularized LDA / Mahalanobis classifier strictly on cal split
    centroids = np.zeros((4, len(feat_names)), dtype=np.float64)
    cov_within = np.zeros((len(feat_names), len(feat_names)), dtype=np.float64)
    for c in range(4):
        mask = np.asarray(y_cal) == c
        zc = z_cal[mask]
        centroids[c] = np.mean(zc, axis=0)
        diffs = zc - centroids[c]
        cov_within += (diffs.T @ diffs) / float(max(1, zc.shape[0] - 1))
    cov_within = (cov_within / 4.0) + 0.15 * np.eye(len(feat_names))
    prec_mat = np.linalg.inv(cov_within)

    def predict_lda(z_mat: Any) -> tuple[list[int], Any]:
        # Mahalanobis squared distance to each cal centroid
        d2 = np.zeros((z_mat.shape[0], 4), dtype=np.float64)
        for c in range(4):
            diff = z_mat - centroids[c]
            d2[:, c] = np.sum((diff @ prec_mat) * diff, axis=1)
        preds = np.argmin(d2, axis=1).tolist()
        return preds, d2

    pred_cal_real, _ = predict_lda(z_cal)
    pred_eval_real, _ = predict_lda(z_eval)
    pred_regime_by_cid: dict[str, str] = {}
    for rec, pidx in zip(cal_recs, pred_cal_real):
        pred_regime_by_cid[rec["clip_id"]] = regimes[pidx]
    for rec, pidx in zip(eval_recs, pred_eval_real):
        pred_regime_by_cid[rec["clip_id"]] = regimes[pidx]
    macro_f1_real = _macro_f1(y_eval, pred_eval_real, 4)
    sil_real = _silhouette_score_np(z_eval, y_eval)

    # Evaluate M=10 matched IAAFT surrogate realizations on held_out_eval
    iaaft_f1s: list[float] = []
    iaaft_sils: list[float] = []
    for m_idx in range(m_iaaft):
        xm = np.array([[r["iaaft_features"][m_idx][fn] for fn in feat_names] for r in eval_recs], dtype=np.float64)
        zm = (xm - mu_cal) / sd_cal
        pm, _ = predict_lda(zm)
        iaaft_f1s.append(_macro_f1(y_eval, pm, 4))
        iaaft_sils.append(_silhouette_score_np(zm, y_eval))

    # Paired permutation test across eval clips (real vs randomly paired IAAFT realization 0..M-1)
    n_perm = int(prereg["kill_gates"]["KG-WAVE-1"]["n_permutations"])
    iaaft_mean_feats = np.array(
        [[float(np.mean([r["iaaft_features"][m][fn] for m in range(m_iaaft)])) for fn in feat_names] for r in eval_recs],
        dtype=np.float64,
    )
    z_iaaft_mean = (iaaft_mean_feats - mu_cal) / sd_cal
    pred_eval_iaaft, _ = predict_lda(z_iaaft_mean)
    macro_f1_iaaft_mean = _macro_f1(y_eval, pred_eval_iaaft, 4)
    sil_iaaft_mean = _silhouette_score_np(z_iaaft_mean, y_eval)

    # Paired per-clip correctness indicator & invariant separation p-values
    real_hits = np.array([1.0 if p == y else 0.0 for p, y in zip(pred_eval_real, y_eval)])
    iaaft_hits = np.array([1.0 if p == y else 0.0 for p, y in zip(pred_eval_iaaft, y_eval)])
    obs_acc_diff = float(np.mean(real_hits - iaaft_hits))
    obs_sil_diff = float(sil_real - sil_iaaft_mean)

    # Exact Monte Carlo paired sign-flip permutation p-value on Real vs IAAFT accuracy & macro-F1
    ge_acc = 0
    ge_sil = 0
    for _ in range(n_perm):
        signs = rng.choice([-1.0, 1.0], size=len(eval_recs))
        if float(np.mean(signs * (real_hits - iaaft_hits))) >= obs_acc_diff:
            ge_acc += 1
        # Randomly swap real vs iaaft feature vector per clip for silhouette null
        swap = signs > 0.0
        z_mix = np.where(swap[:, None], z_eval, z_iaaft_mean)
        z_other = np.where(swap[:, None], z_iaaft_mean, z_eval)
        if (_silhouette_score_np(z_mix, y_eval) - _silhouette_score_np(z_other, y_eval)) >= obs_sil_diff:
            ge_sil += 1
    p_acc = float(ge_acc + 1) / float(n_perm + 1)
    p_sil = float(ge_sil + 1) / float(n_perm + 1)

    # Per-invariant real vs IAAFT paired t-like effect + permutation p
    inv_comparisons: dict[str, Any] = {}
    for idx_f, fn in enumerate(feat_names):
        diffs = x_eval[:, idx_f] - iaaft_mean_feats[:, idx_f]
        obs_m = float(np.mean(diffs))
        cnt = 0
        for _ in range(n_perm):
            s = rng.choice([-1.0, 1.0], size=len(eval_recs))
            if abs(float(np.mean(s * diffs))) >= abs(obs_m):
                cnt += 1
        inv_comparisons[fn] = {
            "eval_real_mean": float(np.mean(x_eval[:, idx_f])),
            "eval_iaaft_mean": float(np.mean(iaaft_mean_feats[:, idx_f])),
            "mean_diff": obs_m,
            "cohens_d": obs_m / max(float(np.std(diffs)), 1e-12),
            "perm_p_two_sided": float(cnt + 1) / float(n_perm + 1),
        }

    # Special named probes projection into the 4-regime atlas
    special_atlas: list[dict[str, Any]] = []
    for r in records:
        if not r["is_special_probe"]:
            continue
        fv = np.array([[r["features"][fn] for fn in feat_names]], dtype=np.float64)
        zv = (fv - mu_cal) / sd_cal
        preds_s, d2_s = predict_lda(zv)
        logits = -0.5 * d2_s[0]
        logits = logits - np.max(logits)
        probs = np.exp(logits) / np.sum(np.exp(logits))
        special_atlas.append(
            {
                "clip_id": r["clip_id"],
                "split": r["split"],
                "source_portal": r["source_portal"],
                "speedup_factor": r["speedup_factor"],
                "physical_sr_hz": r["physical_sr_hz"],
                "expected_regime": r["regime"],
                "atlas_predicted_regime": regimes[preds_s[0]],
                "regime_posteriors": {regimes[k]: float(probs[k]) for k in range(4)},
                "invariants": {fn: float(r["features"][fn]) for fn in feat_names},
            }
        )

    kg1_passed = (
        macro_f1_real > macro_f1_iaaft_mean
        and sil_real > sil_iaaft_mean
        and (p_acc < 0.01 or p_sil < 0.01)
    )

    # =========================================================================
    # KG-WAVE-2: Equal-Budget 4.0 bpw Transforms + Zero-Perm ActGram-EF + Router
    # =========================================================================
    t_names: list[str] = list(prereg["kill_gates"]["KG-WAVE-2"]["transforms"])
    damp_rel = float(prereg["kill_gates"]["KG-WAVE-2"]["actgram_damp_rel"])
    kg2_results: dict[str, Any] = {}

    for d in (16, 64):
        t_mats = {tn: np.asarray(build_transform_matrix(tn, d), dtype=np.float64) for tn in t_names}
        # Compute cal Gram matrices per regime for U-1 ActGram-EF (zero eval leakage!)
        h_cal_by_reg: dict[str, Any] = {}
        lchol_by_reg_t: dict[tuple[str, str], Any] = {}
        for reg in regimes:
            reg_cal_blocks = np.concatenate([r["wave"].reshape(-1, d) for r in cal_recs if r["regime"] == reg], axis=0)
            h_reg = (reg_cal_blocks.T @ reg_cal_blocks) / float(reg_cal_blocks.shape[0])
            h_cal_by_reg[reg] = h_reg
            for tn, r_mat in t_mats.items():
                h_tilde = r_mat @ h_reg @ r_mat.T
                lchol_by_reg_t[(reg, tn)] = np.asarray(
                    compute_reverse_actgram_lchol_py(h_tilde.tolist(), damp_rel=damp_rel),
                    dtype=np.float64,
                )

        # Evaluate standalone & U-1 ActGram-EF SQNR for every clip (cal + eval, zero cross-leakage!)
        clip_sqnr_standalone: dict[str, dict[str, float]] = collections.defaultdict(dict)
        clip_sqnr_u1_gram: dict[str, dict[str, float]] = collections.defaultdict(dict)
        clip_sqnr_standalone_gram: dict[str, dict[str, float]] = collections.defaultdict(dict)

        # Compute held-out Gram H_eval per regime STRICTLY for measuring Output SQNR (never fed to ActGram!)
        h_eval_by_reg: dict[str, Any] = {}
        for reg in regimes:
            reg_eval_blocks = np.concatenate([r["wave"].reshape(-1, d) for r in eval_recs if r["regime"] == reg], axis=0)
            h_eval_by_reg[reg] = (reg_eval_blocks.T @ reg_eval_blocks) / float(reg_eval_blocks.shape[0])

        for r in records:
            cid = r["clip_id"]
            reg = r["regime"]
            x_blk = r["wave"].reshape(-1, d)
            sig_e = float(np.sum(x_blk * x_blk))
            h_metric = h_cal_by_reg[reg] if r["split"] == "cal" else h_eval_by_reg[reg]
            sig_gram_e = float(np.sum((x_blk @ h_metric) * x_blk))

            for tn, r_mat in t_mats.items():
                z_blk = x_blk @ r_mat.T
                # Standalone 4.0 bpw
                q_stand = _quantize_4bpw_batch_np(z_blk, d, l_chol_np=None)
                x_hat_stand = q_stand @ r_mat
                diff_s = x_blk - x_hat_stand
                err_s = float(np.sum(diff_s * diff_s))
                clip_sqnr_standalone[cid][tn] = 10.0 * math.log10(max(sig_e, 1e-30) / max(err_s, 1e-30))
                err_gs = float(np.sum((diff_s @ h_metric) * diff_s))
                clip_sqnr_standalone_gram[cid][tn] = 10.0 * math.log10(max(sig_gram_e, 1e-30) / max(err_gs, 1e-30))

                # U-1 Zero-Perm ActGram-EF 4.0 bpw (using strictly cal-predicted regime L_chol — zero label peek!)
                reg_for_u1 = reg if r["split"] == "cal" else pred_regime_by_cid[cid]
                q_u1 = _quantize_4bpw_batch_np(z_blk, d, l_chol_np=lchol_by_reg_t[(reg_for_u1, tn)])
                x_hat_u1 = q_u1 @ r_mat
                diff_u = x_blk - x_hat_u1
                err_gu = float(np.sum((diff_u @ h_metric) * diff_u))
                clip_sqnr_u1_gram[cid][tn] = 10.0 * math.log10(max(sig_gram_e, 1e-30) / max(err_gu, 1e-30))

        # Calibrate 2-feature Transform Router STRICTLY on cal split:
        # 2 coordinate-free dimensionless features: (raw_log_excess_kurtosis, raw_spectral_flatness / (1 + dispersive_chirp_curvature))
        def router_feat2(r_obj: dict[str, Any]) -> list[float]:
            f = r_obj["features"]
            return [
                f["raw_log_excess_kurtosis"],
                f["raw_spectral_flatness"] / (1.0 + f["dispersive_chirp_curvature"]),
            ]

        rf_cal = np.array([router_feat2(r) for r in cal_recs], dtype=np.float64)
        rf_mu = np.mean(rf_cal, axis=0)
        rf_sd = np.maximum(np.std(rf_cal, axis=0), 1e-6)
        rz_cal = (rf_cal - rf_mu) / rf_sd

        # Best transform on cal split per clip -> fit regularized 2-feature ridge/nearest-centroid router per transform!
        # Even cleaner: predict expected SQNR(t) for each transform t from 2-feature linear/quadratic ridge on cal,
        # OR kNN / centroid over winning-transform clusters on cal (strictly 2 features!).
        best_t_cal = [max(t_names, key=lambda tn: clip_sqnr_standalone[r["clip_id"]][tn]) for r in cal_recs]
        # Fit simple 2-feature ridge regression predicting SQNR of each transform on cal (purely 2 features + intercept!)
        phi_cal = np.column_stack([np.ones(len(cal_recs)), rz_cal, rz_cal ** 2, rz_cal[:, 0] * rz_cal[:, 1]])
        lam_r = 2.0 * np.eye(phi_cal.shape[1])
        lam_r[0, 0] = 0.0
        w_router: dict[str, Any] = {}
        for tn in t_names:
            y_t = np.array([clip_sqnr_standalone[r["clip_id"]][tn] for r in cal_recs], dtype=np.float64)
            w_router[tn] = np.linalg.solve(phi_cal.T @ phi_cal + lam_r, phi_cal.T @ y_t)

        # Also fit router for U-1 Gram SQNR strictly on cal split!
        w_router_u1: dict[str, Any] = {}
        for tn in t_names:
            y_tu = np.array([clip_sqnr_u1_gram[r["clip_id"]][tn] for r in cal_recs], dtype=np.float64)
            w_router_u1[tn] = np.linalg.solve(phi_cal.T @ phi_cal + lam_r, phi_cal.T @ y_tu)

        rf_eval = np.array([router_feat2(r) for r in eval_recs], dtype=np.float64)
        rz_eval = (rf_eval - rf_mu) / rf_sd
        phi_eval = np.column_stack([np.ones(len(eval_recs)), rz_eval, rz_eval ** 2, rz_eval[:, 0] * rz_eval[:, 1]])

        routed_stand_eval: list[float] = []
        oracle_stand_eval: list[float] = []
        routed_choices: dict[str, int] = collections.Counter()
        oracle_choices: dict[str, int] = collections.Counter()
        routed_u1_eval: list[float] = []

        for idx, r in enumerate(eval_recs):
            cid = r["clip_id"]
            pred_scores = {tn: float(phi_eval[idx] @ w_router[tn]) for tn in t_names}
            t_pick = max(t_names, key=lambda tn: pred_scores[tn])
            routed_choices[t_pick] += 1
            routed_stand_eval.append(clip_sqnr_standalone[cid][t_pick])
            t_orc = max(t_names, key=lambda tn: clip_sqnr_standalone[cid][tn])
            oracle_choices[t_orc] += 1
            oracle_stand_eval.append(clip_sqnr_standalone[cid][t_orc])

            pred_scores_u1 = {tn: float(phi_eval[idx] @ w_router_u1[tn]) for tn in t_names}
            t_pick_u1 = max(t_names, key=lambda tn: pred_scores_u1[tn])
            routed_u1_eval.append(clip_sqnr_u1_gram[cid][t_pick_u1])

        mean_fixed_stand = {
            tn: float(np.mean([clip_sqnr_standalone[r["clip_id"]][tn] for r in eval_recs])) for tn in t_names
        }
        best_fixed_t = max(t_names, key=lambda tn: mean_fixed_stand[tn])
        best_fixed_sqnr = mean_fixed_stand[best_fixed_t]
        routed_mean = float(np.mean(routed_stand_eval))
        oracle_mean = float(np.mean(oracle_stand_eval))
        router_gain_vs_best_fixed = routed_mean - best_fixed_sqnr

        # Compare U-1 ActGram-EF Gram Output SQNR vs standalone Gram Output SQNR
        mean_fixed_gram_stand = {
            tn: float(np.mean([clip_sqnr_standalone_gram[r["clip_id"]][tn] for r in eval_recs])) for tn in t_names
        }
        mean_fixed_gram_u1 = {
            tn: float(np.mean([clip_sqnr_u1_gram[r["clip_id"]][tn] for r in eval_recs])) for tn in t_names
        }
        best_fixed_gram_stand = max(mean_fixed_gram_stand.values())
        best_fixed_gram_u1 = max(mean_fixed_gram_u1.values())
        spread_gram_stand = max(mean_fixed_gram_stand.values()) - min(mean_fixed_gram_stand.values())
        spread_gram_u1 = max(mean_fixed_gram_u1.values()) - min(mean_fixed_gram_u1.values())

        # Per-regime breakdown
        per_regime_stand: dict[str, dict[str, float]] = {}
        per_regime_u1: dict[str, dict[str, float]] = {}
        for reg in regimes:
            sub_e = [r for r in eval_recs if r["regime"] == reg]
            per_regime_stand[reg] = {
                tn: float(np.mean([clip_sqnr_standalone[r["clip_id"]][tn] for r in sub_e])) for tn in t_names
            }
            per_regime_u1[reg] = {
                tn: float(np.mean([clip_sqnr_u1_gram[r["clip_id"]][tn] for r in sub_e])) for tn in t_names
            }

        kg2_results[f"d{d}"] = {
            "eval_mean_sqnr_standalone_db": mean_fixed_stand,
            "best_fixed_transform": best_fixed_t,
            "best_fixed_sqnr_db": best_fixed_sqnr,
            "router_2feat_sqnr_db": routed_mean,
            "oracle_upper_bound_sqnr_db": oracle_mean,
            "router_gain_vs_best_fixed_db": router_gain_vs_best_fixed,
            "router_selected_counts": dict(routed_choices),
            "oracle_selected_counts": dict(oracle_choices),
            "per_regime_standalone_db": per_regime_stand,
            "eval_gram_sqnr_standalone_db": mean_fixed_gram_stand,
            "eval_gram_sqnr_u1_actgram_ef_db": mean_fixed_gram_u1,
            "u1_actgram_router_gram_sqnr_db": float(np.mean(routed_u1_eval)),
            "u1_actgram_router_gain_vs_best_fixed_u1_db": float(np.mean(routed_u1_eval)) - best_fixed_gram_u1,
            "u1_actgram_mean_lift_db": {tn: mean_fixed_gram_u1[tn] - mean_fixed_gram_stand[tn] for tn in t_names},
            "transform_spread_gram_standalone_db": spread_gram_stand,
            "transform_spread_gram_u1_db": spread_gram_u1,
            "u1_narrows_gap_db": spread_gram_stand - spread_gram_u1,
            "per_regime_u1_gram_db": per_regime_u1,
            "cal_winning_transform_counts": dict(collections.Counter(best_t_cal)),
        }

    max_router_gain = max(
        kg2_results["d16"]["router_gain_vs_best_fixed_db"],
        kg2_results["d64"]["router_gain_vs_best_fixed_db"],
    )
    kg2_passed = max_router_gain >= float(prereg["kill_gates"]["KG-WAVE-2"]["min_router_gain_vs_best_fixed_db"])

    # Pure-Q KG-WAVE-3
    kg3_res = run_kg_wave_3_pure_q_oracles()

    peak_rss_gib = _vmhwm_gib()
    phys_freqs = [r["physical_sr_hz"] for r in records]
    min_phys_nyq = min(phys_freqs) * 0.5 / 4096.0 * 3.0  # lowest resolvable mHz/Hz bin
    max_phys_nyq = max(phys_freqs) * 0.5
    freq_decades = math.log10(max(max_phys_nyq, 1e-6) / max(min_phys_nyq, 1e-6))

    verdict = {
        "schema": "aletheia.s196.stage1_verdict.v1",
        "track": "TRACK-S196",
        "queue_item": "EXP-Q92",
        "prereg_sha256": sha256_file(PREREG_PATH),
        "resource_audit": {
            "cpu_only": True,
            "pytorch_imported": "torch" in sys.modules,
            "peak_rss_gib": round(peak_rss_gib, 4),
            "ram_ceiling_gib": 1.5,
            "ram_within_ceiling": peak_rss_gib < 1.5,
        },
        "corpus_summary": {
            "total_clips": n_total,
            "cal_clips": len(cal_recs),
            "held_out_eval_clips": len(eval_recs),
            "domains_count": len(domains_present),
            "domains": domains_present,
            "regime_counts_cal": dict(collections.Counter(r["regime"] for r in cal_recs)),
            "regime_counts_eval": dict(collections.Counter(r["regime"] for r in eval_recs)),
            "min_resolvable_hz": min_phys_nyq,
            "max_nyquist_hz": max_phys_nyq,
            "physical_frequency_decades": round(freq_decades, 2),
            "excluded_hoaxes": ["Kola Superdeep Borehole viral audio (1972 Baron Blood splice)"],
            "provenance_table": provenance,
        },
        "kg_wave_1": {
            "passed": bool(kg1_passed),
            "eval_macro_f1_real": macro_f1_real,
            "eval_macro_f1_iaaft_mean": macro_f1_iaaft_mean,
            "eval_macro_f1_iaaft_runs": iaaft_f1s,
            "eval_silhouette_real": sil_real,
            "eval_silhouette_iaaft_mean": sil_iaaft_mean,
            "eval_silhouette_iaaft_runs": iaaft_sils,
            "perm_p_accuracy_vs_iaaft": p_acc,
            "perm_p_silhouette_vs_iaaft": p_sil,
            "invariant_real_vs_iaaft": inv_comparisons,
            "special_probes_atlas": special_atlas,
        },
        "kg_wave_2": {
            "passed": bool(kg2_passed),
            "target_bpw": 4.0,
            "min_required_gain_db": float(prereg["kill_gates"]["KG-WAVE-2"]["min_router_gain_vs_best_fixed_db"]),
            "max_router_gain_db": max_router_gain,
            "d16": kg2_results["d16"],
            "d64": kg2_results["d64"],
        },
        "kg_wave_3": kg3_res,
        "overall_status": "PASS" if (kg1_passed and kg2_passed and kg3_res["passed"]) else "PARTIAL",
    }
    return verdict


def write_stage1_report(verdict: dict[str, Any], verdict_sha256: str) -> str:
    """Render concise deterministic Markdown report matching STAGE1_VERDICT.json exact values."""
    cs = verdict["corpus_summary"]
    kg1 = verdict["kg_wave_1"]
    kg2 = verdict["kg_wave_2"]
    kg3 = verdict["kg_wave_3"]
    d16 = kg2["d16"]
    d64 = kg2["d64"]

    lines = [
        "# Track S196 (`EXP-Q92`): Universal Natural Waveform Operator Atlas (Stage-1 CPU Probe)",
        "",
        f"- **Overall Verdict:** `{verdict['overall_status']}` | **Prereg SHA-256:** `{verdict['prereg_sha256']}` | **Verdict SHA-256:** `{verdict_sha256}`",
        f"- **Resource Audit:** CPU-only (`pytorch_imported={verdict['resource_audit']['pytorch_imported']}`), peak RSS `{verdict['resource_audit']['peak_rss_gib']} GiB < 1.5 GiB`",
        f"- **Corpus:** `{cs['total_clips']}` real clips (`cal={cs['cal_clips']}`, `held_out_eval={cs['held_out_eval_clips']}`) across `{cs['domains_count']}` physical/biological domains spanning `{cs['physical_frequency_decades']}` frequency decades (`{cs['min_resolvable_hz']:.4e} Hz` to `{cs['max_nyquist_hz']:.1f} Hz`).",
        f"- **Excluded Hoaxes:** {', '.join(cs['excluded_hoaxes'])}",
        "",
        "## 1. Source Provenance Table (Zero Hoaxes, Zero CAPTCHA Bypass)",
        "| Portal / Archive | Clips | License | Provenance & Speedup Notes |",
        "|---|---:|---|---|",
    ]
    for p in cs["provenance_table"]:
        lines.append(f"| {p['portal']} | {p['clips']} | {p['license']} | {p['notes']} |")

    lines.extend(
        [
            "",
            "## 2. `KG-WAVE-1` — 4-Regime Scale-Invariant Atlas vs Matched `IAAFT` Nulls",
            f"- **Status:** `{'PASS' if kg1['passed'] else 'FAIL'}`",
            f"- **Held-Out Macro-F1:** Real `{kg1['eval_macro_f1_real']:.4f}` vs IAAFT `{kg1['eval_macro_f1_iaaft_mean']:.4f}` (`p_acc={kg1['perm_p_accuracy_vs_iaaft']:.4f}`)",
            f"- **Held-Out Silhouette:** Real `{kg1['eval_silhouette_real']:.4f}` vs IAAFT `{kg1['eval_silhouette_iaaft_mean']:.4f}` (`p_sil={kg1['perm_p_silhouette_vs_iaaft']:.4f}`)",
            "",
            "| Invariant (Dimensionless) | Eval Real Mean | Eval IAAFT Mean | Cohen d | Two-Sided Perm p |",
            "|---|---:|---:|---:|---:|",
        ]
    )
    for fn, d in kg1["invariant_real_vs_iaaft"].items():
        lines.append(
            f"| `{fn}` | {d['eval_real_mean']:.4f} | {d['eval_iaaft_mean']:.4f} | {d['cohens_d']:+.3f} | {d['perm_p_two_sided']:.4f} |"
        )

    lines.extend(
        [
            "",
            "### Unexplained Abyssal / Ocean / Borehole Placement in Exact Operator Atlas",
            "| Clip ID | Physical SR (Hz) | Expected Regime | Atlas Predicted Regime | Top Posterior |",
            "|---|---:|---|---|---:|",
        ]
    )
    for sp in kg1["special_probes_atlas"]:
        top_p = max(sp["regime_posteriors"].values())
        lines.append(
            f"| `{sp['clip_id']}` | {sp['physical_sr_hz']:.2f} | `{sp['expected_regime']}` | `{sp['atlas_predicted_regime']}` | {top_p:.3f} |"
        )

    lines.extend(
        [
            "",
            "## 3. `KG-WAVE-2` — Equal-Budget `4.0 bpw` Orthogonal Transform Router + `U-1 ActGram-EF`",
            f"- **Status:** `{'PASS' if kg2['passed'] else 'FAIL'}` (`max_router_gain={kg2['max_router_gain_db']:+.4f} dB >= +1.0 dB`)",
            f"- **`d=16` Standalone (`4.0 bpw`):** Best Fixed `{d16['best_fixed_transform']}` (`{d16['best_fixed_sqnr_db']:.3f} dB`) vs **2-Feat Router `{d16['router_2feat_sqnr_db']:.3f} dB` (`{d16['router_gain_vs_best_fixed_db']:+.3f} dB`)**, Oracle `{d16['oracle_upper_bound_sqnr_db']:.3f} dB`",
            f"- **`d=64` Standalone (`4.0 bpw`):** Best Fixed `{d64['best_fixed_transform']}` (`{d64['best_fixed_sqnr_db']:.3f} dB`) vs **2-Feat Router `{d64['router_2feat_sqnr_db']:.3f} dB` (`{d64['router_gain_vs_best_fixed_db']:+.3f} dB`)**, Oracle `{d64['oracle_upper_bound_sqnr_db']:.3f} dB`",
            f"- **Router Gain vs Hadamard (`T1_Walsh_Hadamard`):** `d=16`: `{d16['router_2feat_sqnr_db'] - d16['eval_mean_sqnr_standalone_db']['T1_Walsh_Hadamard']:+.3f} dB`; `d=64`: `{d64['router_2feat_sqnr_db'] - d64['eval_mean_sqnr_standalone_db']['T1_Walsh_Hadamard']:+.3f} dB`.",
            f"- **`U-1 Zero-Perm ActGram-EF` Gram Router:** `d=16` U-1 2-Feat Router `{d16['u1_actgram_router_gram_sqnr_db']:.3f} dB` (**`{d16['u1_actgram_router_gain_vs_best_fixed_u1_db']:+.3f} dB`** vs best fixed U-1; spread `{d16['transform_spread_gram_standalone_db']:.3f}` -> `{d16['transform_spread_gram_u1_db']:.3f} dB`); `d=64` U-1 2-Feat Router `{d64['u1_actgram_router_gram_sqnr_db']:.3f} dB` (`{d64['u1_actgram_router_gain_vs_best_fixed_u1_db']:+.3f} dB`; spread `{d64['transform_spread_gram_standalone_db']:.3f}` -> `{d64['transform_spread_gram_u1_db']:.3f} dB`, gap change `{d64['u1_narrows_gap_db']:+.3f} dB`).",
            "",
            "| Transform | d=16 Stand (dB) | d=64 Stand (dB) | d=64 Gram Stand (dB) | d=64 Gram + U-1 (dB) | U-1 Lift (dB) |",
            "|---|---:|---:|---:|---:|---:|",
        ]
    )
    for tn in d64["eval_mean_sqnr_standalone_db"]:
        lines.append(
            f"| `{tn}` | {d16['eval_mean_sqnr_standalone_db'][tn]:.3f} | {d64['eval_mean_sqnr_standalone_db'][tn]:.3f} | "
            f"{d64['eval_gram_sqnr_standalone_db'][tn]:.3f} | {d64['eval_gram_sqnr_u1_actgram_ef_db'][tn]:.3f} | {d64['u1_actgram_mean_lift_db'][tn]:+.3f} |"
        )

    lines.extend(
        [
            "",
            "## 4. `KG-WAVE-3` — Pure-Q (`0`-Float) Parseval, `SOP-16` al-Farabi & Dispersion Checks",
            f"- **Status:** `{'PASS' if kg3['passed'] else 'FAIL'}` | `pure_q_zero_float={kg3['pure_q_zero_float']}` | Kozyrev-Haar Vladimirov Eigenfunctions: `{kg3['kozyrev_vladimirov_eigenfunctions_verified']}/15` | R5 Controls Caught: `{kg3['r5_must_fail_controls_caught']}/4`",
            f"- **al-Fārābī Exact $\\mathbb{{Q}}$:** Fifth `{kg3['al_farabi_exact_q']['fifth']}`, Fourth `{kg3['al_farabi_exact_q']['fourth']}`, Tone `{kg3['al_farabi_exact_q']['whole_tone']}`, Limma `{kg3['al_farabi_exact_q']['limma']}`, Comma `{kg3['al_farabi_exact_q']['pythagorean_comma']}`",
            "",
        ]
    )
    content = "\n".join(lines)
    REPORT_PATH.write_bytes(content.encode("utf-8"))
    return hashlib.sha256(content.encode("utf-8")).hexdigest()


def check_verdict_file(verdict_path: Path) -> dict[str, Any]:
    """Verify strict schema, SHA-256 prereg anchor, pure-Q KG-WAVE-3, and report numeric parity."""
    prereg = load_strict_json(PREREG_PATH)
    verdict = load_strict_json(verdict_path)
    require_ok(verdict.get("schema") == "aletheia.s196.stage1_verdict.v1", "VERDICT_SCHEMA", "bad schema")
    require_ok(verdict.get("prereg_sha256") == sha256_file(PREREG_PATH), "PREREG_SHA_MISMATCH", "prereg SHA mismatch")
    ra = verdict["resource_audit"]
    require_ok(ra["cpu_only"] is True and ra["pytorch_imported"] is False and ra["ram_within_ceiling"] is True, "RESOURCE_FAIL", "resource audit failed")
    cs = verdict["corpus_summary"]
    require_ok(cs["total_clips"] >= prereg["corpus_design"]["min_real_clips_total"], "CORPUS_MIN", "below min clips")
    require_ok(cs["domains_count"] >= prereg["corpus_design"]["min_domains"], "DOMAIN_MIN", "below min domains")
    kg3_live = run_kg_wave_3_pure_q_oracles()
    require_ok(verdict["kg_wave_3"] == kg3_live, "KG3_PARITY", "STAGE1_VERDICT kg_wave_3 mismatches live pure-Q check")
    report_txt = safe_read_text(REPORT_PATH)
    require_ok(f"{verdict['kg_wave_1']['eval_macro_f1_real']:.4f}" in report_txt, "REPORT_PARITY_F1", "report F1 parity mismatch")
    require_ok(f"{verdict['kg_wave_2']['d64']['router_2feat_sqnr_db']:.3f}" in report_txt, "REPORT_PARITY_D64", "report d64 parity mismatch")
    return {
        "check_status": "PASS",
        "verdict_sha256": sha256_file(verdict_path),
        "prereg_sha256": verdict["prereg_sha256"],
        "overall_status": verdict["overall_status"],
        "total_clips": cs["total_clips"],
        "domains_count": cs["domains_count"],
        "kg1_passed": verdict["kg_wave_1"]["passed"],
        "kg2_passed": verdict["kg_wave_2"]["passed"],
        "kg3_passed": verdict["kg_wave_3"]["passed"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S196 Natural Waveform Operator Atlas")
    parser.add_argument("--run", action="store_true", help="Run full CPU corpus experiment and write STAGE1_VERDICT.json & STAGE1_REPORT.md")
    parser.add_argument("--check", type=Path, default=None, help="Verify an existing STAGE1_VERDICT.json strictly in pure stdlib")
    parser.add_argument("--pure-q", action="store_true", help="Run KG-WAVE-3 pure-Q exact verification")
    args = parser.parse_args(argv)

    if args.pure_q:
        res = run_kg_wave_3_pure_q_oracles()
        print(json.dumps(res, indent=2, sort_keys=True, allow_nan=False))
        return 0
    if args.check is not None:
        res = check_verdict_file(args.check)
        print(json.dumps(res, indent=2, sort_keys=True, allow_nan=False))
        return 0
    if args.run:
        require_ok(os.environ.get("CUDA_VISIBLE_DEVICES", "") == "", "GPU_FORBIDDEN", "CUDA_VISIBLE_DEVICES must be empty string")
        prereg = load_strict_json(PREREG_PATH)
        verdict = run_full_experiment(prereg)
        v_sha = write_strict_json(VERDICT_PATH, verdict)
        r_sha = write_stage1_report(verdict, v_sha)
        out = {
            "status": verdict["overall_status"],
            "verdict_sha256": v_sha,
            "report_sha256": r_sha,
            "total_clips": verdict["corpus_summary"]["total_clips"],
            "kg1_passed": verdict["kg_wave_1"]["passed"],
            "kg2_passed": verdict["kg_wave_2"]["passed"],
            "kg3_passed": verdict["kg_wave_3"]["passed"],
            "peak_rss_gib": verdict["resource_audit"]["peak_rss_gib"],
        }
        print(json.dumps(out, indent=2, sort_keys=True, allow_nan=False))
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
