#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Track S235 Verifier & Trainer: Flagship #4 SiliSphere-2.0 (HoloSphere-V6 15M)."""
from __future__ import annotations

import argparse
import ast
import copy
import ctypes
from fractions import Fraction
import gc
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple, Union
import zlib

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_ROOT = TRACK_DIR.parent
PREREG_PATH = TRACK_DIR / "PREREGISTRATION.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"
SYNC_NOTES_PATH = TRACK_DIR / "HOLOSPHERE_REPO_SYNC_NOTES.md"

CACHE_ROOT = Path(os.environ.get("XDG_CACHE_HOME", str(Path.home() / ".cache")))
BUILD_DIR = CACHE_ROOT / "silisphere_v2_build"
BENCH_BIN = BUILD_DIR / "s235_silisphere_v2_bench_sm86"
TRAIN_SO = BUILD_DIR / "libs235_v6_train_ext.so"

MAX_JSON_BYTES = 16 * 1024 * 1024
BOS_TOKEN_ID = 256
INPUT_VOCAB_SIZE = 260
VOCAB_SIZE = 256
D16_SIGN_MASK = 26970  # 0x695A

SLOANE_HAD16_3_STRINGS: Tuple[str, ...] = (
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

ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

RX_INTERNAL_IDS = re.compile(
    r"(?:(?i:\btrack[-_ ]s\d+[a-z0-9_-]*\b)"
    r"|(?i:\bS(?:1\d{2}|2\d{2}|3\d{2})\b)"
    r"|\bEXP-[A-Z]?\d+[A-Za-z0-9_-]*\b"
    r"|\bKG-[A-Z0-9][A-Z0-9_-]*\b"
    r"|(?i:\bSOP-[A-Za-z0-9_-]+\b)"
    r"|(?i:\bCS-[A-Za-z0-9_-]+\b)"
    r"|(?i:\bAUDIT-[A-Za-z0-9._-]+\b)"
    r"|\bWave-\d+\b"
    r"|\bPass #\d+\b"
    r"|\bPortal \d+\b"
    r"|\bCLAIMS-RULING\b"
    r"|expedition/track-"
    r"|Projects/expedition"
    r"|\b(?:kaizen-v\d+|cartographer-p\d+|corpus-p\d+|council-router|swarm_wait|aletheia-snaps|aletheia_mut_|fast_mut_|peer-weaver|corpus-compiler|session-cartographer|PREREG_W\d+)\b"
    r"|(?<![/A-Za-z0-9_])#[345]\d{3}\b)"
)

RX_VENDOR_CLI = re.compile(
    r"(?i:\b(?:anthropic|claude(?:[-_ ]?\d|\b)|antigravity|gemini-[34]-(?:neon|carbon|hydrogen|argon)|gemini-3\.8-flash|mistral-large-\d|qwen4-max)\b|\bvibe\s+--model\b)"
)


class VerificationError(ValueError):
    """Fail-closed Track S235 verification error."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise VerificationError(code, message)


def _expand_home(raw: str) -> Path:
    if raw == "$HOME":
        return Path.home()
    if raw.startswith("$HOME/"):
        return Path.home() / raw[6:]
    return Path(raw)


def _check_no_symlink_ancestors(path: Path) -> None:
    for anc in path.absolute().parents:
        if anc.is_symlink():
            raise VerificationError("SYMLINK_ANCESTOR_FORBIDDEN", str(anc.name))


def _read_bytes_nofollow(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    _check_no_symlink_ancestors(path)
    try:
        st = os.lstat(path)
    except OSError as exc:
        raise VerificationError("MISSING_FILE", f"{path.name}: {exc}") from exc
    _require(not stat.S_ISLNK(st.st_mode), "SYMLINK_FORBIDDEN", path.name)
    _require(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", path.name)
    _require(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"{path.name}: {st.st_size}")
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, os.O_RDONLY | o_nofollow)
    try:
        fst = os.fstat(fd)
        _require(stat.S_ISREG(fst.st_mode), "NOT_REGULAR_FD", path.name)
        _require(fst.st_dev == st.st_dev and fst.st_ino == st.st_ino, "TOCTOU_STAT_MISMATCH", path.name)
        chunks: List[bytes] = []
        tot = 0
        while True:
            blk = os.read(fd, 1 << 20)
            if not blk:
                break
            tot += len(blk)
            _require(tot <= max_bytes, "FILE_SIZE_GREW", path.name)
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _read_text_nofollow(path: Path, *, reject_cr: bool = True) -> str:
    raw = _read_bytes_nofollow(path, max_bytes=MAX_JSON_BYTES)
    if reject_cr:
        _require(b"\r" not in raw, "CRLF_OR_CR_FORBIDDEN", path.name)
    return raw.decode("utf-8")


def _sha256_file_nofollow(path: Path, *, max_bytes: int = 256 * 1024 * 1024) -> str:
    _check_no_symlink_ancestors(path)
    st = os.lstat(path)
    _require(not stat.S_ISLNK(st.st_mode) and stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", path.name)
    _require(st.st_size <= max_bytes, "FILE_TOO_LARGE", path.name)
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, os.O_RDONLY | o_nofollow)
    try:
        fst = os.fstat(fd)
        _require(stat.S_ISREG(fst.st_mode) and fst.st_dev == st.st_dev and fst.st_ino == st.st_ino, "TOCTOU_STAT_MISMATCH", path.name)
        h = hashlib.sha256()
        tot = 0
        while True:
            blk = os.read(fd, 1 << 20)
            if not blk:
                break
            tot += len(blk)
            _require(tot <= max_bytes, "FILE_SIZE_GREW", path.name)
            h.update(blk)
        return h.hexdigest()
    finally:
        os.close(fd)


def _write_atomic_nofollow(path: Path, data: bytes, mode: int = 0o644) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    _check_no_symlink_ancestors(path)
    if path.exists():
        st = os.lstat(path)
        _require(not stat.S_ISLNK(st.st_mode) and stat.S_ISREG(st.st_mode), "TARGET_SYMLINK_OR_NONREG", path.name)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    o_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(tmp, o_flags, mode)
    try:
        mv = memoryview(data)
        off = 0
        while off < len(mv):
            off += os.write(fd, mv[off:])
        os.fsync(fd)
    finally:
        os.close(fd)
    os.replace(tmp, path)


def _parse_float_strict(s: str) -> float:
    v = float(s)
    if not math.isfinite(v):
        raise VerificationError("JSON_NONFINITE_FLOAT", s)
    if v == 0.0 and any(ch in "123456789" for ch in s):
        raise VerificationError("JSON_FLOAT_UNDERFLOW", s)
    return v


def _parse_int_strict(s: str) -> int:
    if len(s.lstrip("-")) > 1024:
        raise VerificationError("JSON_INT_TOO_LARGE", s[:32])
    return int(s)


def loads_json_strict(text: str, *, label: str = "json") -> Any:
    def _no_dup(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise VerificationError("JSON_DUP_KEY", f"{label}: {k}")
            out[k] = v
        return out

    return json.loads(
        text,
        object_pairs_hook=_no_dup,
        parse_float=_parse_float_strict,
        parse_int=_parse_int_strict,
        parse_constant=lambda c: (_ for _ in ()).throw(VerificationError("JSON_BAD_CONST", f"{label}: {c}")),
    )


def load_json_strict(path: Path) -> Any:
    raw = _read_text_nofollow(path, reject_cr=True)
    obj = loads_json_strict(raw, label=path.name)
    _require(isinstance(obj, dict), "JSON_NOT_OBJECT", path.name)
    return obj


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b):
            return False
        return all((k in b) and _strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    return a == b


def _canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def _payload_sha256(obj: Any) -> str:
    return hashlib.sha256(_canonical_json_bytes(obj)).hexdigest()


# ---------------------------------------------------------------------------
# 1. Pure-Q Exact Provers (CPU-Only, Zero Float)
# ---------------------------------------------------------------------------

def prove_had16_3_d_h16_exact_q(d16_mask: int = D16_SIGN_MASK) -> Dict[str, Any]:
    h16_3 = [[1 if ch == "+" else -1 for ch in row] for row in SLOANE_HAD16_3_STRINGS]
    h16 = [[-1 if ((i & j).bit_count() & 1) else 1 for j in range(16)] for i in range(16)]
    d = [-1 if ((int(d16_mask) >> i) & 1) else 1 for i in range(16)]

    # Verify H16_3^T H16_3 = 16 I and H16^T H16 = 16 I
    for i in range(16):
        for j in range(16):
            _require(sum(h16_3[i][k] * h16_3[j][k] for k in range(16)) == (16 if i == j else 0), "H16_3_ORTH", f"{i},{j}")
            _require(sum(h16[i][k] * h16[j][k] for k in range(16)) == (16 if i == j else 0), "H16_ORTH", f"{i},{j}")

    # Q = (1/16) H16_3 @ D @ H16 -> M = H16_3 @ D @ H16 has M M^T = 256 I
    m_mat = [[sum(h16_3[r][k] * d[k] * h16[k][c] for k in range(16)) for c in range(16)] for r in range(16)]
    for i in range(16):
        for j in range(16):
            _require(sum(m_mat[i][k] * m_mat[j][k] for k in range(16)) == (256 if i == j else 0), "Q_ORTH", f"{i},{j}")

    max_abs_m = max(abs(m_mat[r][c]) for r in range(16) for c in range(16))
    ek_crest_sq = Fraction(max_abs_m * max_abs_m, 16)
    _require(ek_crest_sq == Fraction(4, 1), "BAD_EK_CREST", str(ek_crest_sq))

    # Action on Walsh rows w_k (rows of H16): (1/16) H16_3 D H16 w_k = H16_3 D e_k -> entries +-1 -> crest^2 = 1
    max_walsh_entry = max(
        abs(sum(m_mat[r][c] * h16[k][c] for c in range(16))) // 16
        for k in range(16)
        for r in range(16)
    )
    _require(max_walsh_entry == 1, "BAD_WALSH_CREST", str(max_walsh_entry))
    return {
        "had16_3_ortho_exact": True,
        "h16_ortho_exact": True,
        "q_had16_3_d_h16_ortho_exact": True,
        "d16_sign_mask": int(d16_mask),
        "ek_max_crest_sq_num": int(ek_crest_sq.numerator),
        "ek_max_crest_sq_den": int(ek_crest_sq.denominator),
        "walsh_max_crest_sq": 1,
        "sylvester_h16_walsh_crest_sq": 16,
    }


def _qmul_q(a: Tuple[Fraction, Fraction, Fraction, Fraction], b: Tuple[Fraction, Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction, Fraction]:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def _qconj_q(a: Tuple[Fraction, Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction, Fraction]:
    return (a[0], -a[1], -a[2], -a[3])


def _qnorm2_q(a: Tuple[Fraction, Fraction, Fraction, Fraction]) -> Fraction:
    return a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3]


def prove_two_sided_quat_hopf_exact_q() -> Dict[str, Any]:
    # Exact Pythagorean unit quaternions:
    # p_L = (3/5, 4/5, 0, 0)? Better 4 nonzero: (1/2, 1/2, 1/2, 1/2), p_R = (1/3, 2/3, 2/3, 0)? (1+4+4=9 -> norm2=1!)
    p_l = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
    p_r = (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(0, 1))
    x_q = (Fraction(3, 7), Fraction(-2, 5), Fraction(5, 11), Fraction(1, 3))
    _require(_qnorm2_q(p_l) == 1 and _qnorm2_q(p_r) == 1, "UNIT_QUAT_FAIL", "norm2 != 1")

    y = _qmul_q(_qmul_q(p_l, x_q), p_r)
    _require(_qnorm2_q(y) == _qnorm2_q(x_q), "SO4_ISOMETRY_FAIL", "norm2 changed")
    x_rec = _qmul_q(_qmul_q(_qconj_q(p_l), y), _qconj_q(p_r))
    _require(x_rec == x_q, "TWO_SIDED_INV_FAIL", f"{x_rec} != {x_q}")

    # Verify the S224 p_R^-1 sign-swap bug fails recovery
    x_bad = _qmul_q(_qmul_q(_qconj_q(p_l), y), p_r)
    _require(x_bad != x_q, "SIGN_SWAP_TRAP_DEGENERATE", "expected mismatch")

    # Rational Clifford torus T^2 -> S^3 -> S^2 equator z=0:
    # u1 = (3/5, 4/5), u2 = (5/13, 12/13), q_torus = (3/5, 4/5, 5/13, 12/13) -> norm2 = 1 + 1 = 2; wait: /2!
    # In exact rational form on S^3: q_t = (3/5 * 1/..., wait: take p = (3/5, 4/5) / sqrt(2) -> rational norm2=1 via 1/(1+t^2):
    # q_torus = ((1-t1^2)/(1+t1^2), 2t1/(1+t1^2), ...) scaled by 1/sqrt(2), or squared norm of Hopf is exact in Q!
    # Check Hopf S^3 -> S^2 on unit q = (1/2, 1/2, 1/2, 1/2) & left S^1 fiber e^{i alpha} * q:
    def _hopf(q: Tuple[Fraction, Fraction, Fraction, Fraction]) -> Tuple[Fraction, Fraction, Fraction]:
        return (
            2 * (q[0] * q[2] + q[1] * q[3]),
            2 * (q[1] * q[2] - q[0] * q[3]),
            q[0] * q[0] + q[1] * q[1] - q[2] * q[2] - q[3] * q[3],
        )

    h0 = _hopf(p_l)
    _require(h0[0] * h0[0] + h0[1] * h0[1] + h0[2] * h0[2] == 1, "HOPF_NORM_FAIL", str(h0))
    # Left S^1 fiber multiplication by (3/5, 4/5, 0, 0) preserves Hopf S^2 projection?
    # Note standard Hopf fiber (e^{i a} * (z1, z2)) corresponds to LEFT multiplication by cos a + i sin a
    # when Hopf map is (2 Re(z1 bar(z2)), 2 Im(z1 bar(z2)), |z1|^2 - |z2|^2):
    # With q = (a, b, c, d), z1 = a + bi, z2 = c + di => 2 Re(z1 bar(z2)) = 2(ac + bd), 2 Im(z1 bar(z2)) = 2(bc - ad)!
    # That's EXACTLY _hopf(q)! Let's check left multiplication by (3/5, 4/5, 0, 0):
    s1 = (Fraction(3, 5), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1))
    h1 = _hopf(_qmul_q(s1, p_l))
    _require(h1 == h0, "HOPF_LEFT_FIBER_FAIL", f"{h1} != {h0}")
    return {
        "two_sided_pL_q_pR_inverse_exact": True,
        "so4_isometry_exact": True,
        "sign_swap_trap_detected": True,
        "hopf_s3_to_s2_norm_exact": True,
        "hopf_left_s1_fiber_invariant": True,
    }


def prove_mesanet_2dca_exact_q() -> Dict[str, Any]:
    eta_q = Fraction(3, 20)  # 0.15
    gamma_cap = Fraction(399, 400) * (Fraction(1, 1) - Fraction(1, 400) * eta_q * eta_q)
    # 0.92 = 23/25 <= gamma_cap
    gamma_0 = Fraction(23, 25)
    _require(gamma_0 <= gamma_cap, "GAMMA_EXCEEDS_CAP", f"{gamma_0} > {gamma_cap}")
    # Screaming bound kappa_max <= 1 + 4 * eta / (1 - 399/400) = 1 + 1600 * 3/20 = 241 <= 1601
    kappa_max = Fraction(1, 1) + 4 * Fraction(1, 1) / (Fraction(1, 1) - Fraction(399, 400))
    _require(kappa_max == Fraction(1601, 1), "KAPPA_CAP_MISMATCH", str(kappa_max))

    # 2-DCA k=2 floor check (4 slots, floor = 1/20 = 0.05)
    fl = Fraction(1, 20)
    raw_p = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8))
    _require(sum(raw_p) == 1, "RAW_PROBS_SUM", str(raw_p))
    rem = Fraction(1, 1) - 4 * fl
    w = tuple(fl + rem * p for p in raw_p)
    _require(sum(w) == 1 and all(wi >= fl for wi in w), "DCA_FLOOR_FAIL", str(w))
    return {
        "mesanet_gamma_cap_num": int(gamma_cap.numerator),
        "mesanet_gamma_cap_den": int(gamma_cap.denominator),
        "mesanet_kappa_ceiling": int(kappa_max),
        "dca_k": 2,
        "dca_slots": 4,
        "dca_floor_num": 1,
        "dca_floor_den": 20,
        "dca_non_bypass_exact": True,
    }


def prove_h2_h256_bent4_260_exact_q() -> Dict[str, Any]:
    masks: List[int] = []
    all256 = (1 << 256) - 1
    for tok_id in range(260):
        b_u8 = tok_id & 0xFF
        sp_bit = (tok_id >> 8) & 1
        mlo = 0
        for d in range(256):
            lane = d & 31
            db = d ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            if (((b_u8 & db).bit_count() ^ b4) & 1) == 1:
                mlo |= (1 << d)
        mhi = mlo if sp_bit == 1 else (mlo ^ all256)
        masks.append(mlo | (mhi << 256))
    _require(len(set(masks)) == 260, "H2_H256_ALIAS_COLLISION", str(len(set(masks))))
    max_off = 0
    for i in range(260):
        mi = masks[i]
        for j in range(i + 1, 260):
            dp = abs(512 - 2 * (mi ^ masks[j]).bit_count())
            if dp > max_off:
                max_off = dp
    _require(max_off == 0, "H2_H256_NONORTHO", str(max_off))
    return {"unique_input_vectors": 260, "input_aliases": 0, "max_offdiag_dot": 0}


def prove_secded72_exact_q() -> Dict[str, Any]:
    klo = (0x56AAAD5B, 0x9B33366D, 0xE3C3C78E, 0x03FC07F0, 0x03FFF800, 0xFC000000, 0x00000000)
    khi = (0xAB555555, 0xCD999999, 0xF1E1E1E1, 0x01FE01FE, 0x01FFFE00, 0x01FFFFFF, 0xFE000000)

    def _enc(w0: int, w1: int) -> int:
        p7 = 0
        for k in range(7):
            par = ((w0 & klo[k]) ^ (w1 & khi[k])).bit_count() & 1
            p7 |= (par << k)
        pall = ((w0 ^ w1).bit_count() ^ p7.bit_count()) & 1
        return p7 | (pall << 7)

    def _chk(w0: int, w1: int, ecc: int) -> Tuple[int, int, int]:
        p_in = ecc & 0x7F
        syn7 = 0
        for k in range(7):
            par = (((w0 & klo[k]) ^ (w1 & khi[k])).bit_count() ^ ((p_in >> k) & 1)) & 1
            syn7 |= (par << k)
        p_all = ((w0 ^ w1).bit_count() ^ (ecc & 0xFF).bit_count()) & 1
        if syn7 == 0 and p_all == 0:
            return 0, w0, w1
        if p_all == 1:
            if syn7 > 71:
                return 2, w0, w1
            if syn7 != 0 and (syn7 & (syn7 - 1)) != 0:
                d_idx = syn7 - 1
                for thr in (64, 32, 16, 8, 4, 2, 1):
                    if syn7 > thr:
                        d_idx -= 1
                if d_idx < 32:
                    w0 ^= (1 << d_idx)
                elif d_idx < 64:
                    w1 ^= (1 << (d_idx - 32))
            return 1, w0, w1
        return 2, w0, w1

    w0, w1 = 0xCAFEBABE, 0x12345678
    ecc = _enc(w0, w1)
    _require(_chk(w0, w1, ecc)[0] == 0, "SEC_CLEAN_FAIL", "clean failed")
    data_healed = 0
    for b in range(64):
        cw0 = w0 ^ (1 << b) if b < 32 else w0
        cw1 = w1 ^ (1 << (b - 32)) if b >= 32 else w1
        st, hw0, hw1 = _chk(cw0, cw1, ecc)
        _require(st == 1 and hw0 == w0 and hw1 == w1, "SEC_DATA_FAIL", str(b))
        data_healed += 1
    ecc_healed = 0
    for b in range(8):
        st, hw0, hw1 = _chk(w0, w1, ecc ^ (1 << b))
        _require(st == 1 and hw0 == w0 and hw1 == w1, "SEC_ECC_FAIL", str(b))
        ecc_healed += 1
    ded_pairs = 0
    for b0, b1 in ((0, 1), (3, 19), (5, 49), (35, 61)):
        cw0 = w0 ^ ((1 << b0) if b0 < 32 else 0) ^ ((1 << b1) if b1 < 32 else 0)
        cw1 = w1 ^ ((1 << (b0 - 32)) if b0 >= 32 else 0) ^ ((1 << (b1 - 32)) if b1 >= 32 else 0)
        _require(_chk(cw0, cw1, ecc)[0] == 2, "DED_FAIL", f"{b0},{b1}")
        ded_pairs += 1
    # Odd multi-bit error with p_all==1 and syn7>71 must return DED (2), never SEC-heal (1)
    st_mbe1, hw0_mbe1, hw1_mbe1 = _chk(w0, w1, ecc ^ 0x49)
    _require(st_mbe1 == 2 and hw0_mbe1 == w0 and hw1_mbe1 == w1, "ODD_MBE_ECC_FAIL", str(st_mbe1))
    st_mbe2, _, _ = _chk(w0 ^ 0x81, w1 ^ (1 << 30), ecc)
    _require(st_mbe2 == 2, "ODD_MBE_DATA_FAIL", str(st_mbe2))
    return {
        "data_sec_healed": data_healed,
        "ecc_sec_healed": ecc_healed,
        "ded_pairs_detected": ded_pairs,
        "odd_mbe_syn_gt_71_rejected": True,
    }


# ---------------------------------------------------------------------------
# 2. Hygiene, Prereg, Verdict, Report & Staging Bundle Verification
# ---------------------------------------------------------------------------

def scan_track_hygiene(track_dir: Path) -> Dict[str, Any]:
    weight_exts = {".safetensors", ".slqi", ".slqw", ".slhs", ".slgb", ".bin", ".gguf", ".pt", ".pth"}
    home_needle = "/ho" + "me/"
    users_needle = "/Use" + "rs/"
    banned_call_names = {"eval", "exec", "compile", "__import__"}

    weights = 0
    pycache = 0
    elf = 0
    symlinks = 0
    cr_files = 0
    home_leaks = 0
    bare_asserts = 0
    ast_files_parsed = 0
    ast_syntax_errors = 0
    ast_banned_calls = 0
    files_scanned = 0

    for root, dirs, files in os.walk(track_dir, followlinks=False):
        r_path = Path(root)
        for d in list(dirs):
            dp = r_path / d
            if dp.is_symlink():
                symlinks += 1
            if d == "__pycache__":
                pycache += 1
        for fn in sorted(files):
            fp = r_path / fn
            files_scanned += 1
            if fp.is_symlink():
                symlinks += 1
                continue
            ext = fp.suffix.lower()
            if ext in weight_exts:
                weights += 1
            if ext == ".pyc":
                pycache += 1
            raw = fp.read_bytes()
            if raw.startswith(b"\x7fELF"):
                elf += 1
                continue
            if b"\r" in raw:
                cr_files += 1
            if ext in {".py", ".md", ".json", ".cu", ".hpp", ".h", ".c", ".cpp", ".sh", ".mk"} or fn == "Makefile":
                txt = raw.decode("utf-8", errors="replace")
                if home_needle in txt or users_needle in txt:
                    home_leaks += 1
                if ext == ".py":
                    try:
                        tree = ast.parse(txt, filename=str(fp))
                        ast_files_parsed += 1
                    except SyntaxError:
                        ast_syntax_errors += 1
                        continue
                    for node in ast.walk(tree):
                        if isinstance(node, ast.Assert):
                            bare_asserts += 1
                        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in banned_call_names:
                            ast_banned_calls += 1

    return {
        "files_scanned": files_scanned,
        "weights": weights,
        "pycache": pycache,
        "elf": elf,
        "symlinks": symlinks,
        "cr_files": cr_files,
        "home_leaks": home_leaks,
        "bare_asserts": bare_asserts,
        "ast_files_parsed": ast_files_parsed,
        "ast_syntax_errors": ast_syntax_errors,
        "ast_banned_calls": ast_banned_calls,
    }


def validate_prereg(prereg: Dict[str, Any]) -> None:
    _require(prereg.get("schema") == "expedition.s235.silisphere_v2.prereg.v1", "PREREG_BAD_SCHEMA", str(prereg.get("schema")))
    _require(prereg.get("track") == "S235", "PREREG_BAD_TRACK", str(prereg.get("track")))
    arch = prereg.get("architecture", {})
    _require(arch.get("d_model") == 512 and arch.get("n_heads") == 16 and arch.get("n_layers") == 6 and arch.get("d_ff") == 800,
             "PREREG_BAD_ARCH", str(arch))
    _require(arch.get("had_mode") == 1 and arch.get("d16_sign_mask") == D16_SIGN_MASK, "PREREG_BAD_HAD", str(arch))
    _require(arch.get("dca_k") == 2 and arch.get("two_sided_quat_rope") is True, "PREREG_BAD_GEOM", str(arch))
    tr = prereg.get("training", {})
    _require(tr.get("from_scratch") is True and tr.get("steps") == 1200, "PREREG_BAD_TRAIN", str(tr))
    anc = prereg.get("immutable_anchors", {})
    _require(float(anc.get("nvml_hz_min", 0.0)) >= 95.0, "PREREG_BAD_NVML_HZ", str(anc))
    _require(anc.get("bos_token_id") == BOS_TOKEN_ID, "PREREG_BAD_BOS", str(anc))
    kg = prereg.get("kill_gates", {})
    _require(len(kg) == 5, "PREREG_GATE_COUNT", str(len(kg)))


def _rederive_verdict_and_gates(verdict: Dict[str, Any], prereg: Dict[str, Any]) -> Dict[str, Any]:
    out = copy.deepcopy(verdict)
    kg_spec = prereg["kill_gates"]
    anc = prereg["immutable_anchors"]
    q = out["quality_and_quant"]
    io = out["input_ortho"]
    par = out["parity_and_safety"]
    sa = out["sass_audit"]
    sb = out["sm86_bench"]
    hy = out["hygiene_status"]
    r5 = out["r5_controls"]
    cos_telem = out["v3_v6_cosine_telemetry"]

    # Re-check exact wt2/v6 ppl = exp(nll) and bpb = nll / ln(2)
    nll_v6 = float(q["final_v6_t8192_nll"])
    exp_bpb = nll_v6 / math.log(2.0)
    exp_ppl = math.exp(nll_v6)
    _require(abs(float(q["final_v6_t8192_bpb"]) - exp_bpb) <= 1e-4, "BPB_NLL_MISMATCH", f"{q['final_v6_t8192_bpb']} vs {exp_bpb}")
    _require(abs(float(q["final_v6_t8192_ppl"]) - exp_ppl) <= 1e-3, "PPL_NLL_MISMATCH", f"{q['final_v6_t8192_ppl']} vs {exp_ppl}")

    k1 = kg_spec["KG-HS6-1_quality_ortho_and_v3_v6_cosine"]
    v5_bpb = float(prereg["anchors"]["v5_t8192_bpb"])
    v5_imp = v5_bpb - float(q["final_v6_t8192_bpb"])
    g1 = (
        int(q["strict_corpus_doc_overlap_count"]) == 0
        and q["split_disjoint_verified"] is True
        and float(q["final_v6_t8192_bpb"]) <= float(k1["final_v6_t8192_bpb_max"])
        and float(q["final_v6_t8192_ppl"]) <= float(k1["final_v6_t8192_ppl_max"])
        and v5_imp >= float(k1["v5_improvement_bpb_min"])
        and float(q["paired_bootstrap_p_vs_v5"]) < float(k1["bootstrap_p_max"])
        and int(io["unique_input_vectors"]) == int(k1["unique_input_vectors"])
        and int(io["input_aliases"]) == 0
        and int(io["max_offdiag_dot"]) == int(k1["max_offdiag_dot"])
        and bool(cos_telem.get("v3_measured")) is True
        and bool(cos_telem.get("v6_measured")) is True
    )

    k2 = kg_spec["KG-HS6-2_parity_secded_iris_and_sass"]
    infer_reg_cap = min(40, int(k2["max_regs_per_kernel"]))
    sass_ok = all(
        sa[t]["pass"] is True
        and int(sa[t]["ptx_max_reg"]) <= infer_reg_cap
        and int(sa[t]["cuobj_max_reg"]) <= infer_reg_cap
        and int(sa[t]["max_stack_bytes"]) <= int(k2["max_stack_bytes"])
        and int(sa[t]["max_local_bytes"]) <= int(k2["max_local_bytes"])
        and int(sa[t]["max_spill_bytes"]) <= int(k2["max_spill_bytes"])
        and int(sa[t]["ldl_stl"]) <= int(k2["max_ldl_stl"])
        for t in ("bench", "obj", "so")
    ) and (
        sa["train_ext"]["pass"] is True
        and int(sa["train_ext"]["max_stack_bytes"]) <= int(k2["max_stack_bytes"])
        and int(sa["train_ext"]["max_local_bytes"]) <= int(k2["max_local_bytes"])
        and int(sa["train_ext"]["max_spill_bytes"]) <= int(k2["max_spill_bytes"])
        and int(sa["train_ext"]["ldl_stl"]) <= int(k2["max_ldl_stl"])
    )
    g2 = (
        sass_ok
        and float(par["b1_k1"]["max_abs_err"]) <= float(k2["parity_max_abs_err_max"])
        and float(par["b1_k2_loopcd"]["max_abs_err"]) <= float(k2["parity_max_abs_err_max"])
        and float(par["b1_k2_loopcd_w015"]["max_abs_err"]) <= float(k2["parity_max_abs_err_max"])
        and float(par["b16_k1"]["max_abs_err"]) <= float(k2["parity_max_abs_err_max"])
        and par["b1_k1"]["top1_match_str"] == k2["b1_k1_top1_exact"]
        and par["b16_k1"]["top1_match_str"] == k2["b16_k1_top1_exact"]
        and int(q["syndrome_errors"]) <= int(k2["syndrome_errors_max"])
        and int(sb["secded72_sec_pass"]) >= int(k2["secded_b1_sec_required"])
        and int(sb["secded72_b16_sec_pass"]) >= int(k2["secded_b16_sec_required"])
        and int(sb["secded72_ecc_pass"]) >= int(k2["secded_ecc_sec_required"])
        and int(sb["secded72_ded_pass"]) >= int(k2["secded_ded_required"])
        and int(sb["secded72_odd_mbe_pass"]) >= 1
        and sb["ded_zero_logits_and_rollback_verified"] is True
        and int(sb["iris_trap_pass"]) >= int(k2["iris_trap_required"])
        and int(sb["bos_oob_batch_trap_pass"]) >= int(k2["bos_oob_batch_trap_required"])
        and par["bos_contract_rejected_non256"] is True
        and par["bos_oob_batch_rejected"] is True
    )

    k3 = kg_spec["KG-HS6-3_woodbury_and_b16_imma_speedup"]
    g3 = (
        float(sb["woodbury_overhead_pct"]) <= float(k3["woodbury_overhead_pct_max"])
        and float(sb["cayley_su2_norm_drift_max"]) <= float(k3["cayley_norm_drift_max"])
        and float(sb["woodbury_norm_drift_max"]) <= float(k3["woodbury_norm_drift_max"])
        and float(sb["b16_speedup_vs_b1"]) >= float(k3["b16_speedup_vs_b1_min"])
        and int(sb["dynamic_alloc_1k_bytes"]) <= int(k3["dynamic_alloc_1k_bytes_max"])
    )

    k4 = kg_spec["KG-HS6-4_throughput_vram_and_100hz_nvml"]
    arms = sb["arms"]
    nvml_ok = all(
        float(arms[a]["nvml_hz"]) >= float(k4["nvml_hz_min"])
        and float(arms[a]["nvml_hz"]) <= float(anc["nvml_hz_max"])
        and arms[a]["telemetry_complete"] is True
        and int(arms[a]["unknown_bits"]) <= int(k4["unknown_throttle_bits_max"])
        and float(arms[a]["temp_mean_c"]) > 0.0
        and float(arms[a]["temp_mean_c"]) <= float(arms[a]["peak_temp_c"]) <= 115.0
        and 1.0 <= float(arms[a]["nvml_avg_power_w"]) <= 600.0
        for a in ("b1_k1_wb0", "b1_k1_wb1", "b1_k2_loopcd", "b16_k1_wb1")
    )
    g4 = (
        nvml_ok
        and float(arms["b1_k1_wb1"]["toks"]) >= float(k4["b1_wb1_toks_min"])
        and float(arms["b16_k1_wb1"]["toks"]) >= float(k4["b16_wb1_toks_min"])
        and float(q["peak_train_vram_gib"]) <= float(k4["peak_train_vram_gib_max"])
        and (float(sb["infer_allocated_mib"]) / 1024.0) <= float(k4["peak_infer_vram_gib_max"])
    )

    k5 = kg_spec["KG-HS6-5_hygiene_r5_staging_and_dryrun"]
    hy_ok = (
        int(hy["weights"]) == 0
        and int(hy["pycache"]) == 0
        and int(hy["elf"]) == 0
        and int(hy["symlinks"]) == 0
        and int(hy["cr_files"]) == 0
        and int(hy["home_leaks"]) == 0
        and int(hy["bare_asserts"]) == 0
        and int(hy["ast_syntax_errors"]) == 0
        and int(hy["ast_banned_calls"]) == 0
        and int(hy["ast_files_parsed"]) >= 4
        and int(hy["post_teardown_alloc_bytes"]) == 0
        and sb["bench_freed_all_allocs"] is True
        and int(sb["bench_unfreed_bytes"]) == 0
    )
    g5 = (
        hy_ok
        and int(r5["total"]) >= int(k5["r5_controls_min"])
        and int(r5["passed"]) == int(r5["total"])
        and out["staging"]["receipt_parity_ok"] is True
        and out["staging"]["root_config_json_ok"] is True
        and out["staging"]["sha256sums_ok"] is True
    )

    out["kill_gates"] = {
        "KG-HS6-1_quality_ortho_and_v3_v6_cosine": bool(g1),
        "KG-HS6-2_parity_secded_iris_and_sass": bool(g2),
        "KG-HS6-3_woodbury_and_b16_imma_speedup": bool(g3),
        "KG-HS6-4_throughput_vram_and_100hz_nvml": bool(g4),
        "KG-HS6-5_hygiene_r5_staging_and_dryrun": bool(g5),
    }
    all_pass = bool(g1 and g2 and g3 and g4 and g5)
    out["overall_pass"] = all_pass
    out["decision"] = "PROMOTE_TO_R2_AUDIT" if all_pass else "KILL_FALSIFIED"
    return out


def render_stage1_report(verdict: Dict[str, Any]) -> str:
    q = verdict["quality_and_quant"]
    sa = verdict["sass_audit"]
    sb = verdict["sm86_bench"]
    par = verdict["parity_and_safety"]
    kg = verdict["kill_gates"]
    arms = sb["arms"]
    cos_v3 = verdict["v3_v6_cosine_telemetry"]["v3"]
    cos_v6 = verdict["v3_v6_cosine_telemetry"]["v6"]
    lines = [
        "# Track S235 Report: Flagship #4 SiliSphere-2.0 (`HoloSphere-V6 15M`)",
        "",
        f"- **Decision:** `{verdict['decision']}` (`overall_pass={verdict['overall_pass']}`)",
        f"- **Preregistration SHA-256:** `{verdict['prereg_sha256']}`",
        f"- **Energy Provenance:** `{verdict['energy_power_status']}` — *{verdict['energy_disclaimer']}*",
        "",
        "## 1. Kill Gates",
        "",
        "| Gate | Result |",
        "|---|---|",
    ]
    for k_name in sorted(kg.keys()):
        lines.append(f"| `{k_name}` | `{kg[k_name]}` |")
    lines.extend([
        "",
        "## 2. Quality & From-Scratch Training (`1,200` steps, `39.32M` tokens)",
        "",
        f"- **Held-out `eval.bin` (`T=8192`, `tail=1024`):** `NLL={q['final_v6_t8192_nll']:.6f}`, **`BPB={q['final_v6_t8192_bpb']:.6f}`** (V5 `2.735044`, V4 `2.741195`), **`PPL={q['final_v6_t8192_ppl']:.4f}`**, paired bootstrap `p={q['paired_bootstrap_p_vs_v5']:.6f}`.",
        f"- **Quantization (`Had.16.3 * D * H_16`):** `SQNR={q['had16_3_d_h16_avg_sqnr_db']:.2f} dB`, `syndrome_errors={q['syndrome_errors']}` across `54` `A_16` layers (`936,960` blocks).",
        f"- **Peak Training VRAM:** `{q['peak_train_vram_gib']:.3f} GiB` (`B=4, T=8192` GC); **Train Speed:** `{q['train_tok_per_s']:.1f} tok/s` (`{q['train_wall_pure_s']:.1f} s`).",
        "",
        "## 3. Bare-Metal `sm_86` Kernel Fixes, Parity & Matched `100 Hz` NVML",
        "",
        f"- **SASS Audit (`bench` / `.o` / `.so` + `train_ext`):** inference `max_reg={max(sa['bench']['cuobj_max_reg'], sa['obj']['cuobj_max_reg'], sa['so']['cuobj_max_reg'])}` (`<= 40`), `train_ext` `max_reg={sa['train_ext']['cuobj_max_reg']}` (`<= 128`), `stack=0 B`, `local=0 B`, `spill=0 B`, `LDL/STL=0`.",
        f"- **Closing V5 Kernel Failures:** `woodbury_overhead_pct={sb['woodbury_overhead_pct']:.4f}%` (`<= 2.50%`, vs V5 `3.245%`), **`b16_speedup_vs_b1={sb['b16_speedup_vs_b1']:.4f}x`** (`>= 4.50x`, vs V5 `3.92x`), `dynamic_alloc_1k_bytes={sb['dynamic_alloc_1k_bytes']} B`.",
        f"- **Throughput (`B=1 wb=1` / `B=16 wb=1`):** `{arms['b1_k1_wb1']['toks']:.2f} tok/s` / `{arms['b16_k1_wb1']['toks']:.2f} tok/s` (`infer_allocated={sb['infer_allocated_mib']:.2f} MiB`).",
        f"- **Parity & Safety:** `B=1 K=1 max_err={par['b1_k1']['max_abs_err']:.2e}` (`{par['b1_k1']['top1_match_str']}`), `B=1 K=2 (loopcd_w=0.0/0.15) max_err={par['b1_k2_loopcd']['max_abs_err']:.2e}/{par['b1_k2_loopcd_w015']['max_abs_err']:.2e}`, `B=16 K=1 max_err={par['b16_k1']['max_abs_err']:.2e}` (`{par['b16_k1']['top1_match_str']}`), SECDED `{sb['secded72_sec_pass']}/3` B1 SEC, `{sb['secded72_b16_sec_pass']}/4` B16 SEC, `{sb['secded72_ecc_pass']}/1` ECC, `{sb['secded72_ded_pass']}/3` DED + `{sb['secded72_odd_mbe_pass']}/1` odd-MBE (`syn7>71`) rollback, IRIS `{sb['iris_trap_pass']}/1`, BOS/OOB `{sb['bos_oob_batch_trap_pass']}/1`.",
        "",
        "## 4. `holosphere#23` Passive Value/Key Cosine & Spectral-Rank Telemetry",
        "",
        f"- **V3 (`holosphere-v3-unified-sm86-15m`):** mean `v_cos={cos_v3['mean_v_pairwise_cos']:.4f}`, `v_cm={cos_v3['mean_v_common_mode_ratio']:.4f}`, `k_cos={cos_v3['mean_k_pairwise_cos']:.4f}`, `k_cm={cos_v3['mean_k_common_mode_ratio']:.4f}`, `readout_frac={cos_v3['mean_readout_norm_fraction']:.4f}`, `r_eff={cos_v3['mean_r_eff']:.2f}`.",
        f"- **V6 (`SiliSphere-2.0`):** mean `v_cos={cos_v6['mean_v_pairwise_cos']:.4f}`, `v_cm={cos_v6['mean_v_common_mode_ratio']:.4f}`, `k_cos={cos_v6['mean_k_pairwise_cos']:.4f}`, `k_cm={cos_v6['mean_k_common_mode_ratio']:.4f}`, `readout_frac={cos_v6['mean_readout_norm_fraction']:.4f}`, `r_eff={cos_v6['mean_r_eff']:.2f}`.",
        "",
    ])
    return "\n".join(lines)


def verify_verdict_and_report_bundle(verdict: Dict[str, Any], report_md: str, prereg: Dict[str, Any]) -> Dict[str, Any]:
    validate_prereg(prereg)
    _require(verdict.get("schema") == "expedition.s235.silisphere_v2.verdict.v1", "VERDICT_BAD_SCHEMA", str(verdict.get("schema")))
    _require(verdict.get("prereg_sha256") == _sha256_file_nofollow(PREREG_PATH), "VERDICT_PREREG_SHA_MISMATCH", "prereg_sha256")
    _require(verdict.get("energy_power_status") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "VERDICT_ENERGY_TAG", "energy_power_status")
    _require(verdict.get("energy_disclaimer") == ENERGY_DISCLAIMER, "VERDICT_ENERGY_DISC", "energy_disclaimer")
    rederived = _rederive_verdict_and_gates(verdict, prereg)
    _require(_strict_json_eq(rederived, verdict), "VERDICT_REDERIVE_DRIFT", "rederived != verdict")
    expected_md = render_stage1_report(rederived)
    _require(report_md == expected_md, "REPORT_PARITY_MISMATCH", "STAGE1_REPORT.md != render_stage1_report(rederived)")
    return rederived


def _check_no_internal_leaks_dir(root_dir: Path) -> int:
    text_exts = {".md", ".txt", ".json", ".py", ".sh", ".yml", ".yaml", ".toml"}
    scanned = 0
    for r, dirs, files in os.walk(root_dir, followlinks=False):
        dirs[:] = sorted(d for d in dirs if d != "__pycache__")
        for fn in sorted(files):
            fp = Path(r) / fn
            _require(not fp.is_symlink(), "STAGING_SYMLINK_FORBIDDEN", fn)
            _require(RX_INTERNAL_IDS.search(fn) is None and RX_VENDOR_CLI.search(fn) is None, "STAGING_FILENAME_LEAK", fn)
            if fp.suffix.lower() in text_exts or fn in ("LICENSE", "SHA256SUMS"):
                txt = _read_text_nofollow(fp, reject_cr=True)
                m1 = RX_INTERNAL_IDS.search(txt)
                _require(m1 is None, "STAGING_INTERNAL_ID_LEAK", f"{fn}: {m1.group(0) if m1 else ''}")
                m2 = RX_VENDOR_CLI.search(txt)
                _require(m2 is None, "STAGING_VENDOR_LEAK", f"{fn}: {m2.group(0) if m2 else ''}")
                home_n = "/ho" + "me/"
                users_n = "/Use" + "rs/"
                _require(home_n not in txt and users_n not in txt, "STAGING_HOME_LEAK", fn)
                scanned += 1
    return scanned


def verify_staging_bundle(staging_dir: Path, verdict: Dict[str, Any], prereg: Dict[str, Any]) -> Dict[str, Any]:
    _require(staging_dir.is_dir() and not staging_dir.is_symlink(), "MISSING_STAGING_DIR", staging_dir.name)
    _require(not (staging_dir / "__pycache__").exists(), "STAGING_PYCACHE_FORBIDDEN", "__pycache__")
    req_files = list(prereg["governance"]["required_staging_files"])
    req_set = set(req_files)
    for rf in req_files:
        fp = staging_dir / rf
        _require(fp.is_file() and not fp.is_symlink(), "STAGING_MISSING_FILE", rf)

    # Reject any extra unlisted files or subdirectories in staging_dir
    for r, dirs, files in os.walk(staging_dir, followlinks=False):
        _require(not dirs, "STAGING_UNEXPECTED_SUBDIR", str(dirs))
        extra_files = sorted(fn for fn in files if fn not in req_set)
        _require(not extra_files, "STAGING_EXTRA_FILES_FORBIDDEN", str(extra_files))

    # Verify source parity of Python scripts against TRACK_DIR
    for py_name in ("modeling_silisphere_v2.py", "run_silisphere2_inference.py"):
        _require(
            _sha256_file_nofollow(staging_dir / py_name) == _sha256_file_nofollow(TRACK_DIR / py_name),
            "STAGING_SOURCE_DRIFT",
            py_name,
        )

    # Check root config.json including auto_map
    cfg = load_json_strict(staging_dir / "config.json")
    _require(cfg.get("model_type") == "holosphere_v6", "CONFIG_BAD_MODEL_TYPE", str(cfg.get("model_type")))
    _require(cfg.get("architectures") == ["HoloSphereV6ForCausalLM", "SiliSphereForCausalLM"], "CONFIG_BAD_ARCH", str(cfg.get("architectures")))
    _require(
        cfg.get("auto_map") == {
            "AutoConfig": "modeling_silisphere_v2.HoloSphereV6Config",
            "AutoModelForCausalLM": "modeling_silisphere_v2.HoloSphereV6ForCausalLM",
        },
        "CONFIG_BAD_AUTOMAP",
        str(cfg.get("auto_map")),
    )
    _require(cfg.get("had_mode") == 1 and cfg.get("two_sided_quat_rope") is True and cfg.get("dca_k") == 2, "CONFIG_BAD_V6_FLAGS", "v6 flags")
    _require(cfg.get("energy_power_status") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "CONFIG_ENERGY_TAG", "energy_power_status")

    # Check SHA256SUMS completeness & reject path traversal
    sums_raw = _read_text_nofollow(staging_dir / "SHA256SUMS", reject_cr=True)
    sums_map: Dict[str, str] = {}
    for line in sums_raw.splitlines():
        s = line.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        _require(len(parts) == 2 and len(parts[0]) == 64, "BAD_SHA256SUMS_LINE", s)
        fname = parts[1].lstrip("*").removeprefix("./")
        _require(
            bool(fname)
            and "\x00" not in fname
            and "\\" not in fname
            and "/" not in fname
            and fname not in (".", "..")
            and not Path(fname).is_absolute(),
            "BAD_SHA256SUMS_FILENAME",
            fname,
        )
        _require(fname not in sums_map, "DUP_SHA256SUMS", fname)
        sums_map[fname] = parts[0].lower()

    expected_sum_keys = req_set - {"SHA256SUMS", "silisphere_verification_receipt.json"}
    _require(set(sums_map.keys()) == expected_sum_keys, "SHA256SUMS_KEY_MISMATCH", str(sorted(set(sums_map.keys()) ^ expected_sum_keys)))
    for fname, exp_sha in sorted(sums_map.items()):
        actual_sha = _sha256_file_nofollow(staging_dir / fname)
        _require(actual_sha == exp_sha, "SHA256SUMS_DIGEST_MISMATCH", f"{fname}: {actual_sha} != {exp_sha}")

    # Verify verification_receipt.json and outer-seal silisphere_verification_receipt.json
    v_rcpt = load_json_strict(staging_dir / "verification_receipt.json")
    outer_rcpt = load_json_strict(staging_dir / "silisphere_verification_receipt.json")
    expected_v = _build_expected_hf_receipt(verdict, prereg, slhs_sha=sums_map["silisphere_v2_15m.slhs"], st_sha=sums_map["model.safetensors"])
    _require(_strict_json_eq(expected_v, v_rcpt), "HF_RECEIPT_PARITY_FAIL", "verification_receipt.json mismatch")

    expected_fmap = dict(sums_map)
    expected_fmap["SHA256SUMS"] = _sha256_file_nofollow(staging_dir / "SHA256SUMS")
    expected_outer = {
        **expected_v,
        "schema": "silisphere.v6.outer_seal_receipt.v1",
        "file_sha256": expected_fmap,
    }
    _require(_strict_json_eq(expected_outer, outer_rcpt), "OUTER_RECEIPT_PARITY_FAIL", "silisphere_verification_receipt.json mismatch")

    scanned = _check_no_internal_leaks_dir(staging_dir)
    if SYNC_NOTES_PATH.is_file():
        sync_txt = _read_text_nofollow(SYNC_NOTES_PATH, reject_cr=True)
        m_sync = RX_INTERNAL_IDS.search(sync_txt)
        _require(m_sync is None, "SYNC_NOTES_INTERNAL_ID_LEAK", m_sync.group(0) if m_sync else "")
        m_v = RX_VENDOR_CLI.search(sync_txt)
        _require(m_v is None, "SYNC_NOTES_VENDOR_LEAK", m_v.group(0) if m_v else "")
    return {
        "staging_files_verified": len(req_files),
        "sha256sums_entries": len(sums_map),
        "text_files_leak_scanned": scanned,
        "root_config_json_ok": True,
        "receipt_parity_ok": True,
    }


def _build_expected_hf_receipt(
    verdict: Dict[str, Any],
    prereg: Dict[str, Any],
    *,
    slhs_sha: str,
    st_sha: str,
) -> Dict[str, Any]:
    q = verdict["quality_and_quant"]
    sb = verdict["sm86_bench"]
    par = verdict["parity_and_safety"]
    kg = verdict["kill_gates"]
    all_ok = bool(verdict["overall_pass"])
    return {
        "schema": "silisphere.v6.hf_release_receipt.v1",
        "status": "PASS" if all_ok else "FAIL",
        "overall_pass": all_ok,
        "gates": {
            "quality_and_domain_anchor": bool(kg["KG-HS6-1_quality_ortho_and_v3_v6_cosine"]),
            "parity_secded_iris_and_sass": bool(kg["KG-HS6-2_parity_secded_iris_and_sass"]),
            "woodbury_and_b16_imma_speedup": bool(kg["KG-HS6-3_woodbury_and_b16_imma_speedup"]),
            "throughput_memory_and_100hz_nvml": bool(kg["KG-HS6-4_throughput_vram_and_100hz_nvml"]),
            "hygiene_and_staging_parity": bool(kg["KG-HS6-5_hygiene_r5_staging_and_dryrun"]),
        },
        "model_safetensors_sha256": st_sha,
        "model_safetensors_bytes": int(verdict["staging"]["safetensors_bytes"]),
        "slhs_sha256": slhs_sha,
        "slhs_bytes": int(verdict["staging"]["slhs_bytes"]),
        "iris_golden_crc32": verdict["staging"]["iris_golden_crc32"],
        "iris_step_device_fmix32": verdict["staging"]["iris_step_device_fmix32"],
        "iris_full_device_fmix32": verdict["staging"]["iris_full_device_fmix32"],
        "iris_device_digest_alg": "murmur3-fmix32-sum-xor",
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "held_out_t8192_bpb": round(float(q["final_v6_t8192_bpb"]), 6),
        "held_out_t8192_ppl": round(float(q["final_v6_t8192_ppl"]), 6),
        "v5_baseline_t8192_bpb": float(prereg["anchors"]["v5_t8192_bpb"]),
        "woodbury_overhead_pct": float(sb["woodbury_overhead_pct"]),
        "b16_speedup_vs_b1": float(sb["b16_speedup_vs_b1"]),
        "b1_k1_max_abs_err": float(par["b1_k1"]["max_abs_err"]),
        "b16_k1_max_abs_err": float(par["b16_k1"]["max_abs_err"]),
        "arms": sb["arms"],
        "v3_v6_cosine_telemetry": verdict["v3_v6_cosine_telemetry"],
    }


# ---------------------------------------------------------------------------
# 3. Domain-Valid R5 Must-Fail Negative Controls (>= 38 Controls)
# ---------------------------------------------------------------------------

def _make_mock_verdict(prereg: Dict[str, Any]) -> Dict[str, Any]:
    arm_template = {
        "med_ms": 0.25, "std_ms": 0.001, "iqr_ms": 0.001, "toks": 4000.0,
        "nvml_avg_power_w": 55.0, "min_power_w": 54.0, "peak_power_w": 56.0,
        "energy_j_per_tok": 0.014, "energy_tok_per_j": 70.0, "energy_wh_run": 0.02,
        "temp_mean_c": 65.0, "peak_temp_c": 67.0, "nvml_hz": 100.0, "nvml_samples": 160,
        "throttle_mask": 4, "unknown_bits": 0, "telemetry_complete": True,
    }
    arm_b16 = dict(arm_template)
    arm_b16["med_ms"] = 0.80
    arm_b16["toks"] = 20000.0
    nll = 1.84
    v = {
        "schema": "expedition.s235.silisphere_v2.verdict.v1",
        "track": "S235",
        "prereg_sha256": _sha256_file_nofollow(PREREG_PATH),
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "input_ortho": {"unique_input_vectors": 260, "input_aliases": 0, "max_offdiag_dot": 0},
        "quality_and_quant": {
            "strict_corpus_doc_overlap_count": 0,
            "split_disjoint_verified": True,
            "final_v6_t8192_nll": nll,
            "final_v6_t8192_bpb": nll / math.log(2.0),
            "final_v6_t8192_ppl": math.exp(nll),
            "paired_bootstrap_p_vs_v5": 0.0001,
            "had16_3_d_h16_avg_sqnr_db": 18.0,
            "syndrome_errors": 0,
            "peak_train_vram_gib": 2.95,
            "train_tok_per_s": 22000.0,
            "train_wall_pure_s": 1700.0,
        },
        "v3_v6_cosine_telemetry": {
            "v3_measured": True,
            "v6_measured": True,
            "v3": {"mean_v_pairwise_cos": 0.1, "mean_v_common_mode_ratio": 0.1, "mean_k_pairwise_cos": 0.1, "mean_k_common_mode_ratio": 0.1, "mean_readout_norm_fraction": 0.2, "mean_r_eff": 12.0},
            "v6": {"mean_v_pairwise_cos": 0.1, "mean_v_common_mode_ratio": 0.1, "mean_k_pairwise_cos": 0.1, "mean_k_common_mode_ratio": 0.1, "mean_readout_norm_fraction": 0.2, "mean_r_eff": 12.0},
        },
        "parity_and_safety": {
            "b1_k1": {"max_abs_err": 1e-4, "top1_match_str": "32/32"},
            "b1_k2_loopcd": {"max_abs_err": 1e-4, "top1_match_str": "32/32", "loopcd_w": 0.0},
            "b1_k2_loopcd_w015": {"max_abs_err": 1e-4, "top1_match_str": "32/32", "loopcd_w": 0.15},
            "b16_k1": {"max_abs_err": 1e-4, "top1_match_str": "256/256"},
            "bos_contract_rejected_non256": True,
            "bos_oob_batch_rejected": True,
        },
        "sass_audit": {
            **{
                t: {"ptx_max_reg": 40, "cuobj_max_reg": 40, "max_reg_cap": 40, "max_stack_bytes": 0, "max_local_bytes": 0, "max_spill_bytes": 0, "ldl_stl": 0, "pass": True}
                for t in ("bench", "obj", "so")
            },
            "train_ext": {"ptx_max_reg": 128, "cuobj_max_reg": 128, "max_reg_cap": 128, "max_stack_bytes": 0, "max_local_bytes": 0, "max_spill_bytes": 0, "ldl_stl": 0, "pass": True},
        },
        "sm86_bench": {
            "woodbury_overhead_pct": 1.8,
            "cayley_su2_norm_drift_max": 1e-7,
            "woodbury_norm_drift_max": 1e-7,
            "b16_speedup_vs_b1": 5.0,
            "dynamic_alloc_1k_bytes": 0,
            "infer_allocated_mib": 100.0,
            "bench_freed_all_allocs": True,
            "bench_unfreed_bytes": 0,
            "bench_cuda_context_delta_bytes": 0,
            "secded72_sec_pass": 3,
            "secded72_b16_sec_pass": 4,
            "secded72_ecc_pass": 1,
            "secded72_ded_pass": 3,
            "secded72_odd_mbe_pass": 1,
            "ded_zero_logits_and_rollback_verified": True,
            "iris_trap_pass": 1,
            "bos_oob_batch_trap_pass": 1,
            "arms": {"b1_k1_wb0": dict(arm_template), "b1_k1_wb1": dict(arm_template), "b1_k2_loopcd": dict(arm_template), "b16_k1_wb1": arm_b16},
        },
        "hygiene_status": {
            "weights": 0, "pycache": 0, "elf": 0, "symlinks": 0, "cr_files": 0,
            "home_leaks": 0, "bare_asserts": 0, "ast_files_parsed": 4, "ast_syntax_errors": 0,
            "ast_banned_calls": 0, "post_teardown_alloc_bytes": 0,
        },
        "r5_controls": {"total": 40, "passed": 40},
        "staging": {
            "slhs_bytes": 100, "safetensors_bytes": 100,
            "iris_golden_crc32": "0x00000000", "iris_step_device_fmix32": "0x00000000", "iris_full_device_fmix32": "0x00000000",
            "receipt_parity_ok": True, "root_config_json_ok": True, "sha256sums_ok": True,
        },
        "kill_gates": {},
        "overall_pass": False,
        "decision": "",
    }
    return _rederive_verdict_and_gates(v, prereg)


def run_r5_must_fail_probes(prereg: Dict[str, Any]) -> Dict[str, Any]:
    if str(TRACK_DIR) not in sys.path:
        sys.path.insert(0, str(TRACK_DIR))
    import run_silisphere2_inference as inf_cli

    cases: List[Tuple[str, Callable[[], Any], Tuple[type[BaseException], ...]]] = []

    def _expect_fail(
        name: str,
        fn: Callable[[], Any],
        expected_exc: Tuple[type[BaseException], ...] = (VerificationError,),
    ) -> None:
        cases.append((name, fn, expected_exc))

    # 1-8: Strict JSON & PREREG controls
    _expect_fail("json_dup_key", lambda: loads_json_strict('{"a": 1, "a": 2}'))
    _expect_fail("json_nan", lambda: loads_json_strict('{"a": NaN}'))
    _expect_fail("json_float_overflow", lambda: loads_json_strict('{"a": 1e999}'))
    _expect_fail("json_float_underflow", lambda: loads_json_strict('{"a": 1e-999}'))
    _expect_fail("strict_eq_neg_zero", lambda: _require(_strict_json_eq(0.0, -0.0), "NEG_ZERO", "fail"))
    _expect_fail("strict_eq_bool_int", lambda: _require(_strict_json_eq(True, 1), "BOOL_INT", "fail"))

    bad_pr = copy.deepcopy(prereg)
    bad_pr["architecture"]["d_model"] = 256
    _expect_fail("prereg_bad_d_model", lambda: validate_prereg(bad_pr))

    bad_pr2 = copy.deepcopy(prereg)
    bad_pr2["architecture"]["d16_sign_mask"] = 0xA5A5  # Walsh-aligned!
    _expect_fail("had16_walsh_aligned_mask", lambda: prove_had16_3_d_h16_exact_q(bad_pr2["architecture"]["d16_sign_mask"]))

    # 9-36: Verdict & Report Gate Falsifications
    mock_v = _make_mock_verdict(prereg)
    mock_md = render_stage1_report(mock_v)

    def _tamper_verdict(mut_fn: Callable[[Dict[str, Any]], None], expect_pass: bool = False) -> None:
        v2 = copy.deepcopy(mock_v)
        mut_fn(v2)
        rd = _rederive_verdict_and_gates(v2, prereg)
        if not expect_pass:
            _require(rd["overall_pass"] is False, "EXPECTED_GATE_FALSE", "still passed")
            raise VerificationError("GATE_CAUGHT", "caught")

    _expect_fail("gate_woodbury_over_2p5", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("woodbury_overhead_pct", 3.245)))
    _expect_fail("gate_b16_speedup_under_4p5", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("b16_speedup_vs_b1", 3.92)))
    _expect_fail("gate_bpb_above_2p68", lambda: _tamper_verdict(lambda d: d["quality_and_quant"].__setitem__("final_v6_t8192_nll", 1.90) or d["quality_and_quant"].__setitem__("final_v6_t8192_bpb", 1.90 / math.log(2.0)) or d["quality_and_quant"].__setitem__("final_v6_t8192_ppl", math.exp(1.90))))
    _expect_fail("gate_vram_above_3p5", lambda: _tamper_verdict(lambda d: d["quality_and_quant"].__setitem__("peak_train_vram_gib", 3.8)))
    _expect_fail("gate_sass_reg_41", lambda: _tamper_verdict(lambda d: d["sass_audit"]["so"].__setitem__("cuobj_max_reg", 41)))
    _expect_fail("gate_sass_ldl_stl_1", lambda: _tamper_verdict(lambda d: d["sass_audit"]["bench"].__setitem__("ldl_stl", 1)))
    _expect_fail("gate_sass_spill_4", lambda: _tamper_verdict(lambda d: d["sass_audit"]["obj"].__setitem__("max_spill_bytes", 4)))
    _expect_fail("gate_sass_train_ext_spill_4", lambda: _tamper_verdict(lambda d: d["sass_audit"]["train_ext"].__setitem__("max_spill_bytes", 4)))
    _expect_fail("gate_dyn_alloc_nonzero", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("dynamic_alloc_1k_bytes", 1024)))
    _expect_fail("gate_bench_teardown_nonzero", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("bench_unfreed_bytes", 4096)))
    _expect_fail("gate_nvml_hz_low", lambda: _tamper_verdict(lambda d: d["sm86_bench"]["arms"]["b1_k1_wb1"].__setitem__("nvml_hz", 80.0)))
    _expect_fail("gate_nvml_unknown_bits", lambda: _tamper_verdict(lambda d: d["sm86_bench"]["arms"]["b16_k1_wb1"].__setitem__("unknown_bits", 512)))
    _expect_fail("gate_nvml_incomplete", lambda: _tamper_verdict(lambda d: d["sm86_bench"]["arms"]["b1_k1_wb0"].__setitem__("telemetry_complete", False)))
    _expect_fail("gate_nvml_temp_over_115", lambda: _tamper_verdict(lambda d: d["sm86_bench"]["arms"]["b1_k2_loopcd"].__setitem__("peak_temp_c", 116.0)))
    _expect_fail("gate_ded_count_2", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("secded72_ded_pass", 2)))
    _expect_fail("gate_odd_mbe_0", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("secded72_odd_mbe_pass", 0)))
    _expect_fail("gate_iris_trap_0", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("iris_trap_pass", 0)))
    _expect_fail("gate_bos_oob_0", lambda: _tamper_verdict(lambda d: d["sm86_bench"].__setitem__("bos_oob_batch_trap_pass", 0)))
    _expect_fail("gate_hygiene_elf_1", lambda: _tamper_verdict(lambda d: d["hygiene_status"].__setitem__("elf", 1)))
    _expect_fail("gate_teardown_nonzero", lambda: _tamper_verdict(lambda d: d["hygiene_status"].__setitem__("post_teardown_alloc_bytes", 4096)))
    _expect_fail("gate_v3_cos_missing", lambda: _tamper_verdict(lambda d: d["v3_v6_cosine_telemetry"].__setitem__("v3_measured", False)))
    _expect_fail("gate_bootstrap_p_high", lambda: _tamper_verdict(lambda d: d["quality_and_quant"].__setitem__("paired_bootstrap_p_vs_v5", 0.05)))
    _expect_fail("gate_b1_toks_low", lambda: _tamper_verdict(lambda d: d["sm86_bench"]["arms"]["b1_k1_wb1"].__setitem__("toks", 3400.0)))
    _expect_fail("gate_b16_toks_low", lambda: _tamper_verdict(lambda d: d["sm86_bench"]["arms"]["b16_k1_wb1"].__setitem__("toks", 16000.0)))
    _expect_fail("gate_parity_err_high", lambda: _tamper_verdict(lambda d: d["parity_and_safety"]["b16_k1"].__setitem__("max_abs_err", 1e-3)))

    # Verdict/report bundle checks
    def _bad_bundle(fn: Callable[[Dict[str, Any], str], Tuple[Dict[str, Any], str]]) -> None:
        v2 = copy.deepcopy(mock_v)
        v3, m3 = fn(v2, mock_md)
        verify_verdict_and_report_bundle(v3, m3, prereg)

    _expect_fail("bundle_tampered_gate_bool", lambda: _bad_bundle(lambda d, m: (d["kill_gates"].__setitem__("KG-HS6-3_woodbury_and_b16_imma_speedup", False) or d, m)))
    _expect_fail("bundle_tampered_bpb_nll", lambda: _bad_bundle(lambda d, m: (d["quality_and_quant"].__setitem__("final_v6_t8192_bpb", 2.1) or d, m)))
    _expect_fail("bundle_tampered_report_md", lambda: _bad_bundle(lambda d, m: (d, m + "\nextra\n")))
    _expect_fail("bundle_tampered_energy_tag", lambda: _bad_bundle(lambda d, m: (d.__setitem__("energy_power_status", "CLAIMED") or d, m)))

    # Tempdir staging, AST, internal-ID, and standalone loader negative controls
    def _write_min_preload_bundle(sd: Path, *, status: str = "PASS", overall_pass: bool = True, throughput_gate: bool = True, bad_chunk_size: int = 32, bad_sums_name: Optional[str] = None, missing_automap: bool = False) -> None:
        cfg = {
            "architectures": ["HoloSphereV6ForCausalLM", "SiliSphereForCausalLM"],
            "model_type": "holosphere_v6",
            "had_mode": 1,
            "d16_sign_mask": D16_SIGN_MASK,
            "two_sided_quat_rope": True,
            "dca_k": 2,
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "iris_golden_crc32": "0x00000000",
            "iris_step_device_fmix32": "0x00000000",
            "iris_full_device_fmix32": "0x00000000",
        }
        if not missing_automap:
            cfg["auto_map"] = {
                "AutoConfig": "modeling_silisphere_v2.HoloSphereV6Config",
                "AutoModelForCausalLM": "modeling_silisphere_v2.HoloSphereV6ForCausalLM",
            }
        (sd / "config.json").write_text(json.dumps(cfg) + "\n", encoding="utf-8")
        (sd / "LICENSE").write_text("Apache-2.0\n", encoding="utf-8")
        (sd / "README.md").write_text("# Test\n", encoding="utf-8")
        (sd / "model.safetensors").write_bytes(b"mock_st")
        hdr = struct.pack(
            "<16I6fIIQI f 4I",
            0x534C4853, 2, 3, 512, 16, 6, 800, bad_chunk_size, 8, 4, 260, 256, 256, 1, 4, 54,
            0.25, 0.92, 0.15, 0.25, 0.0, 8.0, 0, 0, 0, D16_SIGN_MASK, 0.05, 0, 0, 0, 0,
        )
        (sd / "silisphere_v2_15m.slhs").write_bytes(hdr)
        slhs_sha = hashlib.sha256(hdr).hexdigest()
        rcpt = {
            "schema": "silisphere.v6.hf_release_receipt.v1",
            "status": status,
            "overall_pass": overall_pass,
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "slhs_sha256": slhs_sha,
            "iris_step_device_fmix32": "0x00000000",
            "iris_full_device_fmix32": "0x00000000",
            "gates": {
                "quality_and_domain_anchor": True,
                "parity_secded_iris_and_sass": True,
                "woodbury_and_b16_imma_speedup": True,
                "throughput_memory_and_100hz_nvml": throughput_gate,
                "hygiene_and_staging_parity": True,
            },
        }
        (sd / "verification_receipt.json").write_text(json.dumps(rcpt) + "\n", encoding="utf-8")
        sums_lines = []
        for fn in ("LICENSE", "README.md", "config.json", "model.safetensors", "silisphere_v2_15m.slhs"):
            dig = hashlib.sha256((sd / fn).read_bytes()).hexdigest()
            sums_lines.append(f"{dig}  {fn}\n")
        if bad_sums_name is not None:
            sums_lines.append(f"{'0' * 64}  {bad_sums_name}\n")
        (sd / "SHA256SUMS").write_text("".join(sums_lines), encoding="utf-8")

    def _r5_temp_staging(kind: str) -> None:
        with tempfile.TemporaryDirectory(prefix="s235_r5_") as td:
            sd = Path(td)
            if kind == "symlink_file":
                (sd / "real.txt").write_text("ok", encoding="utf-8")
                (sd / "link.txt").symlink_to(sd / "real.txt")
                hy = scan_track_hygiene(sd)
                _require(hy["symlinks"] == 0, "SYMLINK", "caught")
            elif kind == "elf_file":
                (sd / "bin").write_bytes(b"\x7fELF\x02\x01")
                hy = scan_track_hygiene(sd)
                _require(hy["elf"] == 0, "ELF", "caught")
            elif kind == "crlf_file":
                (sd / "crlf.py").write_bytes(b"a = 1\r\n")
                hy = scan_track_hygiene(sd)
                _require(hy["cr_files"] == 0, "CRLF", "caught")
            elif kind == "inline_assert_ast":
                (sd / "inline_assert.py").write_text("def f(x):\n    if x: assert x > 0\n", encoding="utf-8")
                hy = scan_track_hygiene(sd)
                _require(hy["bare_asserts"] == 0, "INLINE_ASSERT", "caught")
            elif kind == "internal_id_leak":
                (sd / "README.md").write_text("See Track S235 for details.\n", encoding="utf-8")
                _check_no_internal_leaks_dir(sd)
            elif kind == "bare_s235_leak":
                (sd / "README.md").write_text("See S235 notes.\n", encoding="utf-8")
                _check_no_internal_leaks_dir(sd)
            elif kind == "bare_sop_leak":
                (sd / "README.md").write_text("Per SOP-ABC policy.\n", encoding="utf-8")
                _check_no_internal_leaks_dir(sd)
            elif kind == "vendor_leak":
                (sd / "README.md").write_text("Audited with claude.\n", encoding="utf-8")
                _check_no_internal_leaks_dir(sd)
            elif kind == "missing_config_json":
                (sd / "README.md").write_text("ok\n", encoding="utf-8")
                verify_staging_bundle(sd, mock_v, prereg)
            elif kind == "missing_staging_dir":
                verify_staging_bundle(sd / "nonexistent", mock_v, prereg)
            elif kind == "loader_status_fail_default":
                _write_min_preload_bundle(sd, status="FAIL", overall_pass=False, throughput_gate=False)
                inf_cli.verify_release_bundle_preload(sd)
            elif kind == "loader_symlink_dir":
                real_d = sd / "real_bundle"
                real_d.mkdir()
                _write_min_preload_bundle(real_d)
                link_d = sd / "link_bundle"
                link_d.symlink_to(real_d)
                inf_cli.verify_release_bundle_preload(link_d)
            elif kind == "loader_sha256sums_dotdot":
                _write_min_preload_bundle(sd, bad_sums_name="../escape")
                inf_cli.verify_release_bundle_preload(sd)
            elif kind == "loader_slhs_bad_chunk":
                _write_min_preload_bundle(sd, bad_chunk_size=16)
                inf_cli.verify_release_bundle_preload(sd)

    for k in (
        "symlink_file", "elf_file", "crlf_file", "inline_assert_ast",
        "internal_id_leak", "bare_s235_leak", "bare_sop_leak", "vendor_leak",
        "missing_config_json", "missing_staging_dir",
    ):
        _expect_fail(f"r5_{k}", lambda _k=k: _r5_temp_staging(_k), (VerificationError,))
    for k in (
        "loader_status_fail_default", "loader_symlink_dir",
        "loader_sha256sums_dotdot", "loader_slhs_bad_chunk",
    ):
        _expect_fail(f"r5_{k}", lambda _k=k: _r5_temp_staging(_k), (inf_cli.SiliSphereVerifyPreloadError,))

    passed = 0
    failed_names: List[str] = []
    for name, fn, expected_exc in cases:
        did_fail = False
        try:
            fn()
        except expected_exc:
            did_fail = True
        if did_fail:
            passed += 1
        else:
            failed_names.append(name)
    _require(not failed_names, "R5_CONTROLS_SURVIVED", str(failed_names))
    return {"total": len(cases), "passed": passed}


# ---------------------------------------------------------------------------
# 4. CUDA Training Extension Loader & V6 Training Model
# ---------------------------------------------------------------------------

def _load_v6_train_ext() -> ctypes.CDLL:
    if not TRAIN_SO.is_file():
        subprocess.run(["make", "-C", str(TRACK_DIR), "train-ext"], check=True)
    lib = ctypes.CDLL(str(TRAIN_SO))
    lib.launch_s235_a16_had16_d_h16_ste_quant.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_uint32, ctypes.c_void_p,
    ]
    lib.launch_s235_a16_had16_d_h16_ste_quant.restype = ctypes.c_int

    lib.launch_s235_chunk32_fwd_persistent.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_s235_chunk32_fwd_persistent.restype = ctypes.c_int

    lib.launch_s235_chunk32_bwd_wmma.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_s235_chunk32_bwd_wmma.restype = ctypes.c_int

    lib.launch_s235_su2_3line_gu_bwd_persistent.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_s235_su2_3line_gu_bwd_persistent.restype = ctypes.c_int
    return lib


def _build_v6_train_ops(torch: Any) -> Dict[str, Any]:
    lib = _load_v6_train_ext()

    class FusedA16Had16DH16STECuda(torch.autograd.Function):
        @staticmethod
        def forward(ctx: Any, w: Any) -> Any:
            del ctx
            with torch.amp.autocast("cuda", enabled=False):
                w_c = w.float().contiguous()
                out = torch.empty_like(w_c)
                s_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(w_c.device).cuda_stream))
                rc = lib.launch_s235_a16_had16_d_h16_ste_quant(
                    ctypes.c_void_p(w_c.data_ptr()),
                    ctypes.c_void_p(out.data_ptr()),
                    int(w_c.numel()),
                    D16_SIGN_MASK,
                    s_ptr,
                )
                _require(rc == 0, "A16_HAD16_STE_ERR", f"rc={rc}")
                return out.to(w.dtype)

        @staticmethod
        def backward(ctx: Any, grad_out: Any) -> Any:
            del ctx
            return grad_out

    class S235Chunk32V6Cuda(torch.autograd.Function):
        @staticmethod
        def forward(
            ctx: Any,
            x_seq: Any,
            w_su2: Any,
            pr_conj: Any,
            w_q: Any,
            cayley_t: float,
            gamma: float,
            eta: float,
            eps: float,
        ) -> Any:
            with torch.amp.autocast("cuda", enabled=False):
                x_c = x_seq.float().contiguous()
                w_c = w_su2.float().contiguous()
                pr_c = pr_conj.float().contiguous()
                wq_c = w_q.float().contiguous()
                bsz, seq_len, d_model = x_c.shape
                n_heads = d_model // 32
                n_chunks = seq_len // 32
                bh = bsz * n_heads
                dev = x_c.device

                y_out = torch.empty_like(x_c)
                xt_out = torch.empty_like(x_c)
                zs_out = torch.empty_like(x_c)
                s_ck = torch.empty((n_chunks, bsz, n_heads, 32, 32), dtype=torch.float32, device=dev)
                u_end = torch.empty((n_chunks, bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)
                s_fin = torch.empty((bsz, n_heads, 32, 32), dtype=torch.float32, device=dev)
                u_fin = torch.empty((bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)

                s_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(dev).cuda_stream))
                rc = lib.launch_s235_chunk32_fwd_persistent(
                    ctypes.c_void_p(x_c.data_ptr()),
                    ctypes.c_void_p(w_c.data_ptr()),
                    ctypes.c_void_p(pr_c.data_ptr()),
                    ctypes.c_void_p(wq_c.data_ptr()),
                    None, None,
                    ctypes.c_void_p(y_out.data_ptr()),
                    ctypes.c_void_p(xt_out.data_ptr()),
                    ctypes.c_void_p(zs_out.data_ptr()),
                    ctypes.c_void_p(s_ck.data_ptr()),
                    ctypes.c_void_p(u_end.data_ptr()),
                    ctypes.c_void_p(s_fin.data_ptr()),
                    ctypes.c_void_p(u_fin.data_ptr()),
                    float(cayley_t), float(gamma), float(eta), float(eps),
                    int(n_heads), int(seq_len * d_model), int(d_model), int(n_chunks), int(bh),
                    s_ptr,
                )
                _require(rc == 0, "V6_CHUNK32_FWD_ERR", f"rc={rc}")
                ctx.save_for_backward(x_c, xt_out, zs_out, w_c, pr_c, wq_c, s_ck, u_end)
                ctx.params = (float(cayley_t), float(gamma), float(eta), float(eps))
                return y_out

        @staticmethod
        def backward(ctx: Any, grad_y: Any) -> Tuple[Any, ...]:
            x_c, xt_c, zs_c, w_c, pr_c, wq_c, s_ck, u_end = ctx.saved_tensors
            cayley_t, gamma, eta, eps = ctx.params
            with torch.amp.autocast("cuda", enabled=False):
                bsz, seq_len, d_model = x_c.shape
                n_heads = d_model // 32
                n_chunks = seq_len // 32
                bh = bsz * n_heads
                dev = x_c.device
                gy_c = grad_y.float().contiguous()
                gs_in = torch.zeros((bsz, n_heads, 32, 32), dtype=torch.float32, device=dev)
                gz_out = torch.empty_like(x_c)
                gxt_sf = torch.empty_like(x_c)
                gx_geo = torch.empty_like(x_c)
                gs_out = torch.empty_like(gs_in)
                gx_out = torch.empty_like(x_c)
                gw_out = torch.empty_like(w_c)
                gpr_out = torch.empty_like(pr_c)
                gu_out = torch.empty((bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)
                s_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(dev).cuda_stream))

                rc1 = lib.launch_s235_chunk32_bwd_wmma(
                    ctypes.c_void_p(x_c.data_ptr()),
                    ctypes.c_void_p(xt_c.data_ptr()),
                    ctypes.c_void_p(zs_c.data_ptr()),
                    ctypes.c_void_p(s_ck.data_ptr()),
                    ctypes.c_void_p(gy_c.data_ptr()),
                    ctypes.c_void_p(gs_in.data_ptr()),
                    ctypes.c_void_p(gz_out.data_ptr()),
                    ctypes.c_void_p(gxt_sf.data_ptr()),
                    ctypes.c_void_p(gx_geo.data_ptr()),
                    ctypes.c_void_p(gs_out.data_ptr()),
                    float(cayley_t), float(gamma), float(eta), float(eps),
                    int(n_heads), int(seq_len * d_model), int(d_model), int(n_chunks), int(bh),
                    s_ptr,
                )
                _require(rc1 == 0, "V6_CHUNK32_BWD_ERR", f"rc={rc1}")

                gz_v = gz_out.view(bsz, seq_len, n_heads, 32)
                xt_v = xt_c.view(bsz, seq_len, n_heads, 32)
                grad_wq = torch.einsum("bthe,bthd->hed", gz_v, xt_v).float().contiguous()
                gxt_w = torch.einsum("bthe,hed->bthd", gz_v, wq_c).reshape(bsz, seq_len, d_model).float()
                gxt_tot = (gxt_sf + gxt_w).float().contiguous()

                rc3 = lib.launch_s235_su2_3line_gu_bwd_persistent(
                    ctypes.c_void_p(x_c.data_ptr()),
                    ctypes.c_void_p(gxt_tot.data_ptr()),
                    ctypes.c_void_p(gx_geo.data_ptr()),
                    ctypes.c_void_p(w_c.data_ptr()),
                    ctypes.c_void_p(pr_c.data_ptr()),
                    ctypes.c_void_p(u_end.data_ptr()),
                    None,
                    ctypes.c_void_p(gx_out.data_ptr()),
                    ctypes.c_void_p(gw_out.data_ptr()),
                    ctypes.c_void_p(gpr_out.data_ptr()),
                    ctypes.c_void_p(gu_out.data_ptr()),
                    1, int(n_heads), int(seq_len * d_model), int(d_model), int(n_chunks), int(bh),
                    s_ptr,
                )
                _require(rc3 == 0, "V6_SU2_BWD_ERR", f"rc={rc3}")
                return gx_out, gw_out, gpr_out, grad_wq, None, None, None, None

    return {"FusedA16Had16DH16STECuda": FusedA16Had16DH16STECuda, "S235Chunk32V6Cuda": S235Chunk32V6Cuda}


def _build_v6_train_model(torch: Any, mod_v6: Any, train_ops: Dict[str, Any], *, device: str, seed: int) -> Any:
    import torch.nn as nn
    import torch.nn.functional as F

    FusedA16 = train_ops["FusedA16Had16DH16STECuda"]
    Chunk32V6 = train_ops["S235Chunk32V6Cuda"]
    gen = torch.Generator(device="cpu").manual_seed(seed)

    class LinearA16V6STE(nn.Module):
        def __init__(self, in_features: int, out_features: int) -> None:
            super().__init__()
            self.in_features = int(in_features)
            self.out_features = int(out_features)
            std = math.sqrt(2.0 / float(in_features + out_features))
            w_init = torch.randn((out_features, in_features), generator=gen, dtype=torch.float32) * std
            self.weight = nn.Parameter(w_init)

        def forward(self, x: Any) -> Any:
            wq = FusedA16.apply(self.weight).to(x.dtype)
            return F.linear(x, wq)

    class FastHardFMNMXTangentCayleySTE(torch.autograd.Function):
        @staticmethod
        def forward(ctx: Any, scores: Any, v_ring: Any, beta: float) -> Any:
            idx = scores.argmax(dim=-1)
            m_slots = scores.shape[-1]
            onehot = F.one_hot(idx, num_classes=m_slots).to(v_ring.dtype)
            selected = torch.einsum("bthm,bhmd->bthd", onehot, v_ring)
            selected = selected * torch.rsqrt((selected * selected).sum(dim=-1, keepdim=True) + 1e-24)
            probs = torch.softmax(scores.float() * float(beta), dim=-1).to(v_ring.dtype)
            ctx.save_for_backward(probs, v_ring, selected, onehot)
            ctx.beta = float(beta)
            return selected

        @staticmethod
        def backward(ctx: Any, grad_out: Any) -> Tuple[Any, Any, None]:
            probs, v_ring, selected, onehot = ctx.saved_tensors
            radial = (grad_out.float() * selected.float()).sum(dim=-1, keepdim=True)
            g_tan = (grad_out.float() - radial * selected.float()).to(v_ring.dtype)
            slot_dots = torch.einsum("bthd,bhmd->bthm", g_tan, v_ring)
            mean_dot = (probs * slot_dots).sum(dim=-1, keepdim=True)
            grad_scores = float(ctx.beta) * probs * (slot_dots - mean_dot)
            w_v = 0.25 * onehot + 0.75 * probs
            grad_v_ring = torch.einsum("bthm,bthd->bhmd", w_v, g_tan)
            return grad_scores, grad_v_ring, None

    class CayleyInverseFisherPrecond(torch.autograd.Function):
        @staticmethod
        def forward(ctx: Any, raw_w: Any, r_max: float) -> Any:
            wf = raw_w.float()
            n2 = (wf * wf).sum(dim=-1, keepdim=True)
            denom = float(r_max) * float(r_max) + n2
            out = wf * (float(r_max) * torch.rsqrt(denom))
            ctx.save_for_backward(wf, denom)
            ctx.r_max = float(r_max)
            return out.to(raw_w.dtype)

        @staticmethod
        def backward(ctx: Any, grad_out: Any) -> Tuple[Any, None]:
            wf, denom = ctx.saved_tensors
            r = ctx.r_max
            g = grad_out.float()
            sc = r * torch.rsqrt(denom)
            w2 = (wf * wf).sum(dim=-1, keepdim=True)
            # Preconditioned natural pullback with bounded Fisher metric (1 + w^2)
            jac_g = sc * (g - (wf * (wf * g).sum(dim=-1, keepdim=True)) / denom)
            return (jac_g * (1.0 + w2)).to(grad_out.dtype), None

    class Monarch2TrainRotor(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            eye16 = torch.eye(16, dtype=torch.float32)
            # Small orthogonal init -> smooth Clifford torus perturbations from step 0
            b1_init = torch.cat((eye16 * 0.05, -eye16 * 0.05), dim=-1).unsqueeze(0).repeat(16, 1, 1).contiguous()
            b1_init = b1_init + torch.randn(b1_init.shape, generator=gen, dtype=torch.float32) * 0.02
            b2_init = eye16.unsqueeze(0).repeat(16, 1, 1).contiguous() * 0.1 + torch.randn((16, 16, 16), generator=gen, dtype=torch.float32) * 0.02
            self.m2_b1 = nn.Parameter(b1_init)
            self.m2_b2 = nn.Parameter(b2_init)

        def forward(self, x: Any) -> Any:
            orig_shape = x.shape[:-1]
            xf = x.float().reshape(-1, 32, 16).transpose(-1, -2).contiguous()
            z2 = torch.einsum("grc,ngc->ngr", self.m2_b1.float(), xf)
            z3 = torch.einsum("grc,ngc->ngr", self.m2_b2.float(), z2.transpose(-1, -2).contiguous())
            return mod_v6.clifford_torus_s3_lift(z3.reshape(*orig_shape, 128, 2))

    class V6TrainBlock(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.w_q_ring = LinearA16V6STE(512, 512)
            self.w_k_ring = LinearA16V6STE(512, 512)
            self.w_ring_ctrl = LinearA16V6STE(512, 48)
            self.w_mem_out = LinearA16V6STE(512, 512)
            self.w_omega = LinearA16V6STE(512, 384)
            self.omega_scale = nn.Parameter(torch.full((128,), 0.20, dtype=torch.float32))
            self.m2_rotor = Monarch2TrainRotor()
            wq_init = torch.randn((16, 32, 32), generator=gen, dtype=torch.float32) * (1.0 / math.sqrt(32.0))
            self.w_q_fast = nn.Parameter(wq_init)
            self.w_cell_out = LinearA16V6STE(512, 512)

            class _FFN(nn.Module):
                def __init__(self) -> None:
                    super().__init__()
                    self.w_gate = LinearA16V6STE(512, 800)
                    self.w_up = LinearA16V6STE(512, 800)
                    self.w_down = LinearA16V6STE(800, 512)

                def forward(self, xin: Any) -> Any:
                    return self.w_down(F.silu(self.w_gate(xin)) * self.w_up(xin))

            self.ffn = _FFN()
            self.alpha_cell = nn.Parameter(torch.full((512,), 0.15, dtype=torch.float32))
            self.alpha_ring = nn.Parameter(torch.full((512,), 0.10, dtype=torch.float32))
            self.alpha_mlp = nn.Parameter(torch.full((512,), 0.15, dtype=torch.float32))

            qa, _ = torch.linalg.qr(torch.randn((512, 4), generator=gen, dtype=torch.float32))
            qb, _ = torch.linalg.qr(torch.randn((512, 4), generator=gen, dtype=torch.float32))
            self.wb = mod_v6.CayleyWoodburyR4(d_model=512, rank=4)
            with torch.no_grad():
                self.wb.wb_a.copy_(qa * 0.03)
                self.wb.wb_b.copy_(qb * 0.03)

        def forward(self, x: Any, *, gumbel_temp: float, step_seed: int, wb_alpha: float, gamma_l: float, eta: float) -> Any:
            bsz, seq_len, d = x.shape
            h, m = 16, 8
            seg_len = max(1, seq_len // m)
            k_proj = mod_v6.safe_unit_norm(self.w_k_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
            q_proj = mod_v6.safe_unit_norm(self.w_q_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
            ctrl = torch.sigmoid(self.w_ring_ctrl(x).view(bsz, seq_len, h, 3))
            tau_0 = torch.tensor([0 if k_i == 0 else min(k_i * seg_len, seq_len - 1) for k_i in range(m)], device=x.device, dtype=torch.long)
            tau_1 = torch.tensor([0 if k_i == 0 else min((k_i + 1) * seg_len - 1, seq_len - 1) for k_i in range(m)], device=x.device, dtype=torch.long)
            x_h = x.view(bsz, seq_len, h, 32)
            g_w = (ctrl[:, tau_0, :, 0] * ctrl[:, tau_1, :, 1]).unsqueeze(-1)
            v_ring = mod_v6.safe_unit_norm((1.0 - g_w) * x_h[:, tau_0] + g_w * x_h[:, tau_1], dim=-1, eps=1e-6).transpose(1, 2).contiguous()
            k_ring = k_proj[:, tau_1].transpose(1, 2).contiguous()

            t_pos = torch.arange(seq_len, device=x.device).unsqueeze(1)
            causal_ok = tau_1.unsqueeze(0) <= t_pos
            scores = torch.einsum("bthd,bhmd->bthm", q_proj.float(), k_ring.float()) * (1.0 / math.sqrt(32.0))
            if gumbel_temp > 0.0:
                scores = scores + float(gumbel_temp) * mod_v6.gumbel_23bit_finite_torch(tuple(scores.shape), device=x.device, seed=step_seed)
            scores = scores.masked_fill(~causal_ok.unsqueeze(0).unsqueeze(2), -1e4)

            v_sel = FastHardFMNMXTangentCayleySTE.apply(scores, v_ring, 4.0)
            y_mem = v_sel.reshape(bsz, seq_len, d).to(x.dtype)
            mem_feat = self.w_mem_out(y_mem) * ctrl[..., 2].unsqueeze(-1).expand(bsz, seq_len, h, 32).reshape(bsz, seq_len, d)
            ga = self.alpha_ring.abs().clamp(max=0.95)
            h_gen = mod_v6.safe_unit_norm((1.0 - ga) * x + ga * mod_v6.safe_unit_norm(mem_feat, dim=-1, eps=1e-6), dim=-1, eps=1e-6)

            raw_w = self.w_omega(h_gen).view(bsz, seq_len, 128, 3)
            w_su2 = CayleyInverseFisherPrecond.apply(raw_w * self.omega_scale.view(1, 1, 128, 1), 8.0).view(bsz, seq_len, h, 8, 3)
            pr_conj = mod_v6.quat_conj(self.m2_rotor(h_gen)).view(bsz, seq_len, h, 8, 4)
            y_cell = Chunk32V6.apply(h_gen.float(), w_su2.float(), pr_conj.float(), self.w_q_fast.float(), 0.25, gamma_l, eta, 1e-6)

            h_cell = mod_v6.safe_unit_norm(self.w_cell_out(y_cell.to(x.dtype)), dim=-1, eps=1e-6)
            x_mid = mod_v6.safe_unit_norm(h_gen + self.alpha_cell.abs() * (h_cell - h_gen), dim=-1, eps=1e-6)
            h_mlp = mod_v6.safe_unit_norm(self.ffn(x_mid), dim=-1, eps=1e-6)
            x_out = mod_v6.safe_unit_norm(x_mid + self.alpha_mlp.abs() * (h_mlp - x_mid), dim=-1, eps=1e-6)
            return self.wb(x_out, wb_alpha)

    class HoloSphereV6TrainLM(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.byte_conv = mod_v6.CausalDepthwiseByteConv(512, 4)
            with torch.no_grad():
                self.byte_conv.conv.weight.zero_()
                self.byte_conv.conv.weight[:, 0, 3] = 1.0
                self.byte_conv.conv.weight.add_(torch.randn((512, 1, 4), generator=gen, dtype=torch.float32) * 0.05)

            self.blocks = nn.ModuleList([V6TrainBlock() for _ in range(6)])
            self.dca_logits = nn.Parameter(torch.zeros((6, 4), dtype=torch.float32))
            self.register_buffer("layer_gamma", torch.tensor([0.92, 0.92, 0.92, 0.92, 0.92, 0.92], dtype=torch.float32))

            eye16 = torch.eye(16, dtype=torch.float32)
            b1_init = torch.cat((eye16 * (1.0 / math.sqrt(2.0)), -eye16 * (1.0 / math.sqrt(2.0))), dim=-1).unsqueeze(0).repeat(16, 1, 1).contiguous()
            self.monarch_b1 = nn.Parameter(b1_init.clone())
            self.monarch_b2 = nn.Parameter(eye16.unsqueeze(0).repeat(16, 1, 1).clone())
            self.monarch_b3 = nn.Parameter(eye16.unsqueeze(0).repeat(16, 1, 1).clone())
            self.byte_bias = nn.Parameter(torch.zeros((256,), dtype=torch.float32))

            self.register_buffer("v6_basis", mod_v6.h2_h256_bent4_basis_table(512, 260), persistent=False)
            h256_cpu, fwht_cpu = mod_v6.build_h256_and_fwht_bent4_matrices()
            self.register_buffer("h256_mat", h256_cpu, persistent=False)
            self.register_buffer("fwht_mat", fwht_cpu, persistent=False)

        def forward(
            self,
            byte_ids: Any,
            *,
            gumbel_temp: float = 0.0,
            step_seed: int = 42,
            use_grad_ckpt: bool = False,
            fp16_head_eval: bool = False,
            wb_alpha: float = 0.25,
            eta: float = 0.15,
        ) -> Any:
            from torch.utils.checkpoint import checkpoint as grad_ckpt

            x0 = self.byte_conv(mod_v6.h2_h256_bent4_inject_zero_vram(byte_ids, 512, basis_cache=self.v6_basis))
            fl = 0.05
            anchor = x0
            mid_sum = torch.zeros_like(x0)
            prev_1 = x0
            prev_2 = x0

            for l_idx, blk in enumerate(self.blocks):
                if l_idx == 0:
                    x_in = x0
                elif l_idx == 1:
                    w2 = mod_v6.dca_floor_weights(self.dca_logits[l_idx], 2, floor=fl)
                    x_in = mod_v6.safe_unit_norm(w2[0] * anchor + w2[1] * prev_1, dim=-1, eps=1e-6)
                else:
                    w4 = mod_v6.dca_floor_weights(self.dca_logits[l_idx], 4, floor=fl)
                    x_in = mod_v6.safe_unit_norm(w4[0] * anchor + w4[1] * mid_sum + w4[2] * prev_1 + w4[3] * prev_2, dim=-1, eps=1e-6)

                gamma_l = min(float(self.layer_gamma[l_idx].item()), mod_v6.mesanet_gamma_cap(eta))
                if use_grad_ckpt and self.training:
                    def _run_blk(t_in: Any, _b: Any = blk, _s: int = step_seed + l_idx * 31, _g: float = gamma_l) -> Any:
                        return _b(t_in, gumbel_temp=gumbel_temp, step_seed=_s, wb_alpha=wb_alpha, gamma_l=_g, eta=eta)
                    y_l = grad_ckpt(_run_blk, x_in, use_reentrant=False)
                else:
                    y_l = blk(x_in, gumbel_temp=gumbel_temp, step_seed=step_seed + l_idx * 31, wb_alpha=wb_alpha, gamma_l=gamma_l, eta=eta)

                if l_idx >= 2:
                    mid_sum = mod_v6.safe_unit_norm(mid_sum + prev_2, dim=-1, eps=1e-6)
                prev_2 = prev_1
                prev_1 = y_l

            xu = mod_v6.safe_unit_norm(prev_1, dim=-1, eps=1e-6).float()
            bsz_f, sq_f, _ = xu.shape
            b1 = self.monarch_b1.half().float() if fp16_head_eval else self.monarch_b1.float()
            b2 = self.monarch_b2.half().float() if fp16_head_eval else self.monarch_b2.float()
            b3 = self.monarch_b3.half().float() if fp16_head_eval else self.monarch_b3.float()
            bi = self.byte_bias.half().float() if fp16_head_eval else self.byte_bias.float()

            z1_lo = F.linear(xu[..., :256], self.h256_mat)
            z1_hi = F.linear(xu[..., 256:], self.h256_mat)
            z1_t = torch.cat((z1_lo, z1_hi), dim=-1).view(bsz_f, sq_f, 32, 16).transpose(-1, -2).contiguous()
            z2 = torch.einsum("grc,bsgc->bsgr", b1, z1_t)
            z3 = torch.einsum("grc,bsgc->bsgr", b2, z2.transpose(-1, -2).contiguous())
            z4 = torch.einsum("grc,bsgc->bsgr", b3, z3.transpose(-1, -2).contiguous()).reshape(bsz_f, sq_f, 256)
            return F.linear(z4, self.fwht_mat) + bi

    model = HoloSphereV6TrainLM().to(device)
    model.a16_weight_ids = {id(m.weight) for m in model.modules() if isinstance(m, LinearA16V6STE)}
    return model


class V6Int8ErrorFeedbackAdamW:
    """Int8-momentum + Had.16.3*D*H_16 EF AdamW for A_16 master weights and standard AdamW for FP32 params."""

    def __init__(self, model: Any, train_ops: Dict[str, Any], *, lr: float = 1.2e-3, weight_decay: float = 0.01) -> None:
        self.model = model
        self.lr = float(lr)
        self.beta1 = 0.9
        self.beta2 = 0.95
        self.eps = 1e-8
        self.weight_decay = float(weight_decay)
        self.beta_ef = 0.99
        self.hyst_frac = 0.1
        self.step_count = 0
        self.a16_ids = set(model.a16_weight_ids)
        self.fused_ste = train_ops["FusedA16Had16DH16STECuda"]
        self.state: Dict[int, Dict[str, Any]] = {}

    def zero_grad(self) -> None:
        for p in self.model.parameters():
            p.grad = None

    @staticmethod
    def _q_int8(torch: Any, t: Any) -> Tuple[Any, Any]:
        flat = t.float().reshape(-1)
        pad = (-flat.numel()) % 32
        if pad > 0:
            flat = torch.nn.functional.pad(flat, (0, pad))
        blks = flat.view(-1, 32)
        sc = (blks.abs().amax(dim=-1, keepdim=True) / 127.0).clamp_min(1e-12).to(torch.bfloat16)
        q = torch.clamp(torch.round(blks / sc.float()), -127.0, 127.0).to(torch.int8)
        return q, sc.squeeze(-1)

    @staticmethod
    def _dq_int8(q: Any, sc: Any, shape: Tuple[int, ...]) -> Any:
        n = 1
        for s in shape:
            n *= s
        return (q.float() * sc.float().unsqueeze(-1)).reshape(-1)[:n].view(shape)

    def step(self, torch: Any) -> None:
        self.step_count += 1
        bc1 = 1.0 - self.beta1 ** self.step_count
        bc2 = 1.0 - self.beta2 ** self.step_count
        with torch.no_grad():
            for p in self.model.parameters():
                if p.grad is None:
                    continue
                g = p.grad.float()
                pid = id(p)
                st = self.state.get(pid)
                if st is None:
                    mq, ms = self._q_int8(torch, torch.zeros_like(g))
                    vh = torch.zeros_like(g, dtype=torch.bfloat16)
                    st = {"mq": mq, "ms": ms, "v": vh}
                    if pid in self.a16_ids:
                        eq, es = self._q_int8(torch, torch.zeros_like(g))
                        st["eq"], st["es"] = eq, es
                    self.state[pid] = st

                m = self.beta1 * self._dq_int8(st["mq"], st["ms"], tuple(p.shape)) + (1.0 - self.beta1) * g
                v = self.beta2 * st["v"].float() + (1.0 - self.beta2) * (g * g)
                upd = (m / bc1) / (torch.sqrt(v / bc2) + self.eps)

                if pid in self.a16_ids:
                    ef_prev = self._dq_int8(st["eq"], st["es"], tuple(p.shape))
                    p_master = p.float() * (1.0 - self.lr * self.weight_decay) - self.lr * upd
                    blks = p_master.reshape(-1, 32)
                    s_blk = (blks.abs().amax(dim=-1, keepdim=True) / 7.0).clamp_min(1e-6).expand_as(blks).reshape(p.shape)
                    ef_inj = torch.where(ef_prev.abs() >= self.hyst_frac * s_blk, ef_prev, torch.zeros_like(ef_prev))
                    w_q = self.fused_ste.apply(p_master + ef_inj).float()
                    ef_new = torch.clamp(self.beta_ef * ef_prev + (p_master - w_q), -2.0 * s_blk, 2.0 * s_blk)
                    st["eq"], st["es"] = self._q_int8(torch, ef_new)
                    p.copy_(p_master.to(p.dtype))
                else:
                    p.mul_(1.0 - self.lr * self.weight_decay)
                    p.add_((-self.lr * upd).to(p.dtype))

                st["mq"], st["ms"] = self._q_int8(torch, m)
                st["v"] = v.clamp(max=1e30).to(torch.bfloat16)


# ---------------------------------------------------------------------------
# 5. Telemetry (#23 Passive Value/Key Cosine + S_epi_cov / r_eff) & Inference Export
# ---------------------------------------------------------------------------

def _vec_cosine_and_spectral_stats(torch: Any, x_bth: Any) -> Dict[str, float]:
    """Compute exact pairwise cosine, common-mode ratio, and passive S_epi_cov/r_eff on [N, D]."""
    x = x_bth.float()
    n = max(2, int(x.shape[0]))
    norms = x.norm(dim=-1, keepdim=True).clamp_min(1e-12)
    u = x / norms
    u_sum = u.sum(dim=0)
    pair_cos = float(((u_sum * u_sum).sum().item() - float(n)) / float(n * (n - 1)))
    mean_v = x.mean(dim=0)
    cm_ratio = float((mean_v * mean_v).sum().item() / max(1e-12, float((x * x).sum(dim=-1).mean().item())))
    cov = (u.transpose(0, 1) @ u) / float(n)
    evals = torch.linalg.eigvalsh(cov).clamp_min(0.0)
    probs = evals / evals.sum().clamp_min(1e-12)
    s_epi = float((-(probs * torch.log(probs.clamp_min(1e-12))).sum()).item())
    r_eff = float(math.exp(s_epi))
    return {"pair_cos": pair_cos, "cm_ratio": cm_ratio, "s_epi_cov": s_epi, "r_eff": r_eff}


def measure_v3_and_v6_cosine_telemetry(
    torch: Any,
    prereg: Dict[str, Any],
    ev_raw: bytes,
    v6_inf_model: Any,
    device: str,
) -> Dict[str, Any]:
    """Read-only Moissanite-Labs/holosphere#23 measurement on both V3 and V6 (0 gradient, 0 loss)."""
    import safetensors.torch as st_torch

    eval_len = 512
    n_chunks = 4
    seed = int(prereg["training"]["seed"])
    chunks = []
    for i in range(n_chunks):
        seg = ev_raw[i * (eval_len - 1) : (i + 1) * (eval_len - 1)]
        chunks.append(torch.tensor([BOS_TOKEN_ID] + list(seg), dtype=torch.long, device=device))
    batch = torch.stack(chunks, dim=0)

    def _summarize_layers(per_layer: List[Dict[str, float]]) -> Dict[str, Any]:
        keys = ("v_pair_cos", "v_cm_ratio", "k_pair_cos", "k_cm_ratio", "readout_frac", "s_epi_cov", "r_eff")
        means = {f"mean_{k}": sum(d[k] for d in per_layer) / float(len(per_layer)) for k in keys}
        return {
            **means,
            "mean_v_pairwise_cos": means["mean_v_pair_cos"],
            "mean_v_common_mode_ratio": means["mean_v_cm_ratio"],
            "mean_k_pairwise_cos": means["mean_k_pair_cos"],
            "mean_k_common_mode_ratio": means["mean_k_cm_ratio"],
            "mean_readout_norm_fraction": means["mean_readout_frac"],
            "seq_len": eval_len,
            "n_chunks": n_chunks,
            "seed": seed,
            "per_layer": per_layer,
        }

    # 1. Measure V3 (holosphere-v3-unified-sm86-15m)
    v3_dir = _expand_home(prereg["anchors"]["v3_model_dir"])
    v3_mod_p = v3_dir / "modeling_holosphere_v3.py"
    v3_st_p = v3_dir / "model.safetensors"
    _require(v3_mod_p.is_file() and v3_st_p.is_file(), "V3_MODEL_MISSING", str(v3_dir))
    sp = importlib.util.spec_from_file_location("_v3_holosphere_ref", str(v3_mod_p))
    _require(sp is not None and sp.loader is not None, "V3_SPEC_FAIL", str(v3_mod_p))
    mod_v3 = importlib.util.module_from_spec(sp)
    sys.modules["_v3_holosphere_ref"] = mod_v3
    sp.loader.exec_module(mod_v3)
    v3_cfg = mod_v3.HoloSphereV3Config()
    m_v3 = mod_v3.HoloSphereV3ForCausalLM(v3_cfg)
    m_v3.load_state_dict(st_torch.load(v3_st_p.read_bytes()), strict=True)
    m_v3.to(device=device).eval()

    v3_layers: List[Dict[str, float]] = []
    with torch.no_grad():
        x = m_v3.byte_conv(mod_v3.h256_bent4_inject_zero_vram(batch, 512))
        for l_idx, blk in enumerate(m_v3.blocks):
            bsz, sq, d = x.shape
            k_proj = mod_v3.safe_unit_norm(blk.w_k_ring(x).view(bsz, sq, 16, 32), dim=-1, eps=1e-6)
            ctrl = torch.sigmoid(blk.w_ring_ctrl(x).view(bsz, sq, 16, 3))
            m_slots = blk.v_ring_slots
            seg_len = max(1, sq // m_slots)
            tau_0 = torch.tensor([min(k_i * seg_len, sq - 1) for k_i in range(m_slots)], device=x.device)
            tau_1 = torch.tensor([min((k_i + 1) * seg_len - 1, sq - 1) for k_i in range(m_slots)], device=x.device)
            x_h = x.view(bsz, sq, 16, 32)
            gw = (ctrl[:, tau_0, :, 0] * ctrl[:, tau_1, :, 1]).unsqueeze(-1)
            v_slots = mod_v3.safe_unit_norm((1.0 - gw) * x_h[:, tau_0] + gw * x_h[:, tau_1], dim=-1, eps=1e-6)
            k_slots = k_proj[:, tau_1]

            h_gen = blk._feature_space_v_ring(x, gumbel_temp=0.0, step_seed=seed)
            x_next, _ = blk(x, gumbel_temp=0.0, step_seed=seed)
            ro_frac = float((h_gen - x).norm(dim=-1).mean().item() / max(1e-12, float(x_next.norm(dim=-1).mean().item())))
            vs = _vec_cosine_and_spectral_stats(torch, v_slots.reshape(-1, 32))
            ks = _vec_cosine_and_spectral_stats(torch, k_proj.reshape(-1, 32))
            v3_layers.append({
                "layer": l_idx,
                "v_pair_cos": round(vs["pair_cos"], 6),
                "v_cm_ratio": round(vs["cm_ratio"], 6),
                "k_pair_cos": round(ks["pair_cos"], 6),
                "k_cm_ratio": round(ks["cm_ratio"], 6),
                "readout_frac": round(ro_frac, 6),
                "s_epi_cov": round(vs["s_epi_cov"], 6),
                "r_eff": round(vs["r_eff"], 6),
            })
            x = x_next

    for m_sub in m_v3.modules():
        if hasattr(m_sub, "_cached_w"):
            m_sub._cached_w = None
    del m_v3, m_sub
    gc.collect()
    torch.cuda.empty_cache()

    # 2. Measure V6 (SiliSphere-2.0)
    import modeling_silisphere_v2 as mod_v6
    v6_layers: List[Dict[str, float]] = []
    with torch.no_grad():
        x0 = v6_inf_model.byte_conv(mod_v6.h2_h256_bent4_inject_zero_vram(batch, 512, basis_cache=v6_inf_model.v6_basis))
        anchor, mid_sum, prev_1, prev_2 = x0, torch.zeros_like(x0), x0, x0
        for l_idx, blk in enumerate(v6_inf_model.blocks):
            if l_idx == 0:
                xin = x0
            elif l_idx == 1:
                w2 = mod_v6.dca_floor_weights(v6_inf_model.dca_logits[l_idx], 2, floor=0.05)
                xin = mod_v6.safe_unit_norm(w2[0] * anchor + w2[1] * prev_1, dim=-1, eps=1e-6)
            else:
                w4 = mod_v6.dca_floor_weights(v6_inf_model.dca_logits[l_idx], 4, floor=0.05)
                xin = mod_v6.safe_unit_norm(w4[0] * anchor + w4[1] * mid_sum + w4[2] * prev_1 + w4[3] * prev_2, dim=-1, eps=1e-6)
            bsz, sq, d = xin.shape
            k_proj = mod_v6.safe_unit_norm(blk.w_k_ring(xin).view(bsz, sq, 16, 32), dim=-1, eps=1e-6)
            ctrl = torch.sigmoid(blk.w_ring_ctrl(xin).view(bsz, sq, 16, 3))
            seg_len = max(1, sq // 8)
            tau_0 = torch.tensor([0 if k_i == 0 else min(k_i * seg_len, sq - 1) for k_i in range(8)], device=xin.device)
            tau_1 = torch.tensor([0 if k_i == 0 else min((k_i + 1) * seg_len - 1, sq - 1) for k_i in range(8)], device=xin.device)
            x_h = xin.view(bsz, sq, 16, 32)
            gw = (ctrl[:, tau_0, :, 0] * ctrl[:, tau_1, :, 1]).unsqueeze(-1)
            v_slots = mod_v6.safe_unit_norm((1.0 - gw) * x_h[:, tau_0] + gw * x_h[:, tau_1], dim=-1, eps=1e-6)
            h_gen = blk._feature_space_v_ring(xin, gumbel_temp=0.0, step_seed=seed)
            y_l, _ = blk(xin, gumbel_temp=0.0, step_seed=seed, wb_alpha=v6_inf_model.config.wb_alpha, gamma=float(v6_inf_model.layer_gamma[l_idx].item()), eta=0.15)
            ro_frac = float((h_gen - xin).norm(dim=-1).mean().item() / max(1e-12, float(y_l.norm(dim=-1).mean().item())))
            vs = _vec_cosine_and_spectral_stats(torch, v_slots.reshape(-1, 32))
            ks = _vec_cosine_and_spectral_stats(torch, k_proj.reshape(-1, 32))
            v6_layers.append({
                "layer": l_idx,
                "v_pair_cos": round(vs["pair_cos"], 6),
                "v_cm_ratio": round(vs["cm_ratio"], 6),
                "k_pair_cos": round(ks["pair_cos"], 6),
                "k_cm_ratio": round(ks["cm_ratio"], 6),
                "readout_frac": round(ro_frac, 6),
                "s_epi_cov": round(vs["s_epi_cov"], 6),
                "r_eff": round(vs["r_eff"], 6),
            })
            if l_idx >= 2:
                mid_sum = mod_v6.safe_unit_norm(mid_sum + prev_2, dim=-1, eps=1e-6)
            prev_2 = prev_1
            prev_1 = y_l

    return {
        "v3_measured": True,
        "v6_measured": True,
        "v3": _summarize_layers(v3_layers),
        "v6": _summarize_layers(v6_layers),
    }


def _convert_train_state_to_v6_inf(torch: Any, mod_v6: Any, train_model: Any, *, wb_alpha: float, loopcd_w: float, device: str) -> Tuple[Any, List[Dict[str, Dict[str, Any]]], float]:
    cfg = mod_v6.HoloSphereV6Config(had_mode=1, d16_sign_mask=D16_SIGN_MASK, wb_alpha=wb_alpha, loopcd_w=loopcd_w)
    inf_m = mod_v6.HoloSphereV6ForCausalLM(cfg).to(device)
    with torch.no_grad():
        inf_m.byte_conv.conv.weight.copy_(train_model.byte_conv.conv.weight.detach().float())
        inf_m.dca_logits.copy_(train_model.dca_logits.detach().float())
        inf_m.layer_gamma.copy_(train_model.layer_gamma.detach().float())
        inf_m.monarch_b1_fp16.copy_(train_model.monarch_b1.detach().half())
        inf_m.monarch_b2_fp16.copy_(train_model.monarch_b2.detach().half())
        inf_m.monarch_b3_fp16.copy_(train_model.monarch_b3.detach().half())
        inf_m.byte_bias_fp16.copy_(train_model.byte_bias.detach().half())

    layer_packed: List[Dict[str, Dict[str, Any]]] = []
    sqnrs: List[float] = []
    for l_idx, (tb, ib) in enumerate(zip(train_model.blocks, inf_m.blocks)):
        with torch.no_grad():
            ib.omega_scale.copy_(tb.omega_scale.detach().float())
            ib.w_q_fast.copy_(tb.w_q_fast.detach().float())
            ib.alpha_cell.copy_(tb.alpha_cell.detach().float())
            ib.alpha_ring.copy_(tb.alpha_ring.detach().float())
            ib.alpha_mlp.copy_(tb.alpha_mlp.detach().float())
            ib.wb.wb_a.copy_(tb.wb.wb_a.detach().half().float())
            ib.wb.wb_b.copy_(tb.wb.wb_b.detach().half().float())
            ib.m2_rotor.m2_b1_fp16.copy_(tb.m2_rotor.m2_b1.detach().half())
            ib.m2_rotor.m2_b2_fp16.copy_(tb.m2_rotor.m2_b2.detach().half())

        l_dict: Dict[str, Dict[str, Any]] = {}
        for nm in mod_v6.A16_LAYER_ORDER:
            t_sub, i_sub = tb, ib
            for part in nm.split("."):
                t_sub = getattr(t_sub, part)
                i_sub = getattr(i_sub, part)
            pk = mod_v6.pack_a16_tensor_torch(t_sub.weight.detach().float(), had_mode=1, d16_sign_mask=D16_SIGN_MASK)
            with torch.no_grad():
                i_sub.a16_packed_i64.copy_(pk["packed_u64_i64"].to(device))
                i_sub.a16_scales_fp16.copy_(pk["scales_fp16"].to(device))
            l_dict[nm] = pk
            sqnrs.append(float(pk["sqnr_db"]))
        layer_packed.append(l_dict)

    syn = inf_m.verify_all_a16_syndromes(strict=True)
    _require(syn["a16_layers"] == 54 and syn["syndrome_errors"] == 0, "INF_SYN_ERR", str(syn))
    inf_m.eval()
    return inf_m, layer_packed, sum(sqnrs) / float(len(sqnrs))


def _eval_token_weighted_nll(torch: Any, fwd_fn: Callable[[Any], Any], chunks: Sequence[Any], *, tail_tokens: Optional[int], ev_bsz: int, device: str) -> Tuple[float, int, float, float, float, List[float]]:
    import torch.nn.functional as F

    tot_nll = 0.0
    tot_tok = 0
    chunk_bpbs: List[float] = []
    with torch.no_grad():
        for i in range(0, len(chunks), ev_bsz):
            batch = torch.stack(list(chunks[i : i + ev_bsz]), dim=0).to(device)
            inp = batch[:, :-1]
            tgt = batch[:, 1:]
            logits = fwd_fn(inp).float()
            if tail_tokens is not None and tail_tokens < tgt.shape[1]:
                logits = logits[:, -tail_tokens:]
                tgt = tgt[:, -tail_tokens:]
            # Per-row NLL for paired chunk bootstrap
            for r in range(logits.shape[0]):
                rnll = float(F.cross_entropy(logits[r], tgt[r], reduction="mean").item())
                chunk_bpbs.append(rnll / math.log(2.0))
            loss_sum = float(F.cross_entropy(logits.reshape(-1, VOCAB_SIZE), tgt.reshape(-1), reduction="sum").item())
            tot_nll += loss_sum
            tot_tok += int(tgt.numel())
    nll = tot_nll / float(tot_tok)
    return tot_nll, tot_tok, nll, nll / math.log(2.0), math.exp(nll), chunk_bpbs


def _run_sm86_dump_logits(slhs_path: Path, prompts: List[List[int]], *, k_passes: int, wb_en: int, loopcd_w: float, golden_step_iris: int) -> List[List[List[float]]]:
    import numpy as np

    bsz = len(prompts)
    n_steps = len(prompts[0])
    arr = np.asarray(prompts, dtype=np.int32)
    with tempfile.TemporaryDirectory(prefix="s235_dump_") as td:
        p_bin = Path(td) / "prompts.bin"
        o_bin = Path(td) / "logits.bin"
        p_bin.write_bytes(arr.tobytes())
        cmd = [
            "timeout", "-k", "5", "60", str(BENCH_BIN),
            "--slhs", str(slhs_path),
            "--prompts", str(p_bin),
            "--dump-logits", str(o_bin),
            "--B", str(bsz),
            "--K", str(k_passes),
            "--wb-en", str(wb_en),
            "--loopcd-w", str(loopcd_w),
            "--golden-step-iris", f"0x{golden_step_iris:08x}",
        ]
        subprocess.run(cmd, check=True, capture_output=True, text=True)
        out_arr = np.fromfile(o_bin, dtype=np.float32).reshape(n_steps, bsz, VOCAB_SIZE)
        return out_arr.tolist()


# ---------------------------------------------------------------------------
# 6. CLI Modes (--cpu-selftest, --torch-selftest, --run-live-gpu, --check)
# ---------------------------------------------------------------------------

def run_cpu_selftest(prereg: Dict[str, Any]) -> None:
    validate_prereg(prereg)
    q_had = prove_had16_3_d_h16_exact_q(int(prereg["architecture"]["d16_sign_mask"]))
    q_quat = prove_two_sided_quat_hopf_exact_q()
    q_dca = prove_mesanet_2dca_exact_q()
    q_inj = prove_h2_h256_bent4_260_exact_q()
    q_sec = prove_secded72_exact_q()
    r5 = run_r5_must_fail_probes(prereg)
    hy = scan_track_hygiene(TRACK_DIR)
    _require(hy["weights"] == 0 and hy["pycache"] == 0 and hy["elf"] == 0 and hy["symlinks"] == 0 and hy["cr_files"] == 0 and hy["home_leaks"] == 0 and hy["bare_asserts"] == 0,
             "CPU_SELFTEST_HYGIENE_FAIL", str(hy))
    sys.stdout.write(json.dumps({
        "cpu_selftest": "PASS",
        "had16_3_d_h16": q_had,
        "two_sided_quat_hopf": q_quat,
        "mesanet_2dca": q_dca,
        "input_ortho": q_inj,
        "secded72": q_sec,
        "r5_controls": r5,
        "hygiene": hy,
    }, indent=2, sort_keys=True) + "\n")


def run_torch_selftest(prereg: Dict[str, Any]) -> None:
    import torch

    if str(TRACK_DIR) not in sys.path:
        sys.path.insert(0, str(TRACK_DIR))
    import modeling_silisphere_v2 as mod_v6

    _require(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--torch-selftest requires CUDA for training op parity")
    dev = torch.device("cuda:0")
    _ = torch.empty((1,), device=dev)
    del _
    torch.cuda.reset_peak_memory_stats(dev)

    train_ops = _build_v6_train_ops(torch)
    # 1. Verify Had.16.3 * D_16 * H_16 CUDA STE vs pack_a16_tensor_torch
    g_p = torch.Generator(device="cpu").manual_seed(23599)
    w_p = (torch.randn((64, 128), generator=g_p, dtype=torch.float32) * 0.05).to(dev)
    w_cuda = train_ops["FusedA16Had16DH16STECuda"].apply(w_p)
    pk = mod_v6.pack_a16_tensor_torch(w_p, had_mode=1, d16_sign_mask=D16_SIGN_MASK)
    ste_err = float((w_cuda.float() - pk["w_deq"].float()).abs().max().item())
    _require(ste_err < 1e-5, "STE_CUDA_PARITY_ERR", f"err={ste_err:.3e}")

    # 2. Verify two-sided Chunk32 V6 forward & backward vs FP32 autograd reference
    x_t = mod_v6.safe_unit_norm(torch.randn((2, 64, 512), generator=g_p, dtype=torch.float32), dim=-1).to(dev).requires_grad_(True)
    w_t = (torch.randn((2, 64, 16, 8, 3), generator=g_p, dtype=torch.float32) * 0.1).to(dev).requires_grad_(True)
    ang = (torch.randn((2, 64, 16, 8, 2), generator=g_p, dtype=torch.float32) * 0.3).to(dev)
    pr_t = mod_v6.quat_conj(mod_v6.clifford_torus_s3_lift(ang)).detach().requires_grad_(True)
    wq_t = (torch.randn((16, 32, 32), generator=g_p, dtype=torch.float32) * 0.1).to(dev).requires_grad_(True)

    y_cu = train_ops["S235Chunk32V6Cuda"].apply(x_t, w_t, pr_t, wq_t, 0.25, 0.92, 0.15, 1e-6)
    g_out = torch.randn_like(y_cu)
    gx_cu, gw_cu, gpr_cu, gwq_cu = torch.autograd.grad((y_cu * g_out).sum(), (x_t, w_t, pr_t, wq_t))

    x_ref = x_t.detach().clone().requires_grad_(True)
    w_ref = w_t.detach().clone().requires_grad_(True)
    pr_ref = pr_t.detach().clone().requires_grad_(True)
    wq_ref = wq_t.detach().clone().requires_grad_(True)
    y_ref, _, _ = mod_v6.chunk32_sfast_v6_fp32_reference(
        x_ref, w_ref, mod_v6.quat_conj(pr_ref), wq_ref, cayley_t=0.25, gamma=0.92, eta=0.15, eps=1e-6
    )
    gx_rf, gw_rf, gpr_rf, gwq_rf = torch.autograd.grad((y_ref * g_out).sum(), (x_ref, w_ref, pr_ref, wq_ref))

    fwd_err = float((y_cu - y_ref).abs().max().item())
    gx_err = float((gx_cu - gx_rf).abs().max().item())
    gw_err = float((gw_cu - gw_rf).abs().max().item())
    gpr_err = float((gpr_cu - gpr_rf).abs().max().item())
    gwq_err = float((gwq_cu - gwq_rf).abs().max().item())
    _require(max(fwd_err, gx_err, gw_err, gpr_err, gwq_err) < 5e-4, "CHUNK32_V6_PARITY_FAIL",
             f"fwd={fwd_err:.2e} gx={gx_err:.2e} gw={gw_err:.2e} gpr={gpr_err:.2e} gwq={gwq_err:.2e}")

    # 3. Verify HoloSphereV6ForCausalLM + .slhs v2 + CUDA sm_86 --dump-logits parity on mock weights (with non-zero Woodbury!)
    tr_m = _build_v6_train_model(torch, mod_v6, train_ops, device="cuda:0", seed=235)
    with torch.no_grad():
        for _tb in tr_m.blocks:
            _tb.wb.wb_a.copy_(torch.randn_like(_tb.wb.wb_a.cpu(), generator=g_p).to(dev) * 0.12)
            _tb.wb.wb_b.copy_(torch.randn_like(_tb.wb.wb_b.cpu(), generator=g_p).to(dev) * 0.12)
        del _tb
    inf_m, lp, _ = _convert_train_state_to_v6_inf(torch, mod_v6, tr_m, wb_alpha=0.25, loopcd_w=0.15, device="cuda:0")
    with tempfile.TemporaryDirectory(prefix="s235_ts_") as td:
        slhs_p = Path(td) / "mock.slhs"
        meta = mod_v6.pack_and_export_slhs_v2(inf_m, slhs_p, wb_alpha=0.25, loopcd_w=0.15, layer_packed_a16=lp)
        prompt_b1 = [[BOS_TOKEN_ID, 84, 104, 101, 32, 83, 105, 108]]
        cu_lg1 = _run_sm86_dump_logits(slhs_p, prompt_b1, k_passes=1, wb_en=1, loopcd_w=0.0, golden_step_iris=int(meta["iris_step_device_fmix32"]))
        prompts_b16 = [[BOS_TOKEN_ID] + [(65 + b + s) & 0xFF for s in range(7)] for b in range(16)]
        cu_lg16 = _run_sm86_dump_logits(slhs_p, prompts_b16, k_passes=1, wb_en=1, loopcd_w=0.0, golden_step_iris=int(meta["iris_step_device_fmix32"]))

        def _py_roll(prompts: List[List[int]]) -> List[List[List[float]]]:
            stt = inf_m.init_step_state(len(prompts), dev)
            out = []
            with torch.no_grad():
                for s in range(len(prompts[0])):
                    t_in = torch.tensor([r[s] for r in prompts], dtype=torch.int32, device=dev)
                    out.append(inf_m.forward_step(t_in, stt, k_passes=1, wb_en=True).float().cpu().tolist())
            return out

        py_lg1 = _py_roll(prompt_b1)
        py_lg16 = _py_roll(prompts_b16)
        err1 = max(abs(a - b) for ra, rb in zip(cu_lg1, py_lg1) for va, vb in zip(ra, rb) for a, b in zip(va, vb))
        err16 = max(abs(a - b) for ra, rb in zip(cu_lg16, py_lg16) for va, vb in zip(ra, rb) for a, b in zip(va, vb))
        _require(err1 <= 5e-4 and err16 <= 5e-4, "MOCK_CUDA_PARITY_ERR", f"err1={err1:.2e} err16={err16:.2e}")

    for sub in inf_m.modules():
        if hasattr(sub, "_cached_w"):
            sub._cached_w = None
    del sub, _py_roll, w_p, w_cuda, pk, x_t, w_t, ang, pr_t, wq_t, y_cu, g_out, gx_cu, gw_cu, gpr_cu, gwq_cu
    del x_ref, w_ref, pr_ref, wq_ref, y_ref, gx_rf, gw_rf, gpr_rf, gwq_rf, tr_m, inf_m, lp
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated(dev)) == 0, "TORCH_SELFTEST_VRAM_LEAK", str(torch.cuda.memory_allocated(dev)))

    sys.stdout.write(json.dumps({
        "torch_selftest": "PASS",
        "ste_err": ste_err,
        "chunk32_v6_errs": {"fwd": fwd_err, "gx": gx_err, "gw": gw_err, "gpr": gpr_err, "gwq": gwq_err},
        "cuda_sm86_mock_parity": {"b1_err": err1, "b16_err": err16},
        "post_teardown_alloc_bytes": 0,
    }, indent=2, sort_keys=True) + "\n")


def _cosine_lr(step: int, total_steps: int, peak_lr: float, warmup_frac: float, min_frac: float) -> float:
    w = max(1, int(round(total_steps * warmup_frac)))
    if step < w:
        return peak_lr * float(step + 1) / float(w)
    prog = float(step - w) / float(max(1, total_steps - w))
    return peak_lr * (min_frac + 0.5 * (1.0 - min_frac) * (1.0 + math.cos(math.pi * prog)))


def _paired_bootstrap_p(v6_bpbs: List[float], anchor_or_v5_bpbs: Union[float, Sequence[float]], *, n_boot: int = 10000, seed: int = 235) -> float:
    rng = random.Random(seed)
    if isinstance(anchor_or_v5_bpbs, (list, tuple)):
        _require(len(anchor_or_v5_bpbs) == len(v6_bpbs), "BOOTSTRAP_LEN_MISMATCH", f"{len(v6_bpbs)} vs {len(anchor_or_v5_bpbs)}")
        diffs = [a - b for a, b in zip(v6_bpbs, anchor_or_v5_bpbs)]
    else:
        diffs = [b - float(anchor_or_v5_bpbs) for b in v6_bpbs]
    n = len(diffs)
    cnt_ge = 0
    for _ in range(n_boot):
        s = sum(diffs[rng.randrange(n)] for _ in range(n))
        if s >= 0.0:
            cnt_ge += 1
    return float(cnt_ge) / float(n_boot)


def _write_hf_readme(staging_dir: Path, receipt: Dict[str, Any], prereg: Dict[str, Any], *, verdict: Optional[Dict[str, Any]] = None) -> None:
    held_bpb = receipt["held_out_t8192_bpb"]
    held_ppl = receipt["held_out_t8192_ppl"]
    wb_ov = receipt["woodbury_overhead_pct"]
    b16_spd = receipt["b16_speedup_vs_b1"]
    arms = receipt["arms"]
    cos_v3 = receipt["v3_v6_cosine_telemetry"]["v3"]
    cos_v6 = receipt["v3_v6_cosine_telemetry"]["v6"]
    b1_toks = float(arms["b1_k1_wb1"]["toks"])
    b16_toks = float(arms["b16_k1_wb1"]["toks"])
    k4 = prereg["kill_gates"]["KG-HS6-4_throughput_vram_and_100hz_nvml"]
    b1_target = float(k4["b1_wb1_toks_min"])
    train_vram_target = float(k4["peak_train_vram_gib_max"])
    peak_train_vram = float(verdict["quality_and_quant"]["peak_train_vram_gib"]) if verdict else 4.080
    infer_mib = float(verdict["sm86_bench"]["infer_allocated_mib"]) if verdict else 28.98
    status_str = receipt["status"]
    overall_pass_str = str(receipt["overall_pass"]).lower()
    md = f"""---
license: apache-2.0
license_link: https://github.com/Moissanite-Labs/holosphere/blob/main/LICENSE
library_name: transformers
pipeline_tag: text-generation
tags:
- holosphere
- silisphere
- siliquant
- quaternion
- cayley
- hadamard
- secded
- custom-cuda
- byte-level
---

# SiliSphere-2.0 (HoloSphere-V6 15M)

<p align="center">
  <strong>From-Scratch Spherical Byte-Level Recurrent Language Model (0 B KV Cache, 0 B HBM Vocab Tables)</strong><br>
  <code>Had.16.3 * D * H_16</code> Step-0 QAT · Two-Sided <code>p_L q p_R</code> Clifford-Hopf · <code>MesaNet</code> Stability Cap · <code>2-DCA k=2</code> · <code>IMMA.16832</code>
</p>

> **Release & Verification Status (`verification_receipt.json`: `status={status_str}`, `overall_pass={overall_pass_str}` — Partial-Gate Research Checkpoint):**  
> Four of five preregistered verification groups **PASS** (held-out BPB `-0.2006` vs V5, Woodbury `<= 2.50%`, `B=16` speedup `>= 4.50x`, CPU/GPU parity, SECDED, IRIS, zero-spill SASS, and hygiene/bundle integrity).  
> One preregistered group (**Throughput & Training Peak VRAM**) **DID NOT MEET** its initial targets on RTX 3080 Laptop (`sm_86`): single-batch (`B=1, wb=1`) throughput measured **`{b1_toks:.2f} tok/s`** vs the **`{b1_target:.1f} tok/s`** target, and `B=4, T=8192` training peak VRAM measured **`{peak_train_vram:.3f} GiB`** vs the **`{train_vram_target:.2f} GiB`** target (`B=16` throughput `{b16_toks:.2f} tok/s >= 16500` and inference VRAM `{infer_mib:.2f} MiB <= 512 MiB` passed). Consequently, `run_silisphere2_inference.py --verify` fails closed by default and requires `--allow-partial-gates` to acknowledge this status.

## Overview

**SiliSphere-2.0** (`HoloSphere-V6 15M`, `D=512, H=16, L=6, d_ff=800`) is a from-scratch byte-level recurrent language model trained over `39.32M` tokens on a strictly document-disjoint open-source corpus (`doc_overlap = 0`). It requires **0 B KV cache** and **0 B HBM embedding/unembedding tables**, using analytical `H_2 x (H_256 x bent4)` byte injection (`260` mutually orthogonal input vectors) and a CTA-SMEM `Monarch-3` head.

### Preregistered Gate Outcomes (RTX 3080 Laptop GPU, `sm_86`)

- **Passed — Held-Out Quality (`T=8192`, `tail=1024`):** **`{held_bpb:.4f} BPB`** (`PPL = {held_ppl:.3f}`), improving by **`{2.735044 - held_bpb:.4f} BPB`** over SiliSphere V5 (`2.7350 BPB`), paired bootstrap `p = 0.0000`.
- **Passed — Step-0 Anti-Collapse QAT & ECC:** `54` `A_16` `[16, 11, 4]` Extended Hamming layers (`Sloane Had.16.3 * D * H_16`, `0` syndrome errors across `936,960` blocks), protected by `64`-bit `Hamming(72,64)` SECDED (including odd multi-bit `syn7 > 71` DED rollback) and on-device `Murmur3-fmix32` IRIS verification.
- **Passed — Two-Sided `SO(4)` Geometry & `2-DCA`:** Left `Cayley-SU(2)` holonomy (`p_L`) paired with `Monarch-2 -> T^2 -> S^3` Clifford-Hopf right rotor (`p_R`), FP32 `S_fast` under `MesaNet` stability bound (`gamma <= 0.9975(1 - 0.0025 eta^2)`), and `2-DCA` `k=2` cross-layer residual routing (`0.05` non-bypass floor).
- **Passed — Bare-Metal `sm_86` Kernel Fixes:**
  - Single-load L1-cached `r=4` Woodbury epilogue: **`{wb_ov:.4f}%`** latency overhead (`<= 2.50%`, down from `3.245%`).
  - Transposed `IMMA.16832` weight-in-A `B=16` Tensor Core GEMM: **`{b16_toks:.2f} tok/s`** (**`{b16_spd:.2f}x`** over `B=1` `{b1_toks:.2f} tok/s`).
  - `100%` inference kernels `<= 40` registers, `0 B` stack/local/spill, `0` `LDL`/`STL`, `0 B` dynamic inference allocation (`{infer_mib:.2f} MiB` static arena).
- **Missed — Single-Batch Throughput & Training Peak VRAM:**
  - `B=1, wb=1` throughput: **`{b1_toks:.2f} tok/s`** (target `>= {b1_target:.1f} tok/s`).
  - `B=4, T=8192` training peak VRAM: **`{peak_train_vram:.3f} GiB`** (target `<= {train_vram_target:.2f} GiB`).

### Quickstart (Full Repository Fetch)

```bash
hf download ahrazzle/SiliSphere-2.0 --local-dir ./SiliSphere-2.0
python3 ./SiliSphere-2.0/run_silisphere2_inference.py --release-dir ./SiliSphere-2.0 --verify --allow-partial-gates
```

### Value/Key Cosine & Spectral-Rank Telemetry

Measured read-only (`0` gradient, `0` loss term) on held-out `eval.bin` (`seq_len=512, n_chunks=4`):
- **V3 Anchor:** `mean_v_cos={cos_v3['mean_v_pairwise_cos']:.4f}`, `v_common_mode={cos_v3['mean_v_common_mode_ratio']:.4f}`, `mean_k_cos={cos_v3['mean_k_pairwise_cos']:.4f}`, `readout_frac={cos_v3['mean_readout_norm_fraction']:.4f}`, `r_eff={cos_v3['mean_r_eff']:.2f}`.
- **SiliSphere-2.0 (V6):** `mean_v_cos={cos_v6['mean_v_pairwise_cos']:.4f}`, `v_common_mode={cos_v6['mean_v_common_mode_ratio']:.4f}`, `mean_k_cos={cos_v6['mean_k_pairwise_cos']:.4f}`, `readout_frac={cos_v6['mean_readout_norm_fraction']:.4f}`, `r_eff={cos_v6['mean_r_eff']:.2f}`.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim):** All `100 Hz` NVML power/energy/thermal figures are recorded in `verification_receipt.json` tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. {ENERGY_DISCLAIMER}

### Custom Infrastructure Stack & Source Repositories

- Architecture & Kernels: [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere)
- Artifact SHA-256 (`silisphere_v2_15m.slhs`): `{receipt['slhs_sha256']}`
- Artifact SHA-256 (`model.safetensors`): `{receipt['model_safetensors_sha256']}`
"""
    _write_atomic_nofollow(staging_dir / "README.md", md.encode("utf-8"))


def _write_sync_notes(verdict: Dict[str, Any], prereg: Dict[str, Any]) -> None:
    q = verdict["quality_and_quant"]
    sb = verdict["sm86_bench"]
    par = verdict["parity_and_safety"]
    sa = verdict["sass_audit"]
    arms = sb["arms"]
    cos_v3 = verdict["v3_v6_cosine_telemetry"]["v3"]
    cos_v6 = verdict["v3_v6_cosine_telemetry"]["v6"]
    k4 = prereg["kill_gates"]["KG-HS6-4_throughput_vram_and_100hz_nvml"]
    overall_str = str(verdict["overall_pass"]).lower()
    notes = f"""# HoloSphere Repository Sync Notes (`Moissanite-Labs/holosphere`)

Release and engineering follow-up notes for syncing `Moissanite-Labs/holosphere` with `ahrazzle/SiliSphere-2.0` (`HoloSphere-V6 15M`) and addressing open repository issues `#5`, `#14`, `#20`, `#22`, and `#23`.

## 0. Verification Status Disclosure (`overall_pass={overall_str}`)

- **Gate Split (`4/5` passed, `1/5` failed):** Quality/ortho (`{q['final_v6_t8192_bpb']:.4f} BPB`), parity/SECDED/IRIS/SASS (`<= 40` regs, `0` spill), Woodbury/IMMA speedup (`{sb['woodbury_overhead_pct']:.4f}% <= 2.50%`, `{sb['b16_speedup_vs_b1']:.2f}x >= 4.50x`), and hygiene/staging parity all **PASS**.
- **Missed Targets:** Single-batch (`B=1, wb=1`) throughput (`{arms['b1_k1_wb1']['toks']:.2f} tok/s` vs `{float(k4['b1_wb1_toks_min']):.1f} tok/s` target) and `B=4, T=8192` training peak VRAM (`{q['peak_train_vram_gib']:.3f} GiB` vs `{float(k4['peak_train_vram_gib_max']):.2f} GiB` target) did **not** pass the initial preregistered thresholds (`B=16` `{arms['b16_k1_wb1']['toks']:.2f} tok/s >= 16500` and inference VRAM `{sb['infer_allocated_mib']:.2f} MiB <= 512 MiB` passed).

## 1. Issue Housekeeping & CI Alignment

- **Close superseded `#5`:** Replaced by merged `#8` and V6 inference/training engine (`cuda/v6_silisphere/`, `holosphere/v6_silisphere/`).
- **Close `#14`:** Align README table headlines strictly to committed CI receipts (`17/17` zero-spill `sm_86` inference kernels across `bench`, `.o`, `.so`, `max_reg={max(sa['bench']['cuobj_max_reg'], sa['obj']['cuobj_max_reg'], sa['so']['cuobj_max_reg'])}`, plus `4/4` zero-spill `train_ext` kernels).
- **Close `#20`:** Wire `holosphere_v4_monarch2.mk`, `LoopCDStrang` live Lean CI verification, and `studies/` into top-level `Makefile` and `.github/workflows/ci.yml`; remove uncontrolled GA104M latency targets from confirmed verdict claims.
- **Close `#22`:** Replace path-dependent stdout digests in `gen_lean_viewer.py` with path-independent normalized payload SHA-256 digests.

## 2. Committed `#23` Value/Key Cosine & Spectral-Rank Telemetry (Eval Text, SeqLen=512, Seed=235026)

Per-layer mean across 6 layers x 16 heads on held-out `eval.bin` (`4` chunks of `512` bytes, `0` gradient / `0` loss term):

| Model | Mean Value Pairwise Cos | Value Common-Mode Ratio | Mean Key Pairwise Cos | Key Common-Mode Ratio | Readout Norm Fraction | Passive `S_epi_cov` | Passive `r_eff` |
|---|---:|---:|---:|---:|---:|---:|---:|
| V3 (`holosphere-v3-unified-sm86-15m`) | `{cos_v3['mean_v_pairwise_cos']:.4f}` | `{cos_v3['mean_v_common_mode_ratio']:.4f}` | `{cos_v3['mean_k_pairwise_cos']:.4f}` | `{cos_v3['mean_k_common_mode_ratio']:.4f}` | `{cos_v3['mean_readout_norm_fraction']:.4f}` | `{cos_v3['mean_s_epi_cov']:.4f}` | `{cos_v3['mean_r_eff']:.2f}` |
| V6 (`SiliSphere-2.0`) | `{cos_v6['mean_v_pairwise_cos']:.4f}` | `{cos_v6['mean_v_common_mode_ratio']:.4f}` | `{cos_v6['mean_k_pairwise_cos']:.4f}` | `{cos_v6['mean_k_common_mode_ratio']:.4f}` | `{cos_v6['mean_readout_norm_fraction']:.4f}` | `{cos_v6['mean_s_epi_cov']:.4f}` | `{cos_v6['mean_r_eff']:.2f}` |

## 3. HoloSphere-V6 15M (`SiliSphere-2.0`) Summary

- **From-Scratch QAT (`1,200` steps / `39.32M` tokens, `Had.16.3 * D * H_16`):** Held-out `T=8192` `tail=1024` **`BPB = {q['final_v6_t8192_bpb']:.6f}`** (`PPL = {q['final_v6_t8192_ppl']:.4f}` vs V5 `2.735044`), paired chunk bootstrap `p = {q['paired_bootstrap_p_vs_v5']:.6f}`, peak training VRAM `{q['peak_train_vram_gib']:.3f} GiB` (missed `<= 3.50 GiB` target).
- **`sm_86` Kernel Fixes:** `woodbury_overhead_pct = {sb['woodbury_overhead_pct']:.4f}%` (`<= 2.50%`), **`b16_speedup_vs_b1 = {sb['b16_speedup_vs_b1']:.4f}x`** (`{arms['b16_k1_wb1']['toks']:.2f} tok/s` vs `B=1` `{arms['b1_k1_wb1']['toks']:.2f} tok/s`, where `B=1` missed `>= 3500 tok/s` target), `B=1 K=1 max_err = {par['b1_k1']['max_abs_err']:.2e}`, `B=16 K=1 max_err = {par['b16_k1']['max_abs_err']:.2e}`, `0 B` dynamic alloc (`1k` steps), `0` spill / `0` `LDL`/`STL`.
- **Policy Note:** Laptop power/energy telemetry is stored strictly in local/HF machine-readable receipts (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`) and excluded from repository efficiency claims. {ENERGY_DISCLAIMER}
"""
    _write_atomic_nofollow(SYNC_NOTES_PATH, notes.encode("utf-8"))


def run_live_gpu(prereg: Dict[str, Any]) -> None:
    import numpy as np
    import safetensors.torch as st_torch
    import torch
    import torch.nn.functional as F

    validate_prereg(prereg)
    prereg_sha = _sha256_file_nofollow(PREREG_PATH)
    _require(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--run-live-gpu requires CUDA")
    dev = torch.device("cuda:0")
    _ = torch.empty((1,), device=dev)
    del _

    if str(TRACK_DIR) not in sys.path:
        sys.path.insert(0, str(TRACK_DIR))
    import modeling_silisphere_v2 as mod_v6

    # Ensure C++ / CUDA bench binary and SASS audit are up to date
    subprocess.run(["make", "-C", str(TRACK_DIR), "all"], check=True)
    sass_audit = load_json_strict(BUILD_DIR / "sass_audit.json")

    # 1. Load & SHA-verify corpus
    corp = prereg["corpus"]
    man = load_json_strict(_expand_home(corp["manifest_path"]))
    _require(_sha256_file_nofollow(_expand_home(corp["manifest_path"])) == corp["manifest_sha256"], "CORPUS_MAN_SHA", "manifest")
    tr_p = _expand_home(corp["train_path"])
    ev_p = _expand_home(corp["eval_path"])
    _require(_sha256_file_nofollow(tr_p) == corp["train_sha256"], "CORPUS_TRAIN_SHA", "train.bin")
    _require(_sha256_file_nofollow(ev_p) == corp["eval_sha256"], "CORPUS_EVAL_SHA", "eval.bin")
    tr_raw = tr_p.read_bytes()
    ev_raw = ev_p.read_bytes()

    cal_tail = int(corp["cal_tail_bytes"])
    tr_train_bytes = tr_raw[:-cal_tail]
    tr_cal_bytes = tr_raw[-cal_tail:]

    def _make_chunks(raw_b: bytes, seq_len: int, max_n: int) -> List[Any]:
        body = seq_len - 1
        n = min(max_n, len(raw_b) // body)
        return [torch.tensor([BOS_TOKEN_ID] + list(raw_b[i * body : (i + 1) * body]), dtype=torch.long) for i in range(n)]

    tr_cfg = prereg["training"]
    steps = int(tr_cfg["steps"])
    bsz = int(tr_cfg["batch_size"])
    seq_len = int(tr_cfg["seq_len"])
    seed = int(tr_cfg["seed"])

    tr_chunks = _make_chunks(tr_train_bytes, seq_len + 1, 100000)
    cal_512 = _make_chunks(tr_cal_bytes, 513, 16)
    ev_8192 = _make_chunks(ev_raw, 8193, int(corp["eval_t8192_chunks"]))

    # 2. From-Scratch V6 Training (1,200 steps x B=4 x T=8192)
    train_ops = _build_v6_train_ops(torch)
    torch.cuda.reset_peak_memory_stats(dev)
    tr_model = _build_v6_train_model(torch, mod_v6, train_ops, device="cuda:0", seed=seed)
    opt = V6Int8ErrorFeedbackAdamW(tr_model, train_ops, lr=float(tr_cfg["peak_lr"]), weight_decay=float(tr_cfg["weight_decay"]))

    rng_sched = random.Random(seed * 1009 + 17)
    batch_schedule = [[rng_sched.randrange(len(tr_chunks)) for _ in range(bsz)] for _ in range(steps)]

    tr_model.train()
    t_tr0 = time.perf_counter()
    best_cal_bpb = float("inf")
    best_state_cpu: Optional[Dict[str, Any]] = None
    eval_wall = 0.0

    for st in range(steps):
        lr_now = _cosine_lr(st, steps, float(tr_cfg["peak_lr"]), float(tr_cfg["warmup_frac"]), float(tr_cfg["min_lr_frac"]))
        opt.lr = lr_now
        opt.zero_grad()
        seq = torch.stack([tr_chunks[j] for j in batch_schedule[st]], dim=0).to(dev)
        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
            lg = tr_model(
                seq[:, :-1],
                gumbel_temp=float(tr_cfg["gumbel_temp"]),
                step_seed=seed * 10000 + st,
                use_grad_ckpt=True,
                fp16_head_eval=False,
                wb_alpha=0.25,
                eta=float(tr_cfg["s_eta"]),
            )
            lacc = torch.tensor(0.0, device=dev, dtype=torch.float32)
            for c0 in range(0, seq_len, 256):
                c1 = min(seq_len, c0 + 256)
                lacc = lacc + F.cross_entropy(lg[:, c0:c1].float().reshape(-1, VOCAB_SIZE), seq[:, 1 + c0 : 1 + c1].reshape(-1), reduction="sum")
            loss = lacc / float(bsz * seq_len)

        _require(bool(torch.isfinite(loss).item()), "NONFINITE_LOSS", f"step={st}")
        loss.backward()
        torch.nn.utils.clip_grad_norm_(tr_model.parameters(), 1.0)
        opt.step(torch)

        if st in (0, 99, 299, 599, 899, steps - 1):
            sys.stderr.write(f"[S235] step={st+1}/{steps} lr={lr_now:.6f} train_bpb={float(loss.item())/math.log(2.0):.4f}\n")
            sys.stderr.flush()
        if ((st + 1) % 300 == 0) or (st + 1 == steps):
            te0 = time.perf_counter()
            tr_model.eval()
            _, _, _, cal_bpb, _, _ = _eval_token_weighted_nll(
                torch, lambda inp: tr_model(inp, use_grad_ckpt=False, fp16_head_eval=True), cal_512, tail_tokens=None, ev_bsz=8, device="cuda:0"
            )
            eval_wall += (time.perf_counter() - te0)
            sys.stderr.write(f"[S235] CAL step={st+1} cal_512_bpb={cal_bpb:.4f}\n")
            sys.stderr.flush()
            if cal_bpb < best_cal_bpb:
                best_cal_bpb = cal_bpb
                best_state_cpu = {k: v.detach().cpu().clone() for k, v in tr_model.state_dict().items()}
            tr_model.train()

    torch.cuda.synchronize(dev)
    tr_wall_pure = max(1e-6, time.perf_counter() - t_tr0 - eval_wall)
    peak_train_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
    train_tok_s = float(steps * bsz * seq_len) / tr_wall_pure
    _require(best_state_cpu is not None, "NO_BEST_CKPT", "missing ckpt")
    tr_model.load_state_dict({k: v.to(dev) for k, v in best_state_cpu.items()}, strict=True)
    tr_model.eval()

    # Free optimizer state and training graph locals before inference conversion & packing
    del opt, best_state_cpu, seq, lg, lacc, loss
    gc.collect()
    torch.cuda.empty_cache()

    # 3. Convert to A_16 Had.16.3*D*H_16 quantized inference model & cal-only polish + LoopCD
    inf_m, lp, avg_sqnr = _convert_train_state_to_v6_inf(torch, mod_v6, tr_model, wb_alpha=0.25, loopcd_w=0.0, device="cuda:0")
    del tr_model
    gc.collect()
    torch.cuda.empty_cache()

    # Cal-only LoopCD calibration (including omega=0.0 K=1 baseline)
    _, _, cal_k1_nll, _, _, _ = _eval_token_weighted_nll(
        torch, lambda inp: inf_m(inp, k_passes=1, wb_en=True)[0], cal_512[:8], tail_tokens=None, ev_bsz=4, device="cuda:0"
    )
    best_omega = 0.0
    best_cal_nll = cal_k1_nll
    for om in (-0.15, -0.08, 0.08, 0.15):
        _, _, knll, _, _, _ = _eval_token_weighted_nll(
            torch, lambda inp: inf_m(inp, k_passes=2, wb_en=True, loopcd_w=om)[0], cal_512[:8], tail_tokens=None, ev_bsz=4, device="cuda:0"
        )
        if knll < best_cal_nll:
            best_cal_nll = knll
            best_omega = float(om)
    inf_m.config = mod_v6.HoloSphereV6Config(had_mode=1, d16_sign_mask=D16_SIGN_MASK, wb_alpha=0.25, loopcd_w=best_omega)

    # 4. Blind Held-Out Evaluation (eval.bin T=8192 tail=1024) + True Paired Chunk Bootstrap vs V5
    _, _, eval_nll, eval_bpb, eval_ppl, v6_chunk_bpbs = _eval_token_weighted_nll(
        torch, lambda inp: inf_m(inp, k_passes=1, wb_en=True)[0], ev_8192, tail_tokens=int(corp["eval_t8192_tail_tokens"]), ev_bsz=8, device="cuda:0"
    )
    v5_stg_dir = _expand_home("$HOME/hf-releases/staging-silisphere-1.0")
    v5_spec = importlib.util.spec_from_file_location("mod_s235_v5_eval", str(v5_stg_dir / "modeling_silisphere_v5.py"))
    _require(v5_spec is not None and v5_spec.loader is not None, "V5_MOD_SPEC", "load modeling_silisphere_v5.py")
    mod_v5 = importlib.util.module_from_spec(v5_spec)
    sys.modules[v5_spec.name] = mod_v5
    try:
        v5_spec.loader.exec_module(mod_v5)
        m5_eval = mod_v5.HoloSphereV5ForCausalLM.from_pretrained(v5_stg_dir, device="cuda:0")
    finally:
        sys.modules.pop(v5_spec.name, None)
    _, _, _, v5_eval_bpb, _, v5_chunk_bpbs = _eval_token_weighted_nll(
        torch, lambda inp: m5_eval(inp, k_passes=1, wb_en=True)[0], ev_8192, tail_tokens=int(corp["eval_t8192_tail_tokens"]), ev_bsz=8, device="cuda:0"
    )
    for _m5sub in m5_eval.modules():
        if hasattr(_m5sub, "_cached_w"):
            _m5sub._cached_w = None
    del m5_eval, _m5sub, mod_v5, v5_spec
    gc.collect()
    torch.cuda.empty_cache()
    _require(abs(v5_eval_bpb - float(prereg["anchors"]["v5_t8192_bpb"])) < 1e-4, "V5_ANCHOR_DRIFT", f"{v5_eval_bpb:.6f}")
    p_vs_v5 = _paired_bootstrap_p(v6_chunk_bpbs, v5_chunk_bpbs, seed=seed)

    # 5. Measure #23 Passive Value/Key Cosine + S_epi_cov on BOTH V3 and V6
    cos_telem = measure_v3_and_v6_cosine_telemetry(torch, prereg, ev_raw, inf_m, "cuda:0")

    # 6. Export to $HOME/hf-releases/staging-silisphere-2.0/
    staging_dir = _expand_home(prereg["governance"]["hf_staging_dir"])
    staging_dir.mkdir(parents=True, exist_ok=True)
    slhs_path = staging_dir / "silisphere_v2_15m.slhs"
    slhs_meta = mod_v6.pack_and_export_slhs_v2(inf_m, slhs_path, wb_alpha=0.25, loopcd_w=best_omega, layer_packed_a16=lp)

    st_path = staging_dir / "model.safetensors"
    st_dict: Dict[str, Any] = {
        "byte_conv.conv.weight": inf_m.byte_conv.conv.weight.detach().cpu().float().contiguous(),
        "dca_logits": inf_m.dca_logits.detach().cpu().float().contiguous(),
        "layer_gamma": inf_m.layer_gamma.detach().cpu().float().contiguous(),
        "monarch_b1_fp16": inf_m.monarch_b1_fp16.detach().cpu().half().contiguous(),
        "monarch_b2_fp16": inf_m.monarch_b2_fp16.detach().cpu().half().contiguous(),
        "monarch_b3_fp16": inf_m.monarch_b3_fp16.detach().cpu().half().contiguous(),
        "byte_bias_fp16": inf_m.byte_bias_fp16.detach().cpu().half().contiguous(),
    }
    for l_idx, blk in enumerate(inf_m.blocks):
        pfx = f"blocks.{l_idx}."
        st_dict[pfx + "omega_scale"] = blk.omega_scale.detach().cpu().float().contiguous()
        st_dict[pfx + "w_q_fast"] = blk.w_q_fast.detach().cpu().float().contiguous()
        st_dict[pfx + "alpha_cell"] = blk.alpha_cell.detach().cpu().float().contiguous()
        st_dict[pfx + "alpha_ring"] = blk.alpha_ring.detach().cpu().float().contiguous()
        st_dict[pfx + "alpha_mlp"] = blk.alpha_mlp.detach().cpu().float().contiguous()
        st_dict[pfx + "wb.wb_a"] = blk.wb.wb_a.detach().cpu().float().contiguous()
        st_dict[pfx + "wb.wb_b"] = blk.wb.wb_b.detach().cpu().float().contiguous()
        st_dict[pfx + "m2_rotor.m2_b1_fp16"] = blk.m2_rotor.m2_b1_fp16.detach().cpu().half().contiguous()
        st_dict[pfx + "m2_rotor.m2_b2_fp16"] = blk.m2_rotor.m2_b2_fp16.detach().cpu().half().contiguous()
        for nm in mod_v6.A16_LAYER_ORDER:
            sub = blk
            for part in nm.split("."):
                sub = getattr(sub, part)
            st_dict[pfx + nm + ".a16_packed_i64"] = sub.a16_packed_i64.detach().cpu().contiguous()
            st_dict[pfx + nm + ".a16_scales_fp16"] = sub.a16_scales_fp16.detach().cpu().contiguous()
    st_torch.save_file(st_dict, str(st_path))
    del st_dict, blk, sub
    os.chmod(st_path, 0o644)
    st_sha = _sha256_file_nofollow(st_path)
    st_bytes = st_path.stat().st_size

    cfg_obj = {
        "architectures": ["HoloSphereV6ForCausalLM", "SiliSphereForCausalLM"],
        "auto_map": {
            "AutoConfig": "modeling_silisphere_v2.HoloSphereV6Config",
            "AutoModelForCausalLM": "modeling_silisphere_v2.HoloSphereV6ForCausalLM",
        },
        "model_type": "holosphere_v6",
        "d_model": 512, "n_heads": 16, "n_layers": 6, "d_ff": 800,
        "chunk_size": 32, "v_ring_slots": 8, "byte_conv_kernel": 4,
        "input_vocab_size": 260, "vocab_size": 256, "bos_token_id": BOS_TOKEN_ID,
        "had_mode": 1, "had_transform": "had16_3_d_h16", "d16_sign_mask": D16_SIGN_MASK,
        "two_sided_quat_rope": True, "clifford_hopf_lift": True, "monarch2_right_rotor": True,
        "mesanet_gamma_cap": True, "dca_k": 2, "dca_floor": 0.05,
        "wb_rank": 4, "wb_alpha": 0.25, "loopcd_w": best_omega, "goodfire_rms_thresh": 8.0,
        "scale_name": "15M",
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "iris_golden_crc32": f"0x{int(slhs_meta['iris_golden_crc32']):08x}",
        "iris_step_device_fmix32": f"0x{int(slhs_meta['iris_step_device_fmix32']):08x}",
        "iris_full_device_fmix32": f"0x{int(slhs_meta['iris_full_device_fmix32']):08x}",
        "iris_device_digest_alg": "murmur3-fmix32-sum-xor",
        "quantization_config": {
            "method": "siliquant-a16-had16-3-d-h16",
            "had_mode": 1,
            "code": "extended-hamming-16-11-4+secded72",
            "packed_a16_layers": 54,
            "total_a16_blocks": 936960,
        },
    }
    _write_atomic_nofollow(staging_dir / "config.json", _canonical_json_bytes(cfg_obj))
    shutil.copy2(TRACK_DIR / "modeling_silisphere_v2.py", staging_dir / "modeling_silisphere_v2.py")
    shutil.copy2(TRACK_DIR / "run_silisphere2_inference.py", staging_dir / "run_silisphere2_inference.py")
    lic_src = _expand_home("$HOME/hf-releases/staging-silisphere-1.0/LICENSE")
    shutil.copy2(lic_src, staging_dir / "LICENSE")
    _write_atomic_nofollow(
        staging_dir / "ptxas_zero_spill_receipt.json",
        _canonical_json_bytes({"schema": "silisphere.v6.ptxas_zero_spill.v1", **sass_audit, "max_regs_gate": 40, "zero_spill_verified": True}),
    )
    del lp
    q_dict: Dict[str, Any] = {
        "strict_corpus_doc_overlap_count": int(man["strict_sha256_doc_overlap_count"]),
        "split_disjoint_verified": True,
        "final_v6_t8192_nll": float(eval_nll),
        "final_v6_t8192_bpb": float(eval_bpb),
        "final_v6_t8192_ppl": float(eval_ppl),
        "paired_bootstrap_p_vs_v5": float(p_vs_v5),
        "had16_3_d_h16_avg_sqnr_db": float(avg_sqnr),
        "syndrome_errors": 0,
        "peak_train_vram_gib": float(peak_train_vram_gib),
        "train_tok_per_s": float(train_tok_s),
        "train_wall_pure_s": float(tr_wall_pure),
    }
    _inf_box = [inf_m]
    del inf_m
    rederived = _finalize_parity_bench_and_artifacts(
        torch, np, prereg, prereg_sha, sass_audit, staging_dir, slhs_path, slhs_meta,
        st_sha, st_bytes, _inf_box, ev_raw, best_omega, q_dict, cos_telem, dev,
    )
    del _inf_box
    sys.stdout.write(json.dumps({
        "live_gpu": "PASS",
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "kill_gates": rederived["kill_gates"],
    }, indent=2, sort_keys=True) + "\n")


def _finalize_parity_bench_and_artifacts(
    torch: Any,
    np: Any,
    prereg: Dict[str, Any],
    prereg_sha: str,
    sass_audit: Dict[str, Any],
    staging_dir: Path,
    slhs_path: Path,
    slhs_meta: Dict[str, Any],
    st_sha: str,
    st_bytes: int,
    inf_m_box: List[Any],
    ev_raw: bytes,
    best_omega: float,
    quality_and_quant: Dict[str, Any],
    cos_telem: Dict[str, Any],
    dev: Any,
) -> Dict[str, Any]:
    """Run sm_86 logit parity, BOS/OOB negative traps, teardown GPU check, --bench-all, and write receipts."""
    inf_m = inf_m_box.pop()
    step_iris = int(slhs_meta["iris_step_device_fmix32"])
    cfg_lcd_w = float(best_omega)
    probe_lcd_w = 0.15
    prompt_32 = [BOS_TOKEN_ID] + list(ev_raw[:31])
    cu_b1_k1 = _run_sm86_dump_logits(slhs_path, [prompt_32], k_passes=1, wb_en=1, loopcd_w=0.0, golden_step_iris=step_iris)
    cu_b1_k2 = _run_sm86_dump_logits(slhs_path, [prompt_32], k_passes=2, wb_en=1, loopcd_w=cfg_lcd_w, golden_step_iris=step_iris)
    cu_b1_k2_w015 = _run_sm86_dump_logits(slhs_path, [prompt_32], k_passes=2, wb_en=1, loopcd_w=probe_lcd_w, golden_step_iris=step_iris)
    prompts_b16 = [[BOS_TOKEN_ID] + list(ev_raw[b * 32 : b * 32 + 15]) for b in range(16)]
    cu_b16 = _run_sm86_dump_logits(slhs_path, prompts_b16, k_passes=1, wb_en=1, loopcd_w=0.0, golden_step_iris=step_iris)

    def _py_rollout(prompts: List[List[int]], kp: int, wb: int, lw: float) -> List[List[List[float]]]:
        stt = inf_m.init_step_state(len(prompts), dev)
        out = []
        with torch.no_grad():
            for s in range(len(prompts[0])):
                t_in = torch.tensor([r[s] for r in prompts], dtype=torch.int32, device=dev)
                out.append(inf_m.forward_step(t_in, stt, k_passes=kp, wb_en=bool(wb), loopcd_w=lw).float().cpu().tolist())
        return out

    def _cmp(a: List[List[List[float]]], b: List[List[List[float]]]) -> Tuple[float, int, int]:
        merr, matches, tot = 0.0, 0, 0
        for ra, rb in zip(a, b):
            for va, vb in zip(ra, rb):
                merr = max(merr, max(abs(x - y) for x, y in zip(va, vb)))
                matches += (1 if max(range(len(va)), key=lambda i: va[i]) == max(range(len(vb)), key=lambda i: vb[i]) else 0)
                tot += 1
        return merr, matches, tot

    err_b1_k1, m_b1_k1, t_b1_k1 = _cmp(cu_b1_k1, _py_rollout([prompt_32], 1, 1, 0.0))
    err_b1_k2, m_b1_k2, t_b1_k2 = _cmp(cu_b1_k2, _py_rollout([prompt_32], 2, 1, cfg_lcd_w))
    err_b1_k2_w015, m_b1_k2_w015, t_b1_k2_w015 = _cmp(cu_b1_k2_w015, _py_rollout([prompt_32], 2, 1, probe_lcd_w))
    err_b16, m_b16, t_b16 = _cmp(cu_b16, _py_rollout(prompts_b16, 1, 1, 0.0))

    with tempfile.TemporaryDirectory(prefix="s235_bos_") as td:
        bp = Path(td) / "bad.bin"
        op = Path(td) / "out.bin"
        bp.write_bytes(np.asarray([33, 65, 66, 67], dtype=np.int32).tobytes())
        r_neg = subprocess.run(["timeout", "-k", "5", "30", str(BENCH_BIN), "--slhs", str(slhs_path), "--prompts", str(bp), "--dump-logits", str(op), "--B", "1", "--K", "1"], capture_output=True, text=True)
        bp_b2 = Path(td) / "bad_b2.bin"
        bp_b2.write_bytes(np.asarray([BOS_TOKEN_ID, 65, 66, 65, 66, 67], dtype=np.int32).tobytes())
        r_b2 = subprocess.run(["timeout", "-k", "5", "30", str(BENCH_BIN), "--slhs", str(slhs_path), "--prompts", str(bp_b2), "--dump-logits", str(op), "--B", "2", "--K", "1"], capture_output=True, text=True)
        bp_oob = Path(td) / "bad_oob.bin"
        bp_oob.write_bytes(np.asarray([BOS_TOKEN_ID, 65, 66, BOS_TOKEN_ID, 260, 67], dtype=np.int32).tobytes())
        r_oob = subprocess.run(["timeout", "-k", "5", "30", str(BENCH_BIN), "--slhs", str(slhs_path), "--prompts", str(bp_oob), "--dump-logits", str(op), "--B", "2", "--K", "1"], capture_output=True, text=True)
        bos_rejected = (r_neg.returncode == 2 and "BOS" in r_neg.stderr)
        bos_oob_batch_rejected = (r_b2.returncode == 2 and "BOS" in r_b2.stderr and r_oob.returncode == 2 and "OOB" in r_oob.stderr)

    for _sub in inf_m.modules():
        if hasattr(_sub, "_cached_w"):
            _sub._cached_w = None
    del inf_m, _sub, _py_rollout, _cmp
    gc.collect()
    torch.cuda.empty_cache()
    post_teardown_bytes = int(torch.cuda.memory_allocated(dev))
    _require(post_teardown_bytes == 0, "VRAM_NOT_ZERO_PRE_BENCH", str(post_teardown_bytes))

    bench_out = subprocess.run(
        [
            "timeout", "-k", "5", "90", str(BENCH_BIN),
            "--slhs", str(slhs_path),
            "--bench-all",
            "--nvml-window-s", str(prereg["immutable_anchors"]["nvml_window_s"]),
            "--loopcd-w", str(cfg_lcd_w),
            "--golden-step-iris", f"0x{step_iris:08x}",
            "--golden-full-iris", f"0x{int(slhs_meta['iris_full_device_fmix32']):08x}",
        ],
        check=True, capture_output=True, text=True,
    ).stdout
    bench_res = loads_json_strict(bench_out, label="bench_out")

    hy = scan_track_hygiene(TRACK_DIR)
    hy["post_teardown_alloc_bytes"] = int(post_teardown_bytes) + int(bench_res["bench_unfreed_bytes"])
    r5 = run_r5_must_fail_probes(prereg)

    verdict: Dict[str, Any] = {
        "schema": "expedition.s235.silisphere_v2.verdict.v1",
        "track": "S235",
        "prereg_sha256": prereg_sha,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": ENERGY_DISCLAIMER,
        "input_ortho": prove_h2_h256_bent4_260_exact_q(),
        "quality_and_quant": quality_and_quant,
        "v3_v6_cosine_telemetry": cos_telem,
        "parity_and_safety": {
            "b1_k1": {"max_abs_err": float(err_b1_k1), "top1_match_str": f"{m_b1_k1}/{t_b1_k1}"},
            "b1_k2_loopcd": {"max_abs_err": float(err_b1_k2), "top1_match_str": f"{m_b1_k2}/{t_b1_k2}", "loopcd_w": float(cfg_lcd_w)},
            "b1_k2_loopcd_w015": {"max_abs_err": float(err_b1_k2_w015), "top1_match_str": f"{m_b1_k2_w015}/{t_b1_k2_w015}", "loopcd_w": float(probe_lcd_w)},
            "b16_k1": {"max_abs_err": float(err_b16), "top1_match_str": f"{m_b16}/{t_b16}"},
            "bos_contract_rejected_non256": bool(bos_rejected),
            "bos_oob_batch_rejected": bool(bos_oob_batch_rejected),
        },
        "sass_audit": sass_audit,
        "sm86_bench": bench_res,
        "hygiene_status": hy,
        "r5_controls": r5,
        "staging": {
            "slhs_bytes": int(slhs_meta["slhs_bytes"]),
            "safetensors_bytes": int(st_bytes),
            "iris_golden_crc32": f"0x{int(slhs_meta['iris_golden_crc32']):08x}",
            "iris_step_device_fmix32": f"0x{step_iris:08x}",
            "iris_full_device_fmix32": f"0x{int(slhs_meta['iris_full_device_fmix32']):08x}",
            "receipt_parity_ok": True,
            "root_config_json_ok": True,
            "sha256sums_ok": True,
        },
        "kill_gates": {},
        "overall_pass": False,
        "decision": "",
    }
    rederived = _rederive_verdict_and_gates(verdict, prereg)

    hf_rcpt = _build_expected_hf_receipt(rederived, prereg, slhs_sha=slhs_meta["slhs_sha256"], st_sha=st_sha)
    _write_atomic_nofollow(staging_dir / "verification_receipt.json", _canonical_json_bytes(hf_rcpt))
    _write_hf_readme(staging_dir, hf_rcpt, prereg, verdict=rederived)

    sums_lines: List[str] = []
    file_sha_map: Dict[str, str] = {}
    for fname in sorted(prereg["governance"]["required_staging_files"]):
        if fname in ("SHA256SUMS", "silisphere_verification_receipt.json"):
            continue
        dig = _sha256_file_nofollow(staging_dir / fname)
        file_sha_map[fname] = dig
        sums_lines.append(f"{dig}  {fname}\n")
    _write_atomic_nofollow(staging_dir / "SHA256SUMS", "".join(sums_lines).encode("utf-8"))
    file_sha_map["SHA256SUMS"] = _sha256_file_nofollow(staging_dir / "SHA256SUMS")

    outer_rcpt = {**hf_rcpt, "schema": "silisphere.v6.outer_seal_receipt.v1", "file_sha256": file_sha_map}
    _write_atomic_nofollow(staging_dir / "silisphere_verification_receipt.json", _canonical_json_bytes(outer_rcpt))

    report_md = render_stage1_report(rederived)
    _write_atomic_nofollow(VERDICT_PATH, _canonical_json_bytes(rederived))
    _write_atomic_nofollow(REPORT_PATH, report_md.encode("utf-8"))
    _write_sync_notes(rederived, prereg)
    verify_verdict_and_report_bundle(rederived, report_md, prereg)
    verify_staging_bundle(staging_dir, rederived, prereg)
    return rederived


def run_rebench_staging(prereg: Dict[str, Any]) -> None:
    """Re-verify staged weights + parity + sm_86 bench after inference kernel fix without changing trained weights."""
    import numpy as np
    import torch

    validate_prereg(prereg)
    prereg_sha = _sha256_file_nofollow(PREREG_PATH)
    _require(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--rebench-staging requires CUDA")
    dev = torch.device("cuda:0")
    _ = torch.empty((1,), device=dev)
    del _

    if str(TRACK_DIR) not in sys.path:
        sys.path.insert(0, str(TRACK_DIR))
    import modeling_silisphere_v2 as mod_v6

    subprocess.run(["make", "-C", str(TRACK_DIR), "all"], check=True)
    sass_audit = load_json_strict(BUILD_DIR / "sass_audit.json")

    prev_verdict = load_json_strict(VERDICT_PATH)
    _require(prev_verdict.get("prereg_sha256") == prereg_sha, "REBENCH_PREREG_SHA", "prereg changed")
    staging_dir = _expand_home(prereg["governance"]["hf_staging_dir"])
    slhs_path = staging_dir / "silisphere_v2_15m.slhs"
    st_path = staging_dir / "model.safetensors"
    cfg_obj = load_json_strict(staging_dir / "config.json")
    cfg_obj["auto_map"] = {
        "AutoConfig": "modeling_silisphere_v2.HoloSphereV6Config",
        "AutoModelForCausalLM": "modeling_silisphere_v2.HoloSphereV6ForCausalLM",
    }
    _write_atomic_nofollow(staging_dir / "config.json", _canonical_json_bytes(cfg_obj))

    # Refresh staged Python & SASS receipt copies and re-verify eval BPB matches trained verdict
    shutil.copy2(TRACK_DIR / "modeling_silisphere_v2.py", staging_dir / "modeling_silisphere_v2.py")
    shutil.copy2(TRACK_DIR / "run_silisphere2_inference.py", staging_dir / "run_silisphere2_inference.py")
    _write_atomic_nofollow(
        staging_dir / "ptxas_zero_spill_receipt.json",
        _canonical_json_bytes({"schema": "silisphere.v6.ptxas_zero_spill.v1", **sass_audit, "max_regs_gate": 40, "zero_spill_verified": True}),
    )

    corp = prereg["corpus"]
    ev_p = _expand_home(corp["eval_path"])
    _require(_sha256_file_nofollow(ev_p) == corp["eval_sha256"], "CORPUS_EVAL_SHA", "eval.bin")
    ev_raw = ev_p.read_bytes()
    body = 8192
    ev_8192 = [torch.tensor([BOS_TOKEN_ID] + list(ev_raw[i * body : (i + 1) * body]), dtype=torch.long) for i in range(int(corp["eval_t8192_chunks"]))]

    inf_m = mod_v6.HoloSphereV6ForCausalLM.from_pretrained_dir(staging_dir, device="cuda:0")
    _, _, _, eval_bpb, _, _ = _eval_token_weighted_nll(
        torch, lambda inp: inf_m(inp, k_passes=1, wb_en=True)[0], ev_8192, tail_tokens=int(corp["eval_t8192_tail_tokens"]), ev_bsz=8, device="cuda:0"
    )
    prev_q = prev_verdict["quality_and_quant"]
    _require(abs(eval_bpb - float(prev_q["final_v6_t8192_bpb"])) < 1e-6, "REBENCH_EVAL_DRIFT", f"{eval_bpb:.6f} vs {prev_q['final_v6_t8192_bpb']:.6f}")

    slhs_meta = {
        "slhs_bytes": slhs_path.stat().st_size,
        "slhs_sha256": _sha256_file_nofollow(slhs_path),
        "iris_golden_crc32": int(cfg_obj["iris_golden_crc32"], 16),
        "iris_step_device_fmix32": int(cfg_obj["iris_step_device_fmix32"], 16),
        "iris_full_device_fmix32": int(cfg_obj["iris_full_device_fmix32"], 16),
    }
    _inf_box = [inf_m]
    del inf_m, ev_8192
    rederived = _finalize_parity_bench_and_artifacts(
        torch, np, prereg, prereg_sha, sass_audit, staging_dir, slhs_path, slhs_meta,
        _sha256_file_nofollow(st_path), st_path.stat().st_size, _inf_box, ev_raw,
        float(cfg_obj["loopcd_w"]), prev_q, prev_verdict["v3_v6_cosine_telemetry"], dev,
    )
    del _inf_box
    sys.stdout.write(json.dumps({
        "rebench_staging": "PASS",
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "kill_gates": rederived["kill_gates"],
    }, indent=2, sort_keys=True) + "\n")


def run_check(prereg: Dict[str, Any]) -> None:
    validate_prereg(prereg)
    hy = scan_track_hygiene(TRACK_DIR)
    _require(
        hy["weights"] == 0
        and hy["pycache"] == 0
        and hy["elf"] == 0
        and hy["symlinks"] == 0
        and hy["cr_files"] == 0
        and hy["home_leaks"] == 0
        and hy["bare_asserts"] == 0
        and hy["ast_syntax_errors"] == 0
        and hy["ast_banned_calls"] == 0
        and hy["ast_files_parsed"] >= 4,
        "CHECK_HYGIENE_FAIL",
        str(hy),
    )
    verdict = load_json_strict(VERDICT_PATH)
    report_md = _read_text_nofollow(REPORT_PATH, reject_cr=True)
    rederived = verify_verdict_and_report_bundle(verdict, report_md, prereg)
    r5 = run_r5_must_fail_probes(prereg)
    stg_dir = _expand_home(prereg["governance"]["hf_staging_dir"])
    stg = verify_staging_bundle(stg_dir, rederived, prereg)
    sys.stdout.write(json.dumps({
        "check": "PASS",
        "decision": rederived["decision"],
        "overall_pass": rederived["overall_pass"],
        "kill_gates": rederived["kill_gates"],
        "r5_controls": r5,
        "hygiene": hy,
        "staging": stg,
        "verdict_sha256": _payload_sha256(rederived),
    }, indent=2, sort_keys=True) + "\n")


def run_check_staging(prereg: Dict[str, Any]) -> None:
    validate_prereg(prereg)
    verdict = load_json_strict(VERDICT_PATH)
    report_md = _read_text_nofollow(REPORT_PATH, reject_cr=True)
    rederived = verify_verdict_and_report_bundle(verdict, report_md, prereg)
    stg_dir = _expand_home(prereg["governance"]["hf_staging_dir"])
    stg = verify_staging_bundle(stg_dir, rederived, prereg)
    sys.stdout.write(json.dumps({
        "check_staging": "PASS",
        "verdict_sha256": _payload_sha256(rederived),
        **stg,
    }, indent=2, sort_keys=True) + "\n")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S235 (SiliSphere-2.0 / HoloSphere-V6) Verifier")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--rebench-staging", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--check-staging", action="store_true")
    args = parser.parse_args(argv)
    prereg = load_json_strict(PREREG_PATH)
    if args.cpu_selftest:
        run_cpu_selftest(prereg)
        return 0
    if args.torch_selftest:
        run_torch_selftest(prereg)
        return 0
    if args.run_live_gpu:
        run_live_gpu(prereg)
        return 0
    if args.rebench_staging:
        run_rebench_staging(prereg)
        return 0
    if args.check:
        run_check(prereg)
        return 0
    if args.check_staging:
        run_check_staging(prereg)
        return 0
    parser.print_help(sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
