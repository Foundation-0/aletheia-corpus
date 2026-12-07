#!/usr/bin/env python3
"""Zero-shared-code exact-Q oracle for Moissanite-Labs Convergence C3 + C5 Bridge.

Pure Python 3 standard library (`int`, `fractions.Fraction`, `math.gcd`, `math.isqrt`).
Zero `float` literals or float arithmetic anywhere on trust paths, zero bare `assert`s,
zero host path literals, LF-only UTF-8, deterministic across `-I -B`, `-I -O -B`,
and `-I -B -W error`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any

MAX_INT_BITS = 3321
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LEAN_THEOREM_COUNT = 280
EXPECTED_HOLOEMIT_OPCODES = (
    "constU32",
    "mov",
    "and32",
    "or32",
    "xor32",
    "shlImm",
    "shrImm",
    "shlReg",
    "lop3",
    "popc",
    "cmpEq",
    "selp",
)
HAD163_ROW_NEG_MASKS = (
    0x0000,
    0xAAAA,
    0xCCCC,
    0x6666,
    0xF0F0,
    0x5A5A,
    0x3C3C,
    0x9696,
    0xFF00,
    0x17E8,
    0x8B74,
    0x639C,
    0x2DD2,
    0xC53A,
    0x59A6,
    0xB14E,
)
RM14_MASKS = (
    0x0000,
    0xAAAA,
    0xCCCC,
    0x6666,
    0xF0F0,
    0x5A5A,
    0x3C3C,
    0x9696,
    0xFF00,
    0x55AA,
    0x33CC,
    0x9966,
    0x0FF0,
    0xA55A,
    0xC33C,
    0x6996,
    0xFFFF,
    0x5555,
    0x3333,
    0x9999,
    0x0F0F,
    0xA5A5,
    0xC3C3,
    0x6969,
    0x00FF,
    0xAA55,
    0xCC33,
    0x6699,
    0xF00F,
    0x5AA5,
    0x3CC3,
    0x9669,
)
FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom ",
    "unsafe ",
    "opaque ",
    "native_decide",
    "set_option",
    "import Mathlib",
    "import Std",
    "import Lean",
)
LEAN_SOURCE_FILES = (
    "MLabsC3C5Bridge.lean",
    "MLabsC3C5Bridge/ZeroAxiomRing.lean",
    "MLabsC3C5Bridge/C5MantissaCliffs.lean",
    "MLabsC3C5Bridge/C3ObstructionGame.lean",
    "VerifyAxioms.lean",
)
# Static Section 3.3 parity audit summary synced to MLABS_C3_C5_PARITY_REPORT.md.
VERIFIED_PARITY_GAPS = (
    ("3.3.1", "Lean toolchain drift & axiom profiles", "CONFIRMED_NUANCED"),
    ("3.3.2", "0 sorry != 0 axioms in fractal-neural-synthesis", "CONFIRMED_BUG"),
    ("3.3.3", "Ideal Lean semantics vs quantized/Triton/CUDA runtime", "CONFIRMED_GAP"),
    ("3.3.4", "Hardware provenance mismatch on wc-showcase Track 1", "FALSIFIED_FALSE_ALARM"),
    ("3.3.5", "Weft invariant drift (<=85 vs <85, M7/M12)", "CONFIRMED_BUG"),
    ("3.3.6", "SiliGemma model inventory drift", "PARTIAL_DISCLOSED_ERRATA"),
    ("3.3.7", "Inkling arch pin claimed against silqing .slqi", "FALSIFIED_ON_SILQING"),
    ("3.3.8", "Zone-B MAX_INT_BITS drift (2048 vs 3321 vs 3322)", "CONFIRMED_3WAY_DRIFT"),
    ("3.3.9", "CFRP checker 3.38 ksi vs 2.40 ksi limit", "CONFIRMED_DISCLOSED"),
    ("3.3.10", "Repeat-count statistics (2 vs 3 repeats & A/A floor)", "PARTIAL_NUANCED"),
)
_SCHUR_INDEFINITE_CODES = frozenset(
    ("C3_SCHUR_NEG_PIVOT", "C3_SCHUR_SINGULAR_NEG_A", "C3_SCHUR_COMPLEMENT_NEG")
)
_AXIOM_ZERO_LINE_RE = re.compile(r"^'MLabsC3C5Bridge\.([A-Za-z0-9_']+)' does not depend on any axioms$")


class BridgeError(ValueError):
    """Fail-closed semantic error carrying a stable machine code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise BridgeError(code, message)


def require_strict_int(val: Any, label: str, max_bits: int = MAX_INT_BITS) -> int:
    require_ok(type(val) is int, "TYPE_NOT_INT", f"{label} must be exact int")
    require_ok(val.bit_length() <= max_bits, "INT_BIT_LIMIT", f"{label} exceeds {max_bits} bits")
    return val


def require_exact_q(val: Any, label: str, max_bits: int = MAX_INT_BITS) -> Fraction:
    if type(val) is int:
        require_strict_int(val, label, max_bits=max_bits)
        return Fraction(val)
    require_ok(type(val) is Fraction, "TYPE_NOT_EXACT_Q", f"{label} must be exact int or Fraction")
    require_strict_int(val.numerator, f"{label}.num", max_bits=max_bits)
    require_strict_int(val.denominator, f"{label}.den", max_bits=max_bits)
    return val


def frac_str(q: Fraction) -> str:
    q_chk = require_exact_q(q, "frac_str")
    return f"{q_chk.numerator}/{q_chk.denominator}"


def frac_div(a: Any, b: Any) -> Fraction:
    qa = require_exact_q(a, "frac_div.a")
    qb = require_exact_q(b, "frac_div.b")
    require_ok(qb != 0, "ZERO_DIVISOR", "exact rational divisor cannot be zero")
    return qa * Fraction(qb.denominator, qb.numerator)


def _validate_exact_json_value(obj: Any, depth: int = 0) -> None:
    require_ok(depth <= 64, "JSON_DEPTH_LIMIT", "JSON nesting depth exceeds 64")
    t = type(obj)
    if obj is None or t is bool or t is str:
        return
    if t is int:
        require_strict_int(obj, "json_out_int", max_bits=MAX_INT_BITS)
        return
    require_ok(t is not float, "FLOAT_FORBIDDEN", "float value rejected by canonical encoder")
    if t is list:
        for item in obj:
            _validate_exact_json_value(item, depth + 1)
        return
    require_ok(t is dict, "JSON_UNSUPPORTED_TYPE", f"unsupported JSON type: {t.__name__}")
    for k, v in obj.items():
        require_ok(type(k) is str, "JSON_KEY_NOT_STR", "JSON object keys must be str")
        _validate_exact_json_value(v, depth + 1)


def canonical_json_bytes(obj: Any) -> bytes:
    _validate_exact_json_value(obj)
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"
    return text.encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def safe_read_bytes(path: Path) -> bytes:
    """Read regular file bytes with O_NOFOLLOW | O_CLOEXEC and S_ISREG check."""
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = -1
    try:
        fd = os.open(str(path), flags)
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "IO_NOT_REGULAR", f"{path.name} is not a regular file")
        chunks: list[bytes] = []
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            chunks.append(blk)
        return b"".join(chunks)
    except BridgeError:
        raise
    except OSError as exc:
        raise BridgeError("IO_READ_ERROR", str(exc)) from exc
    finally:
        if fd >= 0:
            os.close(fd)


def atomic_write_bytes(path: Path, data: bytes) -> None:
    """Atomically write bytes via O_CREAT|O_EXCL|O_NOFOLLOW temp sibling, fsync, and os.replace."""
    require_ok(not path.is_symlink(), "IO_SYMLINK_FORBIDDEN", f"refusing symlink target {path.name}")
    parent = path.parent
    tmp_name = f".{path.name}.tmp.{os.getpid()}"
    tmp_path = parent / tmp_name
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
    fd = -1
    try:
        fd = os.open(str(tmp_path), flags, 0o644)
        view = memoryview(data)
        total = 0
        while total < len(view):
            written = os.write(fd, view[total:])
            total += written
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(str(tmp_path), str(path))
    except OSError as exc:
        if fd >= 0:
            os.close(fd)
        try:
            os.unlink(str(tmp_path))
        except OSError:
            pass
        raise BridgeError("IO_WRITE_ERROR", str(exc)) from exc


def load_strict_json(raw_bytes: bytes) -> Any:
    require_ok(b"\r" not in raw_bytes, "CRLF_FORBIDDEN", "CR byte rejected in strict JSON")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise BridgeError("UTF8_INVALID", str(exc)) from exc

    def _no_dups(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, "DUP_JSON_KEY", f"duplicate key {k}")
            out[k] = v
        return out

    def _forbid_float(tok: str) -> Any:
        raise BridgeError("FLOAT_FORBIDDEN", f"float literal rejected: {tok}")

    def _forbid_const(tok: str) -> Any:
        raise BridgeError("NONFINITE_JSON", f"non-finite constant rejected: {tok}")

    def _checked_int(tok: str) -> int:
        digits = tok[1:] if tok.startswith("-") else tok
        require_ok(len(digits) <= 1000, "INT_DIGIT_LIMIT", "integer token too long")
        v = int(tok)
        return require_strict_int(v, "json_int", max_bits=MAX_INT_BITS)

    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_no_dups,
            parse_float=_forbid_float,
            parse_constant=_forbid_const,
            parse_int=_checked_int,
        )
    except BridgeError:
        raise
    except (json.JSONDecodeError, ValueError, RecursionError) as exc:
        raise BridgeError("JSON_DECODE_ERROR", str(exc)) from exc
    _validate_exact_json_value(parsed)
    return parsed


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b or not strict_json_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return bool(a == b)


# ---------------------------------------------------------------------------
# Convergence C5: Exact Finite-Mantissa Cliffs
# ---------------------------------------------------------------------------


def rne_binade_exact(p: int, v: int) -> int:
    """Exact single-binade IEEE-754 RNE quantization for v in [0, 2^(p+1))."""
    require_strict_int(p, "p", max_bits=16)
    require_strict_int(v, "v", max_bits=MAX_INT_BITS)
    require_ok(p >= 2, "C5_INVALID_PRECISION", "precision p must be >= 2")
    require_ok(v >= 0, "C5_NEGATIVE_VALUE", "value v must be >= 0")
    upper = 1 << (p + 1)
    require_ok(v < upper, "C5_VALUE_EXCEEDS_BINADE", f"v={v} exceeds single-binade cap 2^(p+1)={upper}")
    cap = 1 << p
    if v <= cap:
        return v
    if v % 2 == 0:
        return v
    lo = v - 1
    if (lo // 2) % 2 == 0:
        return lo
    return v + 1


def rne_div_grid(prod: int, ulp: int) -> int:
    """Exact IEEE-754 RNE quotient of prod / ulp (ties to even integer quotient)."""
    require_strict_int(prod, "prod", max_bits=MAX_INT_BITS)
    require_strict_int(ulp, "ulp", max_bits=MAX_INT_BITS)
    require_ok(prod >= 0 and ulp > 0, "C5_BAD_RNE_GRID", "prod must be >= 0 and ulp > 0")
    q = prod // ulp
    r = prod % ulp
    if 2 * r < ulp:
        return q
    if 2 * r > ulp:
        return q + 1
    return q if (q % 2 == 0) else q + 1


def sub_unity_mul_rne(f: int, h_units: int, g_units: int) -> int:
    """Exact IEEE-754 sub-unity RNE multiply (h / 2^(f+2)) * (g / 2^(f+2)) onto 1/2^(f+1) ULP grid."""
    require_strict_int(f, "f", max_bits=16)
    require_strict_int(h_units, "h_units", max_bits=64)
    require_strict_int(g_units, "g_units", max_bits=64)
    require_ok(f >= 1, "C5_INVALID_FRAC_BITS", "fraction bits f must be >= 1")
    unit = 1 << (f + 2)
    require_ok(0 <= h_units <= unit and 0 <= g_units <= unit, "C5_SUBUNITY_RANGE", "operands must lie in [0, 1]")
    return 2 * rne_div_grid(h_units * g_units, 1 << (f + 3))


def simulate_bf16_carry_scan(g_units: int, steps: int) -> dict[str, Any]:
    """Simulate genuine recursive BF16 (f=7) carry scan h_{t+1} = RNE_BF16(h_t * g_units / 512)."""
    require_strict_int(g_units, "g_units", max_bits=16)
    require_strict_int(steps, "steps", max_bits=16)
    require_ok(1 <= g_units <= 512 and steps >= 1, "C5_BAD_CARRY_PARAMS", "invalid BF16 carry parameters")
    h = 512
    for _ in range(steps):
        h = sub_unity_mul_rne(7, h, g_units)
    exact = Fraction(g_units, 512) ** steps
    sim_q = Fraction(h, 512)
    return {
        "g_units": g_units,
        "steps": steps,
        "final_units": h,
        "frozen_at_unity": bool(h == 512 and g_units < 512),
        "exact_lt_37_100": bool(exact < Fraction(37, 100)),
        "rel_err_gt_170pct": bool(abs(sim_q - exact) * 10 > 17 * exact),
    }


def check_bf16_carry_no_freeze(g_units: int, steps: int) -> dict[str, Any]:
    """Fail-closed gate rejecting BF16 carry-scan freeze at unity for g < 1."""
    res = simulate_bf16_carry_scan(g_units, steps)
    require_ok(
        not res["frozen_at_unity"],
        "C5_BF16_CARRY_FROZEN",
        f"BF16 carry scan froze at 512/512 for g={g_units}/512 over {steps} steps",
    )
    return res


def check_wmax_f64_exact(w_max: int, f16_max_units: int = 65504 * (1 << 24)) -> dict[str, Any]:
    """Check sharp IEEE-754 binary64 exact-decode wall for 128-weight f16 groups."""
    require_strict_int(w_max, "w_max", max_bits=32)
    require_strict_int(f16_max_units, "f16_max_units", max_bits=64)
    require_ok(w_max >= 1, "C5_INVALID_WMAX", "w_max must be >= 1")
    worst_units = 128 * w_max * f16_max_units
    cap_f64 = 1 << 53
    require_ok(
        worst_units <= cap_f64,
        "C5_WMAX_EXCEEDS_F64_CLIFF",
        f"w_max={w_max} exceeds 2^53 binary64 exactness cliff",
    )
    return {
        "w_max": w_max,
        "worst_units": worst_units,
        "cap_f64": cap_f64,
        "exact_in_f64": True,
    }


def check_bf16_scale256_assoc(a: int, b: int, c: int) -> None:
    """Reject non-associative BF16 scale-256 addition triple."""
    left = rne_binade_exact(8, rne_binade_exact(8, a + b) + c)
    right = rne_binade_exact(8, a + rne_binade_exact(8, b + c))
    require_ok(
        left == right,
        "C5_BF16_NON_ASSOCIATIVE",
        f"BF16 non-associativity: ({a}+{b})+{c}={left} != {a}+({b}+{c})={right}",
    )


def check_int8_mxu_fit(peak_abs: int) -> int:
    """Enforce symmetric INT8 [-127, 127] dynamic range without clipping."""
    require_strict_int(peak_abs, "peak_abs", max_bits=32)
    require_ok(peak_abs >= 0, "C5_NEGATIVE_PEAK", "peak_abs must be >= 0")
    require_ok(
        peak_abs <= 127,
        "C5_INT8_OVERFLOW",
        f"peak {peak_abs} overflows symmetric INT8 limit 127",
    )
    return peak_abs


def compute_int8_hadamard_peaks(
    v_h2: tuple[int, ...] = (38, 40, 2, 0, 0, 0, 0, 0),
    v_wht8: tuple[int, ...] = (20, 20, 20, 20, 20, 20, 18, 18),
    sphere_budget: int = 8 * 391,
) -> dict[str, Any]:
    """Derive INT8 MXU peaks directly from explicit Block-H2, WHT_8, and H_4 matrices."""
    h2 = ((1, 1), (1, -1))
    # Explicit 8x8 Block-H2 = I_4 (x) H_2
    block_h2 = [[0] * 8 for _ in range(8)]
    for blk in range(4):
        for r in range(2):
            for c in range(2):
                block_h2[2 * blk + r][2 * blk + c] = h2[r][c]
    # Explicit 4x4 H_4 = H_2 (x) H_2 and 8x8 WHT_8 = H_2 (x) H_4
    h4 = [
        [h2[r // 2][c // 2] * h2[r % 2][c % 2] for c in range(4)]
        for r in range(4)
    ]
    wht8 = [
        [h2[r // 4][c // 4] * h4[r % 4][c % 4] for c in range(8)]
        for r in range(8)
    ]
    norm_sq_h2 = sum(x * x for x in v_h2)
    norm_sq_wht8 = sum(x * x for x in v_wht8)
    require_ok(
        norm_sq_h2 <= sphere_budget and norm_sq_wht8 <= sphere_budget,
        "C5_EBG32_SPHERE_EXCEEDED",
        "witness exceeds EBG32:b136s8 sphere budget",
    )
    y_h2 = [sum(block_h2[r][c] * v_h2[c] for c in range(8)) for r in range(8)]
    y_wht8 = [sum(wht8[r][c] * v_wht8[c] for c in range(8)) for r in range(8)]
    peak_h2 = max(abs(val) for val in y_h2)
    peak_wht8 = max(abs(val) for val in y_wht8)
    # Exact worst-case over all 16 extreme vertices {-7, +7}^4 of H_4
    peak_h4 = 0
    for mask in range(16):
        vec4 = [7 if ((mask >> idx) & 1) else -7 for idx in range(4)]
        for r in range(4):
            val = abs(sum(h4[r][c] * vec4[c] for c in range(4)))
            if val > peak_h4:
                peak_h4 = val
    cs_h2_cap_below_80 = bool(2 * sphere_budget < 80 * 80)
    return {
        "sphere_budget_l2sq": sphere_budget,
        "block_h2_peak": peak_h2,
        "wht8_peak": peak_wht8,
        "block_h4_vnni_peak": peak_h4,
        "cs_block_h2_cap_below_80": cs_h2_cap_below_80,
    }


def _popcount(x: int) -> int:
    return x.bit_count()


def encode_secded16(msg11: int) -> int:
    """Exact [16, 11, 4] Extended Hamming encoder (bit 0 overall parity, 1/2/4/8 check bits)."""
    require_strict_int(msg11, "msg11", max_bits=16)
    require_ok(0 <= msg11 < 2048, "C5_INVALID_MSG11", "msg11 out of range [0, 2048)")
    data_pos = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
    word = 0
    for bit_idx, pos in enumerate(data_pos):
        if (msg11 >> bit_idx) & 1:
            word |= 1 << pos
    if _popcount(word & 0xAAAA) & 1:
        word |= 1 << 1
    if _popcount(word & 0xCCCC) & 1:
        word |= 1 << 2
    if _popcount(word & 0xF0F0) & 1:
        word |= 1 << 4
    if _popcount(word & 0xFF00) & 1:
        word |= 1 << 8
    if _popcount(word) & 1:
        word |= 1
    return word


def secded16_syndrome(word16: int) -> tuple[int, int]:
    """Return (syn4, overall_parity) for a 16-bit [16, 11, 4] codeword."""
    w = word16 & 0xFFFF
    syn = (
        (_popcount(w & 0xAAAA) & 1)
        | ((_popcount(w & 0xCCCC) & 1) << 1)
        | ((_popcount(w & 0xF0F0) & 1) << 2)
        | ((_popcount(w & 0xFF00) & 1) << 3)
    )
    return syn, _popcount(w) & 1


def secded16_heal(word16: int) -> tuple[int, str]:
    """Heal 1-bit SEC, flag 2-bit DED without miscorrection, or accept clean word."""
    syn, p_all = secded16_syndrome(word16)
    if syn == 0 and p_all == 0:
        return word16, "CLEAN"
    if p_all == 1:
        return word16 ^ (1 << syn), "SEC"
    return word16, "DED"


def folded_upper_parity_bit(nibbles16: tuple[int, ...]) -> int:
    """Exact folded upper-bit parity XOR_{j=0..15} (bit1 ^ bit2 ^ bit3)."""
    require_ok(len(nibbles16) == 16, "C5_BAD_NIBBLE_LEN", "expected 16 nibbles")
    acc = 0
    for nib in nibbles16:
        acc ^= ((nib >> 1) & 1) ^ ((nib >> 2) & 1) ^ ((nib >> 3) & 1)
    return acc


def check_upper_bit_coverage(use_folded_parity: bool) -> dict[str, Any]:
    """Verify 48/48 single upper-bit fault detection (folded parity vs LSB-only blindness)."""
    base_nibs = tuple((j * 5 + 3) & 0xF for j in range(16))
    base_lsb_word = sum(((base_nibs[j] & 1) << j) for j in range(16))
    base_fold = folded_upper_parity_bit(base_nibs)
    lsb_caught = 0
    folded_caught = 0
    per_epoch = [0, 0, 0, 0]
    union_caught = 0
    for j in range(16):
        for bit in (1, 2, 3):
            mut = list(base_nibs)
            mut[j] ^= 1 << bit
            mut_t = tuple(mut)
            mut_lsb_word = sum(((mut_t[i] & 1) << i) for i in range(16))
            if mut_lsb_word != base_lsb_word:
                lsb_caught += 1
            if folded_upper_parity_bit(mut_t) != base_fold:
                folded_caught += 1
            caught_any_epoch = False
            for ep in range(4):
                plane = ep & 3
                if ((mut_t[j] >> plane) & 1) != ((base_nibs[j] >> plane) & 1):
                    per_epoch[ep] += 1
                    caught_any_epoch = True
            if caught_any_epoch:
                union_caught += 1
    detected = folded_caught if use_folded_parity else lsb_caught
    require_ok(
        detected == 48,
        "C5_UPPER_PARITY_BLIND",
        f"selected parity detector caught only {detected}/48 upper-bit faults",
    )
    return {
        "lsb_caught": lsb_caught,
        "folded_caught": folded_caught,
        "per_epoch_bitplane_partition": per_epoch,
        "four_epoch_union": union_caught,
    }


def build_u64_int() -> list[list[int]]:
    """Build exact integer unnormalized 8*U_64 = H_4 (x) Had.16.3 in {-1, +1}^{64 x 64}."""
    h4 = (
        (1, 1, 1, 1),
        (1, -1, 1, -1),
        (1, 1, -1, -1),
        (1, -1, -1, 1),
    )
    had163 = [
        [-1 if ((HAD163_ROW_NEG_MASKS[r] >> c) & 1) else 1 for c in range(16)]
        for r in range(16)
    ]
    mat: list[list[int]] = []
    for r4 in range(4):
        for r16 in range(16):
            row: list[int] = []
            for c4 in range(4):
                s = h4[r4][c4]
                for c16 in range(16):
                    row.append(s * had163[r16][c16])
            mat.append(row)
    return mat


def check_u64_inverse(use_transpose: bool) -> dict[str, int]:
    """Verify U_64 @ U_64^T == I_64 (exact 64*I_64) vs R5 failure on U_64 @ U_64."""
    u = build_u64_int()
    n = 64
    max_err = 0
    for i in range(n):
        row_i = u[i]
        for j in range(n):
            if use_transpose:
                row_j = u[j]
                dot = sum(row_i[k] * row_j[k] for k in range(n))
            else:
                dot = sum(row_i[k] * u[k][j] for k in range(n))
            target = 64 if i == j else 0
            err = abs(dot - target)
            if err > max_err:
                max_err = err
    require_ok(
        max_err == 0,
        "C5_U64_NON_INVOLUTIVE",
        f"U_64 inverse residual max_err={max_err} (must use U_64^T, not U_64)",
    )
    return {"max_err": max_err, "scale_sq": 64}


def check_bw16_membership(vec16: tuple[int, ...]) -> dict[str, Any]:
    """Exact membership gate for BW_16^int = 2*D_16 + RM(1,4)."""
    require_ok(len(vec16) == 16, "C5_BW16_BAD_DIM", "BW_16^int requires length 16")
    rm_set = set(RM14_MASKS)
    mask = 0
    z_sum = 0
    for j, v in enumerate(vec16):
        require_strict_int(v, f"vec16[{j}]", max_bits=64)
        bit = v & 1
        mask |= bit << j
        z_sum += (v - bit) >> 1
    require_ok(mask in rm_set, "C5_BW16_RM14_FAIL", f"coset mask {mask:#x} not in RM(1,4)")
    require_ok(
        (z_sum & 1) == 0,
        "C5_BW16_D16_PARITY_FAIL",
        f"D_16 parity bit odd (sum(z)={z_sum}); point lies in Lambda_A \\ BW_16^int",
    )
    return {"in_bw16_int": True, "rm14_mask": mask, "d16_sum": z_sum}


def verify_c5_mantissa_cliffs() -> dict[str, Any]:
    """Run all Convergence C5 exact-Q verifications."""
    # 1. Parametrized cliff sweep across p in {4, 7, 8, 11, 24, 53}
    cliff_sweep: dict[str, Any] = {}
    sweep_all_ok = True
    for p in (4, 7, 8, 11, 24, 53):
        cap = 1 << p
        exact_prefix = all(rne_binade_exact(p, cap - k) == cap - k for k in range(5))
        drop_at_plus1 = rne_binade_exact(p, cap + 1)
        left_assoc = rne_binade_exact(p, rne_binade_exact(p, cap + 1) + 1)
        right_assoc = rne_binade_exact(p, cap + 2)
        if not (exact_prefix and drop_at_plus1 == cap and left_assoc == cap and right_assoc == cap + 2):
            sweep_all_ok = False
        cliff_sweep[f"p{p}"] = {
            "capacity": str(cap),
            "drop_at_plus1": str(drop_at_plus1),
            "nonassoc_gap": right_assoc - left_assoc,
        }

    # 2. W_max = 64 exact vs W_max = 65 1-ULP drop at 2^53 (within 128 * 65 budget)
    w64 = check_wmax_f64_exact(64)
    w65_max = 128 * 65 * 65504 * (1 << 24)
    v65 = 127 * 65 * 65504 * (1 << 24) + 1
    v65_rne = rne_binade_exact(53, v65)
    w65_drop_ok = bool((1 << 53) < v65 <= w65_max < (1 << 54) and v65_rne == v65 - 1)

    # 3. BF16 scale-256 non-associativity
    bf16_left = rne_binade_exact(8, rne_binade_exact(8, 256 + 1) + 1)
    bf16_right = rne_binade_exact(8, 256 + rne_binade_exact(8, 1 + 1))

    # 4. Genuine BF16 carry-scan simulation (511/512 freeze, 509->508 tie-to-even, 510 decay) vs FP32 g representability
    bf16_sim_511 = simulate_bf16_carry_scan(511, 512)
    bf16_tie_509 = sub_unity_mul_rne(7, 512, 509)
    bf16_decay_510 = check_bf16_carry_no_freeze(510, 2)
    fp32_g_rep = bool(
        511 * (1 << 15) <= (1 << 24)
        and 512 * (1 << 15) == (1 << 24)
        and (1 << 24) < (511 ** 3)
    )

    # 5. INT8 MXU fit vs overflow derived explicitly from Block-H2, WHT_8, and H_4
    int8_peaks = compute_int8_hadamard_peaks()
    check_int8_mxu_fit(int8_peaks["block_h2_peak"])
    check_int8_mxu_fit(int8_peaks["block_h4_vnni_peak"])

    # 6. [16, 11, 4] SECDED exhaustive over ALL 2048 codewords (2048 clean, 32768 SEC, 245760 DED)
    clean_ok = 0
    sec_total_ok = 0
    ded_total_ok = 0
    for msg in range(2048):
        cw = encode_secded16(msg)
        healed, tag = secded16_heal(cw)
        if tag == "CLEAN" and healed == cw:
            clean_ok += 1
        for i in range(16):
            h1, t1 = secded16_heal(cw ^ (1 << i))
            if t1 == "SEC" and h1 == cw:
                sec_total_ok += 1
        for i in range(16):
            w_i = cw ^ (1 << i)
            for j in range(i + 1, 16):
                w_ij = w_i ^ (1 << j)
                h2, t2 = secded16_heal(w_ij)
                if t2 == "DED" and h2 == w_ij:
                    ded_total_ok += 1
    upper_cov = check_upper_bit_coverage(use_folded_parity=True)

    # 7. U_64 & BW_16^int scale-shift + non-square obstructions
    u64_ok = check_u64_inverse(use_transpose=True)
    non_sq_2_and_8 = bool(math.isqrt(2) ** 2 != 2 and math.isqrt(8) ** 2 != 8)
    bw16_ok = check_bw16_membership((2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
    q16_e0_entry = Fraction(2, 4)
    q16_e01_entry = Fraction(4, 4)

    # 8. MAX_INT_BITS = 3321 vs 3322 non-biconditional boundary
    p10_999 = 10 ** 999
    p10_1000 = 10 ** 1000
    pow2_3321 = 1 << 3321
    pow2_3322 = 1 << 3322
    max_int_asymm = bool(
        p10_999 < pow2_3321 < p10_1000 < pow2_3322
        and ((1 << 3321) - 1 < p10_1000)
        and ((1 << 3322) - 1 >= p10_1000)
        and int("9" * 1000).bit_length() == 3322
    )

    return {
        "sweep_all_ok": sweep_all_ok,
        "cliff_sweep": cliff_sweep,
        "wmax_64_exact": w64,
        "wmax_65_drop_ok": w65_drop_ok,
        "wmax_65_witness_units": str(v65),
        "wmax_65_rne_units": str(v65_rne),
        "bf16_scale256_left": bf16_left,
        "bf16_scale256_right": bf16_right,
        "bf16_carry_511_512_sim": bf16_sim_511,
        "bf16_carry_tie_509_to_508": bf16_tie_509,
        "bf16_carry_510_step2_units": bf16_decay_510["final_units"],
        "fp32_g_511_512_representable": fp32_g_rep,
        "int8_hadamard_peaks": int8_peaks,
        "secded16_clean": clean_ok,
        "secded16_sec_all2048": sec_total_ok,
        "secded16_ded_all2048": ded_total_ok,
        "upper_bit_coverage": upper_cov,
        "u64_exact_ortho": u64_ok,
        "non_square_2_and_8": non_sq_2_and_8,
        "bw16_even_d16_check": bw16_ok,
        "bw16_q16_odd_entry": frac_str(q16_e0_entry),
        "bw16_q16_even_entry": frac_str(q16_e01_entry),
        "max_int_bits_3321_3322_asymmetric": max_int_asymm,
    }


# ---------------------------------------------------------------------------
# Convergence C3: Unified Schur / Farkas / Krein / Anti-Goodhart Obstruction Game
# ---------------------------------------------------------------------------


def check_schur2_psd(a: int, b: int, d: int) -> dict[str, Any]:
    """Exact 2x2 symmetric Schur PSD & range-inclusion gate."""
    require_strict_int(a, "a", max_bits=256)
    require_strict_int(b, "b", max_bits=256)
    require_strict_int(d, "d", max_bits=256)
    require_ok(d >= 0, "C3_SCHUR_NEG_PIVOT", f"pivot d={d} < 0 violates PSD")
    if d == 0:
        if b != 0:
            wx, wy = 2 * b, -(a + 1)
            q_val = a * wx * wx + 2 * b * wx * wy + d * wy * wy
            raise BridgeError(
                "C3_SCHUR_RANGE_INCLUSION_FAIL",
                f"d=0, b={b}!=0 fails range inclusion; Q({wx},{wy})={q_val}<0",
            )
        require_ok(a >= 0, "C3_SCHUR_SINGULAR_NEG_A", f"d=0, b=0, a={a} < 0")
        return {"psd": True, "singular_pivot": True, "schur_det": 0}
    s_det = a * d - b * b
    if s_det < 0:
        wx, wy = d, -b
        q_val = a * wx * wx + 2 * b * wx * wy + d * wy * wy
        raise BridgeError(
            "C3_SCHUR_COMPLEMENT_NEG",
            f"schur_det={s_det}<0; witness ({wx},{wy}) gives Q={q_val}<0",
        )
    return {"psd": True, "singular_pivot": False, "schur_det": s_det}


def exact_symmetric_inertia_q(mat: list[list[Any]]) -> tuple[int, int, int, list[int] | None]:
    """Exact rational LDL^T (with 2x2 congruence fallback) inertia over Fraction."""
    require_ok(type(mat) is list and len(mat) >= 1, "C3_MATRIX_BAD_SHAPE", "matrix must be non-empty list")
    n = len(mat)
    work: list[list[Fraction]] = []
    for i, row in enumerate(mat):
        require_ok(type(row) is list and len(row) == n, "C3_MATRIX_BAD_SHAPE", f"row {i} must have length {n}")
        work.append([require_exact_q(row[j], f"mat[{i}][{j}]") for j in range(n)])
    for i in range(n):
        for j in range(i + 1, n):
            require_ok(work[i][j] == work[j][i], "C3_MATRIX_NOT_SYMMETRIC", f"mat[{i}][{j}] != mat[{j}][{i}]")
    basis = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    n_pos = 0
    n_zero = 0
    n_neg = 0
    neg_vec: list[Fraction] | None = None
    k = 0
    while k < n:
        piv = work[k][k]
        if piv != 0:
            if piv > 0:
                n_pos += 1
            else:
                n_neg += 1
                if neg_vec is None:
                    neg_vec = list(basis[k])
            for i in range(k + 1, n):
                factor = frac_div(work[i][k], piv)
                if factor != 0:
                    for j in range(k, n):
                        work[i][j] -= factor * work[k][j]
                    for j in range(n):
                        basis[i][j] -= factor * basis[k][j]
            k += 1
            continue
        swap_idx = -1
        for i in range(k + 1, n):
            if work[i][i] != 0:
                swap_idx = i
                break
        if swap_idx != -1:
            work[k], work[swap_idx] = work[swap_idx], work[k]
            for row_w in work:
                row_w[k], row_w[swap_idx] = row_w[swap_idx], row_w[k]
            basis[k], basis[swap_idx] = basis[swap_idx], basis[k]
            continue
        off_idx = -1
        for i in range(k + 1, n):
            if work[k][i] != 0:
                off_idx = i
                break
        if off_idx == -1:
            n_zero += 1
            k += 1
            continue
        for j in range(n):
            work[k][j] += work[off_idx][j]
        for i in range(n):
            work[i][k] += work[i][off_idx]
        for j in range(n):
            basis[k][j] += basis[off_idx][j]

    neg_int: list[int] | None = None
    if neg_vec is not None:
        lcm_den = 1
        for c in neg_vec:
            lcm_den = (lcm_den * c.denominator) // math.gcd(lcm_den, c.denominator)
        raw = [int((c * lcm_den).numerator) for c in neg_vec]
        g_all = 0
        for v in raw:
            g_all = math.gcd(g_all, abs(v))
        neg_int = [v // g_all for v in raw] if g_all > 1 else raw
    return n_pos, n_zero, n_neg, neg_int


def check_hermitian_3x3_schur_psd(h_mat: list[list[tuple[int, int]]]) -> dict[str, Any]:
    """Verify 3x3 Hermitian Z[i] matrix via cleared 2x2 Hermitian Schur complement + 6x6 real lift."""
    require_ok(type(h_mat) is list and len(h_mat) == 3, "C3_HERMITIAN_BAD_SHAPE", "expected 3x3 matrix")
    re_m = [[0] * 3 for _ in range(3)]
    im_m = [[0] * 3 for _ in range(3)]
    for i in range(3):
        require_ok(type(h_mat[i]) is list and len(h_mat[i]) == 3, "C3_HERMITIAN_BAD_SHAPE", f"row {i} len != 3")
        for j in range(3):
            entry = h_mat[i][j]
            require_ok(type(entry) is tuple and len(entry) == 2, "C3_HERMITIAN_BAD_ENTRY", "expected (re, im) pair")
            re_m[i][j] = require_strict_int(entry[0], f"H[{i}][{j}].re", max_bits=64)
            im_m[i][j] = require_strict_int(entry[1], f"H[{i}][{j}].im", max_bits=64)
    for i in range(3):
        require_ok(im_m[i][i] == 0, "C3_HERMITIAN_NOT_HERMITIAN", f"diagonal H[{i}][{i}] must be real")
        for j in range(i + 1, 3):
            require_ok(
                re_m[i][j] == re_m[j][i] and im_m[i][j] == -im_m[j][i],
                "C3_HERMITIAN_NOT_HERMITIAN",
                f"H[{j}][{i}] != conj(H[{i}][{j}])",
            )
    d = re_m[2][2]
    require_ok(d > 0, "C3_HERMITIAN_BAD_PIVOT", f"pivot H[2][2]={d} must be > 0")
    # Cleared 2x2 Hermitian Schur complement S = d * A - b * b^*
    b0_re, b0_im = re_m[0][2], im_m[0][2]
    b1_re, b1_im = re_m[1][2], im_m[1][2]
    s00 = d * re_m[0][0] - (b0_re * b0_re + b0_im * b0_im)
    s11 = d * re_m[1][1] - (b1_re * b1_re + b1_im * b1_im)
    # b0 * conj(b1) = (b0_re*b1_re + b0_im*b1_im) + i*(b0_im*b1_re - b0_re*b1_im)
    s01_re = d * re_m[0][1] - (b0_re * b1_re + b0_im * b1_im)
    s01_im = d * im_m[0][1] - (b0_im * b1_re - b0_re * b1_im)
    schur_det = s00 * s11 - (s01_re * s01_re + s01_im * s01_im)
    # Real 6x6 symmetric lift [[Re H, -Im H], [Im H, Re H]]
    real6 = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            real6[i][j] = re_m[i][j]
            real6[i][j + 3] = -im_m[i][j]
            real6[i + 3][j] = im_m[i][j]
            real6[i + 3][j + 3] = re_m[i][j]
    n_pos, n_zero, n_neg, _ = exact_symmetric_inertia_q(real6)
    require_ok(
        s00 >= 0 and s11 >= 0 and schur_det >= 0 and n_neg == 0,
        "C3_HERMITIAN_NOT_PSD",
        f"3x3 Hermitian matrix not PSD: s00={s00}, s11={s11}, det(S)={schur_det}, real6_neg={n_neg}",
    )
    return {
        "pivot_d": d,
        "schur_s00": s00,
        "schur_s01": [s01_re, s01_im],
        "schur_s11": s11,
        "schur_det": schur_det,
        "real6_inertia": [n_pos, n_zero, n_neg],
        "psd": True,
    }


def _exact_rref_and_pivots_q(mat: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Exact Gaussian elimination over Fraction returning (rref_matrix, pivot_columns)."""
    m = len(mat)
    n = len(mat[0]) if m > 0 else 0
    work = [[mat[i][j] for j in range(n)] for i in range(m)]
    pivots: list[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv_row = -1
        for i in range(r, m):
            if work[i][c] != 0:
                piv_row = i
                break
        if piv_row == -1:
            continue
        work[r], work[piv_row] = work[piv_row], work[r]
        piv_val = work[r][c]
        work[r] = [frac_div(val, piv_val) for val in work[r]]
        for i in range(m):
            if i != r and work[i][c] != 0:
                fac = work[i][c]
                work[i] = [work[i][j] - fac * work[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return work, pivots


def exact_nullspace_q(mat: list[list[Fraction]], n_cols: int) -> list[list[Fraction]]:
    """Exact basis of ker(mat) over Fraction for an m x n_cols matrix."""
    if not mat:
        return [[Fraction(1 if i == j else 0) for j in range(n_cols)] for i in range(n_cols)]
    rref, pivots = _exact_rref_and_pivots_q(mat)
    piv_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -rref[row_idx][fc]
        basis.append(vec)
    return basis


def compute_g5_07_cross_polytope_rank(l_rows: list[list[int]]) -> dict[str, Any]:
    """Compute exact G5-07 actual S_el rank vs conjectured rank formula for n x n integer L."""
    require_ok(type(l_rows) is list and len(l_rows) >= 2, "C3_G507_BAD_SHAPE", "L must be n x n with n >= 2")
    n = len(l_rows)
    l_mat: list[list[Fraction]] = []
    for i, row in enumerate(l_rows):
        require_ok(type(row) is list and len(row) == n, "C3_G507_BAD_SHAPE", f"L row {i} must have length {n}")
        l_mat.append([Fraction(require_strict_int(v, f"L[{i}][{j}]", max_bits=64)) for j, v in enumerate(row)])

    def _vpos(idx: int) -> list[Fraction]:
        ax = idx // 2
        sb = idx % 2
        vec = [Fraction(0)] * n
        vec[ax] = Fraction(1 if sb == 0 else -1)
        return vec

    bars: list[tuple[int, int, list[Fraction]]] = []
    for i in range(n):
        for j in range(i + 1, n):
            for si in (0, 1):
                for sj in (0, 1):
                    v = 2 * i + si
                    u = 2 * j + sj
                    pv = _vpos(v)
                    pu = _vpos(u)
                    bars.append((u, v, [pv[k] - pu[k] for k in range(n)]))
    for i in range(n):
        u, v = 2 * i, 2 * i + 1
        pv = _vpos(v)
        pu = _vpos(u)
        bars.append((u, v, [pv[k] - pu[k] + l_mat[i][k] for k in range(n)]))

    nb = len(bars)
    nu = 2 * n * n
    ns = (n * (n + 1)) // 2
    d0 = [[Fraction(0)] * nu for _ in range(nb)]
    ae = [[Fraction(0)] * ns for _ in range(nb)]
    pairs = [(k, l_i) for k in range(n) for l_i in range(k + 1, n)]
    for r, (u, v, ell) in enumerate(bars):
        for k in range(n):
            d0[r][v * n + k] += ell[k]
            d0[r][u * n + k] -= ell[k]
            ae[r][k] = ell[k] * ell[k]
        for p_idx, (k, l_i) in enumerate(pairs):
            ae[r][n + p_idx] = Fraction(2) * ell[k] * ell[l_i]

    d0_t = [[d0[r][c] for r in range(nb)] for c in range(nu)]
    ns_basis = exact_nullspace_q(d0_t, nb)
    if not ns_basis:
        actual_rank = 0
    else:
        k_dim = len(ns_basis)
        prod = [
            [sum(ae[b][s] * ns_basis[col][b] for b in range(nb)) for col in range(k_dim)]
            for s in range(ns)
        ]
        _, pivs = _exact_rref_and_pivots_q(prod)
        actual_rank = len(pivs)

    # Conjectured formula: dim(Z_B) - dim({z in Z_B : z_i = 0 where row i of L(L - 2I) != 0})
    sym_eqs: list[list[Fraction]] = []
    for i in range(n):
        for j in range(i + 1, n):
            eq_row = [Fraction(0)] * n
            eq_row[i] = l_mat[i][j]
            eq_row[j] = -l_mat[j][i]
            sym_eqs.append(eq_row)
    dim_zb = len(exact_nullspace_q(sym_eqs, n))
    l_minus_2i = [
        [l_mat[i][j] - (Fraction(2) if i == j else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]
    m_prod = [
        [sum(l_mat[i][k] * l_minus_2i[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]
    ker_eqs = list(sym_eqs)
    for i in range(n):
        if any(m_prod[i][j] != 0 for j in range(n)):
            er = [Fraction(0)] * n
            er[i] = Fraction(1)
            ker_eqs.append(er)
    dim_ker = len(exact_nullspace_q(ker_eqs, n))
    formula_rank = dim_zb - dim_ker
    return {
        "n": n,
        "actual_rank": actual_rank,
        "formula_rank": formula_rank,
        "dim_zb": dim_zb,
        "formula_matches": bool(actual_rank == formula_rank),
    }


def check_stacked_gram_psd(
    g_b: list[list[int]], g_a: list[list[int]], s_num: int, s_den: int
) -> dict[str, Any]:
    """Exact warp-drive stacked-adapter Gram gate Q_stack(s) = s_num*G_B - s_den*G_B*G_A*G_B >= 0."""
    require_strict_int(s_num, "s_num", max_bits=64)
    require_strict_int(s_den, "s_den", max_bits=64)
    require_ok(s_den > 0, "C3_GRAM_BAD_DEN", "s_den must be > 0")
    require_ok(type(g_b) is list and len(g_b) >= 1 and type(g_a) is list and len(g_a) == len(g_b),
               "C3_GRAM_BAD_SHAPE", "G_B and G_A must be non-empty square matrices of equal dimension")
    r = len(g_b)
    for i in range(r):
        require_ok(type(g_b[i]) is list and len(g_b[i]) == r and type(g_a[i]) is list and len(g_a[i]) == r,
                   "C3_GRAM_BAD_SHAPE", f"row {i} must have length {r}")
        for j in range(r):
            require_strict_int(g_b[i][j], f"g_b[{i}][{j}]", max_bits=64)
            require_strict_int(g_a[i][j], f"g_a[{i}][{j}]", max_bits=64)
    for i in range(r):
        for j in range(i + 1, r):
            require_ok(g_b[i][j] == g_b[j][i] and g_a[i][j] == g_a[j][i],
                       "C3_GRAM_NOT_SYMMETRIC", "G_B and G_A must be symmetric")
    ga_gb = [
        [sum(g_a[i][k] * g_b[k][j] for k in range(r)) for j in range(r)]
        for i in range(r)
    ]
    gb_ga_gb = [
        [sum(g_b[i][k] * ga_gb[k][j] for k in range(r)) for j in range(r)]
        for i in range(r)
    ]
    q_int = [
        [s_num * g_b[i][j] - s_den * gb_ga_gb[i][j] for j in range(r)]
        for i in range(r)
    ]
    q_frac = [[Fraction(q_int[i][j]) for j in range(r)] for i in range(r)]
    n_pos, n_zero, n_neg, witness = exact_symmetric_inertia_q(q_frac)
    if n_neg > 0:
        w_vec = witness if witness is not None else []
        quad = sum(w_vec[i] * q_int[i][j] * w_vec[j] for i in range(r) for j in range(r))
        raise BridgeError(
            "C3_GRAM_NOT_PSD",
            f"Q_stack({s_num}/{s_den}) indefinite inertia=({n_pos},{n_zero},{n_neg}), x^T Q x={quad}",
        )
    return {
        "dim": r,
        "s": f"{s_num}/{s_den}",
        "inertia": [n_pos, n_zero, n_neg],
        "psd": True,
    }


def check_farkas_refutes_primal(
    a_mat: list[list[Any]], b_vec: list[Any], y_ray: list[Any], x_cand: list[Any]
) -> None:
    """Verify Farkas ray (y>=0, A^T y = 0, b^T y < 0) and refute any candidate x against A x <= b."""
    require_ok(
        type(a_mat) is list and len(a_mat) >= 1 and type(a_mat[0]) is list and len(a_mat[0]) >= 1,
        "C3_FARKAS_BAD_SHAPE",
        "A must be non-empty m x n matrix",
    )
    m = len(a_mat)
    n = len(a_mat[0])
    require_ok(
        type(b_vec) is list and len(b_vec) == m
        and type(y_ray) is list and len(y_ray) == m
        and type(x_cand) is list and len(x_cand) == n,
        "C3_FARKAS_BAD_SHAPE",
        "vector dimensions must match A",
    )
    a_q: list[list[Fraction]] = []
    for i in range(m):
        require_ok(type(a_mat[i]) is list and len(a_mat[i]) == n, "C3_FARKAS_BAD_SHAPE", f"row {i} len != {n}")
        a_q.append([require_exact_q(a_mat[i][j], f"A[{i}][{j}]") for j in range(n)])
    b_q = [require_exact_q(b_vec[i], f"b[{i}]") for i in range(m)]
    y_q = [require_exact_q(y_ray[i], f"y[{i}]") for i in range(m)]
    x_q = [require_exact_q(x_cand[j], f"x[{j}]") for j in range(n)]
    for i in range(m):
        require_ok(y_q[i] >= 0, "C3_FARKAS_RAY_NEG", f"y[{i}] < 0")
    for j in range(n):
        aty_j = sum(y_q[i] * a_q[i][j] for i in range(m))
        require_ok(aty_j == 0, "C3_FARKAS_ATY_NONZERO", f"(A^T y)[{j}] != 0")
    bty = sum(y_q[i] * b_q[i] for i in range(m))
    require_ok(bty < 0, "C3_FARKAS_BTY_NONNEG", f"b^T y = {bty} >= 0")
    violated = 0
    for i in range(m):
        lhs = sum(a_q[i][j] * x_q[j] for j in range(n))
        if lhs > b_q[i]:
            violated += 1
    require_ok(
        violated == 0,
        "C3_FARKAS_REFUTED",
        f"primal candidate violated {violated} constraints (certified infeasible by b^T y = {bty})",
    )


def compute_krein_bridge12_inertia(g_diag: tuple[int, int, int]) -> dict[str, Any]:
    """Compute exact Fraction Krein defect inertia for BRIDGE_12 UL vs LU orders."""
    require_ok(type(g_diag) is tuple and len(g_diag) == 3, "C3_KREIN_BAD_METRIC", "expected 3-tuple metric")
    g_ints = tuple(require_strict_int(v, f"g_diag[{i}]", max_bits=64) for i, v in enumerate(g_diag))
    u_cyc = (
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(0)),
    )
    l_diag = (
        (Fraction(3, 5), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(6, 5), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(3, 5)),
    )
    g_mat = [
        [Fraction(g_ints[i] if i == j else 0) for j in range(3)]
        for i in range(3)
    ]

    def _mul3(x: Any, y: Any) -> list[list[Fraction]]:
        return [[sum(x[i][k] * y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def _defect(a_op: list[list[Fraction]]) -> tuple[int, int, int]:
        at = [[a_op[j][i] for j in range(3)] for i in range(3)]
        at_g_a = _mul3(_mul3(at, g_mat), a_op)
        k_mat = [[g_mat[i][j] - at_g_a[i][j] for j in range(3)] for i in range(3)]
        p, z, neg, _ = exact_symmetric_inertia_q(k_mat)
        return p, z, neg

    ul_in = _defect(_mul3(u_cyc, l_diag))
    lu_in = _defect(_mul3(l_diag, u_cyc))
    require_ok(
        ul_in[2] != lu_in[2],
        "C3_KREIN_SCALAR_BLIND",
        f"metric diag{g_ints} blind to UL vs LU: n_neg=({ul_in[2]},{lu_in[2]})",
    )
    return {
        "metric_diag": list(g_ints),
        "ul_inertia": list(ul_in),
        "lu_inertia": list(lu_in),
        "splits_order": True,
    }


def check_anti_goodhart_holdout(
    m_hyp: int, eps_num: int, eps_den: int, del_num: int, del_den: int, k_h: int
) -> dict[str, Any]:
    """Exact division-free anti-Goodhart holdout bound M*(1-eps)^k_h <= delta."""
    require_strict_int(m_hyp, "m_hyp", max_bits=32)
    require_strict_int(eps_num, "eps_num", max_bits=32)
    require_strict_int(eps_den, "eps_den", max_bits=32)
    require_strict_int(del_num, "del_num", max_bits=32)
    require_strict_int(del_den, "del_den", max_bits=32)
    require_strict_int(k_h, "k_h", max_bits=16)
    require_ok(
        m_hyp >= 1 and 0 < eps_num < eps_den and 0 < del_num < del_den and k_h >= 1,
        "C3_HOLDOUT_BAD_PARAMS",
        "invalid anti-Goodhart parameters",
    )
    lhs = m_hyp * del_den * ((eps_den - eps_num) ** k_h)
    rhs = del_num * (eps_den ** k_h)
    require_ok(
        lhs <= rhs,
        "C3_HOLDOUT_BOUND_EXCEEDED",
        f"k_h={k_h} fails union bound: M*(1-eps)^k_h > delta",
    )
    return {
        "m_hyp": m_hyp,
        "eps": f"{eps_num}/{eps_den}",
        "delta": f"{del_num}/{del_den}",
        "k_h": k_h,
        "bound_holds": True,
    }


def check_g5_10_valuation_bound(val_kbb: int, val_s01: int, t01: int) -> dict[str, Any]:
    """Enforce G5-10 Schur valuation bound val(S_ij) >= T_ij (requires val(K_BB) >= 1)."""
    require_strict_int(val_kbb, "val_kbb", max_bits=32)
    require_strict_int(val_s01, "val_s01", max_bits=32)
    require_strict_int(t01, "t01", max_bits=32)
    require_ok(
        val_kbb >= 1 and val_s01 >= t01,
        "C3_VALUATION_DROP",
        f"val(K_BB)={val_kbb} yields val(S_01)-T_01={val_s01 - t01} < 0",
    )
    return {"val_kbb": val_kbb, "val_s01": val_s01, "t01": t01, "bound_holds": True}


def check_holoemit_opcode_supported(op_name: str) -> None:
    """Reject PTX/kernel ops outside HoloEmit's verified 12-op bitwise UInt32 IR."""
    require_ok(
        op_name in EXPECTED_HOLOEMIT_OPCODES,
        "HOLOEMIT_UNSUPPORTED_OP",
        f"opcode {op_name!r} is absent from HoloEmit 12-op bitwise UInt32 IR",
    )


def _classify_schur_sweep_error(exc: BridgeError) -> str:
    """Classify expected Schur sweep failure codes and fail-closed on unexpected errors."""
    if exc.code == "C3_SCHUR_RANGE_INCLUSION_FAIL":
        return "range"
    if exc.code in _SCHUR_INDEFINITE_CODES:
        return "indefinite"
    raise exc


def verify_c3_obstruction_game() -> dict[str, Any]:
    """Run all Convergence C3 exact-Q verifications."""
    # 1. Deterministic 2x2 Schur sweep (explicit indefinite code whitelist)
    psd_count = 0
    neg_count = 0
    range_fail_count = 0
    for a in (-2, 0, 1, 4, 9):
        for b in (-3, 0, 2, 3):
            for d in (0, 1, 2, 5):
                try:
                    check_schur2_psd(a, b, d)
                    psd_count += 1
                except BridgeError as exc:
                    kind = _classify_schur_sweep_error(exc)
                    if kind == "range":
                        range_fail_count += 1
                    else:
                        neg_count += 1

    # 2. Genuine 3x3 Hermitian Z[i] matrix H = [[5,1,1],[1,5,i],[1,-i,2]] -> cleared S=[[9,2+i],[2-i,9]], det=76
    herm3_h = [
        [(5, 0), (1, 0), (1, 0)],
        [(1, 0), (5, 0), (0, 1)],
        [(1, 0), (0, -1), (2, 0)],
    ]
    herm3_res = check_hermitian_3x3_schur_psd(herm3_h)

    # 3. warp-drive stacked-adapter Gram Q_stack(s) PSD: tight boundary (N=4, N=8), non-zero positive G_B!=G_A, & non-zero singular G_B
    g_b4 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    g_a4 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    gram_n4 = check_stacked_gram_psd(g_b4, g_a4, 1, 1)
    g_b8 = [[1 if i == j else 0 for j in range(16)] for i in range(16)]
    g_a8 = [[1 if i == j else 0 for j in range(16)] for i in range(16)]
    gram_n8 = check_stacked_gram_psd(g_b8, g_a8, 1, 1)
    g_b_pos = [[0] * 8 for _ in range(8)]
    for blk in range(4):
        g_b_pos[2 * blk][2 * blk] = 2
        g_b_pos[2 * blk][2 * blk + 1] = 1
        g_b_pos[2 * blk + 1][2 * blk] = 1
        g_b_pos[2 * blk + 1][2 * blk + 1] = 2
    gram_pos = check_stacked_gram_psd(g_b_pos, g_a4, 4, 1)
    gram_sing = check_stacked_gram_psd([[2, 2], [2, 2]], [[1, 0], [0, 2]], 7, 1)

    # 4. Exact Farkas ray y=(0,1,1,0,1,0,0,1), b^T y = -32/113 < 0, plus 3^53 - 2^84
    farkas_a = [
        [1, 0],
        [1, 1],
        [-1, 0],
        [0, 1],
        [0, -1],
        [2, -1],
        [-2, 1],
        [0, 0],
    ]
    farkas_b = [
        Fraction(1),
        Fraction(0),
        Fraction(0),
        Fraction(1),
        Fraction(0),
        Fraction(1),
        Fraction(1),
        Fraction(-32, 113),
    ]
    farkas_y = [0, 1, 1, 0, 1, 0, 0, 1]
    aty_ok = all(
        sum(Fraction(farkas_y[i]) * Fraction(farkas_a[i][j]) for i in range(8)) == 0
        for j in range(2)
    )
    bty_val = sum(Fraction(farkas_y[i]) * farkas_b[i] for i in range(8))
    wall_diff = (3 ** 53) - (2 ** 84)
    mcproof_floor = (2 * 9 + 1 * 8) // 2

    # 5. Krein BRIDGE_12 non-scalar order split G_3 = diag(3, 1, 1)
    krein_ns = compute_krein_bridge12_inertia((3, 1, 1))

    # 6. Anti-Goodhart exact sharp rational threshold k_h = 66 (65 fails) + loom conservative k_h = 70
    ag_exact = check_anti_goodhart_holdout(10, 1, 10, 1, 100, 66)
    ag_ok = check_anti_goodhart_holdout(10, 1, 10, 1, 100, 70)

    # 7. transverse-interp GL(2) dual bilinear gauge invariance (W A)(W' A^{-T})^T == W W'^T
    w_m = ((Fraction(3), Fraction(-2)), (Fraction(5), Fraction(7)))
    wp_m = ((Fraction(1), Fraction(4)), (Fraction(-3), Fraction(2)))
    a_gl = ((Fraction(2), Fraction(3)), (Fraction(1), Fraction(5)))
    det_a = a_gl[0][0] * a_gl[1][1] - a_gl[0][1] * a_gl[1][0]
    a_inv_t = (
        (frac_div(a_gl[1][1], det_a), frac_div(-a_gl[1][0], det_a)),
        (frac_div(-a_gl[0][1], det_a), frac_div(a_gl[0][0], det_a)),
    )

    def _m2(x: Any, y: Any) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
        return (
            (x[0][0] * y[0][0] + x[0][1] * y[1][0], x[0][0] * y[0][1] + x[0][1] * y[1][1]),
            (x[1][0] * y[0][0] + x[1][1] * y[1][0], x[1][0] * y[0][1] + x[1][1] * y[1][1]),
        )

    def _t2(x: Any) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
        return ((x[0][0], x[1][0]), (x[0][1], x[1][1]))

    lhs_gl = _m2(_m2(w_m, a_gl), _t2(_m2(wp_m, a_inv_t)))
    rhs_gl = _m2(w_m, _t2(wp_m))
    gl2_inv_ok = bool(lhs_gl == rhs_gl)

    # 8. siliquant R_cross exact algebraic identity + genuine G5-07 n=2 refutation & n=3 confirmation + positive G5-10
    d_big, d_drop, g_big, g_inc = 100, 10, 50, 7
    rcross_ok = bool((d_big - d_drop) * (g_big + g_inc) - d_big * g_big == g_inc * (d_big - d_drop) - d_drop * g_big)
    g5_07_diag32 = compute_g5_07_cross_polytope_rank([[3, 0], [0, 2]])
    g5_07_3i = compute_g5_07_cross_polytope_rank([[3, 0], [0, 3]])
    g5_07_n3 = compute_g5_07_cross_polytope_rank([[3, 0, 0], [0, 2, 0], [0, 0, 2]])
    g5_07_summary = {
        "diag32_actual_rank": g5_07_diag32["actual_rank"],
        "diag32_formula_rank": g5_07_diag32["formula_rank"],
        "diag33_actual_rank": g5_07_3i["actual_rank"],
        "diag33_formula_rank": g5_07_3i["formula_rank"],
        "n2_refuted": bool((not g5_07_diag32["formula_matches"]) and (not g5_07_3i["formula_matches"])),
        "n3_diag322_actual_rank": g5_07_n3["actual_rank"],
        "n3_diag322_formula_rank": g5_07_n3["formula_rank"],
        "n3_diag322_matches": g5_07_n3["formula_matches"],
    }
    g5_10_pos = check_g5_10_valuation_bound(1, 2, 2)

    # 9. HoloEmit 12-op ISA check
    for op in EXPECTED_HOLOEMIT_OPCODES:
        check_holoemit_opcode_supported(op)

    return {
        "schur2_sweep": {
            "total": psd_count + neg_count + range_fail_count,
            "psd": psd_count,
            "indefinite": neg_count,
            "range_inclusion_failures": range_fail_count,
        },
        "hermitian_3x3_schur": herm3_res,
        "warp_drive_gram_n4": gram_n4,
        "warp_drive_gram_n8": gram_n8,
        "warp_drive_gram_nontrivial_pos": gram_pos,
        "warp_drive_gram_singular_gb": gram_sing,
        "farkas_aty_zero": aty_ok,
        "farkas_bty": frac_str(bty_val),
        "wall_breaker_3_53_minus_2_84": str(wall_diff),
        "mcproof_dual_floor": mcproof_floor,
        "krein_bridge12_nonscalar": krein_ns,
        "anti_goodhart_exact_kh66": ag_exact,
        "anti_goodhart_kh70": ag_ok,
        "transverse_gl2_det": frac_str(det_a),
        "transverse_gl2_invariant": gl2_inv_ok,
        "siliquant_rcross_exact": rcross_ok,
        "g5_07_rank_audit": g5_07_summary,
        "g5_10_positive_valuation": g5_10_pos,
        "holoemit_verified_op_count": len(EXPECTED_HOLOEMIT_OPCODES),
    }


# ---------------------------------------------------------------------------
# Lean 4.36.0 Static & Live Verification
# ---------------------------------------------------------------------------


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character Lean 4 lexer stripping comments, char literals, raw & interpolated string text.

    Preserves code inside `{...}` interpolations of `s!"..."` / `ident!"..."` so forbidden tokens
    hidden inside interpolated expressions remain visible to static scans.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_interp_str = False
    raw_hashes = -1
    interp_brace_stack: list[int] = []
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif raw_hashes >= 0:
            if ch == '"':
                end_ok = True
                for h_idx in range(raw_hashes):
                    if i + 1 + h_idx >= n or src[i + 1 + h_idx] != "#":
                        end_ok = False
                        break
                if end_ok:
                    i += 1 + raw_hashes
                    raw_hashes = -1
                    out.append(" ")
                    continue
            if ch == "\n":
                out.append("\n")
            i += 1
        elif in_interp_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == "{":
                in_interp_str = False
                interp_brace_stack.append(1)
                out.append("{")
                i += 1
            elif ch == '"':
                in_interp_str = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "{" and interp_brace_stack:
                interp_brace_stack[-1] += 1
                out.append(ch)
                i += 1
            elif ch == "}" and interp_brace_stack:
                interp_brace_stack[-1] -= 1
                out.append(ch)
                i += 1
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    in_interp_str = True
            elif ch == "r" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
                j = i + 1
                while j < n and src[j] == "#":
                    j += 1
                if j < n and src[j] == '"':
                    raw_hashes = j - (i + 1)
                    i = j + 1
                else:
                    out.append(ch)
                    i += 1
            elif ch == "!" and nxt == '"' and i > 0 and _is_lean_ident_char(src[i - 1]):
                in_interp_str = True
                i += 2
            elif ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append(" ")
                    i += 4
                elif i + 2 < n and src[i + 1] not in ("'", "\n", "\\") and src[i + 2] == "'":
                    out.append(" ")
                    i += 3
                else:
                    out.append(ch)
                    i += 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def verify_lean_static(lean_dir: Path) -> dict[str, Any]:
    """Strict static Pure-Init audit of the local Lean 4.36.0 bridge project."""
    tc_path = lean_dir / "lean-toolchain"
    require_ok(tc_path.is_file(), "LEAN_MISSING_TOOLCHAIN", "missing lean-toolchain")
    tc_raw = safe_read_bytes(tc_path)
    require_ok(b"\r" not in tc_raw, "CRLF_FORBIDDEN", "CR in lean-toolchain")
    toolchain = tc_raw.decode("utf-8").strip()
    require_ok(
        toolchain == EXPECTED_TOOLCHAIN,
        "LEAN_WRONG_TOOLCHAIN",
        f"expected {EXPECTED_TOOLCHAIN}, got {toolchain}",
    )

    manifest_path = lean_dir / "lake-manifest.json"
    require_ok(manifest_path.is_file(), "LEAN_MISSING_MANIFEST", "missing lake-manifest.json")
    manifest = load_strict_json(safe_read_bytes(manifest_path))
    require_ok(
        type(manifest) is dict and manifest.get("packages") == [],
        "LEAN_NONEMPTY_PACKAGES",
        "lake-manifest.json must have packages=[]",
    )

    theorems: list[str] = []
    file_shas: dict[str, str] = {}
    for rel in LEAN_SOURCE_FILES:
        fpath = lean_dir / rel
        require_ok(fpath.is_file(), "LEAN_MISSING_SOURCE", f"missing {rel}")
        raw = safe_read_bytes(fpath)
        require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR in {rel}")
        file_shas[f"lean/{rel}"] = sha256_bytes(raw)
        cleaned = strip_lean_comments_and_strings(raw.decode("utf-8"))
        for bad in FORBIDDEN_LEAN_TOKENS:
            require_ok(bad not in cleaned, "LEAN_FORBIDDEN_TOKEN", f"{bad!r} in {rel}")
        if rel != "VerifyAxioms.lean":
            for m in re.finditer(r"^theorem\s+([A-Za-z0-9_']+)", cleaned, re.MULTILINE):
                theorems.append(m.group(1))

    require_ok(
        len(theorems) == EXPECTED_LEAN_THEOREM_COUNT and len(set(theorems)) == EXPECTED_LEAN_THEOREM_COUNT,
        "LEAN_THEOREM_COUNT_MISMATCH",
        f"expected {EXPECTED_LEAN_THEOREM_COUNT} unique public theorems, got {len(theorems)}",
    )
    verify_src = safe_read_bytes(lean_dir / "VerifyAxioms.lean").decode("utf-8")
    printed = re.findall(r"^#print axioms MLabsC3C5Bridge\.([A-Za-z0-9_']+)", verify_src, re.MULTILINE)
    require_ok(
        set(printed) == set(theorems) and len(printed) == EXPECTED_LEAN_THEOREM_COUNT,
        "LEAN_VERIFY_AXIOMS_COVERAGE",
        "VerifyAxioms.lean must print axioms for all public theorems",
    )
    return {
        "toolchain": toolchain,
        "packages_count": 0,
        "public_theorem_count": len(theorems),
        "verify_axioms_covered": len(printed),
        "file_shas": file_shas,
        "expected_theorems_sha256": sha256_bytes("\n".join(theorems).encode("utf-8")),
    }


def _collect_expected_theorems(lean_dir: Path) -> tuple[str, ...]:
    theorems: list[str] = []
    for rel in LEAN_SOURCE_FILES:
        if rel == "VerifyAxioms.lean":
            continue
        cleaned = strip_lean_comments_and_strings(safe_read_bytes(lean_dir / rel).decode("utf-8"))
        for m in re.finditer(r"^theorem\s+([A-Za-z0-9_']+)", cleaned, re.MULTILINE):
            theorems.append(m.group(1))
    return tuple(theorems)


def validate_live_lean_results(
    build_rc: int,
    build_msg: str,
    warn_rc: int,
    warn_stderr: str,
    ax_rc: int,
    ax_stdout: str,
    ax_stderr: str,
    chk_rc: int,
    chk_stderr: str,
    expected_theorems: tuple[str, ...],
) -> dict[str, Any]:
    """Fail-closed validator for live `lake build`, `-DwarningAsError`, `VerifyAxioms`, & `leanchecker`."""
    require_ok(build_rc == 0, "LEAN_BUILD_FAIL", build_msg)
    require_ok(warn_rc == 0 and warn_stderr.strip() == "", "LEAN_WARNING_FAIL", warn_stderr)
    require_ok(ax_rc == 0 and ax_stderr.strip() == "", "LEAN_AXIOM_CMD_FAIL", ax_stderr)
    lines = [ln.strip() for ln in ax_stdout.splitlines() if ln.strip()]
    matched_names: list[str] = []
    for ln in lines:
        m = _AXIOM_ZERO_LINE_RE.match(ln)
        if m is not None:
            matched_names.append(m.group(1))
    require_ok(
        len(lines) == EXPECTED_LEAN_THEOREM_COUNT
        and len(matched_names) == EXPECTED_LEAN_THEOREM_COUNT
        and len(set(matched_names)) == EXPECTED_LEAN_THEOREM_COUNT
        and set(matched_names) == set(expected_theorems),
        "LEAN_NONZERO_AXIOM",
        f"expected exact {EXPECTED_LEAN_THEOREM_COUNT} 0-axiom theorem names, got {len(matched_names)}/{len(lines)}",
    )
    require_ok(chk_rc == 0 and chk_stderr.strip() == "", "LEANCHECKER_FAIL", chk_stderr)
    return {
        "lake_build_rc": 0,
        "warning_as_error_rc": 0,
        "verify_axioms_rc": 0,
        "zero_axiom_theorem_count": EXPECTED_LEAN_THEOREM_COUNT,
        "theorem_name_set_exact_match": True,
        "leanchecker_fresh_rc": 0,
    }


def verify_lean_live(lean_dir: Path, expected_theorems: tuple[str, ...]) -> dict[str, Any]:
    """Run isolated live `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, and `leanchecker --fresh`."""
    try:
        with tempfile.TemporaryDirectory(prefix="mlabs_c3_c5_lean_") as tmp:
            work = Path(tmp) / "lean"
            shutil.copytree(lean_dir, work, ignore=shutil.ignore_patterns(".lake"))
            env = dict(os.environ)
            env["CUDA_VISIBLE_DEVICES"] = ""
            build = subprocess.run(
                ["lake", "build", "-R", "MLabsC3C5Bridge"],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
                check=False,
            )
            warn_rc = 0
            warn_err_parts: list[str] = []
            for rel in LEAN_SOURCE_FILES:
                if rel == "VerifyAxioms.lean":
                    continue
                w = subprocess.run(
                    ["lake", "env", "lean", "-DwarningAsError=true", rel],
                    cwd=str(work),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=180,
                    check=False,
                )
                if w.returncode != 0:
                    warn_rc = w.returncode
                if w.stderr.strip():
                    warn_err_parts.append(w.stderr.strip())
                if w.stdout.strip():
                    warn_err_parts.append(w.stdout.strip())
            ax = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
                check=False,
            )
            chk = subprocess.run(
                ["lake", "env", "leanchecker", "--fresh", "MLabsC3C5Bridge"],
                cwd=str(work),
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
                check=False,
            )
    except (subprocess.SubprocessError, OSError) as exc:
        raise BridgeError("LEAN_SUBPROCESS_ERROR", str(exc)) from exc
    return validate_live_lean_results(
        build.returncode,
        build.stderr or build.stdout,
        warn_rc,
        "\n".join(warn_err_parts),
        ax.returncode,
        ax.stdout,
        ax.stderr,
        chk.returncode,
        chk.stderr,
        expected_theorems,
    )


# ---------------------------------------------------------------------------
# Domain-Valid R5 Falsification Controls
# ---------------------------------------------------------------------------


def _expect_bridge_error(code: str, fn: Any) -> dict[str, Any]:
    try:
        fn()
    except BridgeError as exc:
        require_ok(
            exc.code == code,
            "R5_WRONG_ERROR_CODE",
            f"expected {code}, got {exc.code}: {exc.message}",
        )
        return {"expected_code": code, "caught": True}
    raise BridgeError("R5_CONTROL_SURVIVED", f"control failed to raise {code}")


def run_r5_controls() -> dict[str, Any]:
    """Execute all 16 real domain-valid R5 negative controls hitting named codes."""
    g_b4 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    g_a4 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    farkas_a = [[1, 0], [1, 1], [-1, 0], [0, 1], [0, -1], [2, -1], [-2, 1], [0, 0]]
    farkas_b = [
        Fraction(1), Fraction(0), Fraction(0), Fraction(1),
        Fraction(0), Fraction(1), Fraction(1), Fraction(-32, 113),
    ]
    farkas_y = [0, 1, 1, 0, 1, 0, 0, 1]
    herm3_indef = [
        [(1, 0), (3, 1), (1, 0)],
        [(3, -1), (1, 0), (0, 1)],
        [(1, 0), (0, -1), (2, 0)],
    ]

    controls: dict[str, Any] = {
        "R5_01_WMAX65_REJECTED": _expect_bridge_error(
            "C5_WMAX_EXCEEDS_F64_CLIFF", lambda: check_wmax_f64_exact(65)
        ),
        "R5_02_BF16_ASSOC_REJECTED": _expect_bridge_error(
            "C5_BF16_NON_ASSOCIATIVE", lambda: check_bf16_scale256_assoc(256, 1, 1)
        ),
        "R5_03_INT8_WHT8_OVERFLOW": _expect_bridge_error(
            "C5_INT8_OVERFLOW", lambda: check_int8_mxu_fit(compute_int8_hadamard_peaks()["wht8_peak"])
        ),
        "R5_04_UPPER_PARITY_BLIND": _expect_bridge_error(
            "C5_UPPER_PARITY_BLIND", lambda: check_upper_bit_coverage(use_folded_parity=False)
        ),
        "R5_05_U64_WRONG_INV": _expect_bridge_error(
            "C5_U64_NON_INVOLUTIVE", lambda: check_u64_inverse(use_transpose=False)
        ),
        "R5_06_BW16_D16_PARITY_FAIL": _expect_bridge_error(
            "C5_BW16_D16_PARITY_FAIL",
            lambda: check_bw16_membership((2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
        ),
        "R5_07_SCHUR_RANGE_INCLUSION_FAIL": _expect_bridge_error(
            "C3_SCHUR_RANGE_INCLUSION_FAIL", lambda: check_schur2_psd(1, 3, 0)
        ),
        "R5_08_STACKED_GRAM_TIGHT_S": _expect_bridge_error(
            "C3_GRAM_NOT_PSD", lambda: check_stacked_gram_psd(g_b4, g_a4, 99, 100)
        ),
        "R5_09_FARKAS_REFUTED": _expect_bridge_error(
            "C3_FARKAS_REFUTED", lambda: check_farkas_refutes_primal(farkas_a, farkas_b, farkas_y, [0, 0])
        ),
        "R5_10_KREIN_SCALAR_BLIND": _expect_bridge_error(
            "C3_KREIN_SCALAR_BLIND", lambda: compute_krein_bridge12_inertia((1, 1, 1))
        ),
        "R5_11_ANTIGOODHART_KH65": _expect_bridge_error(
            "C3_HOLDOUT_BOUND_EXCEEDED", lambda: check_anti_goodhart_holdout(10, 1, 10, 1, 100, 65)
        ),
        "R5_12_G5_10_VAL_KBB0": _expect_bridge_error(
            "C3_VALUATION_DROP", lambda: check_g5_10_valuation_bound(0, 1, 2)
        ),
        "R5_13_JSON_FLOAT_REJECTED": _expect_bridge_error(
            "FLOAT_FORBIDDEN", lambda: load_strict_json(b'{"x": 1.5}')
        ),
        "R5_14_HOLOEMIT_ARITH_OP_REJECTED": _expect_bridge_error(
            "HOLOEMIT_UNSUPPORTED_OP", lambda: check_holoemit_opcode_supported("fma.rn.bf16")
        ),
        "R5_15_BF16_CARRY_FREEZE": _expect_bridge_error(
            "C5_BF16_CARRY_FROZEN", lambda: check_bf16_carry_no_freeze(511, 512)
        ),
        "R5_16_HERMITIAN_3X3_INDEFINITE": _expect_bridge_error(
            "C3_HERMITIAN_NOT_PSD", lambda: check_hermitian_3x3_schur_psd(herm3_indef)
        ),
    }
    return {"passed": len(controls), "total": 16, "controls": controls}


def build_verdict(study_dir: Path, run_live_lean: bool) -> dict[str, Any]:
    """Assemble deterministic canonical Stage-1 verdict payload."""
    c5 = verify_c5_mantissa_cliffs()
    c3 = verify_c3_obstruction_game()
    lean_dir = study_dir / "lean"
    lean_static = verify_lean_static(lean_dir)
    r5 = run_r5_controls()
    expected_thms = _collect_expected_theorems(lean_dir)
    lean_live = verify_lean_live(lean_dir, expected_thms) if run_live_lean else None

    kg1_c5 = (
        c5["sweep_all_ok"] is True
        and c5["wmax_64_exact"]["exact_in_f64"] is True
        and c5["wmax_65_drop_ok"] is True
        and c5["bf16_scale256_left"] == 256
        and c5["bf16_scale256_right"] == 258
        and c5["bf16_carry_511_512_sim"]["frozen_at_unity"] is True
        and c5["bf16_carry_511_512_sim"]["rel_err_gt_170pct"] is True
        and c5["bf16_carry_tie_509_to_508"] == 508
        and c5["bf16_carry_510_step2_units"] == 508
        and c5["fp32_g_511_512_representable"] is True
        and c5["int8_hadamard_peaks"]["block_h2_peak"] == 78
        and c5["int8_hadamard_peaks"]["wht8_peak"] == 156
        and c5["int8_hadamard_peaks"]["block_h4_vnni_peak"] == 28
        and c5["int8_hadamard_peaks"]["cs_block_h2_cap_below_80"] is True
        and c5["secded16_clean"] == 2048
        and c5["secded16_sec_all2048"] == 2048 * 16
        and c5["secded16_ded_all2048"] == 2048 * 120
        and c5["upper_bit_coverage"]["folded_caught"] == 48
        and c5["u64_exact_ortho"]["max_err"] == 0
        and c5["non_square_2_and_8"] is True
        and c5["bw16_q16_odd_entry"] == "1/2"
        and c5["bw16_q16_even_entry"] == "1/1"
        and c5["max_int_bits_3321_3322_asymmetric"] is True
    )
    kg2_c3 = (
        c3["schur2_sweep"]["total"] == 80
        and c3["schur2_sweep"]["range_inclusion_failures"] == 15
        and c3["hermitian_3x3_schur"]["psd"] is True
        and c3["hermitian_3x3_schur"]["schur_det"] == 76
        and c3["hermitian_3x3_schur"]["real6_inertia"] == [6, 0, 0]
        and c3["warp_drive_gram_n4"]["psd"] is True
        and c3["warp_drive_gram_n8"]["psd"] is True
        and c3["warp_drive_gram_nontrivial_pos"]["inertia"] == [8, 0, 0]
        and c3["warp_drive_gram_singular_gb"]["inertia"] == [1, 1, 0]
        and c3["farkas_aty_zero"] is True
        and c3["farkas_bty"] == "-32/113"
        and c3["wall_breaker_3_53_minus_2_84"] == "40432553845953101497907"
        and c3["mcproof_dual_floor"] == 13
        and c3["krein_bridge12_nonscalar"]["splits_order"] is True
        and c3["anti_goodhart_exact_kh66"]["bound_holds"] is True
        and c3["anti_goodhart_kh70"]["bound_holds"] is True
        and c3["transverse_gl2_invariant"] is True
        and c3["siliquant_rcross_exact"] is True
        and c3["g5_07_rank_audit"]["n2_refuted"] is True
        and c3["g5_07_rank_audit"]["diag32_actual_rank"] == 0
        and c3["g5_07_rank_audit"]["diag32_formula_rank"] == 1
        and c3["g5_07_rank_audit"]["diag33_actual_rank"] == 1
        and c3["g5_07_rank_audit"]["diag33_formula_rank"] == 2
        and c3["g5_07_rank_audit"]["n3_diag322_matches"] is True
        and c3["g5_10_positive_valuation"]["bound_holds"] is True
        and c3["holoemit_verified_op_count"] == 12
    )
    kg3_r5 = r5["passed"] == 16 and r5["total"] == 16
    kg4_lean_static = (
        lean_static["toolchain"] == EXPECTED_TOOLCHAIN
        and lean_static["packages_count"] == 0
        and lean_static["public_theorem_count"] == EXPECTED_LEAN_THEOREM_COUNT
        and lean_static["verify_axioms_covered"] == EXPECTED_LEAN_THEOREM_COUNT
    )
    kg5_lean_live = (
        lean_live is not None
        and lean_live["lake_build_rc"] == 0
        and lean_live["warning_as_error_rc"] == 0
        and lean_live["verify_axioms_rc"] == 0
        and lean_live["zero_axiom_theorem_count"] == EXPECTED_LEAN_THEOREM_COUNT
        and lean_live["theorem_name_set_exact_match"] is True
        and lean_live["leanchecker_fresh_rc"] == 0
    )

    overall_pass = bool(kg1_c5 and kg2_c3 and kg3_r5 and kg4_lean_static and (kg5_lean_live if run_live_lean else True))
    parity_summary = [
        {"id": gid, "topic": topic, "verdict": verdict}
        for gid, topic, verdict in VERIFIED_PARITY_GAPS
    ]
    payload: dict[str, Any] = {
        "schema": "mlabs_c3_c5_bridge.stage1_verdict.v1",
        "axiom_verification_mode": "live_lean_verified" if run_live_lean else "static_only",
        "live_lean_verified": bool(run_live_lean),
        "overall_pass": overall_pass,
        "kill_gates": {
            "KG1_C5_EXACT_Q_CLIFFS": kg1_c5,
            "KG2_C3_OBSTRUCTION_GAME": kg2_c3,
            "KG3_R5_CONTROLS_16_OF_16": kg3_r5,
            "KG4_LEAN_STATIC_PURE_INIT": kg4_lean_static,
            "KG5_LEAN_LIVE_ZERO_AXIOM": kg5_lean_live if run_live_lean else "NOT_RUN_IN_STATIC_MODE",
        },
        "c5_mantissa_cliffs": c5,
        "c3_obstruction_game": c3,
        "lean_static": lean_static,
        "lean_live": lean_live,
        "r5_controls": r5,
        "section33_parity_audit": parity_summary,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    return {"payload_sha256": payload_sha, "payload": payload}


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Mode-conditional deterministic renderer for STAGE1_REPORT.md."""
    p = verdict["payload"]
    c5 = p["c5_mantissa_cliffs"]
    c3 = p["c3_obstruction_game"]
    live_mode = p["live_lean_verified"] is True
    live_line = (
        f"PASS (`lake build -R RC=0`, `-DwarningAsError=true RC=0`, `VerifyAxioms.lean` "
        f"`{p['lean_live']['zero_axiom_theorem_count']}/{p['lean_live']['zero_axiom_theorem_count']}` "
        f"exact theorem-name literal `[]` 0-axiom match, `lake env leanchecker --fresh MLabsC3C5Bridge RC=0`)"
        if live_mode
        else "NOT RUN IN STATIC MODE (run `oracle.py --live-lean --check` for kernel replay)"
    )
    rows = "\n".join(
        f"| `{item['id']}` | {item['topic']} | `{item['verdict']}` |"
        for item in p["section33_parity_audit"]
    )
    return (
        "# Stage-1 Verification Report — Moissanite-Labs Convergence C3 + C5 Exact Bridge\n\n"
        f"- **Schema:** `{p['schema']}`\n"
        f"- **Verification Mode:** `{p['axiom_verification_mode']}`\n"
        f"- **Overall Pass:** `{p['overall_pass']}`\n"
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`\n"
        f"- **Lean 4.36.0 Static Pure-Init:** `{p['lean_static']['public_theorem_count']}` public theorems, "
        f"`packages = []`, `0` forbidden tokens (`KG4 = {p['kill_gates']['KG4_LEAN_STATIC_PURE_INIT']}`)\n"
        f"- **Lean 4.36.0 Live Kernel Replay:** {live_line}\n"
        f"- **R5 Falsification Controls:** `{p['r5_controls']['passed']}/{p['r5_controls']['total']}` caught (`0` survivors)\n\n"
        "## Convergence C5 — Unified Finite-Mantissa Exactness Cliffs\n\n"
        f"- Parametrized `cliff_exact_iff` + `cliff_failure_witness` verified for `p in {{4,7,8,11,24,53}}`.\n"
        f"- IEEE-754 `binary64` (`p=53`): `W_max = 64` exact (`{c5['wmax_64_exact']['worst_units']} <= 2^53`), "
        f"`W_max = 65` drops 1 ULP (`{c5['wmax_65_witness_units']} -> {c5['wmax_65_rne_units']}`).\n"
        f"- BF16 `scale-256` (`p=8`): `(256+1)+1 -> {c5['bf16_scale256_left']} != {c5['bf16_scale256_right']}`.\n"
        f"- BF16 `g = 511/512` carry-scan simulation (`512` steps): frozen at `{c5['bf16_carry_511_512_sim']['final_units']}/512` "
        f"(`> 170%` error = `{c5['bf16_carry_511_512_sim']['rel_err_gt_170pct']}`; tie-to-even `509 -> {c5['bf16_carry_tie_509_to_508']}`, "
        f"`g=510/512` decays to `{c5['bf16_carry_510_step2_units']}/512`); `g = 511/512` exact in FP32 (`f=23`) = `{c5['fp32_g_511_512_representable']}`.\n"
        f"- `INT8` MXU (derived from explicit `Block-H2`, `WHT_8`, `H_4`): `Block-H2` `{c5['int8_hadamard_peaks']['block_h2_peak']} <= 127` "
        f"vs `WHT_8` `{c5['int8_hadamard_peaks']['wht8_peak']} > 127`; `Block-H4` VNNI `{c5['int8_hadamard_peaks']['block_h4_vnni_peak']} <= 127`.\n"
        f"- `[16, 11, 4]` SECDED exhaustive over all `2048` codewords: `{c5['secded16_clean']}/2048` clean, "
        f"`{c5['secded16_sec_all2048']}/32768` SEC, `{c5['secded16_ded_all2048']}/245760` DED; "
        f"folded upper parity `{c5['upper_bit_coverage']['folded_caught']}/48` (`{c5['upper_bit_coverage']['lsb_caught']}/48` LSB).\n"
        f"- `U_64 = (1/8)(H_4 (x) Had.16.3)`: exact `U_64 U_64^T = I_64` (`max_err = {c5['u64_exact_ortho']['max_err']}`); "
        f"`BW_16^int` vs `Lambda_A(RM(1,4))` `Q_16` split (`{c5['bw16_q16_odd_entry']}` vs `{c5['bw16_q16_even_entry']}`).\n\n"
        "## Convergence C3 — Unified Schur / Farkas / Krein Obstruction Game\n\n"
        f"- 2x2 Schur sweep (`80` triples): `{c3['schur2_sweep']['psd']}` PSD, "
        f"`{c3['schur2_sweep']['indefinite']}` indefinite, "
        f"`{c3['schur2_sweep']['range_inclusion_failures']}` range-inclusion failures.\n"
        f"- 3x3 Hermitian `Z[i]` Schur complement: `det(S) = {c3['hermitian_3x3_schur']['schur_det']}`, "
        f"`real6_inertia = {c3['hermitian_3x3_schur']['real6_inertia']}`, `psd = {c3['hermitian_3x3_schur']['psd']}`.\n"
        f"- `warp-drive` stacked-adapter Gram `Q_stack`: tight `N=4` (`inertia={c3['warp_drive_gram_n4']['inertia']}`), "
        f"tight `N=8` (`inertia={c3['warp_drive_gram_n8']['inertia']}`), non-trivial `G_B!=G_A` (`inertia={c3['warp_drive_gram_nontrivial_pos']['inertia']}`), "
        f"non-zero singular `G_B` (`inertia={c3['warp_drive_gram_singular_gb']['inertia']}`).\n"
        f"- Farkas Wall-Breaker ray: `b^T y = {c3['farkas_bty']}`, `3^53 - 2^84 = {c3['wall_breaker_3_53_minus_2_84']}`, "
        f"`mcproof` dual floor `= {c3['mcproof_dual_floor']}`.\n"
        f"- Krein `BRIDGE_12`: non-scalar `G_3 = diag(3,1,1)` splits `UL` `{c3['krein_bridge12_nonscalar']['ul_inertia']}` "
        f"vs `LU` `{c3['krein_bridge12_nonscalar']['lu_inertia']}`.\n"
        f"- Anti-Goodhart sharp rational bound: `k_h = {c3['anti_goodhart_exact_kh66']['k_h']}` PASS (`k_h = 65` FAIL); "
        f"conservative `loom` bound `k_h = {c3['anti_goodhart_kh70']['k_h']}` PASS.\n"
        f"- `transverse-interp` `GL(2)` bilinear invariance (`det = {c3['transverse_gl2_det']}`), `siliquant` `R_cross` exact, "
        f"`G5-07` cross-polytope rank (`diag(3,2)`: `{c3['g5_07_rank_audit']['diag32_actual_rank']} != {c3['g5_07_rank_audit']['diag32_formula_rank']}`; "
        f"`3I`: `{c3['g5_07_rank_audit']['diag33_actual_rank']} != {c3['g5_07_rank_audit']['diag33_formula_rank']}`; "
        f"`n=3 diag(3,2,2)`: `{c3['g5_07_rank_audit']['n3_diag322_actual_rank']} == {c3['g5_07_rank_audit']['n3_diag322_formula_rank']}`), "
        f"`HoloEmit` verified ISA `{c3['holoemit_verified_op_count']}` bitwise `UInt32` ops (`0` native add/carry/shuffle).\n\n"
        "## Section 3.3 Parity Audit Summary (Law-4 Honesty)\n\n"
        "| ID | Claim | Live Disk Verdict |\n"
        "|---|---|---|\n"
        f"{rows}\n"
    )


def validate_verdict_and_disk_parity(
    verdict: dict[str, Any],
    verdict_bytes: bytes,
    report_bytes: bytes,
    disk_v_raw: bytes | None = None,
    disk_r_raw: bytes | None = None,
) -> None:
    """Fail-closed check for overall_pass and optional disk verdict/report byte parity."""
    require_ok(verdict["payload"]["overall_pass"] is True, "OVERALL_KILL_GATE_FAIL", "overall_pass is not True")
    if disk_v_raw is not None:
        disk_v = load_strict_json(disk_v_raw)
        require_ok(
            strict_json_eq(verdict, disk_v) and verdict_bytes == disk_v_raw,
            "VERDICT_DISK_MISMATCH",
            "STAGE1_VERDICT.json does not match recomputed canonical verdict",
        )
    if disk_r_raw is not None:
        require_ok(
            report_bytes == disk_r_raw,
            "REPORT_DISK_MISMATCH",
            "STAGE1_REPORT.md does not match rendered canonical report",
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="MLabs C3+C5 Exact-Q Bridge Oracle")
    parser.add_argument("--live-lean", action="store_true", help="Run isolated live Lean build + VerifyAxioms + leanchecker")
    parser.add_argument("--emit", action="store_true", help="Atomically write STAGE1_VERDICT.json and STAGE1_REPORT.md")
    parser.add_argument("--check", action="store_true", help="Verify exact disk parity against STAGE1_VERDICT.json & STAGE1_REPORT.md")
    parser.add_argument("--test", action="store_true", help="Run embedded R5 falsification controls")
    args = parser.parse_args(argv)

    study_dir = Path(__file__).resolve().parent
    if args.test:
        r5 = run_r5_controls()
        sys.stdout.buffer.write(canonical_json_bytes(r5))
        return 0

    verdict = build_verdict(study_dir, run_live_lean=args.live_lean)
    verdict_bytes = canonical_json_bytes(verdict)
    report_bytes = render_stage1_report(verdict).encode("utf-8")

    if args.emit:
        atomic_write_bytes(study_dir / "STAGE1_VERDICT.json", verdict_bytes)
        atomic_write_bytes(study_dir / "STAGE1_REPORT.md", report_bytes)

    if args.check:
        disk_v_raw = safe_read_bytes(study_dir / "STAGE1_VERDICT.json")
        disk_r_raw = safe_read_bytes(study_dir / "STAGE1_REPORT.md")
        validate_verdict_and_disk_parity(verdict, verdict_bytes, report_bytes, disk_v_raw, disk_r_raw)
    else:
        validate_verdict_and_disk_parity(verdict, verdict_bytes, report_bytes)

    sys.stdout.buffer.write(verdict_bytes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
