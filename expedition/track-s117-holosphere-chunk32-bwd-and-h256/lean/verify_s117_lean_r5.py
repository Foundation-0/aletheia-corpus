#!/usr/bin/env python3
"""Track S117 / Project HoloSphere Convergence Theorems (#41-#45) Verifier & R5 Suite.

Zero IEEE-754 floats, zero bare asserts, zero external dependencies, zero host-path leaks.
Supports both:
  1. Deterministic R4 CLI check mode (`--verify-lean`, `--check`, `--json`), bit-identical
     across `-I -B`, `-I -O -B`, and `-I -B -W error`.
  2. Full R5 `unittest` suite (default when invoked with no args, `-v`, or via `unittest`),
     exercising:
       - Exact pure-int oracle parity across all 5 theorems (#41-#45), including exhaustive
         all-2,048 valid [16, 11, 4] Extended Hamming codewords x (16 SEC + 120 DED = 278,528
         corrupted words), gamma=0 Woodbury transpose, relational macro holonomy gauge
         invariance, 23-bit vs naive 32-bit 0xFFFFFF80 Gumbel dyadic bounds, and 3-line
         non-Abelian SU(2) adjoint + OBS-ORDA-18 order-reversal counterexample
       - R13b O(1) `in_ident` Lean 4 lexer + all 18 static pre-filter rules (must-fail controls)
       - R13b `#print axioms` parser & allowlist (`{propext, Quot.sound}`; blocks
         `Classical.choice`, `Lean.ofReduceBool`, `sorryAx`)
       - Scrubbed `env -i` live `Lean 4.36.0` `--stdin` kernel check + live `Init.olean`
         `LEAN_PATH` hijack defense
       - Zone-B file I/O & CLI flag refusal must-fail controls
"""

from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any
import unittest

LEAN_DIR = Path(__file__).resolve().parent
LEAN_FILE_NAME = "HoloSphereConvergenceTheorems.lean"
DEFAULT_LEAN_PATH = LEAN_DIR / LEAN_FILE_NAME
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_SOURCE_SHA256 = "6d0f7875e4a98a2e6f7292a7a5538f8daeb1ad246cc8295606ee03fbe7840765"

PUBLIC_THEOREMS: tuple[str, ...] = (
    "HoloSphereConvergenceTheorems.p41_woodbury_zero_inv_chunked_adjoint",
    "HoloSphereConvergenceTheorems.p42_relational_macro_holonomy_left_gauge_invariance",
    "HoloSphereConvergenceTheorems.p43_a16_hamming16_11_4_inline_secded",
    "HoloSphereConvergenceTheorems.p44_dyadic_23bit_gumbel_strict_unit_interval",
    "HoloSphereConvergenceTheorems.p45_su2_nonabelian_3line_adjoint_identity",
)
PRIVATE_THEOREM_COUNT = 37
MAX_FILE_BYTES = 1_048_576
_SAFE_LEAN_ENV_KEYS = frozenset({"PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "USER", "TERM"})
_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})

_HEX_DIGITS = frozenset("0123456789abcdefABCDEF")
_LEAN4_ID_FIRST = frozenset("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_")
_LEAN4_ID_REST = _LEAN4_ID_FIRST | frozenset("0123456789'!?")

LEAN4_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("R01_LITERAL_OR_GUILLEMET", re.compile(r'["«»]')),
    ("R02_IMPORT", re.compile(r"(?m)^\s*import\b")),
    ("R03_SORRY_ADMIT", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    ("R04_AXIOM_DECL", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("R05_UNSAFE_EXTERN", re.compile(r"\bunsafe\b|@\[[^\]]*\b(?:extern|implemented_by|csimp)\b")),
    ("R06_OPAQUE_PARTIAL", re.compile(r"\b(?:opaque|partial|noncomputable)\b")),
    ("R07_NATIVE_DECIDE", re.compile(r"\bnative_decide\b|\bdecide\s*\+\s*(?:native|revert)\b")),
    ("R08_DBG_TRACE", re.compile(r"\b(?:dbg_trace|dbgTrace|dbgTraceVal|dbgTraceIfShared|dbgSleep|dbgStackTrace)\b")),
    ("R09_INIT_EXPORT_ATTR", re.compile(r"@\[[^\]]*\b(?:export|init|builtin_init)\b|\b(?:initialize|builtin_initialize)\b")),
    ("R10_GUARD_MSGS", re.compile(r"#guard_msgs\b")),
    ("R11_WARN_SORRY_OPT", re.compile(r"\b(?:warn\.sorry|terminalTacticsAsSorry|allowUnsafeReducibility)\b")),
    ("R12_META_EVAL_CMD", re.compile(r"#(?:eval|reduce|synth|check_failure)\b|\brun_cmd\b|\brun_meta\b")),
    ("R13_SET_OPTION", re.compile(r"(?m)^\s*set_option\b")),
    ("R14_ELAB_TACTIC_MACRO", re.compile(r"(?m)^\s*(?:elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b")),
    ("R15_IO_SYSTEM", re.compile(r"\bIO\.|\bSystem\.|\bLean\.Environment\b|\bLean\.Elab\b")),
    ("R16_PANIC_UNREACHABLE", re.compile(r"\b(?:panic!|unreachable!|assert!)")),
    ("R17_DECIDE_CONFIG", re.compile(r"\bconfig\s*:=\s*\{[^}]*\bnative\b")),
    ("R18_ROOT_ESCAPE", re.compile(r"\b_root_\.[A-Za-z_]")),
)

_LEAN4_PRINT_LINE_RE = re.compile(r"(?m)^\s*#print\b.*$")
_LEAN4_VALID_PRINT_RE = re.compile(r"^#print\s+axioms\s+(HoloSphereConvergenceTheorems\.[A-Za-z0-9_]+)$")
_LEAN4_AXIOM_NONE_RE = re.compile(r"^'(HoloSphereConvergenceTheorems\.[A-Za-z0-9_]+)' does not depend on any axioms$")
_LEAN4_AXIOM_DEP_RE = re.compile(r"^'(HoloSphereConvergenceTheorems\.[A-Za-z0-9_]+)' depends on axioms: \[([^\]]*)\]$")


class S117LeanError(ValueError):
    """Typed fail-closed error for Track S117 Lean 4.36.0 verifier."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S117LeanError(code, message)


def _reject_symlink_ancestors(path: Path, label: str) -> None:
    cur = Path(os.path.abspath(os.fspath(path)))
    for candidate in (cur, *cur.parents):
        if candidate.is_symlink():
            raise S117LeanError("SYMLINK_FORBIDDEN", f"{label}: symlink path or ancestor forbidden")


def read_regular_bytes_capped(path: Path, label: str, max_bytes: int = MAX_FILE_BYTES) -> bytes:
    _reject_symlink_ancestors(path, label)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    try:
        fd = os.open(os.fspath(path), flags)
    except OSError as exc:
        raise S117LeanError("IO_OPEN_FAIL", f"{label}: cannot open regular file ({exc.__class__.__name__})") from exc
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{label}: not a regular file")
        chunks: list[bytes] = []
        total = 0
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            total += len(blk)
            require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{label}: exceeds {max_bytes} bytes")
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _match_lean4_char_literal(source: str, pos: int) -> int | None:
    n = len(source)
    if pos + 2 >= n or source[pos] != "'":
        return None
    c1 = source[pos + 1]
    if c1 in ("'", "\n", "\r"):
        return None
    if c1 != "\\":
        return (pos + 3) if source[pos + 2] == "'" else None
    if pos + 3 >= n:
        return None
    esc = source[pos + 2]
    if esc in ("\\", "'", '"', "n", "r", "t", "0"):
        return (pos + 4) if source[pos + 3] == "'" else None
    if esc == "x":
        if pos + 5 < n and source[pos + 3] in _HEX_DIGITS and source[pos + 4] in _HEX_DIGITS and source[pos + 5] == "'":
            return pos + 6
        return None
    if esc == "u":
        if pos + 7 < n and all(source[pos + 3 + k] in _HEX_DIGITS for k in range(4)) and source[pos + 7] == "'":
            return pos + 8
        return None
    return None


def strip_lean4_comments_and_chars(source: str) -> str:
    """R13b O(1) in_ident lexer stripping line/nested block comments and Char literals."""
    require_ok("\x00" not in source, "NUL_BYTE_FORBIDDEN", "NUL byte forbidden in Lean source")
    require_ok("\r" not in source, "CRLF_FORBIDDEN", "CR/LF forbidden in Lean source")
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_ident = False
    while i < n:
        ch = source[i]
        if block_depth > 0:
            if ch == "/" and i + 1 < n and source[i + 1] == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and i + 1 < n and source[i + 1] == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            block_depth = 1
            in_ident = False
            out.append("  ")
            i += 2
            continue
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            in_ident = False
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "'" and not in_ident:
            end_pos = _match_lean4_char_literal(source, i)
            if end_pos is not None:
                out.append(" " * (end_pos - i))
                i = end_pos
                continue
        if in_ident:
            if ch not in _LEAN4_ID_REST:
                in_ident = False
        else:
            if ch in _LEAN4_ID_FIRST:
                in_ident = True
        out.append(ch)
        i += 1
    require_ok(block_depth == 0, "UNCLOSED_BLOCK_COMMENT", "unclosed /- ... -/ block comment")
    return "".join(out)


def audit_lean4_static(source: str) -> dict[str, Any]:
    stripped = strip_lean4_comments_and_chars(source)
    for code, pat in LEAN4_RULES:
        m = pat.search(stripped)
        require_ok(m is None, code, f"forbidden Lean token matched {code}")

    pub_theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", stripped)
    priv_theorems = re.findall(r"(?m)^private\s+theorem\s+([A-Za-z0-9_]+)\b", stripped)
    expected_short = [t.split(".", 1)[1] for t in PUBLIC_THEOREMS]
    require_ok(pub_theorems == expected_short, "THEOREM_LIST_MISMATCH", f"got public theorems {pub_theorems}")
    require_ok(len(priv_theorems) == PRIVATE_THEOREM_COUNT, "PRIVATE_HELPER_COUNT", f"got {len(priv_theorems)}")

    print_lines = _LEAN4_PRINT_LINE_RE.findall(stripped)
    require_ok(len(print_lines) == len(PUBLIC_THEOREMS), "PRINT_AXIOMS_COUNT", f"expected {len(PUBLIC_THEOREMS)} #print lines")
    printed: list[str] = []
    for ln in print_lines:
        m = _LEAN4_VALID_PRINT_RE.match(ln.strip())
        require_ok(m is not None, "INVALID_PRINT_CMD", f"invalid #print line: {ln!r}")
        if m is not None:
            printed.append(m.group(1))
    require_ok(tuple(printed) == PUBLIC_THEOREMS, "PRINT_AXIOMS_ORDER", "printed theorem order mismatch")
    return {
        "static_rules_checked": len(LEAN4_RULES),
        "public_theorem_count": len(pub_theorems),
        "private_theorem_count": len(priv_theorems),
        "total_theorem_decls": len(pub_theorems) + len(priv_theorems),
    }


def _unwrap_axiom_lines(stdout: str) -> list[str]:
    """Rejoin Lean pretty-printer wrapped continuation lines (starting with whitespace)."""
    merged: list[str] = []
    for raw_ln in stdout.splitlines():
        if not raw_ln.strip():
            continue
        if raw_ln[0].isspace() and merged:
            merged[-1] = merged[-1] + " " + raw_ln.strip()
        else:
            merged.append(raw_ln.strip())
    return merged


def parse_and_audit_lean_axioms(stdout: str) -> dict[str, list[str]]:
    lines = _unwrap_axiom_lines(stdout)
    require_ok(len(lines) == len(PUBLIC_THEOREMS), "AXIOM_LINE_COUNT", f"expected {len(PUBLIC_THEOREMS)} output lines, got {len(lines)}")
    axiom_map: dict[str, list[str]] = {}
    for expected_thm, line in zip(PUBLIC_THEOREMS, lines):
        m_none = _LEAN4_AXIOM_NONE_RE.match(line)
        if m_none is not None:
            thm = m_none.group(1)
            require_ok(thm == expected_thm, "AXIOM_THM_ORDER", f"expected {expected_thm}, got {thm}")
            axiom_map[thm] = []
            continue
        m_dep = _LEAN4_AXIOM_DEP_RE.match(line)
        require_ok(m_dep is not None, "UNEXPECTED_LEAN_STDOUT", f"unrecognized Lean output line: {line!r}")
        if m_dep is not None:
            thm = m_dep.group(1)
            require_ok(thm == expected_thm, "AXIOM_THM_ORDER", f"expected {expected_thm}, got {thm}")
            axioms = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            for ax in axioms:
                require_ok(ax in _ALLOWED_LEAN_AXIOMS, "FORBIDDEN_AXIOM", f"{thm} uses forbidden axiom {ax!r}")
            axiom_map[thm] = axioms
    return axiom_map


def resolve_lean_binary() -> str:
    override = os.environ.get("ALETHEIA_LEAN_BIN")
    if override:
        return override
    found = shutil.which("lean")
    if found is not None:
        return found
    home = os.environ.get("HOME", "")
    if home:
        cand = Path(home) / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
        if cand.is_file():
            return str(cand)
    raise S117LeanError("LEAN_BINARY_UNAVAILABLE", "lean not found on PATH")


def build_scrubbed_lean_env() -> dict[str, str]:
    return {k: v for k, v in os.environ.items() if k in _SAFE_LEAN_ENV_KEYS}


def verify_lean4_file_live(lean_path: Path = DEFAULT_LEAN_PATH, check_sha: bool = True) -> dict[str, Any]:
    raw = read_regular_bytes_capped(lean_path, LEAN_FILE_NAME)
    try:
        src = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise S117LeanError("INVALID_UTF8", "Lean file is not valid UTF-8") from exc
    sha = hashlib.sha256(raw).hexdigest()
    if check_sha:
        require_ok(sha == LEAN_SOURCE_SHA256, "LEAN_SHA_MISMATCH", f"expected {LEAN_SOURCE_SHA256}, got {sha}")

    static_info = audit_lean4_static(src)
    lean_bin = resolve_lean_binary()
    env = build_scrubbed_lean_env()
    try:
        ver_proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, env=env, timeout=30, check=False)
    except OSError as exc:
        raise S117LeanError("LEAN_EXEC_ERROR", f"cannot execute lean ({exc.__class__.__name__})") from exc
    require_ok(ver_proc.returncode == 0 and "4.36.0" in ver_proc.stdout, "LEAN_VERSION_MISMATCH", f"bad lean version: {ver_proc.stdout!r}")

    try:
        proc = subprocess.run([lean_bin, "--stdin"], input=src, capture_output=True, text=True, env=env, timeout=120, check=False)
    except OSError as exc:
        raise S117LeanError("LEAN_EXEC_ERROR", f"cannot execute lean --stdin ({exc.__class__.__name__})") from exc
    require_ok("warning:" not in (proc.stdout + proc.stderr).lower(), "LEAN_WARNING_FORBIDDEN", "Lean emitted warning")
    require_ok(proc.returncode == 0, "LEAN_COMPILE_FAIL", f"lean exited {proc.returncode}")
    require_ok(proc.stderr == "", "LEAN_STDERR_NONEMPTY", f"non-empty stderr: {proc.stderr!r}")
    axioms = parse_and_audit_lean_axioms(proc.stdout)
    return {
        "status": "LEAN_OK",
        "lean_toolchain": LEAN_TOOLCHAIN,
        "lean_version": ver_proc.stdout.strip().splitlines()[0],
        "lean_source_sha256": sha,
        "theorems_verified": len(axioms),
        "axioms": axioms,
        **static_info,
    }


# ---------------------------------------------------------------------------
# Pure-Int Exact Oracle Verification of Theorems #41-#45
# ---------------------------------------------------------------------------

def _qmul(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    pw, px, py, pz = p
    qw, qx, qy, qz = q
    return (
        pw * qw - px * qx - py * qy - pz * qz,
        pw * qx + px * qw + py * qz - pz * qy,
        pw * qy - px * qz + py * qw + pz * qx,
        pw * qz + px * qy - py * qx + pz * qw,
    )


def _qconj(p: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (p[0], -p[1], -p[2], -p[3])


def _qadd(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])


def _inner4(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> int:
    return p[0] * q[0] + p[1] * q[1] + p[2] * q[2] + p[3] * q[3]


def _a16_syndrome_u16(m: int) -> int:
    m &= 0xFFFF
    p0 = (m & 0xFFFF).bit_count() & 1
    s0 = (m & 0xAAAA).bit_count() & 1
    s1 = (m & 0xCCCC).bit_count() & 1
    s2 = (m & 0xF0F0).bit_count() & 1
    s3 = (m & 0xFF00).bit_count() & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def verify_exact_oracle_witnesses() -> dict[str, Any]:
    # #41: Zero-gamma^-1 Woodbury closed-form transpose (including gamma = 0!)
    dim = 4
    s0_mat = [[(r * 3 - c * 2 + 1) for c in range(dim)] for r in range(dim)]
    e_seq = [[(t + r + 1) * (-1 if (t + r) % 2 else 1) for r in range(dim)] for t in range(8)]
    xt_seq = [[(2 * t - c + 3) for c in range(dim)] for t in range(8)]
    v_vec = [3, -5, 2, 7]
    for gamma in (0, 1, -2, 3):
        eta = 5
        s_cur = [row[:] for row in s0_mat]
        for t in range(len(e_seq) + 1):
            lhs = [sum(s_cur[r][c] * v_vec[r] for r in range(dim)) for c in range(dim)]
            s0_tv = [sum(s0_mat[r][c] * v_vec[r] for r in range(dim)) for c in range(dim)]
            rhs = []
            for c in range(dim):
                acc = (gamma ** t) * s0_tv[c]
                for k in range(t):
                    dot_ev = sum(e_seq[k][r] * v_vec[r] for r in range(dim))
                    acc += (gamma ** (t - 1 - k)) * eta * dot_ev * xt_seq[k][c]
                rhs.append(acc)
            require_ok(lhs == rhs, "THM41_MISMATCH", f"gamma={gamma}, t={t}")
            if t < len(e_seq):
                s_cur = [
                    [gamma * s_cur[r][c] + eta * e_seq[t][r] * xt_seq[t][c] for c in range(dim)]
                    for r in range(dim)
                ]

    # #42: Relational macro holonomy gauge invariance & raw storage failure
    u0 = (0, 1, 0, 0)   # normSq = 1
    u1 = (0, 0, 1, 0)   # normSq = 1
    g = (0, 0, 0, 1)    # normSq = 1, g != qone
    du = _qmul(u1, _qconj(u0))
    du_shifted = _qmul(_qmul(u1, g), _qconj(_qmul(u0, g)))
    require_ok(du_shifted == du, "THM42_GAUGE_FAIL", "DeltaU' != DeltaU")
    require_ok(_qmul(du, u0) == u1, "THM42_RECOVERY_FAIL", "DeltaU * U0 != U1")
    require_ok(_qmul(u1, g) != u1, "THM42_RAW_MUST_FAIL", "U1 * G == U1 for G != 1")

    # #43: Exhaustive all-2048 valid [16, 11, 4] codewords x (16 SEC + 120 DED = 278,528 checks)
    valid_codewords = [w for w in range(65536) if _a16_syndrome_u16(w) == 0]
    require_ok(len(valid_codewords) == 2048, "THM43_CODEWORD_COUNT", f"got {len(valid_codewords)}")
    sec_checks = 0
    ded_checks = 0
    for cw in valid_codewords:
        for j in range(16):
            w1 = cw ^ (1 << j)
            s = _a16_syndrome_u16(w1)
            require_ok(s != 0 and (s & 1) == 1 and ((s >> 1) & 0xF) == j, "THM43_SEC_FAIL", f"cw={cw}, j={j}")
            require_ok((w1 ^ (1 << ((s >> 1) & 0xF))) == cw, "THM43_RECOVER_FAIL", f"cw={cw}, j={j}")
            sec_checks += 1
        for j in range(16):
            for k in range(j + 1, 16):
                w2 = cw ^ (1 << j) ^ (1 << k)
                s2 = _a16_syndrome_u16(w2)
                require_ok(s2 != 0 and (s2 & 1) == 0, "THM43_DED_FAIL", f"cw={cw}, pair={(j, k)}")
                ded_checks += 1

    # #44: 23-bit dyadic Gumbel bounds vs naive 32-bit 0xFFFFFF80 rounding threshold
    for u_val, expected_num in ((0, 1), (0xFFFFFFFF, (1 << 24) - 1), (0xFFFFFF80, (1 << 24) - 1)):
        m = u_val >> 9
        num24 = 2 * m + 1
        require_ok(1 <= num24 <= (1 << 24) - 1 and num24 == expected_num, "THM44_DYADIC_FAIL", f"u={u_val:#x}")
    require_ok((1 << 33) - (2 * 0xFFFFFF80 + 1) == 255, "THM44_BAD_THRESH", "0xFFFFFF80 gap != 255")
    require_ok((1 << 33) - (2 * 0xFFFFFF7F + 1) == 257, "THM44_SAFE_THRESH", "0xFFFFFF7F gap != 257")

    # #45: Exact 3-line non-Abelian SU(2) adjoint identity & OBS-ORDA-18 counterexample
    qt = (2, -1, 3, 1)
    u_prev = (1, 4, -2, 3)
    xt = (-3, 2, 5, -1)
    gxt = (7, -4, 1, 6)
    gu_next = (-2, 3, -5, 4)
    dqt = (1, -2, 1, -3)
    du_prev = (3, 1, -4, 2)
    dxt_in = (-1, 5, 2, -2)

    ut = _qmul(qt, u_prev)
    dut = _qadd(_qmul(dqt, u_prev), _qmul(qt, du_prev))
    dxt_cov = _qadd(_qmul(_qconj(dut), xt), _qmul(_qconj(ut), dxt_in))
    gu_cur = _qadd(gu_next, _qmul(xt, _qconj(gxt)))
    gqt = _qmul(gu_cur, _qconj(u_prev))
    gu_prev = _qmul(_qconj(qt), gu_cur)
    gx_in = _qmul(ut, gxt)
    lhs = _inner4(gxt, dxt_cov) + _inner4(gu_next, dut)
    rhs = _inner4(gqt, dqt) + _inner4(gu_prev, du_prev) + _inner4(gx_in, dxt_in)
    require_ok(lhs == rhs, "THM45_ADJOINT_FAIL", f"{lhs} != {rhs}")
    qi, qj, qone = (0, 1, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0)
    require_ok(_qmul(_qconj(qi), _qmul(_qconj(qj), qone)) != _qmul(_qconj(_qmul(qi, qj)), qone), "THM45_ORDER_BUG", "expected non-Abelian mismatch")

    return {
        "a16_valid_codewords": len(valid_codewords),
        "a16_sec_checks": sec_checks,
        "a16_ded_checks": ded_checks,
        "su2_adjoint_lhs_eq_rhs": lhs,
    }


# ---------------------------------------------------------------------------
# R5 Adversarial & Live-Lean Test Suite
# ---------------------------------------------------------------------------

class TestS117ConvergenceLeanR5(unittest.TestCase):
    def test_01_exact_oracle_witnesses_and_278528_secded(self) -> None:
        res = verify_exact_oracle_witnesses()
        self.assertEqual(res["a16_valid_codewords"], 2048)
        self.assertEqual(res["a16_sec_checks"], 32768)
        self.assertEqual(res["a16_ded_checks"], 245760)

    def test_02_r13b_lexer_and_all_18_static_must_fail_rules(self) -> None:
        clean_src = DEFAULT_LEAN_PATH.read_text(encoding="utf-8")
        info = audit_lean4_static(clean_src)
        self.assertEqual(info["static_rules_checked"], 18)
        self.assertEqual(info["public_theorem_count"], 5)
        self.assertEqual(info["private_theorem_count"], 37)

        # Prime identifiers and comments with keywords must pass cleanly
        primed = clean_src.replace(
            "def qone",
            "-- comment with sorry, native_decide, and \"quote\"\ndef q_prime' : Int := 1\ndef qone",
            1,
        )
        self.assertEqual(audit_lean4_static(primed)["public_theorem_count"], 5)

        for bad_src, expected_code in (
            ("a\x00b", "NUL_BYTE_FORBIDDEN"),
            ("a\r\nb", "CRLF_FORBIDDEN"),
            ("/- unclosed", "UNCLOSED_BLOCK_COMMENT"),
        ):
            with self.assertRaises(S117LeanError) as cm0:
                strip_lean4_comments_and_chars(bad_src)
            self.assertEqual(cm0.exception.code, expected_code)

        snippets = (
            ("R01_LITERAL_OR_GUILLEMET", 'def s := "bad"\n'),
            ("R02_IMPORT", "import Init\n"),
            ("R03_SORRY_ADMIT", "def x := sorry\n"),
            ("R04_AXIOM_DECL", "axiom bad : False\n"),
            ("R05_UNSAFE_EXTERN", "unsafe def u : Nat := 0\n"),
            ("R06_OPAQUE_PARTIAL", "noncomputable def nc : Nat := 0\n"),
            ("R07_NATIVE_DECIDE", "theorem t : True := by native_decide\n"),
            ("R08_DBG_TRACE", "def d := dbg_trace 1\n"),
            ("R09_INIT_EXPORT_ATTR", "@[export c_fn] def f : Nat := 0\n"),
            ("R10_GUARD_MSGS", "#guard_msgs in\n"),
            ("R11_WARN_SORRY_OPT", "def w := terminalTacticsAsSorry\n"),
            ("R12_META_EVAL_CMD", "#eval 1 + 1\n"),
            ("R13_SET_OPTION", "set_option maxHeartbeats 0\n"),
            ("R14_ELAB_TACTIC_MACRO", "macro_rules | `(t) => `(t)\n"),
            ("R15_IO_SYSTEM", "def io := IO.println\n"),
            ("R16_PANIC_UNREACHABLE", "def p := panic! 0\n"),
            ("R17_DECIDE_CONFIG", "def c := decide (config := { native := true })\n"),
            ("R18_ROOT_ESCAPE", "def r := _root_.Nat\n"),
        )
        for expected_code, poison in snippets:
            with self.assertRaises(S117LeanError) as cm:
                audit_lean4_static(poison + clean_src)
            self.assertEqual(cm.exception.code, expected_code)

    def test_03_r13b_axiom_parser_wrapped_lines_and_must_fail_axioms(self) -> None:
        wrapped = (
            f"'{PUBLIC_THEOREMS[0]}' depends on axioms: [propext, Quot.sound]\n"
            f"'{PUBLIC_THEOREMS[1]}' depends on axioms: [propext,\n Quot.sound]\n"
            f"'{PUBLIC_THEOREMS[2]}' does not depend on any axioms\n"
            f"'{PUBLIC_THEOREMS[3]}' depends on axioms: [propext, Quot.sound]\n"
            f"'{PUBLIC_THEOREMS[4]}' depends on axioms: [propext, Quot.sound]\n"
        )
        parsed = parse_and_audit_lean_axioms(wrapped)
        self.assertEqual(parsed[PUBLIC_THEOREMS[2]], [])
        self.assertEqual(parsed[PUBLIC_THEOREMS[1]], ["propext", "Quot.sound"])

        base_lines = [f"'{thm}' depends on axioms: [propext, Quot.sound]" for thm in PUBLIC_THEOREMS]
        for forbidden in ("Classical.choice", "Lean.ofReduceBool", "sorryAx", "Lean.trustCompiler"):
            bad = list(base_lines)
            bad[2] = f"'{PUBLIC_THEOREMS[2]}' depends on axioms: [propext, {forbidden}]"
            with self.assertRaises(S117LeanError) as cm:
                parse_and_audit_lean_axioms("\n".join(bad) + "\n")
            self.assertEqual(cm.exception.code, "FORBIDDEN_AXIOM")

        with self.assertRaises(S117LeanError) as cm_cnt:
            parse_and_audit_lean_axioms("\n".join(base_lines[:4]) + "\n")
        self.assertEqual(cm_cnt.exception.code, "AXIOM_LINE_COUNT")

    def test_04_live_lean_sha_tamper_and_init_olean_hijack(self) -> None:
        res = verify_lean4_file_live(DEFAULT_LEAN_PATH, check_sha=True)
        self.assertEqual(res["theorems_verified"], 5)
        self.assertEqual(res["lean_source_sha256"], LEAN_SOURCE_SHA256)

        with tempfile.TemporaryDirectory(prefix="s117_lean_r5_") as td:
            d = Path(td)
            mod_lean = d / "tampered.lean"
            mod_lean.write_text(DEFAULT_LEAN_PATH.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            with self.assertRaises(S117LeanError) as cm_sha:
                verify_lean4_file_live(mod_lean, check_sha=True)
            self.assertEqual(cm_sha.exception.code, "LEAN_SHA_MISMATCH")

            sym = d / "sym.lean"
            os.symlink(DEFAULT_LEAN_PATH, sym)
            with self.assertRaises(S117LeanError) as cm_sym:
                read_regular_bytes_capped(sym, "sym")
            self.assertEqual(cm_sym.exception.code, "SYMLINK_FORBIDDEN")

            # Live Init.olean LEAN_PATH hijack must corrupt raw lean --stdin yet be blocked by scrubbed env
            lean_bin = resolve_lean_binary()
            src = DEFAULT_LEAN_PATH.read_text(encoding="utf-8")
            (d / "Init.olean").write_bytes(b"CORRUPT_FAKE_INIT_OLEAN")
            poison_env = dict(os.environ)
            poison_env["LEAN_PATH"] = str(d)
            raw_proc = subprocess.run([lean_bin, "--stdin"], input=src, capture_output=True, text=True, env=poison_env, timeout=60, check=False)
            self.assertNotEqual(raw_proc.returncode, 0)

            old_lp = os.environ.get("LEAN_PATH")
            try:
                os.environ["LEAN_PATH"] = str(d)
                clean_res = verify_lean4_file_live(DEFAULT_LEAN_PATH, check_sha=True)
                self.assertEqual(clean_res["theorems_verified"], 5)
            finally:
                if old_lp is None:
                    os.environ.pop("LEAN_PATH", None)
                else:
                    os.environ["LEAN_PATH"] = old_lp

    def test_05_cli_modes_and_must_fail_flags(self) -> None:
        out_buf, err_buf = io.StringIO(), io.StringIO()
        old_out, old_err = sys.stdout, sys.stderr
        try:
            sys.stdout, sys.stderr = out_buf, err_buf
            rc = run_cli(["--verify-lean", "--json"])
        finally:
            sys.stdout, sys.stderr = old_out, old_err
        self.assertEqual(rc, 0)
        payload = json.loads(out_buf.getvalue())
        self.assertEqual(payload["status"], "OK")
        self.assertEqual(payload["theorems_verified"], 5)

        out_buf2, err_buf2 = io.StringIO(), io.StringIO()
        try:
            sys.stdout, sys.stderr = out_buf2, err_buf2
            rc_bad = run_cli(["--unknown-flag"])
        finally:
            sys.stdout, sys.stderr = old_out, old_err
        self.assertEqual(rc_bad, 2)
        self.assertIn("UNKNOWN_FLAG", err_buf2.getvalue())


def run_cli(argv: list[str]) -> int:
    json_out = False
    for a in argv:
        if a == "--json":
            json_out = True
        elif a in ("--verify-lean", "--check"):
            pass
        else:
            sys.stderr.write(f"[UNKNOWN_FLAG] unknown flag: {a}\n")
            return 2
    try:
        oracle_res = verify_exact_oracle_witnesses()
        lean_res = verify_lean4_file_live(DEFAULT_LEAN_PATH, check_sha=True)
        report = {**lean_res, "status": "OK", "oracle_witnesses": oracle_res}
    except S117LeanError as exc:
        sys.stderr.write(f"{exc}\n")
        return 2
    if json_out:
        sys.stdout.write(json.dumps(report, sort_keys=True) + "\n")
    else:
        sys.stdout.write(
            f"S117_LEAN_OK theorems={report['theorems_verified']} "
            f"sha256={report['lean_source_sha256']} "
            f"a16_secded={oracle_res['a16_sec_checks'] + oracle_res['a16_ded_checks']}\n"
        )
    return 0


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args and all(a in ("--verify-lean", "--check", "--json") or a.startswith("--unknown") for a in args):
        return run_cli(args)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestS117ConvergenceLeanR5)
    verbosity = 2 if ("-v" in args or "--verbose" in args) else 1
    runner = unittest.TextTestRunner(verbosity=verbosity)
    result = runner.run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
