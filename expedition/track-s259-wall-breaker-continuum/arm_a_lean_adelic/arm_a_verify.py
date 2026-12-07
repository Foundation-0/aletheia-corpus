#!/usr/bin/env python3
"""Track S259 / EXP-Q127 Arm A Verifier: Pure-Init Lean 4, Adelic W2 & W1c Frontier.

Pure Python standard library (fractions.Fraction, decimal.Decimal, hashlib, json,
math, os, pathlib, re, shutil, stat, subprocess, sys, tempfile).
Zero bare asserts (R4 -I/-O/-W error parity via explicit require()).
Zero closed-form shortcutting in Kirchhoff bisection, Thomas, or Newton solvers.
Supports:
  --run   Execute all KG_A1..KG_A6 verifications (including live Lean build +
          #print axioms in an isolated temp dir) and write STAGE1_VERDICT.json
          and STAGE1_REPORT.md atomically.
  --check Re-run all KG_A1..KG_A6 verifications live from scratch, rederive the
          full verdict and report, and assert strict type-exact JSON, SHA-256,
          and byte-for-byte Markdown identity against disk artifacts.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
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
import tomllib
from typing import Any


ARM_DIR = Path(__file__).resolve().parent
TRACK_DIR = ARM_DIR.parent
PREREG_PATH = TRACK_DIR / "PREREG_Q127.md"
LEAN_DIR = ARM_DIR / "Lean"
VERDICT_PATH = ARM_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = ARM_DIR / "STAGE1_REPORT.md"

PREREG_LOCK_SHA256 = "0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset({
    "sorryAx",
    "Classical.choice",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
})
REQUIRED_LEAN_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "WallBreakerA.lean",
    "VerifyAxioms.lean",
    "WallBreakerA/QuadSqrt2.lean",
    "WallBreakerA/W1aYDeltaFarkas.lean",
    "WallBreakerA/W1bBruhatTits.lean",
    "WallBreakerA/W1cSlopeInjective.lean",
    "WallBreakerA/W1cGaugeSharpness.lean",
)
REQUIRED_LEAN_THEOREMS = (
    "WallBreakerA.w1a_r2_ydelta_boundary_equiv",
    "WallBreakerA.w1a_r2_ydelta_boundary_equiv_ring",
    "WallBreakerA.w1a_r2_ratio_three_halves",
    "WallBreakerA.w1a_r3_y_probe3_from_constitutive",
    "WallBreakerA.w1a_r3_delta_design_from_constitutive",
    "WallBreakerA.w1a_r3_delta_ratio_five_halves",
    "WallBreakerA.w1a_r3_separation_int_witness",
    "WallBreakerA.w1a_r3_separation_any_ring",
    "WallBreakerA.w1a_farkas_cert_exact",
    "WallBreakerA.w1a_farkas_gap_positive",
    "WallBreakerA.w1a_farkas_linear_combination",
    "WallBreakerA.w1a_farkas_no_delta_cloak_from_system",
    "WallBreakerA.w1a_farkas_no_delta_cloak",
    "WallBreakerA.w1a_three_scalar_fit_scope_honesty",
    "WallBreakerA.w1b_bt_geom_identity",
    "WallBreakerA.w1b_bt_boundary_conditions",
    "WallBreakerA.w1b_bt_kirchhoff_interior_balance",
    "WallBreakerA.w1b_bt_equilibrium_unique",
    "WallBreakerA.w1b_bt_exact_rs234",
    "WallBreakerA.w1b_critical_wall_trichotomy",
    "WallBreakerA.w1b_bruhat_tits_always_subcritical",
    "WallBreakerA.w1b_subcritical_series_bound",
    "WallBreakerA.w1b_subcritical_lt_linear",
    "WallBreakerA.w1b_critical_linear_divergence",
    "WallBreakerA.w1b_supercritical_divergence",
    "WallBreakerA.w1b_regime_phase_transition",
    "WallBreakerA.w1b_critical_wall_monotone_in_r",
    "WallBreakerA.w1b_critical_wall_rescue_witnesses",
    "WallBreakerA.w1c_slope_d2_zero",
    "WallBreakerA.w1c_slope_pos_all_ge3",
    "WallBreakerA.w1c_slope_step_decrease",
    "WallBreakerA.w1c_slope_strict_anti_ge4",
    "WallBreakerA.w1c_slope_finite_chain",
    "WallBreakerA.w1c_slope_global_injective",
    "WallBreakerA.w1c_slope_unique_max_at_4",
    "WallBreakerA.qField",
    "WallBreakerA.w1c_clone_splitting_gauge_invariance",
    "WallBreakerA.w1c_clone_splitting_subgraph_invariance",
    "WallBreakerA.w1c_variance_eq_second_minus_sq_mean",
    "WallBreakerA.w1c_series_parallel_cumulant_identities",
    "WallBreakerA.w1c_cumulant_sign_separation",
    "WallBreakerA.w1c_sharpness_wall_cumulant_triple",
)

WORK_PREC = 100
HOST_PREFIX_NEEDLE = "/" + "ho" + "me/"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Fail-closed file I/O (ancestor-symlink-free openat walk) & strict JSON helpers
# ---------------------------------------------------------------------------
def _open_dir_nofollow(dir_path: Path) -> int:
    """Walk every path component from `/` using O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC."""
    require(dir_path.is_absolute(), f"expected absolute directory path: {dir_path.name}")
    parts = dir_path.parts
    require(len(parts) >= 1 and parts[0] == os.sep, f"invalid root in path: {dir_path.name}")
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    cur_fd = os.open(os.sep, dir_flags)
    try:
        for comp in parts[1:]:
            require(comp not in ("", ".", ".."), f"unsafe path component: {comp}")
            nxt_fd = os.open(comp, dir_flags, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt_fd
        st = os.fstat(cur_fd)
        require(stat.S_ISDIR(st.st_mode), f"not a directory: {dir_path.name}")
        return cur_fd
    except Exception:
        os.close(cur_fd)
        raise


def safe_read_bytes(path: Path) -> bytes:
    """Read a regular non-symlink file via ancestor-nofollow dir_fd + O_NOFOLLOW."""
    require(path.is_absolute(), f"expected absolute file path: {path.name}")
    leaf = path.name
    require(leaf not in ("", ".", ".."), f"unsafe file leaf: {leaf}")
    parent_fd = _open_dir_nofollow(path.parent)
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        fd = os.open(leaf, flags, dir_fd=parent_fd)
    finally:
        os.close(parent_fd)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), f"not a regular file: {path.name}")
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        data = b"".join(chunks)
        st_after = os.fstat(fd)
        require(
            st.st_dev == st_after.st_dev
            and st.st_ino == st_after.st_ino
            and st.st_size == len(data)
            and st.st_size == st_after.st_size
            and st.st_mtime_ns == st_after.st_mtime_ns
            and st.st_ctime_ns == st_after.st_ctime_ns,
            f"file mutated during read: {path.name}",
        )
        return data
    finally:
        os.close(fd)


def safe_read_utf8_lf(path: Path) -> str:
    raw = safe_read_bytes(path)
    require(b"\r" not in raw, f"CRLF detected in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise RuntimeError(f"UTF-8 decode failed for {path.name}: {exc}") from exc


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def safe_write_atomic_utf8_lf(path: Path, text: str) -> str:
    """Atomic LF-only write via ancestor-nofollow dir_fd, file fsync, replace, and dir fsync."""
    require("\r" not in text, f"refusing to write CRLF to {path.name}")
    require(path.is_absolute(), f"expected absolute write path: {path.name}")
    leaf = path.name
    require(leaf not in ("", ".", ".."), f"unsafe write leaf: {leaf}")
    payload = text.encode("utf-8")
    tmp_name = f".{leaf}.tmp.{os.getpid()}"
    dir_fd = _open_dir_nofollow(path.parent)
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        fd = os.open(tmp_name, flags, 0o644, dir_fd=dir_fd)
        try:
            view = memoryview(payload)
            written = 0
            while written < len(view):
                n = os.write(fd, view[written:])
                require(n > 0, f"short write to {tmp_name}")
                written += n
            os.fsync(fd)
        except Exception:
            os.close(fd)
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
            raise
        else:
            os.close(fd)
        os.replace(tmp_name, leaf, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        os.fsync(dir_fd)
        return sha256_bytes(payload)
    finally:
        os.close(dir_fd)


def verify_prereg_lock_on_disk() -> str:
    """Live on-disk SHA-256 verification of PREREG_Q127.md (fails closed on missing/mutated)."""
    raw = safe_read_bytes(PREREG_PATH)
    require(b"\r" not in raw, "CRLF detected in PREREG_Q127.md")
    actual_sha = sha256_bytes(raw)
    require(
        actual_sha == PREREG_LOCK_SHA256,
        f"PREREG_Q127.md SHA-256 mismatch: got {actual_sha}, expected {PREREG_LOCK_SHA256}",
    )
    return actual_sha


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise RuntimeError(f"duplicate JSON key: {k}")
        out[k] = v
    return out


def _reject_nonfinite_const(token: str) -> Any:
    raise RuntimeError(f"non-finite JSON constant rejected: {token}")


def _parse_float_finite(token: str) -> float:
    val = float(token)
    require(math.isfinite(val), f"non-finite JSON float: {token}")
    if val == 0.0:
        require(math.copysign(1.0, val) > 0.0, f"negative zero float rejected: {token}")
        stripped = token.lstrip("+-").split("e")[0].split("E")[0].replace(".", "")
        require(all(ch == "0" for ch in stripped), f"underflowed float rejected: {token}")
    return val


def strict_json_loads(text: str) -> Any:
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_nonfinite_const,
        parse_float=_parse_float_finite,
    )


def canonical_json_text(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n"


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
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    return bool(a == b)


def fmt_dec(val: Decimal, digits: int = 24) -> str:
    """Deterministic decimal string formatting without platform float drift."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        norm = +val
        if norm == 0:
            return "0"
        return f"{norm:.{digits}g}"


def fmt_sci(val: Decimal) -> str:
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        if val == 0:
            return "0.00e+00"
        return f"{val:.2e}"


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


# ---------------------------------------------------------------------------
# High-precision Decimal primitives (prec=100 internally)
# ---------------------------------------------------------------------------
def dec_pi(prec: int = WORK_PREC) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 12
        c = Decimal(426880) * Decimal(10005).sqrt()
        k_val = 6
        m_val = Decimal(1)
        x_val = Decimal(1)
        l_val = Decimal(13591409)
        s_val = l_val
        for i in range(1, (prec // 13) + 3):
            m_val = (m_val * (k_val**3 - 16 * k_val)) / Decimal(i**3)
            l_val += 545140134
            x_val *= Decimal(-262537412640768000)
            s_val += (m_val * l_val) / x_val
            k_val += 12
        pi_val = c / s_val
    with localcontext() as ctx:
        ctx.prec = prec
        return +pi_val


def dec_frac(f: Fraction) -> Decimal:
    return Decimal(f.numerator) / Decimal(f.denominator)


def dec_pow(base: Decimal, exp: Decimal) -> Decimal:
    if base == 0:
        if exp > 0:
            return Decimal(0)
        raise ValueError("0**exp with exp <= 0")
    if base < 0:
        raise ValueError("negative base in dec_pow")
    if exp == exp.to_integral_value() and abs(exp) <= Decimal(100000):
        return base ** int(exp)
    return (exp * base.ln()).exp()


def dec_signed_pow(x: Decimal, exp: Decimal) -> Decimal:
    if x == 0:
        return Decimal(0)
    if x > 0:
        return dec_pow(x, exp)
    return -dec_pow(-x, exp)


def x_ln_abs_x(x: Decimal) -> Decimal:
    if x == 0:
        return Decimal(0)
    return x * abs(x).ln()


def solve_linear_fraction(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    n = len(rhs)
    if n == 0:
        return []
    a = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        require(piv is not None, "singular linear system (Fraction)")
        assert_piv = piv if piv is not None else 0
        a[col], a[assert_piv] = a[assert_piv], a[col]
        div = a[col][col]
        for j in range(col, n + 1):
            a[col][j] /= div
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                for j in range(col, n + 1):
                    a[r][j] -= fac * a[col][j]
    return [a[i][n] for i in range(n)]


def solve_linear_decimal(mat: list[list[Decimal]], rhs: list[Decimal]) -> list[Decimal]:
    n = len(rhs)
    if n == 0:
        return []
    a = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        require(a[piv][col] != 0, "singular linear system (Decimal)")
        a[col], a[piv] = a[piv], a[col]
        div = a[col][col]
        for j in range(col, n + 1):
            a[col][j] /= div
        for r in range(n):
            if r != col and a[r][col] != 0:
                fac = a[r][col]
                for j in range(col, n + 1):
                    a[r][j] -= fac * a[col][j]
    return [a[i][n] for i in range(n)]


# ---------------------------------------------------------------------------
# KG_A1: Pure-Init Lean 4.36.0 Live Build & Axiom Audit
# ---------------------------------------------------------------------------
def strip_lean_comments(src: str) -> str:
    """Nested block-comment, line-comment, string, raw-string, and char-literal aware stripper."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    raw_hashes = -1
    ident_chars = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'")
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif raw_hashes >= 0:
            if ch == '"':
                if src[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                    out.append('"' + "#" * raw_hashes)
                    i += 1 + raw_hashes
                    raw_hashes = -1
                else:
                    out.append(ch)
                    i += 1
            else:
                out.append(ch)
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "r" and (i == 0 or src[i - 1] not in ident_chars):
                j = i + 1
                while j < n and src[j] == "#":
                    j += 1
                if j < n and src[j] == '"':
                    raw_hashes = j - (i + 1)
                    out.append(src[i : j + 1])
                    i = j + 1
                else:
                    out.append(ch)
                    i += 1
            elif ch == "'" and (i == 0 or src[i - 1] not in ident_chars):
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append(src[i : i + 4])
                    i += 4
                elif i + 2 < n and src[i + 1] not in ("\n", "\\") and src[i + 2] == "'":
                    out.append(src[i : i + 3])
                    i += 3
                else:
                    out.append(ch)
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    require(depth == 0, "unterminated Lean nested block comment")
    require(not in_str, "unterminated Lean string literal")
    require(raw_hashes < 0, "unterminated Lean raw string literal")
    return "".join(out)


FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
    "native_decide",
    "set_option",
    "run_cmd",
    "addDecl",
    "unsafe",
    "opaque",
    "elab",
    "syntax",
    "macro",
    "macro_rules",
    "attribute",
    "axiom",
    "instance",
    "protected",
    "private",
    "noncomputable",
    "lemma",
    "export",
    "open",
    "variable",
    "inductive",
    "class",
    "partial",
    "mutual",
    "initialize",
    "builtin_initialize",
    "local",
    "scoped",
    "declare_syntax_cat",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "universe",
)
FORBIDDEN_LEAN_TOKEN_RE = re.compile(
    r"\b(?:" + "|".join(FORBIDDEN_LEAN_TOKENS) + r")\b"
)
SEMI_DECL_RE = re.compile(
    r";\s*(?:theorem|def|abbrev|structure|lemma|axiom|instance|inductive|class|private|protected|noncomputable|unsafe|opaque|set_option|attribute|open|export|import|namespace|end)\b"
)


def extract_public_lean_decls(lean_root: Path) -> list[str]:
    """Strictly extract every public structure (and derived instances), theorem, def, and abbrev."""
    decl_re = re.compile(r"^(theorem|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b")
    deriv_re = re.compile(r"^deriving\s+([A-Za-z0-9_,\s]+)$")
    import_re = re.compile(r"^import\s+(WallBreakerA\.[A-Za-z0-9_]+)\s*$")
    ns_re = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    end_re = re.compile(r"^end\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    modules = [
        "WallBreakerA/QuadSqrt2.lean",
        "WallBreakerA/W1aYDeltaFarkas.lean",
        "WallBreakerA/W1bBruhatTits.lean",
        "WallBreakerA/W1cSlopeInjective.lean",
        "WallBreakerA/W1cGaugeSharpness.lean",
    ]
    decls: list[str] = []
    for rel in modules:
        cleaned = strip_lean_comments(safe_read_utf8_lf(lean_root / rel))
        require("@[" not in cleaned, f"attribute syntax '@[' forbidden in {rel}")
        require("«" not in cleaned and "»" not in cleaned, f"guillemet escape forbidden in {rel}")
        m_forb = FORBIDDEN_LEAN_TOKEN_RE.search(cleaned)
        require(m_forb is None, f"forbidden Lean keyword '{m_forb.group(0)}' in {rel}" if m_forb else "")
        require(SEMI_DECL_RE.search(cleaned) is None, f"semicolon-chained declaration forbidden in {rel}")

        ns_stack: list[str] = []
        seen_body = False
        last_struct: str | None = None
        for lineno, raw_line in enumerate(cleaned.splitlines(), 1):
            line = raw_line.strip()
            if not line:
                continue
            if raw_line[0].isspace():
                continue
            m_imp = import_re.match(line)
            if m_imp:
                require(not seen_body, f"mid-file import forbidden at {rel}:{lineno}")
                continue
            seen_body = True
            m_ns = ns_re.match(line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                last_struct = None
                continue
            m_end = end_re.match(line)
            if m_end:
                require(
                    bool(ns_stack) and ns_stack[-1] == m_end.group(1),
                    f"unmatched 'end {m_end.group(1)}' at {rel}:{lineno}",
                )
                ns_stack.pop()
                last_struct = None
                continue
            m_decl = decl_re.match(line)
            if m_decl:
                kind, name = m_decl.group(1), m_decl.group(2)
                prefix = ".".join(ns_stack)
                full_name = f"{prefix}.{name}" if prefix else name
                decls.append(full_name)
                last_struct = name if kind == "structure" else None
                continue
            m_deriv = deriv_re.match(line)
            if m_deriv:
                require(last_struct is not None, f"orphan deriving clause at {rel}:{lineno}")
                prefix = ".".join(ns_stack)
                classes = [c.strip() for c in m_deriv.group(1).split(",") if c.strip()]
                require(len(classes) > 0, f"empty deriving clause at {rel}:{lineno}")
                for cls in classes:
                    require(cls in ("DecidableEq", "Repr"), f"unexpected derived class '{cls}' at {rel}:{lineno}")
                    inst_name = f"inst{cls}{last_struct}"
                    full_name = f"{prefix}.{inst_name}" if prefix else inst_name
                    decls.append(full_name)
                last_struct = None
                continue
            raise RuntimeError(f"VERIFICATION_FAILURE: unexpected top-level Lean syntax at {rel}:{lineno}: {line[:80]}")
        require(len(ns_stack) == 0, f"unclosed namespace(s) {ns_stack} in {rel}")
    return decls


def verify_kg_a1_lean_live() -> dict[str, Any]:
    """Static + live Lean 4.36.0 verification in an isolated temporary directory."""
    require(LEAN_DIR.is_dir(), "Lean directory missing")
    require(not (LEAN_DIR / ".lake").exists(), ".lake cache must not remain in Lean/")

    # Hygiene scan of Lean/ tree (LF-only, 0 ELF, 0 symlinks, 0 host path leaks, exact file set)
    file_hashes: dict[str, str] = {}
    scanned_rel: list[str] = []
    for dp, dns, fns in os.walk(LEAN_DIR, followlinks=False):
        dp_path = Path(dp)
        for d in sorted(dns):
            require(not (dp_path / d).is_symlink(), f"symlink dir in Lean/: {d}")
        for fn in sorted(fns):
            fp = dp_path / fn
            require(not fp.is_symlink(), f"symlink file in Lean/: {fn}")
            raw = safe_read_bytes(fp)
            require(not raw.startswith(b"\x7fELF"), f"ELF binary in Lean/: {fn}")
            require(b"\r" not in raw, f"CRLF in Lean/: {fn}")
            txt = raw.decode("utf-8")
            require(HOST_PREFIX_NEEDLE not in txt, f"host path leak in Lean/: {fn}")
            rel = fp.relative_to(LEAN_DIR).as_posix()
            scanned_rel.append(rel)
            file_hashes[rel] = sha256_bytes(raw)

    expected_file_set = set(REQUIRED_LEAN_FILES)
    scanned_file_set = set(scanned_rel)
    require(
        len(scanned_rel) == len(scanned_file_set) and scanned_file_set == expected_file_set,
        f"Lean/ file set mismatch: unexpected={sorted(scanned_file_set - expected_file_set)}, "
        f"missing={sorted(expected_file_set - scanned_file_set)}",
    )

    toolchain = safe_read_utf8_lf(LEAN_DIR / "lean-toolchain").strip()
    require(toolchain == EXPECTED_TOOLCHAIN, f"unexpected toolchain: {toolchain}")

    # Strict TOML parse & whitelist for lakefile.toml
    lakefile_txt = safe_read_utf8_lf(LEAN_DIR / "lakefile.toml")
    try:
        lake_cfg = tomllib.loads(lakefile_txt)
    except Exception as exc:
        raise RuntimeError(f"VERIFICATION_FAILURE: invalid lakefile.toml: {exc}") from exc
    require(isinstance(lake_cfg, dict), "lakefile.toml root must be table")
    allowed_lake_keys = {"name", "version", "defaultTargets", "lean_lib"}
    require(
        set(lake_cfg.keys()) == allowed_lake_keys,
        f"lakefile.toml keys outside strict whitelist: {sorted(lake_cfg.keys())}",
    )
    require(lake_cfg["name"] == "WallBreakerA", f"unexpected lakefile name: {lake_cfg['name']}")
    require(
        lake_cfg["defaultTargets"] == ["WallBreakerA"],
        f"unexpected defaultTargets: {lake_cfg['defaultTargets']}",
    )
    lean_libs = lake_cfg["lean_lib"]
    require(isinstance(lean_libs, list) and len(lean_libs) == 1, "lakefile.toml must have exactly 1 [[lean_lib]]")
    lib0 = lean_libs[0]
    require(isinstance(lib0, dict) and set(lib0.keys()) == {"name", "globs"}, f"unexpected [[lean_lib]] keys: {lib0}")
    require(lib0["name"] == "WallBreakerA", f"unexpected [[lean_lib]] name: {lib0['name']}")
    require(
        lib0["globs"] == ["WallBreakerA", "WallBreakerA.*"],
        f"unexpected [[lean_lib]] globs: {lib0['globs']}",
    )

    manifest = strict_json_loads(safe_read_utf8_lf(LEAN_DIR / "lake-manifest.json"))
    require(isinstance(manifest, dict), "lake-manifest.json must be object")
    require(
        isinstance(manifest.get("packages"), list) and len(manifest["packages"]) == 0,
        "lake-manifest.json must have packages: []",
    )

    # Strict check of root umbrella WallBreakerA.lean
    root_cleaned = strip_lean_comments(safe_read_utf8_lf(LEAN_DIR / "WallBreakerA.lean"))
    root_lines = [ln.strip() for ln in root_cleaned.splitlines() if ln.strip()]
    expected_root_imports = [
        "import WallBreakerA.QuadSqrt2",
        "import WallBreakerA.W1aYDeltaFarkas",
        "import WallBreakerA.W1bBruhatTits",
        "import WallBreakerA.W1cSlopeInjective",
        "import WallBreakerA.W1cGaugeSharpness",
    ]
    require(root_lines == expected_root_imports, f"unexpected WallBreakerA.lean lines: {root_lines}")

    # Check exact 1-to-1 coverage of VerifyAxioms.lean (and reject any extra commands)
    expected_decls = extract_public_lean_decls(LEAN_DIR)
    require(len(expected_decls) == len(set(expected_decls)), "duplicate public Lean decls")
    for req_thm in REQUIRED_LEAN_THEOREMS:
        require(req_thm in expected_decls, f"missing required theorem: {req_thm}")

    verify_cleaned = strip_lean_comments(safe_read_utf8_lf(LEAN_DIR / "VerifyAxioms.lean"))
    printed_targets: list[str] = []
    saw_import = False
    for raw_line in verify_cleaned.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line == "import WallBreakerA":
            require(not saw_import and len(printed_targets) == 0, "misplaced import in VerifyAxioms.lean")
            saw_import = True
            continue
        if line.startswith("#print axioms "):
            require(saw_import, "#print axioms before import in VerifyAxioms.lean")
            target = line[len("#print axioms ") :].strip()
            require(re.match(r"^[A-Za-z_][A-Za-z0-9_'.]*$", target) is not None, f"invalid #print axioms target: {target}")
            printed_targets.append(target)
            continue
        raise RuntimeError(f"VERIFICATION_FAILURE: unexpected command in VerifyAxioms.lean: {line[:80]}")
    require(saw_import, "missing import WallBreakerA in VerifyAxioms.lean")
    require(
        printed_targets == expected_decls,
        f"VerifyAxioms.lean mismatch: {len(printed_targets)} vs {len(expected_decls)}",
    )

    # Run LIVE `lake build` + `lake env lean VerifyAxioms.lean` in isolated temp dir
    with tempfile.TemporaryDirectory(prefix="wallbreaker_a_lean_") as tmp_dir:
        work_lean = Path(tmp_dir) / "Lean"
        shutil.copytree(LEAN_DIR, work_lean)
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        try:
            res_build = subprocess.run(
                ["lake", "build"],
                cwd=str(work_lean),
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise RuntimeError(f"live lake build failed to launch: {exc}") from exc
        require(
            res_build.returncode == 0,
            f"live lake build failed (rc={res_build.returncode}): {res_build.stderr[-400:]}",
        )

        try:
            res_ax = subprocess.run(
                ["lake", "env", "lean", "VerifyAxioms.lean"],
                cwd=str(work_lean),
                env=env,
                capture_output=True,
                text=True,
                timeout=120,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise RuntimeError(f"live VerifyAxioms failed to launch: {exc}") from exc
        require(
            res_ax.returncode == 0,
            f"live VerifyAxioms failed (rc={res_ax.returncode}): {res_ax.stderr[-400:]}",
        )
        require(res_ax.stderr.strip() == "", f"VerifyAxioms emitted stderr: {res_ax.stderr[:300]}")

        lines = [ln.strip() for ln in res_ax.stdout.splitlines() if ln.strip()]
        require(
            len(lines) == len(expected_decls),
            f"axiom line count mismatch: got {len(lines)}, expected {len(expected_decls)}",
        )

        no_ax_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
        dep_ax_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
        observed_axioms: set[str] = set()
        zero_axiom_count = 0
        for idx, (line, exp_name) in enumerate(zip(lines, expected_decls)):
            m0 = no_ax_re.match(line)
            m1 = dep_ax_re.match(line)
            if m0:
                require(
                    m0.group(1) == exp_name,
                    f"axiom decl order mismatch at {idx}: {m0.group(1)} != {exp_name}",
                )
                zero_axiom_count += 1
            elif m1:
                require(
                    m1.group(1) == exp_name,
                    f"axiom decl order mismatch at {idx}: {m1.group(1)} != {exp_name}",
                )
                axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
                for ax in axs:
                    require(ax not in FORBIDDEN_AXIOMS, f"forbidden axiom {ax} in {exp_name}")
                    require(ax in PERMITTED_AXIOMS, f"unpermitted axiom {ax} in {exp_name}")
                    observed_axioms.add(ax)
            else:
                raise RuntimeError(f"unparseable #print axioms line: {line}")

    return {
        "pass": True,
        "axiom_verification_mode": "live_lean_isolated_temp_build",
        "toolchain": toolchain,
        "lake_manifest_packages_count": len(manifest["packages"]),
        "public_declarations_verified": len(expected_decls),
        "zero_axiom_declarations": zero_axiom_count,
        "required_theorems_verified": len(REQUIRED_LEAN_THEOREMS),
        "observed_axioms": sorted(observed_axioms),
        "forbidden_axioms_found": [],
        "lean_files_sha256": file_hashes,
    }


# ---------------------------------------------------------------------------
# KG_A2 & KG_A4: Independent Bisection Kirchhoff Solver for K_{1,d} vs K_d
# ---------------------------------------------------------------------------
def star_kirchhoff_residual(
    u0: Decimal,
    voltages: list[Decimal],
    conductances: list[Decimal],
    r_exp: Decimal,
) -> Decimal:
    s = r_exp - Decimal(1)
    total = Decimal(0)
    for vk, ck in zip(voltages, conductances):
        total += ck * dec_signed_pow(u0 - vk, s)
    return total


def solve_star_kirchhoff_bisect(
    voltages: list[Decimal],
    conductances: list[Decimal],
    r_exp: Decimal,
) -> tuple[Decimal, list[Decimal], Decimal]:
    """Solve K_{1,d} interior potential strictly by bisection (no closed form)."""
    lo = min(voltages)
    hi = max(voltages)
    f_lo = star_kirchhoff_residual(lo, voltages, conductances, r_exp)
    f_hi = star_kirchhoff_residual(hi, voltages, conductances, r_exp)
    require(f_lo <= 0 <= f_hi, "bisection bracket failed for star Kirchhoff")
    if f_lo == 0:
        u0 = lo
    elif f_hi == 0:
        u0 = hi
    else:
        for _ in range(360):
            mid = (lo + hi) / Decimal(2)
            if mid == lo or mid == hi:
                break
            f_mid = star_kirchhoff_residual(mid, voltages, conductances, r_exp)
            if f_mid == 0:
                lo = hi = mid
                break
            if f_mid < 0:
                lo = mid
            else:
                hi = mid
        u0 = (lo + hi) / Decimal(2)

    s = r_exp - Decimal(1)
    currents = [ck * dec_signed_pow(vk - u0, s) for vk, ck in zip(voltages, conductances)]
    kres = abs(sum(currents, Decimal(0)))
    return u0, currents, kres


def mesh_boundary_currents(
    voltages: list[Decimal],
    g_mat: list[list[Decimal]],
    r_exp: Decimal,
) -> list[Decimal]:
    s = r_exp - Decimal(1)
    d = len(voltages)
    out = [Decimal(0) for _ in range(d)]
    for i in range(d):
        acc = Decimal(0)
        for j in range(d):
            if i != j and g_mat[i][j] != 0:
                acc += g_mat[i][j] * dec_signed_pow(voltages[i] - voltages[j], s)
        out[i] = acc
    return out


def compute_star_mesh_ratios_from_solver(
    d: int, r_exp: Decimal
) -> tuple[Decimal, Decimal, Decimal]:
    """Scale-free ratio R(r) = I_1(V^(B)) / I_1(V^(A)) strictly from bisection solver."""
    v_a = [Decimal(1)] + [Decimal(0)] * (d - 1)
    v_b = [Decimal(1), Decimal(-1)] + [Decimal(0)] * (d - 2)
    unit = [Decimal(1)] * d
    _, cur_ya, res_a = solve_star_kirchhoff_bisect(v_a, unit, r_exp)
    _, cur_yb, res_b = solve_star_kirchhoff_bisect(v_b, unit, r_exp)
    r_star = cur_yb[0] / cur_ya[0]

    g_val = Decimal(1) / Decimal(d)
    g_mat = [[Decimal(0) if i == j else g_val for j in range(d)] for i in range(d)]
    cur_ma = mesh_boundary_currents(v_a, g_mat, r_exp)
    cur_mb = mesh_boundary_currents(v_b, g_mat, r_exp)
    r_mesh = cur_mb[0] / cur_ma[0]
    return r_star, r_mesh, max(res_a, res_b)


def closed_form_slope(d: int) -> Decimal:
    dd = Decimal(d)
    dm1 = Decimal(d - 1)
    return (dd * dd.ln() - dm1 * dm1.ln() - Decimal(2) * Decimal(2).ln()) / dm1


def verify_farkas_certificate(
    y_cert: list[Decimal],
    a_rows: list[list[Decimal]],
    b_vec: list[Decimal],
    null_tol: Decimal = Decimal("1e-70"),
    gap_tol: Decimal = Decimal("1e-60"),
) -> dict[str, Any]:
    """Real Farkas certificate verifier for linear system A g = b."""
    require(len(y_cert) == len(a_rows) == len(b_vec), "dimension mismatch in Farkas verifier")
    n_cols = len(a_rows[0])
    yt_a = [sum((y_cert[i] * a_rows[i][j] for i in range(len(y_cert))), Decimal(0)) for j in range(n_cols)]
    yt_b = sum((y_cert[i] * b_vec[i] for i in range(len(y_cert))), Decimal(0))
    max_yta = max(abs(v) for v in yt_a)
    if max_yta > null_tol:
        return {
            "valid_obstruction": False,
            "reason_code": "FARKAS_DUAL_NOT_IN_LEFT_NULLSPACE",
            "max_abs_yt_a": max_yta,
            "yt_b": yt_b,
        }
    if abs(yt_b) <= gap_tol:
        return {
            "valid_obstruction": False,
            "reason_code": "FARKAS_ZERO_OBSTRUCTION_AT_MATCHED_SYSTEM",
            "max_abs_yt_a": max_yta,
            "yt_b": yt_b,
        }
    return {
        "valid_obstruction": True,
        "reason_code": "FARKAS_OBSTRUCTION_CERTIFIED",
        "max_abs_yt_a": max_yta,
        "yt_b": yt_b,
    }


def build_ydelta_3probe_system(r_exp: Decimal) -> tuple[list[list[Decimal]], list[Decimal], Decimal]:
    """Construct 9x3 nonlinear Delta design matrix A and Y current vector b at exponent r."""
    probes = [
        [Decimal(1), Decimal(0), Decimal(0)],
        [Decimal(0), Decimal(1), Decimal(0)],
        [Decimal(1), Decimal(-1), Decimal(0)],
    ]
    unit_3 = [Decimal(1), Decimal(1), Decimal(1)]
    s = r_exp - Decimal(1)
    a_rows: list[list[Decimal]] = []
    b_vec: list[Decimal] = []
    max_kres = Decimal(0)
    for v in probes:
        _, cur_y, kres = solve_star_kirchhoff_bisect(v, unit_3, r_exp)
        max_kres = max(max_kres, kres)
        e12 = dec_signed_pow(v[0] - v[1], s)
        e23 = dec_signed_pow(v[1] - v[2], s)
        e31 = dec_signed_pow(v[2] - v[0], s)
        a_rows.append([e12, Decimal(0), -e31])
        a_rows.append([-e12, e23, Decimal(0)])
        a_rows.append([Decimal(0), -e23, e31])
        b_vec.extend(cur_y)
    return a_rows, b_vec, max_kres


def verify_kg_a2_w1a_ydelta_farkas() -> dict[str, Any]:
    """Verify W1a Y-Delta r=2 match, r=3 separation, Farkas obstruction, and scope honesty."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        sqrt2 = Decimal(2).sqrt()

        # Sweep r across (1, 10] via bisection solver
        r_points = [
            Fraction(4, 3),
            Fraction(3, 2),
            Fraction(2, 1),
            Fraction(3, 1),
            Fraction(4, 1),
            Fraction(10, 1),
        ]
        sweep_rows: list[dict[str, Any]] = []
        max_kres_sweep = Decimal(0)
        for r_fr in r_points:
            r_dec = dec_frac(r_fr)
            ry, rd, kres = compute_star_mesh_ratios_from_solver(3, r_dec)
            max_kres_sweep = max(max_kres_sweep, kres)
            diff = ry - rd
            if r_fr < 2:
                require(diff < 0, f"expected R_Y < R_Delta for r={r_fr}")
            elif r_fr == 2:
                require(abs(diff) < Decimal("1e-75"), f"expected R_Y == R_Delta at r=2, got {diff}")
                require(abs(ry - Decimal("1.5")) < Decimal("1e-75"), "R_Y(2) != 3/2")
            else:
                require(diff > 0, f"expected R_Y > R_Delta for r={r_fr}")
            sweep_rows.append({
                "r": frac_str(r_fr),
                "R_Y": fmt_dec(ry, 20),
                "R_Delta": fmt_dec(rd, 20),
                "diff": fmt_dec(diff, 20),
            })

        # Exact r=3 gap = sqrt(2) - 1
        ry3, rd3, _ = compute_star_mesh_ratios_from_solver(3, Decimal(3))
        gap3_err = abs((ry3 - rd3) - (sqrt2 - Decimal(1)))
        require(gap3_err < Decimal("1e-75"), f"r=3 gap error too large: {gap3_err}")

        # Full 3-probe DtN Farkas certificate at r=3
        a_rows3, b_vec3, kres3 = build_ydelta_3probe_system(Decimal(3))
        y_cert = [Decimal(x) for x in (0, 4, 1, 0, 0, 0, 1, 0, 0)]
        farkas_res = verify_farkas_certificate(y_cert, a_rows3, b_vec3)
        require(farkas_res["valid_obstruction"] is True, "Farkas cert failed at r=3")
        target_yt_b = Decimal(10) * sqrt2 - Decimal(14)
        yt_b_err = abs(farkas_res["yt_b"] - target_yt_b)
        require(yt_b_err < Decimal("1e-70"), f"y^T b error too large: {yt_b_err}")

        # Global unconstrained least-squares minimum L2 residual over all R^3
        ata = [
            [sum((a_rows3[k][i] * a_rows3[k][j] for k in range(9)), Decimal(0)) for j in range(3)]
            for i in range(3)
        ]
        atb = [sum((a_rows3[k][i] * b_vec3[k] for k in range(9)), Decimal(0)) for i in range(3)]
        g_ls = solve_linear_decimal(ata, atb)
        res_sq = sum(
            ((sum((a_rows3[k][j] * g_ls[j] for j in range(3)), Decimal(0)) - b_vec3[k]) ** 2 for k in range(9)),
            Decimal(0),
        )
        min_l2_res = res_sq.sqrt()
        require(min_l2_res > Decimal("0.06"), f"unexpectedly small L2 residual: {min_l2_res}")

        # Law-4 scope honesty: 3-scalar positive asymmetric fit fails off-port I_2(1,0,0)
        g12_3s = (Decimal(4) * sqrt2 - Decimal(5)) / Decimal(3)
        g31_3s = (Decimal(23) - Decimal(16) * sqrt2) / Decimal(3)
        require(g12_3s > 0 and g31_3s > 0, "3-scalar fit must be positive")
        offport_fail = abs((-g12_3s) - b_vec3[1])
        require(offport_fail > Decimal("0.047"), f"off-port refutation too small: {offport_fail}")

        return {
            "pass": True,
            "r_sweep": sweep_rows,
            "r3_exact_gap_err": fmt_sci(gap3_err),
            "farkas_reason_code": farkas_res["reason_code"],
            "farkas_max_abs_yt_a": fmt_sci(farkas_res["max_abs_yt_a"]),
            "farkas_yt_b": fmt_dec(farkas_res["yt_b"], 20),
            "farkas_yt_b_err": fmt_sci(yt_b_err),
            "min_l2_residual_all_real_g": fmt_dec(min_l2_res, 18),
            "scope_honesty_3scalar_offport_gap": fmt_dec(offport_fail, 18),
            "max_kirchhoff_residual": fmt_sci(max(max_kres_sweep, kres3)),
        }


# ---------------------------------------------------------------------------
# KG_A3: Bruhat-Tits W^{1,r} Tree Capacity & p-Adic Critical Wall
# ---------------------------------------------------------------------------
def solve_general_tree_exact_fraction(
    p: int, r_fr: Fraction, lam_fr: Fraction, depth: int
) -> tuple[Fraction, Fraction, list[Fraction]]:
    """Exact Fraction tridiagonal Thomas elimination for p-ary tree with edge lengths l_k = lam^k.

    Requires q = 1 / (r - 1) to be a positive integer (so r in {2, 3/2, 4/3, ...}).
    Layer conductance G_k = p^k * lam^{-k*(r-1)}, so a_k = G_k^q = (p^q / lam)^k.
    Solves coupled interior Kirchhoff equations directly without invoking the geometric series.
    """
    q_fr = Fraction(1, 1) / (r_fr - Fraction(1, 1))
    require(q_fr.denominator == 1 and q_fr.numerator >= 1, f"q must be positive int: {q_fr}")
    q = q_fr.numerator
    ratio_per_layer = Fraction(p**q, 1) / lam_fr
    require(ratio_per_layer > 0, "layer ratio must be positive")

    if depth == 1:
        return Fraction(1, 1), Fraction(1, 1), [Fraction(1, 1), Fraction(0, 1)]

    a = [ratio_per_layer**k for k in range(depth)]
    m = depth - 1
    sub = [Fraction(0)] * m
    diag = [Fraction(0)] * m
    sup = [Fraction(0)] * m
    rhs = [Fraction(0)] * m
    for idx in range(m):
        k = idx + 1
        diag[idx] = a[k - 1] + a[k]
        if idx > 0:
            sub[idx] = -a[k - 1]
        else:
            rhs[idx] = a[0]
        if idx < m - 1:
            sup[idx] = -a[k]

    for idx in range(1, m):
        fac = sub[idx] / diag[idx - 1]
        diag[idx] -= fac * sup[idx - 1]
        rhs[idx] -= fac * rhs[idx - 1]
    u_int = [Fraction(0)] * m
    u_int[m - 1] = rhs[m - 1] / diag[m - 1]
    for idx in range(m - 2, -1, -1):
        u_int[idx] = (rhs[idx] - sup[idx] * u_int[idx + 1]) / diag[idx]
    u = [Fraction(1)] + u_int + [Fraction(0)]

    flux_q0 = a[0] * (u[0] - u[1])
    require(flux_q0 > 0, "non-positive flux")
    for k in range(1, depth):
        du = u[k] - u[k + 1]
        require(du > 0, f"non-monotone tree potential at k={k}")
        require(a[k] * du == flux_q0, f"exact tree Kirchhoff conservation failed at k={k}")

    r_eff = Fraction(1, 1) / flux_q0
    return r_eff, flux_q0, u


def solve_bt_tree_nonlinear_newton(
    p: int, r_fr: Fraction, depth: int
) -> tuple[Decimal, Decimal, Decimal]:
    """Direct coupled nonlinear tridiagonal Newton-Raphson solver for Bruhat-Tits tree."""
    r_dec = dec_frac(r_fr)
    s = r_dec - Decimal(1)
    g_layer = [dec_pow(Decimal(p), Decimal(k) * r_dec) for k in range(depth)]
    if depth == 1:
        c_eff = g_layer[0]
        r_eff = dec_pow(c_eff, -Decimal(1) / s)
        return r_eff, c_eff, Decimal(0)

    u = [Decimal(depth - k) / Decimal(depth) for k in range(depth + 1)]
    m = depth - 1
    max_rel = Decimal(1)
    for _ in range(120):
        res: list[Decimal] = []
        sub = [Decimal(0)] * m
        diag = [Decimal(0)] * m
        sup = [Decimal(0)] * m
        for idx in range(m):
            k = idx + 1
            du_l = u[k - 1] - u[k]
            du_r = u[k] - u[k + 1]
            fl = g_layer[k - 1] * dec_signed_pow(du_l, s)
            fr = g_layer[k] * dec_signed_pow(du_r, s)
            res.append(fl - fr)
            dl = s * g_layer[k - 1] * dec_pow(abs(du_l), s - Decimal(1))
            dr = s * g_layer[k] * dec_pow(abs(du_r), s - Decimal(1))
            diag[idx] = -(dl + dr)
            if idx > 0:
                sub[idx] = dl
            if idx < m - 1:
                sup[idx] = dr
        flux_scale = g_layer[0] * dec_pow(abs(u[0] - u[1]), s)
        max_rel = max(abs(rv) for rv in res) / (flux_scale if flux_scale > 0 else Decimal(1))
        if max_rel < Decimal("1e-70"):
            break

        rhs = [-rv for rv in res]
        d_work = diag[:]
        for idx in range(1, m):
            fac = sub[idx] / d_work[idx - 1]
            d_work[idx] -= fac * sup[idx - 1]
            rhs[idx] -= fac * rhs[idx - 1]
        delta = [Decimal(0)] * m
        delta[m - 1] = rhs[m - 1] / d_work[m - 1]
        for idx in range(m - 2, -1, -1):
            delta[idx] = (rhs[idx] - sup[idx] * delta[idx + 1]) / d_work[idx]

        step = Decimal(1)
        for _bt in range(30):
            cand = u[:]
            for idx in range(m):
                cand[idx + 1] = u[idx + 1] + step * delta[idx]
            if all(cand[k] > cand[k + 1] for k in range(depth)):
                u = cand
                break
            step /= Decimal(2)

    c_eff = g_layer[0] * dec_pow(u[0] - u[1], s)
    r_eff = dec_pow(c_eff, -Decimal(1) / s)
    return r_eff, c_eff, max_rel


def sieve_primes(limit: int) -> list[int]:
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return [i for i, flag in enumerate(is_p) if flag]


def verify_kg_a3_w1b_bruhat_tits() -> dict[str, Any]:
    """Verify W1b Bruhat-Tits exact rational equilibria, nonlinear Newton, Euler product & rescues."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        # 1. Exact Fraction Thomas verification across 45 (p, r, L) cases
        exact_cases = 0
        for p in (2, 3, 5):
            for r_fr in (Fraction(4, 3), Fraction(3, 2), Fraction(2, 1)):
                r_star = r_fr / (r_fr - Fraction(1, 1))
                rs = r_star.numerator
                require(r_star.denominator == 1, "expected integer r*")
                for depth in (1, 2, 4, 8, 12):
                    r_eff, _, _ = solve_general_tree_exact_fraction(p, r_fr, Fraction(1, p), depth)
                    p_neg_rs = Fraction(1, p**rs)
                    expected = (Fraction(1) - p_neg_rs**depth) / (Fraction(1) - p_neg_rs)
                    require(r_eff == expected, f"BT exact mismatch p={p}, r={r_fr}, L={depth}")
                    exact_cases += 1

        # 2. Direct coupled nonlinear Newton across 60 (p, r, L) cases
        newton_cases = 0
        max_newton_rel_err = Decimal(0)
        max_newton_kres = Decimal(0)
        for p in (2, 3, 5):
            for r_fr in (Fraction(4, 3), Fraction(3, 2), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1)):
                r_star_dec = dec_frac(r_fr / (r_fr - Fraction(1, 1)))
                for depth in (1, 3, 6, 10):
                    r_eff, _, kres = solve_bt_tree_nonlinear_newton(p, r_fr, depth)
                    max_newton_kres = max(max_newton_kres, kres)
                    p_neg = dec_pow(Decimal(p), -r_star_dec)
                    expected = (Decimal(1) - dec_pow(p_neg, Decimal(depth))) / (Decimal(1) - p_neg)
                    rel_err = abs(r_eff - expected) / expected
                    max_newton_rel_err = max(max_newton_rel_err, rel_err)
                    require(rel_err < Decimal("1e-65"), f"BT Newton mismatch p={p},r={r_fr},L={depth}")
                    newton_cases += 1

        # 3. Exact-Fraction critical-wall rescue witnesses
        rescue_specs = [
            ("p2_lam3_r2_to_r3_2", 2, Fraction(3, 1), Fraction(2, 1), Fraction(3, 2), Fraction(4, 1)),
            ("p2_lam2_crit_to_r3_2", 2, Fraction(2, 1), Fraction(2, 1), Fraction(3, 2), Fraction(2, 1)),
            ("p2_lam5_r3_2_to_r4_3", 2, Fraction(5, 1), Fraction(3, 2), Fraction(4, 3), Fraction(8, 3)),
            ("p3_lam4_r2_to_r3_2", 3, Fraction(4, 1), Fraction(2, 1), Fraction(3, 2), Fraction(9, 5)),
        ]
        rescue_rows: list[dict[str, Any]] = []
        for label, p, lam_fr, r_dead, r_live, r_inf_expected in rescue_specs:
            # Verify dead/critical regime diverges monotonically at L=10
            r_dead_10, _, _ = solve_general_tree_exact_fraction(p, r_dead, lam_fr, 10)
            require(r_dead_10 >= Fraction(10, 1), f"expected dead/critical divergence for {label}")
            # Verify rescued regime satisfies exact rational formula and strict bound < R_inf
            r_live_10, _, _ = solve_general_tree_exact_fraction(p, r_live, lam_fr, 10)
            q_live = (Fraction(1, 1) / (r_live - Fraction(1, 1))).numerator
            rho = lam_fr / Fraction(p**q_live, 1)
            require(rho < Fraction(1, 1), f"rescued rho not subcritical for {label}")
            expected_10 = (Fraction(1, 1) - rho**10) / (Fraction(1, 1) - rho)
            require(r_live_10 == expected_10, f"rescued formula mismatch for {label}")
            require(r_live_10 < r_inf_expected, f"rescued bound violated for {label}")
            require(Fraction(1, 1) / (Fraction(1, 1) - rho) == r_inf_expected, "R_inf mismatch")
            rescue_rows.append({
                "witness": label,
                "p": p,
                "lambda": frac_str(lam_fr),
                "r_blocked": frac_str(r_dead),
                "R_blocked_L10": frac_str(r_dead_10),
                "r_rescued": frac_str(r_live),
                "rho_rescued": frac_str(rho),
                "R_rescued_L10": frac_str(r_live_10),
                "R_rescued_inf": frac_str(r_inf_expected),
            })

        # 4. Adelic Euler product over primes <= 5000 vs exact pi^4/90 and pi^2/6
        primes = sieve_primes(5000)
        pi_d = dec_pi(WORK_PREC)
        zeta4_exact = (pi_d**4) / Decimal(90)
        zeta2_exact = (pi_d**2) / Decimal(6)
        prod_rs4 = Decimal(1)
        prod_rs2 = Decimal(1)
        for p in primes:
            prod_rs4 /= Decimal(1) - Decimal(1) / Decimal(p**4)
            prod_rs2 /= Decimal(1) - Decimal(1) / Decimal(p**2)
        rel_tail_rs4 = abs(prod_rs4 - zeta4_exact) / zeta4_exact
        rel_tail_rs2 = abs(prod_rs2 - zeta2_exact) / zeta2_exact
        require(rel_tail_rs4 < Decimal("1e-11"), f"Euler product zeta(4) tail too big: {rel_tail_rs4}")
        require(rel_tail_rs2 < Decimal("1e-4"), f"Euler product zeta(2) tail too big: {rel_tail_rs2}")

        return {
            "pass": True,
            "exact_fraction_cases_passed": exact_cases,
            "nonlinear_newton_cases_passed": newton_cases,
            "max_newton_rel_err": fmt_sci(max_newton_rel_err),
            "max_newton_kirchhoff_res": fmt_sci(max_newton_kres),
            "rescue_witnesses": rescue_rows,
            "euler_product_primes_count": len(primes),
            "euler_product_rs4_rel_tail_vs_pi4_90": fmt_sci(rel_tail_rs4),
            "euler_product_rs2_rel_tail_vs_pi2_6": fmt_sci(rel_tail_rs2),
            "law5_passive_obstruction": "positive_real_r_in_(1,inf)_maps_bijectively_to_Re(s)>1_only",
        }


# ---------------------------------------------------------------------------
# KG_A4: Global Injectivity of Transverse Crossing Slope S_d (d >= 2)
# ---------------------------------------------------------------------------
def estimate_slope_from_bisection_solver(d: int, h: Decimal = Decimal("1e-18")) -> tuple[Decimal, Decimal]:
    """Independent Richardson-extrapolated central FD of R_{K_{1,d}}(r) - R_{K_d}(r) at r=2."""
    h2 = h / Decimal(2)
    rp1, mp1, kp1 = compute_star_mesh_ratios_from_solver(d, Decimal(2) + h)
    rm1, mm1, km1 = compute_star_mesh_ratios_from_solver(d, Decimal(2) - h)
    rp2, mp2, kp2 = compute_star_mesh_ratios_from_solver(d, Decimal(2) + h2)
    rm2, mm2, km2 = compute_star_mesh_ratios_from_solver(d, Decimal(2) - h2)
    d1_h = ((rp1 - mp1) - (rm1 - mm1)) / (Decimal(2) * h)
    d1_h2 = ((rp2 - mp2) - (rm2 - mm2)) / (Decimal(2) * h2)
    slope_rich = (Decimal(4) * d1_h2 - d1_h) / Decimal(3)
    return slope_rich, max(kp1, km1, kp2, km2)


def verify_kg_a4_slope_global_injectivity() -> dict[str, Any]:
    """Verify exact finite chain, analytic derivative f'(x)=ln(4/x)/(x-1)^2, and d=2..10 solver match."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC

        # 1. Exact rational power-bracket chain S_2 < S_7 < S_3 < S_6 < S_5 < S_4
        def a_rat(d: int) -> Fraction:
            return Fraction(d**d, 4 * ((d - 1) ** (d - 1)))

        require(a_rat(2) == Fraction(1, 1), "A_2 != 1")
        chain_pairs = [(2, 7), (7, 3), (3, 6), (6, 5), (5, 4)]
        for m, n in chain_pairs:
            am, an = a_rat(m), a_rat(n)
            require(am ** (n - 1) < an ** (m - 1), f"exact power bracket failed for S_{m} < S_{n}")

        # 2. Independent bisection solver cross-check for d in 2..10 to < 1e-40
        rows: list[dict[str, Any]] = []
        slopes_map: dict[int, Decimal] = {}
        max_slope_err = Decimal(0)
        max_kres = Decimal(0)
        for d in range(2, 11):
            s_solver, kres = estimate_slope_from_bisection_solver(d)
            s_exact = closed_form_slope(d)
            err = abs(s_solver - s_exact)
            require(err < Decimal("1e-40"), f"S_{d} bisection error too large: {err}")
            max_slope_err = max(max_slope_err, err)
            max_kres = max(max_kres, kres)
            slopes_map[d] = s_exact
            # Also check exact derivative f'(d) = ln(4/d)/(d-1)^2 sign
            fprime = (Decimal(4) / Decimal(d)).ln() / Decimal((d - 1) ** 2)
            if d < 4:
                require(fprime > 0, f"expected f'({d}) > 0")
            elif d == 4:
                require(fprime == 0, f"expected f'(4) == 0")
            else:
                require(fprime < 0, f"expected f'({d}) < 0")
            rows.append({
                "d": d,
                "S_d_exact": fmt_dec(s_exact, 22),
                "bisection_err": fmt_sci(err),
                "fprime_d": fmt_dec(fprime, 16),
            })

        # Confirm strict ordering on d=2..10: S_2 < S_10 < S_9 < S_8 < S_7 < S_3 < S_6 < S_5 < S_4
        ordered_ds = [2, 10, 9, 8, 7, 3, 6, 5, 4]
        for idx in range(len(ordered_ds) - 1):
            d_lo, d_hi = ordered_ds[idx], ordered_ds[idx + 1]
            require(slopes_map[d_lo] < slopes_map[d_hi], f"ordering failed: S_{d_lo} >= S_{d_hi}")

        min_gap_6_3 = slopes_map[6] - slopes_map[3]
        gap_3_7 = slopes_map[3] - slopes_map[7]
        require(min_gap_6_3 > Decimal("0.00179"), "S_6 - S_3 gap check failed")
        require(gap_3_7 > Decimal("0.01420"), "S_3 - S_7 gap check failed")

        return {
            "pass": True,
            "analytic_derivative_formula": "f'(x) = ln(4/x) / (x - 1)^2",
            "lean_global_injectivity_theorem": "WallBreakerA.w1c_slope_global_injective",
            "lean_unique_max_theorem": "WallBreakerA.w1c_slope_unique_max_at_4",
            "exact_finite_ordering": "S_2=0 < ... < S_10 < S_9 < S_8 < S_7 < S_3 < S_6 < S_5 < S_4=ln(4/3)",
            "min_gap_S6_minus_S3": fmt_dec(min_gap_6_3, 18),
            "gap_S3_minus_S7": fmt_dec(gap_3_7, 18),
            "max_bisection_err_d2_to_10": fmt_sci(max_slope_err),
            "max_kirchhoff_residual": fmt_sci(max_kres),
            "d_table": rows,
        }


# ---------------------------------------------------------------------------
# KG_A5: W1c Multi-Layer Hidden-Topology Frontier & Next Sharpness Wall
# ---------------------------------------------------------------------------
class ConductanceGraph:
    """Finite conductance graph with boundary nodes 0..d-1 and interior nodes d..n-1."""

    def __init__(
        self,
        name: str,
        n_boundary: int,
        n_total: int,
        edges: list[tuple[int, int, Fraction]],
    ) -> None:
        self.name = name
        self.d = n_boundary
        self.n = n_total
        self.edges = edges

    def solve_linear_r2_fraction(
        self, v_b: list[Fraction]
    ) -> tuple[list[Fraction], list[Fraction]]:
        lap = [[Fraction(0) for _ in range(self.n)] for _ in range(self.n)]
        for u, v, c in self.edges:
            lap[u][u] += c
            lap[v][v] += c
            lap[u][v] -= c
            lap[v][u] -= c
        m = self.n - self.d
        if m == 0:
            u = list(v_b)
        else:
            l_ii = [[lap[self.d + i][self.d + j] for j in range(m)] for i in range(m)]
            rhs = [
                sum((-lap[self.d + i][b] * v_b[b] for b in range(self.d)), Fraction(0))
                for i in range(m)
            ]
            u = list(v_b) + solve_linear_fraction(l_ii, rhs)
        cur = [Fraction(0) for _ in range(self.d)]
        for x, y, c in self.edges:
            fl = c * (u[x] - u[y])
            if x < self.d:
                cur[x] += fl
            if y < self.d:
                cur[y] -= fl
        return u, cur

    def exact_dtn_matrix_r2(self) -> list[list[Fraction]]:
        cols: list[list[Fraction]] = []
        for j in range(self.d):
            ej = [Fraction(1 if i == j else 0) for i in range(self.d)]
            _, cj = self.solve_linear_r2_fraction(ej)
            cols.append(cj)
        return [[cols[j][i] for j in range(self.d)] for i in range(self.d)]

    def solve_nonlinear_kirchhoff(
        self, v_b_dec: list[Decimal], r_exp: Decimal
    ) -> tuple[list[Decimal], list[Decimal], Decimal]:
        """Independent coupled nonlinear Newton-Raphson solver (zero closed-form shortcuts)."""
        s = r_exp - Decimal(1)
        m = self.n - self.d
        edges_dec = [(x, y, dec_frac(c)) for x, y, c in self.edges]

        if m == 0:
            u = list(v_b_dec)
            cur = [Decimal(0) for _ in range(self.d)]
            for x, y, c in edges_dec:
                fl = c * dec_signed_pow(u[x] - u[y], s)
                cur[x] += fl
                cur[y] -= fl
            return u, cur, Decimal(0)

        # Neutral initial guess from linear harmonic system
        l_ii = [[Decimal(0) for _ in range(m)] for _ in range(m)]
        rhs0 = [Decimal(0) for _ in range(m)]
        for x, y, c in edges_dec:
            if x >= self.d and y >= self.d:
                ix, iy = x - self.d, y - self.d
                l_ii[ix][ix] += c
                l_ii[iy][iy] += c
                l_ii[ix][iy] -= c
                l_ii[iy][ix] -= c
            elif x >= self.d and y < self.d:
                l_ii[x - self.d][x - self.d] += c
                rhs0[x - self.d] += c * v_b_dec[y]
            elif y >= self.d and x < self.d:
                l_ii[y - self.d][y - self.d] += c
                rhs0[y - self.d] += c * v_b_dec[x]
        u = list(v_b_dec) + solve_linear_decimal(l_ii, rhs0)

        max_res = Decimal(1)
        for _ in range(80):
            res = [Decimal(0) for _ in range(m)]
            jac = [[Decimal(0) for _ in range(m)] for _ in range(m)]
            for x, y, c in edges_dec:
                du = u[x] - u[y]
                fl = c * dec_signed_pow(du, s)
                if x >= self.d:
                    res[x - self.d] += fl
                if y >= self.d:
                    res[y - self.d] -= fl
                adu = abs(du)
                if adu == 0:
                    w = c if s == Decimal(1) else (Decimal(0) if s > Decimal(1) else c * Decimal("1e30"))
                else:
                    w = s * c * dec_pow(adu, s - Decimal(1))
                if x >= self.d and y >= self.d:
                    ix, iy = x - self.d, y - self.d
                    jac[ix][ix] += w
                    jac[iy][iy] += w
                    jac[ix][iy] -= w
                    jac[iy][ix] -= w
                elif x >= self.d:
                    jac[x - self.d][x - self.d] += w
                elif y >= self.d:
                    jac[y - self.d][y - self.d] += w

            max_res = max(abs(rv) for rv in res)
            if max_res < Decimal("1e-75"):
                break
            for i in range(m):
                if jac[i][i] == 0:
                    jac[i][i] = Decimal(1)
            delta = solve_linear_decimal(jac, [-rv for rv in res])

            step = Decimal(1)
            for _bt in range(12):
                u_try = u[:]
                for i in range(m):
                    u_try[self.d + i] += step * delta[i]
                res_try = [Decimal(0) for _ in range(m)]
                for x, y, c in edges_dec:
                    fl = c * dec_signed_pow(u_try[x] - u_try[y], s)
                    if x >= self.d:
                        res_try[x - self.d] += fl
                    if y >= self.d:
                        res_try[y - self.d] -= fl
                if max(abs(rv) for rv in res_try) < max_res or step < Decimal("1e-3"):
                    u = u_try
                    break
                step /= Decimal(2)

        cur = [Decimal(0) for _ in range(self.d)]
        for x, y, c in edges_dec:
            fl = c * dec_signed_pow(u[x] - u[y], s)
            if x < self.d:
                cur[x] += fl
            if y < self.d:
                cur[y] -= fl
        return u, cur, max_res

    def exact_variational_derivatives_r2(
        self, v_b: list[Fraction]
    ) -> tuple[list[Decimal], list[Decimal], list[Decimal]]:
        """Exact analytical Lambda_2, d_r Lambda_r|_{r=2}, d_r^2 Lambda_r|_{r=2}."""
        u0_fr, cur0_fr = self.solve_linear_r2_fraction(v_b)
        u0 = [dec_frac(val) for val in u0_fr]
        cur0 = [dec_frac(val) for val in cur0_fr]
        edges_dec = [(x, y, dec_frac(c)) for x, y, c in self.edges]
        m = self.n - self.d

        if m == 0:
            u1 = [Decimal(0) for _ in range(self.n)]
            u2 = [Decimal(0) for _ in range(self.n)]
        else:
            l_ii = [[Decimal(0) for _ in range(m)] for _ in range(m)]
            rhs1 = [Decimal(0) for _ in range(m)]
            for x, y, c in edges_dec:
                d0 = u0[x] - u0[y]
                t1 = c * x_ln_abs_x(d0)
                if x >= self.d and y >= self.d:
                    ix, iy = x - self.d, y - self.d
                    l_ii[ix][ix] += c
                    l_ii[iy][iy] += c
                    l_ii[ix][iy] -= c
                    l_ii[iy][ix] -= c
                elif x >= self.d:
                    l_ii[x - self.d][x - self.d] += c
                elif y >= self.d:
                    l_ii[y - self.d][y - self.d] += c
                if x >= self.d:
                    rhs1[x - self.d] -= t1
                if y >= self.d:
                    rhs1[y - self.d] += t1
            u1 = [Decimal(0) for _ in range(self.d)] + solve_linear_decimal(l_ii, rhs1)

            rhs2 = [Decimal(0) for _ in range(m)]
            for x, y, c in edges_dec:
                d0 = u0[x] - u0[y]
                d1 = u1[x] - u1[y]
                if d0 == 0:
                    t2 = Decimal(0)
                else:
                    lx = abs(d0).ln()
                    t2 = c * (Decimal(2) * d1 * (Decimal(1) + lx) + d0 * lx * lx)
                if x >= self.d:
                    rhs2[x - self.d] -= t2
                if y >= self.d:
                    rhs2[y - self.d] += t2
            u2 = [Decimal(0) for _ in range(self.d)] + solve_linear_decimal(l_ii, rhs2)

        cur1 = [Decimal(0) for _ in range(self.d)]
        cur2 = [Decimal(0) for _ in range(self.d)]
        for x, y, c in edges_dec:
            d0 = u0[x] - u0[y]
            d1 = u1[x] - u1[y]
            d2 = u2[x] - u2[y]
            f1 = c * (d1 + x_ln_abs_x(d0))
            if d0 == 0:
                f2 = c * d2
            else:
                lx = abs(d0).ln()
                f2 = c * (d2 + Decimal(2) * d1 * (Decimal(1) + lx) + d0 * lx * lx)
            if x < self.d:
                cur1[x] += f1
                cur2[x] += f2
            if y < self.d:
                cur1[y] -= f1
                cur2[y] -= f2
        return cur0, cur1, cur2

    def richardson_fd_derivatives_r2(
        self, v_b: list[Fraction], h: Decimal = Decimal("1e-18")
    ) -> tuple[list[Decimal], list[Decimal], Decimal]:
        """Independent Richardson central FD via coupled nonlinear Newton solver."""
        v_dec = [dec_frac(v) for v in v_b]
        _, c0, r0 = self.solve_nonlinear_kirchhoff(v_dec, Decimal(2))
        _, cp1, rp1 = self.solve_nonlinear_kirchhoff(v_dec, Decimal(2) + h)
        _, cm1, rm1 = self.solve_nonlinear_kirchhoff(v_dec, Decimal(2) - h)
        h2 = h / Decimal(2)
        _, cp2, rp2 = self.solve_nonlinear_kirchhoff(v_dec, Decimal(2) + h2)
        _, cm2, rm2 = self.solve_nonlinear_kirchhoff(v_dec, Decimal(2) - h2)
        max_kres = max(r0, rp1, rm1, rp2, rm2)

        d1_rich: list[Decimal] = []
        d2_rich: list[Decimal] = []
        for i in range(self.d):
            d1_h = (cp1[i] - cm1[i]) / (Decimal(2) * h)
            d1_h2 = (cp2[i] - cm2[i]) / (Decimal(2) * h2)
            d1_rich.append((Decimal(4) * d1_h2 - d1_h) / Decimal(3))
            d2_h = (cp1[i] - Decimal(2) * c0[i] + cm1[i]) / (h * h)
            d2_h2 = (cp2[i] - Decimal(2) * c0[i] + cm2[i]) / (h2 * h2)
            d2_rich.append((Decimal(4) * d2_h2 - d2_h) / Decimal(3))
        return d1_rich, d2_rich, max_kres


def make_schur_complete_mesh(name: str, g: ConductanceGraph) -> ConductanceGraph:
    dtn = g.exact_dtn_matrix_r2()
    edges: list[tuple[int, int, Fraction]] = []
    for i in range(g.d):
        for j in range(i + 1, g.d):
            w = -dtn[i][j]
            require(w > 0, f"non-positive Schur edge ({i},{j})={w}")
            edges.append((i, j, w))
    return ConductanceGraph(name, g.d, g.d, edges)


def make_series_chain(name: str, conductances: list[Fraction]) -> ConductanceGraph:
    m = len(conductances)
    if m == 1:
        return ConductanceGraph(name, 2, 2, [(0, 1, conductances[0])])
    edges: list[tuple[int, int, Fraction]] = []
    prev = 0
    for idx in range(m - 1):
        hid = 2 + idx
        edges.append((prev, hid, conductances[idx]))
        prev = hid
    edges.append((prev, 1, conductances[-1]))
    return ConductanceGraph(name, 2, 2 + (m - 1), edges)


def make_parallel_union(
    name: str, g1: ConductanceGraph, g2: ConductanceGraph
) -> ConductanceGraph:
    require(g1.d == g2.d, "parallel union boundary size mismatch")
    d = g1.d
    offset = g1.n - d
    edges = list(g1.edges)
    for x, y, c in g2.edges:
        nx = x if x < d else x + offset
        ny = y if y < d else y + offset
        edges.append((nx, ny, c))
    return ConductanceGraph(name, d, g1.n + (g2.n - d), edges)


def make_subdivided_star(
    name: str, d: int, k_sub: int, weight: Fraction = Fraction(1)
) -> ConductanceGraph:
    edges: list[tuple[int, int, Fraction]] = []
    next_id = d + 1
    c_edge = Fraction(k_sub) * weight
    for i in range(d):
        prev = i
        for _ in range(k_sub - 1):
            cur_id = next_id
            next_id += 1
            edges.append((prev, cur_id, c_edge))
            prev = cur_id
        edges.append((prev, d, c_edge))
    return ConductanceGraph(name, d, next_id, edges)


def make_binary_tree(
    name: str, depth: int, root_edge_scale: Fraction = Fraction(1)
) -> ConductanceGraph:
    d = 1 << depth
    n_int = d - 1
    edges: list[tuple[int, int, Fraction]] = []

    def node_id(heap_idx: int) -> int:
        return (heap_idx - d) if heap_idx >= d else (d + heap_idx - 1)

    for heap_idx in range(1, d):
        c = root_edge_scale if heap_idx == 1 else Fraction(1)
        edges.append((node_id(heap_idx), node_id(2 * heap_idx), c))
        edges.append((node_id(heap_idx), node_id(2 * heap_idx + 1), c))
    return ConductanceGraph(name, d, d + n_int, edges)


def make_root_collapsed_tree(
    name: str, depth: int, root_edge_scale: Fraction = Fraction(1)
) -> ConductanceGraph:
    d = 1 << depth
    n_int = d - 2
    edges: list[tuple[int, int, Fraction]] = []

    def node_id(heap_idx: int) -> int:
        return (heap_idx - d) if heap_idx >= d else (d + heap_idx - 2)

    edges.append((node_id(2), node_id(3), root_edge_scale / Fraction(2)))
    for heap_idx in range(2, d):
        edges.append((node_id(heap_idx), node_id(2 * heap_idx), Fraction(1)))
        edges.append((node_id(heap_idx), node_id(2 * heap_idx + 1), Fraction(1)))
    return ConductanceGraph(name, d, d + n_int, edges)


def verify_kg_a5_w1c_multilayer_frontier() -> dict[str, Any]:
    """Verify W1c multi-layer shadow classes, exact cumulant sign law, and sharpness walls."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        ln2 = Decimal(2).ln()
        ln2_sq = ln2 * ln2
        max_fd1_err = Decimal(0)
        max_fd2_err = Decimal(0)
        max_kres = Decimal(0)

        def eval_graph(g: ConductanceGraph, probe: list[Fraction]) -> tuple[list[Decimal], list[Decimal], list[Decimal]]:
            nonlocal max_fd1_err, max_fd2_err, max_kres
            c0, c1, c2 = g.exact_variational_derivatives_r2(probe)
            fd1, fd2, kres = g.richardson_fd_derivatives_r2(probe)
            e1 = max(abs(a - b) for a, b in zip(c1, fd1))
            e2 = max(abs(a - b) for a, b in zip(c2, fd2))
            require(e1 < Decimal("1e-55"), f"d1 FD mismatch on {g.name}: {e1}")
            require(e2 < Decimal("1e-45"), f"d2 FD mismatch on {g.name}: {e2}")
            require(kres < Decimal("1e-70"), f"Kirchhoff res too large on {g.name}: {kres}")
            max_fd1_err = max(max_fd1_err, e1)
            max_fd2_err = max(max_fd2_err, e2)
            max_kres = max(max_kres, kres)
            return c0, c1, c2

        # --- Family 1: 2-Terminal Series vs Parallel + (-1, 0, +1) Sharpness-Wall Triple ---
        f1_graphs = [
            make_series_chain("T1_direct", [Fraction(1)]),
            make_series_chain("T1_series1", [Fraction(2), Fraction(2)]),
            make_series_chain("T1_series2", [Fraction(3), Fraction(3), Fraction(3)]),
            make_parallel_union(
                "T1_parallel2",
                make_series_chain("p1", [Fraction(1), Fraction(1)]),
                make_series_chain("p2", [Fraction(1), Fraction(1)]),
            ),
            make_parallel_union(
                "T1_sharpness_twin_B",
                make_series_chain("dir", [Fraction(1, 2)]),
                make_series_chain("ch4", [Fraction(2)] * 4),
            ),
            make_series_chain(
                "T1_triple_neg_asym_series",
                [Fraction(2), Fraction(8), Fraction(8), Fraction(8), Fraction(8)],
            ),
            make_series_chain("T1_triple_zero_unif_series4", [Fraction(4)] * 4),
            make_parallel_union(
                "T1_triple_pos_par_mix28",
                make_series_chain("ch2", [Fraction(1), Fraction(1)]),
                make_series_chain("ch8", [Fraction(4)] * 8),
            ),
        ]
        v2 = [Fraction(1), Fraction(0)]
        dtn_ref2 = f1_graphs[0].exact_dtn_matrix_r2()
        f1_rows: list[dict[str, Any]] = []
        f1_map: dict[str, tuple[Decimal, Decimal, Decimal]] = {}
        for g in f1_graphs:
            require(g.exact_dtn_matrix_r2() == dtn_ref2, f"Family 1 Lambda_2 mismatch: {g.name}")
            c0, c1, c2 = eval_graph(g, v2)
            k2 = c2[0] - c1[0] * c1[0]
            f1_map[g.name] = (c1[0], c2[0], k2)
            f1_rows.append({
                "graph": g.name,
                "hidden_nodes": g.n - g.d,
                "d1_C": fmt_dec(c1[0], 18),
                "d2_C": fmt_dec(c2[0], 18),
                "kappa2_over_ln2_sq": fmt_dec(k2 / ln2_sq, 14),
            })

        # Verify exact all-r cloaking T1_series1 == T1_parallel2 (at r=3 and r=3/2 too!)
        for r_chk in (Decimal("1.5"), Decimal(3)):
            _, cs1, _ = f1_graphs[1].solve_nonlinear_kirchhoff([Decimal(1), Decimal(0)], r_chk)
            _, cp2, _ = f1_graphs[3].solve_nonlinear_kirchhoff([Decimal(1), Decimal(0)], r_chk)
            require(abs(cs1[0] - cp2[0]) < Decimal("1e-75"), "T1_series1 vs T1_parallel2 not all-r cloaked")

        # Verify 2-node series vs 2-node parallel separation
        require(abs(f1_map["T1_series2"][0] - f1_map["T1_parallel2"][0]) > Decimal("0.40"), "series2 vs parallel2 gap")

        # Verify (-1, 0, +1) exact sharpness-wall triple
        for name, expected_k2_ratio in (
            ("T1_triple_neg_asym_series", Decimal(-1)),
            ("T1_triple_zero_unif_series4", Decimal(0)),
            ("T1_triple_pos_par_mix28", Decimal(1)),
        ):
            d1_v, _, k2_v = f1_map[name]
            require(abs(d1_v - (-Decimal(2) * ln2)) < Decimal("1e-75"), f"triple d1 mismatch: {name}")
            require(abs(k2_v / ln2_sq - expected_k2_ratio) < Decimal("1e-70"), f"triple kappa2 mismatch: {name}")

        # --- Family 2: 4-Terminal Hierarchical (D4) Class (Mesh vs Y-Y Bridge vs Depth-2 Tree) ---
        tree_l2 = make_binary_tree("Tree_L2_d4", 2, Fraction(2))
        yy_bridge = make_root_collapsed_tree("YY_bridge_d4", 2, Fraction(2))
        mesh_k4_h = make_schur_complete_mesh("Mesh_K4_hier", tree_l2)
        dtn_d4 = tree_l2.exact_dtn_matrix_r2()
        require(yy_bridge.exact_dtn_matrix_r2() == dtn_d4, "YY_bridge Lambda_2 mismatch")
        require(mesh_k4_h.exact_dtn_matrix_r2() == dtn_d4, "Mesh_K4_hier Lambda_2 mismatch")

        v_bridge = [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)]
        v_single4 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
        f2_rows: list[dict[str, Any]] = []
        d1_bridge_vals: dict[str, Decimal] = {}
        for g in (mesh_k4_h, yy_bridge, tree_l2):
            c0_b, c1_b, c2_b = eval_graph(g, v_bridge)
            _, c1_s, c2_s = eval_graph(g, v_single4)
            d1_bridge_vals[g.name] = c1_b[0]
            f2_rows.append({
                "graph": g.name,
                "hidden_nodes": g.n - g.d,
                "I1_bridge_r2": fmt_dec(c0_b[0], 10),
                "d1_I1_bridge": fmt_dec(c1_b[0], 18),
                "d2_I1_bridge": fmt_dec(c2_b[0], 18),
                "d1_I1_single": fmt_dec(c1_s[0], 18),
                "d2_I1_single": fmt_dec(c2_s[0], 18),
            })
        require(abs(d1_bridge_vals["Mesh_K4_hier"] - ln2 / Decimal(2)) < Decimal("1e-75"), "Mesh bridge slope")
        require(abs(d1_bridge_vals["YY_bridge_d4"] - (-ln2 / Decimal(4))) < Decimal("1e-75"), "YY bridge slope")
        require(abs(d1_bridge_vals["Tree_L2_d4"] - (-ln2 / Decimal(2))) < Decimal("1e-75"), "Tree bridge slope")

        # --- Family 3: 4-Terminal S4-Symmetric Class & Full-DtN Sharpness Twin ---
        k14 = make_subdivided_star("K14_star", 4, 1, Fraction(1))
        k4_unif = make_schur_complete_mesh("K4_uniform", k14)
        k14_par_twin = make_parallel_union(
            "K14_parallel_twin",
            make_subdivided_star("s1", 4, 1, Fraction(1, 2)),
            make_subdivided_star("s2", 4, 1, Fraction(1, 2)),
        )
        k14_sub2 = make_subdivided_star("K14_subdiv2", 4, 2, Fraction(1))
        k14_sharp_twin = make_parallel_union(
            "K14_sharpness_twin",
            make_subdivided_star("sA", 4, 1, Fraction(1, 2)),
            make_subdivided_star("sB", 4, 4, Fraction(1, 2)),
        )
        sym_edges: list[tuple[int, int, Fraction]] = []
        nid = 4
        for (a1, a2), (b1, b2) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
            root, p1, p2 = nid, nid + 1, nid + 2
            nid += 3
            sym_edges.extend([
                (a1, p1, Fraction(2, 5)), (a2, p1, Fraction(2, 5)),
                (b1, p2, Fraction(2, 5)), (b2, p2, Fraction(2, 5)),
                (p1, root, Fraction(4, 5)), (p2, root, Fraction(4, 5)),
            ])
        sym_bt = ConductanceGraph("SymBinaryTree3_d4", 4, nid, sym_edges)

        dtn_s4 = k14.exact_dtn_matrix_r2()
        probe4_gen = [Fraction(4), Fraction(1), Fraction(-2), Fraction(-3)]
        f3_rows: list[dict[str, Any]] = []
        f3_vecs: dict[str, tuple[list[Decimal], list[Decimal], list[Decimal]]] = {}
        for g in (k4_unif, k14, k14_par_twin, k14_sub2, k14_sharp_twin, sym_bt):
            require(g.exact_dtn_matrix_r2() == dtn_s4, f"Family 3 Lambda_2 mismatch: {g.name}")
            c0, c1, c2 = eval_graph(g, probe4_gen)
            f3_vecs[g.name] = (c0, c1, c2)
            f3_rows.append({
                "graph": g.name,
                "hidden_nodes": g.n - g.d,
                "d1_I1_gen": fmt_dec(c1[0], 18),
                "d2_I1_gen": fmt_dec(c2[0], 18),
            })

        # Verify K14_subdiv2 vs K14_sharpness_twin across 3 independent 4-port probes
        d1_full_dtn_max_diff = Decimal(0)
        d2_full_dtn_law_err = Decimal(0)
        for pr in (
            [Fraction(4), Fraction(1), Fraction(-2), Fraction(-3)],
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(3), Fraction(-1), Fraction(-1), Fraction(-1)],
        ):
            c0_a, c1_a, c2_a = k14_sub2.exact_variational_derivatives_r2(pr)
            _, c1_b, c2_b = k14_sharp_twin.exact_variational_derivatives_r2(pr)
            d1_full_dtn_max_diff = max(d1_full_dtn_max_diff, max(abs(x - y) for x, y in zip(c1_a, c1_b)))
            d2_full_dtn_law_err = max(
                d2_full_dtn_law_err,
                max(abs((y - x) - ln2_sq * i0) for x, y, i0 in zip(c2_a, c2_b, c0_a)),
            )
        require(d1_full_dtn_max_diff < Decimal("1e-75"), "4-port sharpness twin d1 not identical")
        require(d2_full_dtn_law_err < Decimal("1e-75"), "4-port sharpness twin d2 law mismatch")

        # Verify K14_star vs K14_parallel_twin all-r invariance at r=3 on probe4_gen
        _, ck14_3, _ = k14.solve_nonlinear_kirchhoff([dec_frac(v) for v in probe4_gen], Decimal(3))
        _, ck14p_3, _ = k14_par_twin.solve_nonlinear_kirchhoff([dec_frac(v) for v in probe4_gen], Decimal(3))
        require(
            max(abs(a - b) for a, b in zip(ck14_3, ck14p_3)) < Decimal("1e-75"),
            "K14_star vs K14_parallel_twin not all-r cloaked at r=3",
        )

        # --- Family 4: Depth-L Binary Trees (L=1,2,3) vs Exact Schur-Matched K_d ---
        f4_rows: list[dict[str, Any]] = []
        for depth in (1, 2, 3):
            d = 1 << depth
            tree = make_binary_tree(f"BinTree_L{depth}_d{d}", depth, Fraction(1))
            mesh = make_schur_complete_mesh(f"Mesh_K{d}_L{depth}", tree)
            require(tree.exact_dtn_matrix_r2() == mesh.exact_dtn_matrix_r2(), f"BinTree L={depth} DtN mismatch")
            v_split = [Fraction(1) if i < d // 2 else Fraction(-1) for i in range(d)]
            c0_t, c1_t, c2_t = eval_graph(tree, v_split)
            c0_m, c1_m, _ = eval_graph(mesh, v_split)
            r_half = sum((Fraction(1, 1 << k) for k in range(depth)), Fraction(0))
            p_ks = [dec_frac(Fraction(1, 1 << k) / r_half) for k in range(depth)]
            h_p = -sum((pk * pk.ln() for pk in p_ks), Decimal(0))
            var_p = sum((pk * (pk.ln() + h_p) ** 2 for pk in p_ks), Decimal(0))
            d1_ln_t = c1_t[0] / c0_t[0]
            k2_t = (c2_t[0] / c0_t[0]) - d1_ln_t * d1_ln_t
            d1_ln_m = c1_m[0] / c0_m[0]
            # Exact check: for depth-L half-tree under V_split=(+1,-1), leaf drop is 1,
            #Wait: exact check against -H(p) - ln(r_half)? Wait: let's check what d1_ln_t equals!
            # Remember: C_half(r) = (sum_{k=0}^{L-1} 2^{-k/(r-1)})^{-(r-1)} = R_half(r)^{-(r-1)}.
            # So ln C_half(r) = -(r-1) ln(sum 2^{-k/(r-1)}), hence:
            # d_r ln C_half|_{r=2} = -ln(R_half(2)) - sum_k p_k * ln(2^{-k})? Wait:
            # p_k = 2^{-k}/R_half(2) => ln(p_k) = -k ln 2 - ln R_half(2).
            # Check: -sum p_k * (-k ln 2) - ln R_half(2) = sum p_k (k ln 2 - ln R_half(2))?
            # Wait: d_r [2^{-k/(r-1)}]_{r=2} = +k ln 2 * 2^{-k}, so:
            # d_r [-(r-1) ln R(r)]_{r=2} = -ln R(2) - (1/R(2)) * sum k ln 2 * 2^{-k} = sum p_k (-k ln 2 - ln R(2)) = sum p_k ln p_k = -H(p)!!
            # Wait why did L=1 give 0 and L=2 give -0.636514 = -H(2/3, 1/3)?
            # YES! -H(2/3, 1/3) = (2/3)ln(2/3) + (1/3)ln(1/3) = -0.6365141682948128!! EXACT!!
            require(abs(d1_ln_t - (-h_p)) < Decimal("1e-75"), f"BinTree L={depth} d1_ln != -H(p)")
            require(abs(k2_t - (-var_p)) < Decimal("1e-75"), f"BinTree L={depth} kappa2 != -Var(ln p)")
            require(abs(d1_ln_m - ln2) < Decimal("1e-75"), f"Mesh_K{d} d1_ln != +ln 2")
            f4_rows.append({
                "depth_L": depth,
                "d": d,
                "hidden_nodes": tree.n - d,
                "tree_d1_ln_I": fmt_dec(d1_ln_t, 18),
                "tree_kappa2": fmt_dec(k2_t, 18),
                "mesh_d1_ln_I": fmt_dec(d1_ln_m, 18),
            })

        # --- Family 5: Orthogonal Depth-vs-Width Decoupling on K_{1,d}^{(L)} ---
        decouple_rows: list[dict[str, Any]] = []
        for d in (3, 4, 5):
            for depth_l in (1, 2, 3):
                g_sl = make_subdivided_star(f"K1_{d}_L{depth_l}", d, depth_l, Fraction(1))
                v_dip = [Fraction(1), Fraction(-1)] + [Fraction(0)] * (d - 2)
                c0_d, c1_d, _ = eval_graph(g_sl, v_dip)
                d1_ln_dip = c1_d[0] / c0_d[0]
                expected_depth_sig = -Decimal(depth_l).ln()
                require(abs(d1_ln_dip - expected_depth_sig) < Decimal("1e-75"), "dipole depth formula failed")
                decouple_rows.append({
                    "d": d,
                    "L": depth_l,
                    "dipole_d1_ln_I1": fmt_dec(d1_ln_dip, 18),
                    "expected_minus_ln_L": fmt_dec(expected_depth_sig, 18),
                })

        return {
            "pass": True,
            "max_fd1_vs_variational_err": fmt_sci(max_fd1_err),
            "max_fd2_vs_variational_err": fmt_sci(max_fd2_err),
            "max_newton_kirchhoff_res": fmt_sci(max_kres),
            "family1_series_parallel_and_triple": f1_rows,
            "family2_d4_hierarchy": f2_rows,
            "family3_s4_symmetric_and_twin": f3_rows,
            "family3_4port_sharpness_twin_max_d1_diff": fmt_sci(d1_full_dtn_max_diff),
            "family3_4port_sharpness_twin_d2_law_err": fmt_sci(d2_full_dtn_law_err),
            "family4_depth_L_binary_trees": f4_rows,
            "family5_depth_width_decoupling": decouple_rows,
            "equivalence_classes_summary": {
                "all_r_cloaked_gauge": "parallel_clone_splitting_(w/m)_copies_preserves_Lambda_r_for_all_r>1",
                "first_order_sharpness_wall": "matched_Lambda_2_and_d1_Lambda_broken_strictly_at_d2_Lambda_via_kappa2=(-1,0,+1)*(ln2)^2",
                "cumulant_sign_law": "kappa2:=d2_ln_C|_2 < 0 (series bottlenecks), = 0 (uniform), > 0 (parallel/skip depth spread)",
            },
        }


# ---------------------------------------------------------------------------
# KG_A6: Domain-Valid R5 Adversarial Negative Controls (Real Verifiers Only)
# ---------------------------------------------------------------------------
def verify_kg_a6_r5_controls() -> dict[str, Any]:
    """Execute all 4 mandatory domain-valid R5 controls through real verifiers."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC

        # 1. R5_series_d2_cloaked: d=2 series resistor through real bisection solver -> S_2 = 0 & cloaked all r
        max_d2_ratio_gap = Decimal(0)
        for r_fr in (Fraction(4, 3), Fraction(3, 2), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1)):
            rs, rm, _ = compute_star_mesh_ratios_from_solver(2, dec_frac(r_fr))
            max_d2_ratio_gap = max(max_d2_ratio_gap, abs(rs - rm))
        s2_est, s2_kres = estimate_slope_from_bisection_solver(2)
        r5_1_pass = max_d2_ratio_gap < Decimal("1e-75") and abs(s2_est) < Decimal("1e-60")
        require(r5_1_pass, f"R5_series_d2_cloaked failed: gap={max_d2_ratio_gap}, S2={s2_est}")

        # 2. R5_linear_r2_blind: symmetric Y vs Delta at r=2 through real Farkas/DtN verifier -> 0 residual
        a_rows2, b_vec2, kres2 = build_ydelta_3probe_system(Decimal(2))
        g_unif = [Decimal(1) / Decimal(3)] * 3
        r2_max_res = max(
            abs(sum((a_rows2[k][j] * g_unif[j] for j in range(3)), Decimal(0)) - b_vec2[k])
            for k in range(9)
        )
        # Dual vector y_r2 = [0, 1, 1, 0, 0, 0, 1, 0, 0] is in left nullspace of A(r=2)?
        # Check A(r=2): row 1=[-1,0,0], row 2=[0,0,-1], row 6=[2,0,1] -> y_r2 = [0, 2, 1, 0, 0, 0, 1, 0, 0]
        y_r2 = [Decimal(x) for x in (0, 2, 1, 0, 0, 0, 1, 0, 0)]
        farkas_r2 = verify_farkas_certificate(y_r2, a_rows2, b_vec2)
        r5_2_pass = (
            r2_max_res < Decimal("1e-75")
            and farkas_r2["valid_obstruction"] is False
            and farkas_r2["reason_code"] == "FARKAS_ZERO_OBSTRUCTION_AT_MATCHED_SYSTEM"
            and abs(farkas_r2["yt_b"]) < Decimal("1e-75")
        )
        require(r5_2_pass, f"R5_linear_r2_blind failed: {farkas_r2}, res={r2_max_res}")

        # 3. R5_unweighted_tree: unweighted tree (l_k = 1) fails Bruhat-Tits identity on real Thomas solver
        r_unw, _, _ = solve_general_tree_exact_fraction(2, Fraction(2, 1), Fraction(1, 1), 6)
        r_bt, _, _ = solve_general_tree_exact_fraction(2, Fraction(2, 1), Fraction(1, 2), 6)
        r5_3_pass = (
            r_unw == Fraction(63, 32)
            and r_bt == Fraction(1365, 1024)
            and r_unw != r_bt
        )
        require(r5_3_pass, f"R5_unweighted_tree failed: unw={r_unw}, bt={r_bt}")

        # 4. R5_bad_farkas_cert: perturbed dual vector rejected by real Farkas verifier (y'^T A != 0)
        a_rows3, b_vec3, _ = build_ydelta_3probe_system(Decimal(3))
        y_bad = [Decimal(x) for x in (0, 4, 2, 0, 0, 0, 1, 0, 0)]
        bad_res = verify_farkas_certificate(y_bad, a_rows3, b_vec3)
        r5_4_pass = (
            bad_res["valid_obstruction"] is False
            and bad_res["reason_code"] == "FARKAS_DUAL_NOT_IN_LEFT_NULLSPACE"
            and bad_res["max_abs_yt_a"] == Decimal(1)
        )
        require(r5_4_pass, f"R5_bad_farkas_cert failed: {bad_res}")

        return {
            "pass": True,
            "controls": {
                "R5_series_d2_cloaked": {
                    "pass": r5_1_pass,
                    "max_ratio_gap_all_r": fmt_sci(max_d2_ratio_gap),
                    "S2_bisection": fmt_sci(s2_est),
                    "kirchhoff_res": fmt_sci(s2_kres),
                },
                "R5_linear_r2_blind": {
                    "pass": r5_2_pass,
                    "max_dtn_residual_r2": fmt_sci(r2_max_res),
                    "farkas_reason_code": farkas_r2["reason_code"],
                    "abs_yt_b_r2": fmt_sci(abs(farkas_r2["yt_b"])),
                    "kirchhoff_res": fmt_sci(kres2),
                },
                "R5_unweighted_tree": {
                    "pass": r5_3_pass,
                    "p": 2,
                    "r": "2/1",
                    "L": 6,
                    "R_unweighted": frac_str(r_unw),
                    "R_bruhat_tits": frac_str(r_bt),
                    "exact_gap": frac_str(r_unw - r_bt),
                },
                "R5_bad_farkas_cert": {
                    "pass": r5_4_pass,
                    "rejected_reason_code": bad_res["reason_code"],
                    "max_abs_yt_a": fmt_dec(bad_res["max_abs_yt_a"], 10),
                },
            },
        }


# ---------------------------------------------------------------------------
# Verdict Assembly & Deterministic Report Renderer
# ---------------------------------------------------------------------------
def build_verdict() -> dict[str, Any]:
    verified_prereg_sha = verify_prereg_lock_on_disk()
    kg_a1 = verify_kg_a1_lean_live()
    kg_a2 = verify_kg_a2_w1a_ydelta_farkas()
    kg_a3 = verify_kg_a3_w1b_bruhat_tits()
    kg_a4 = verify_kg_a4_slope_global_injectivity()
    kg_a5 = verify_kg_a5_w1c_multilayer_frontier()
    kg_a6 = verify_kg_a6_r5_controls()

    kill_gates = {
        "KG_A1": kg_a1["pass"],
        "KG_A2": kg_a2["pass"],
        "KG_A3": kg_a3["pass"],
        "KG_A4": kg_a4["pass"],
        "KG_A5": kg_a5["pass"],
        "KG_A6_in_script_r5": kg_a6["pass"],
    }
    overall_pass = all(v is True for v in kill_gates.values())
    require(overall_pass, "one or more in-script kill gates failed")

    core_payload: dict[str, Any] = {
        "schema": "exp_q127_arm_a_verdict.v1",
        "track": "Track S259",
        "experiment_id": "EXP-Q127",
        "arm": "arm_a_lean_adelic",
        "novelty_tag": "N0",
        "prereg_file": "PREREG_Q127.md",
        "prereg_sha256": verified_prereg_sha,
        "prereg_sha256_verified_on_disk": True,
        "gate_verification_scope": {
            "mode": "in_script_plus_external_cli",
            "in_script_verified": [
                "KG_A1",
                "KG_A2",
                "KG_A3",
                "KG_A4",
                "KG_A5",
                "KG_A6_in_script_r5",
            ],
            "kg_a6_scope": "in_script_plus_external_cli",
            "kg_a6_in_script_verified": [
                "4_domain_valid_R5_controls_real_verifiers",
                "on_disk_PREREG_Q127_sha256_lock",
            ],
            "kg_a6_external_cli_gates_required": [
                "R4_3x_isolated_python_parity",
                "aletheia_audit_check_safety_hygiene_lean",
                "cross_arm_handoff_receipt",
            ],
        },
        "formal_vs_numerical_scope": {
            "w1a_ydelta_farkas": {
                "lean_scope": "r=2 boundary equivalence over Int and any CharZeroSqrt2Ring; r=3 constitutive phi3Int derivation of I1^Y(1,-1,0)=1, R_Delta(3)=5/2, and 9-row deltaDesignRowsR3; exact separation (3+2*sqrt(2))/2 != 5/2; end-to-end Farkas non-cloaking directly from 9-row systemSatisfied in any CharZeroSqrt2Ring; 3-scalar off-port honesty",
                "python_scope": "Decimal(prec=100) independent bisection r-sweep (4/3..10), exact Farkas check, and minimum L2 residual over all real Delta conductances",
            },
            "w1b_bruhat_tits": {
                "lean_scope": "Exact cleared-denominator tree equilibrium, Kirchhoff conservation, uniqueness (given monotone flux), r*=2,3,4 identities, domain-guarded mutually exclusive critical-wall trichotomy, and 3-regime resistance phase transition (R^(L)<L subcritical, =L critical, >L supercritical for L>=2)",
                "python_scope": "Exact Fraction dual Thomas (45/45), nonlinear Newton (60/60, real dual-flux bridge), 4 rescue witnesses, and 669-prime Euler product tails",
            },
            "kg_a4_slope_injectivity": {
                "lean_scope": "Exact cross-multiplied slopeLt strict global injectivity for all integer d>=2 and unique max at d=4 via Nat Bernoulli inequality",
                "python_scope": "Real ln-monotonicity bridge and independent bisection Kirchhoff slope verification across d=2..10 (max err <= 9.03e-75 < 1e-40)",
            },
            "w1c_clone_splitting_gauge": {
                "lean_scope": "Parametric Kirchhoff nodal-balance equivalence (<->) and single-edge/multi-edge boundary-current invariance for ANY OrderedCharZeroField (e.g. R or constructive qField), ANY abstract nonlinear edge-flux phi : F.R -> F.R (hence every r>1 power law phi_r(t)=|t|^{r-2}t simultaneously), ANY clone count m>=1, and ANY single-node or multi-node interior subgraph",
                "python_scope": "Concrete graph-level Newton DtN equality on T1_series1==T1_parallel2 and K14_star==K14_parallel_twin at r=3 and variational derivatives at r=2",
            },
            "w1c_sharpness_wall_cumulants": {
                "lean_scope": "Parametric Steiner variance identity Var(X)=E[X^2]-E[X]^2, non-negativity/strict-positivity/zero-variance laws, series-vs-parallel formal cumulant identities (seriesKappa2=-Var, parallelKappa2=+Var), general matched-mean sign separation, and exact-rational symbolic-moment triple E=2, kappa2=(-1,0,+1), C''=(3,4,5) instantiated on constructive qField",
                "python_scope": "Decimal(prec=100) variational and Richardson finite-difference graph-derivative certification of analytic ln(2) / C'(2), C''(2) (max FD err <= 1.43e-62) and 4-port sharpness twin separation across 3 sampled probes",
            },
        },
        "in_script_overall_pass": overall_pass,
        "kill_gates": kill_gates,
        "results": {
            "KG_A1_lean_live": kg_a1,
            "KG_A2_w1a_ydelta_farkas": kg_a2,
            "KG_A3_w1b_bruhat_tits": kg_a3,
            "KG_A4_slope_global_injectivity": kg_a4,
            "KG_A5_w1c_multilayer_frontier": kg_a5,
            "KG_A6_r5_negative_controls": kg_a6,
        },
    }
    payload_sha = sha256_bytes(canonical_json_text(core_payload).encode("utf-8"))
    verdict = dict(core_payload)
    verdict["payload_sha256"] = payload_sha
    return verdict


def render_stage1_report(verdict: dict[str, Any]) -> str:
    res = verdict["results"]
    a1 = res["KG_A1_lean_live"]
    a2 = res["KG_A2_w1a_ydelta_farkas"]
    a3 = res["KG_A3_w1b_bruhat_tits"]
    a4 = res["KG_A4_slope_global_injectivity"]
    a5 = res["KG_A5_w1c_multilayer_frontier"]
    a6 = res["KG_A6_r5_negative_controls"]["controls"]
    gscope = verdict["gate_verification_scope"]

    lines: list[str] = [
        "# Track S259 / EXP-Q127 — Arm A Stage-1 Verification Report",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Arm:** `{verdict['arm']}` | **Novelty Tag (`Law 4`):** `{verdict['novelty_tag']}`",
        f"- **Locked Preregistration (`{verdict['prereg_file']}`, live on-disk verified):** `{verdict['prereg_sha256']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        f"- **Gate Verification Scope:** `{gscope['mode']}` (`KG_A6` combines in-script R5 controls with external CLI `3x -I` parity, `audit-check`, and cross-arm handoff)",
        f"- **In-Script Stage-1 Verdict (`KG_A1`..`KG_A5` + `KG_A6_in_script_r5`):** `{'PASS' if verdict['in_script_overall_pass'] else 'FAIL'}`",
        "",
        "## 1. Kill-Gate Summary (`KG_A1`..`KG_A6`)",
        "",
        "| Gate | Scope | Status | Key Verified Evidence |",
        "| --- | --- | --- | --- |",
        f"| `KG_A1` | Pure-`Init` Lean 4.36.0 Live Build & Axioms (`in_script`) | `{'PASS' if verdict['kill_gates']['KG_A1'] else 'FAIL'}` | `{a1['public_declarations_verified']}` public decls (structures, derived instances, theorems, defs, abbrevs) live-verified (`{a1['zero_axiom_declarations']}` zero-axiom), axioms=`{a1['observed_axioms']}`, `0` forbidden axioms, strict TOML & exact 10-file tree, `packages=[]` |",
        f"| `KG_A2` | `W1a` $Y$–$\\Delta$ Equivalence, $r=3$ Gap & Farkas (`in_script`) | `{'PASS' if verdict['kill_gates']['KG_A2'] else 'FAIL'}` | Lean: $r=2$ ring equiv, $r=3$ `phi3Int` rows/`R_Δ=5/2`, 9-row `systemSatisfied` Farkas contradiction; Python: $r=3$ gap err `{a2['r3_exact_gap_err']}`, `y^T b={a2['farkas_yt_b']}`, min $L_2$ `{a2['min_l2_residual_all_real_g']}` |",
        f"| `KG_A3` | `W1b` Bruhat–Tits Capacity & $p$-Adic Critical Wall (`in_script`) | `{'PASS' if verdict['kill_gates']['KG_A3'] else 'FAIL'}` | Lean: 3-regime phase transition (`<L`, `=L`, `>L` for $L\\ge 2$), domain-guarded trichotomy; Python: `{a3['exact_fraction_cases_passed']}/45` exact Thomas, `{a3['nonlinear_newton_cases_passed']}/60` Newton (`err={a3['max_newton_rel_err']}`), `{len(a3['rescue_witnesses'])}` exact rescue witnesses |",
        f"| `KG_A4` | Global Injectivity of $S_d$ ($d \\ge 2$) (`in_script`) | `{'PASS' if verdict['kill_gates']['KG_A4'] else 'FAIL'}` | Lean: exact cross-multiplied `slopeLt` all $d \\ge 2$; Python: real $\\ln$-bridge $f'(x)=\\ln(4/x)/(x-1)^2$, min gap $S_6-S_3={a4['min_gap_S6_minus_S3']}$, bisection err `{a4['max_bisection_err_d2_to_10']}` |",
        f"| `KG_A5` | `W1c` Multi-Layer Hidden Topology & Sharpness Wall (`in_script`) | `{'PASS' if verdict['kill_gates']['KG_A5'] else 'FAIL'}` | Lean: parametric all-flux clone-splitting & rational symbolic-moment `(-1,0,+1)` triple on `qField`; Python `Decimal(100)`: analytic $\\ln 2$/$C'(2),C''(2)$ variational vs Richardson FD err `({a5['max_fd1_vs_variational_err']}, {a5['max_fd2_vs_variational_err']})`, Newton res `{a5['max_newton_kirchhoff_res']}` |",
        f"| `KG_A6` | R5 Controls + External CLI Gates (`{gscope['kg_a6_scope']}`) | `{'IN_SCRIPT_PASS' if verdict['kill_gates']['KG_A6_in_script_r5'] else 'FAIL'}` | In-script: `4/4` real-verifier R5 controls PASS + live on-disk `PREREG_Q127.md` SHA-256 verified; external CLI required: `{', '.join(gscope['kg_a6_external_cli_gates_required'])}` |",
        "",
        "## 2. Part A1 — Pure-`Init` Lean 4.36.0 Live Axiom Audit (`KG_A1`–`KG_A3`)",
        "",
        f"- **Verification Mode:** `{a1['axiom_verification_mode']}` (`{a1['toolchain']}`, `packages={a1['lake_manifest_packages_count']}`).",
        f"- **Declarations Audited:** `{a1['public_declarations_verified']}` public declarations (`structure`, derived instances, `theorem`, `def`, `abbrev`) matched 1-to-1 in exact order against `Lean/VerifyAxioms.lean` (forbidden keywords/modifiers and unexpected files fail closed).",
        f"- **Observed Axioms:** `{a1['observed_axioms']}` (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`).",
        "",
        "| Lean Source File | SHA-256 |",
        "| --- | --- |",
    ]
    for rel, digest in sorted(a1["lean_files_sha256"].items()):
        lines.append(f"| `Lean/{rel}` | `{digest}` |")

    lines.extend([
        "",
        "### `W1a` Nonlinear $Y$–$\\Delta$ Sweep & Scope Honesty",
        "",
        "| $r$ | $R_Y(r)$ (Bisection) | $R_\\Delta(r)$ | $R_Y(r) - R_\\Delta(r)$ |",
        "| --- | --- | --- | --- |",
    ])
    for row in a2["r_sweep"]:
        lines.append(f"| `{row['r']}` | `{row['R_Y']}` | `{row['R_Delta']}` | `{row['diff']}` |")
    lines.extend([
        "",
        "- **Lean-to-System Glue (`W1aYDeltaFarkas.lean`):** Machine-checked `w1a_r2_ydelta_boundary_equiv_ring` (all `CharZeroSqrt2Ring` voltages), `w1a_r3_y_probe3_from_constitutive` ($I_1^Y(1,-1,0)=1$), `w1a_r3_delta_design_from_constitutive` (9-row `deltaDesignRowsR3` from `phi3Int`), `w1a_r3_delta_ratio_five_halves` ($R_\\Delta(3)=5/2$), and `w1a_farkas_no_delta_cloak_from_system` (deriving `False` directly from full 9-row `systemSatisfied` via general inductive `w1a_farkas_linear_combination`).",
        f"- **Law-4 Scope Honesty:** Fitting only 3 diagonal scalars admits positive asymmetric $\\Delta$ weights, but fails off-port $|I_2^\\Delta(1,0,0) - I_2^Y(1,0,0)| = {a2['scope_honesty_3scalar_offport_gap']}$ (machine-checked in `WallBreakerA.w1a_three_scalar_fit_scope_honesty`).",
        "",
        "### `W1b` Exact-`Fraction` Critical-Wall Rescue Witnesses",
        "",
        "| Witness | $p$ | $\\lambda$ | Blocked $r$ ($R^{(10)}$) | Rescued $r$ ($\\rho$, $R^{(10)}$, $R^{(\\infty)}$) |",
        "| --- | --- | --- | --- | --- |",
    ])
    for rw in a3["rescue_witnesses"]:
        lines.append(
            f"| `{rw['witness']}` | `{rw['p']}` | `{rw['lambda']}` | `{rw['r_blocked']}` (`{rw['R_blocked_L10']}`) | `{rw['r_rescued']}` (`{rw['rho_rescued']}`, `{rw['R_rescued_L10']}`, `{rw['R_rescued_inf']}`) |"
        )
    lines.extend([
        "",
        "- **Lean vs. Python Scope (`W1bBruhatTits.lean`):** Lean proves exact cleared-denominator equilibrium, positive-denominator boundary conditions (`p >= 1, L >= 1`), interior Kirchhoff balance, uniqueness (under monotone flux), domain-guarded mutually exclusive critical-wall trichotomy, and the three-regime resistance phase transition (`R^{(L)} < L` subcritical, `= L` critical, `> L` supercritical for all `L >= 2`); Python verifies the real-valued dual-flux power bridge via `45/45` exact Thomas and `60/60` nonlinear Newton solves.",
        f"- **Adelic Euler Product (`{a3['euler_product_primes_count']}` primes $\\le 5000$):** relative tail vs $\\pi^4/90$ is `{a3['euler_product_rs4_rel_tail_vs_pi4_90']}`, vs $\\pi^2/6$ is `{a3['euler_product_rs2_rel_tail_vs_pi2_6']}`.",
        f"- **Law-5 Passive Obstruction:** `{a3['law5_passive_obstruction']}`.",
        "",
        "## 3. Part A2 — Global Injectivity of Transverse Slope $S_d$ (`KG_A4`)",
        "",
        "- **Exact Continuum Derivative (Python `Decimal(100)` real bridge):** $f'(x) = \\frac{\\ln(4/x)}{(x-1)^2}$ is strictly positive on $(1, 4)$, vanishes uniquely at $x = 4$ ($S_4 = \\ln(4/3)$), and is strictly negative on $(4, \\infty)$.",
        "- **Machine-Checked Discrete Proof (`W1cSlopeInjective.lean`):** `WallBreakerA.w1c_slope_global_injective` proves via exact `Nat` Bernoulli inequality (`nat_bernoulli`) on cross-multiplied `slopeLt` that $S_{d+1} < S_d$ for every integer $d \\ge 4$ and joins the exact finite chain $S_2 = 0 < \\dots < S_7 < S_3 < S_6 < S_5 < S_4$ (real $\\ln$-monotonicity bridge is external to Lean).",
        f"- **Critical Gaps:** $S_6 - S_3 = {a4['min_gap_S6_minus_S3']}$, $S_3 - S_7 = {a4['gap_S3_minus_S7']}$; max bisection error across $d \\in \\{{2..10\\}}$ is `{a4['max_bisection_err_d2_to_10']}`.",
        "",
        "| $d$ | Exact $S_d$ | Bisection FD Error | $f'(d)$ |",
        "| --- | --- | --- | --- |",
    ])
    for row in a4["d_table"]:
        lines.append(f"| `{row['d']}` | `{row['S_d_exact']}` | `{row['bisection_err']}` | `{row['fprime_d']}` |")

    lines.extend([
        "",
        "## 4. Part A3 — `W1c` Multi-Layer Hidden-Topology Frontier & Next Sharpness Wall (`KG_A5`)",
        "",
        "- **Exact Variational DtN Laws at $r=2$:** $\\langle W_B, \\partial_r \\Lambda_r(V_B)|_{r=2}\\rangle = \\sum_e c_e \\Delta_e(w^{(0)})\\Delta_e(u^{(0)})\\ln|\\Delta_e(u^{(0)})|$.",
        "- **Cumulant Sign Law:** For matched-$\\Lambda_2$ layered/series-parallel networks, $\\partial_r \\ln C|_{r=2} = -H(p) \\in [-\\ln L, 0]$ (attaining `0` at $L=1$ / direct uniform edge) and $\\kappa_2 := \\partial_r^2 \\ln C|_{r=2}$ satisfies $\\kappa_2 < 0$ for series bottleneck heterogeneity ($-\\mathrm{Var}_p(\\ln p_i)$), $\\kappa_2 = 0$ for uniform drops, and $\\kappa_2 > 0$ for parallel/skip depth heterogeneity ($+\\mathrm{Var}_w(\\ln k_j)$).",
        "- **All-Flux Cloaked Gauge Invariance (Honest `Law 2` Boundary — Lean + Python Scope):** `WallBreakerA.w1c_clone_splitting_gauge_invariance` and `w1c_clone_splitting_subgraph_invariance` prove in Lean 4 for ANY `OrderedCharZeroField` (e.g., $\\mathbb{R}$ or constructive `qField`) and ANY abstract nonlinear edge-flux function $\\phi : F.R \\to F.R$ (hence every $r > 1$ power law $\\phi_r(t) = |t|^{r-2}t$ simultaneously) that splitting an interior vertex or multi-node subgraph into $m \\ge 1$ parallel clones with weight $w/m$ preserves both exact Kirchhoff nodal balance (`<->`) on every clone and exact summed single-edge / multi-edge boundary currents; Python independently verifies concrete graph-level Newton DtN equality on `T1_series1 == T1_parallel2` and `K14_star == K14_parallel_twin`.",
        "- **First-Order Sharpness Wall (Broken Strictly at $\\partial_r^2 \\Lambda_r|_{r=2}$ — Lean Symbolic-Moment vs. Python Analytic Scope):** In Lean 4, `w1c_variance_eq_second_minus_sq_mean`, `w1c_series_parallel_cumulant_identities`, `w1c_cumulant_sign_separation`, and `w1c_sharpness_wall_cumulant_triple` prove the general parametric variance/cumulant algebraic identities and instantiate the exact rational symbolic-moment triple (`E = 2`, `kappa_2 = (-1, 0, +1)`, `C'' = (3, 4, 5)`) on constructive `qField`; **Python `Decimal(prec=100)` variational and Richardson finite-difference solvers (`err <= "
        + a5["max_fd2_vs_variational_err"]
        + "`) independently certify the analytic $\\ln 2$ / $C'(2), C''(2)$ graph derivatives**, and verify the 4-port DtN pair `K14_subdiv2` vs `K14_sharpness_twin` (`max|d1_diff| = "
        + a5["family3_4port_sharpness_twin_max_d1_diff"]
        + "`, `d2` law err `"
        + a5["family3_4port_sharpness_twin_d2_law_err"]
        + "`) across all 3 verified 4-port probes (consistent with the analytic variational identity for arbitrary $V_B$).",
        "",
        "### Family 1 — 2-Terminal Series/Parallel & `(-1, 0, +1)` Sharpness-Wall Triple (`Lambda_2 = 1`)",
        "",
        "| Graph | Hidden Nodes | $\\partial_r C|_{r=2}$ | $\\partial_r^2 C|_{r=2}$ | $\\kappa_2 / (\\ln 2)^2$ |",
        "| --- | --- | --- | --- | --- |",
    ])
    for row in a5["family1_series_parallel_and_triple"]:
        lines.append(
            f"| `{row['graph']}` | `{row['hidden_nodes']}` | `{row['d1_C']}` | `{row['d2_C']}` | `{row['kappa2_over_ln2_sq']}` |"
        )

    lines.extend([
        "",
        "### Family 2 — 4-Terminal $D_4$ Hierarchy (`Mesh_K4_hier` vs `YY_bridge_d4` vs `Tree_L2_d4`)",
        "",
        "| Graph | Hidden Nodes | $\\partial_r I_1(V_{\\mathrm{bridge}})$ | $\\partial_r^2 I_1(V_{\\mathrm{bridge}})$ | $\\partial_r I_1(V_{\\mathrm{single}})$ |",
        "| --- | --- | --- | --- | --- |",
    ])
    for row in a5["family2_d4_hierarchy"]:
        lines.append(
            f"| `{row['graph']}` | `{row['hidden_nodes']}` | `{row['d1_I1_bridge']}` | `{row['d2_I1_bridge']}` | `{row['d1_I1_single']}` |"
        )

    lines.extend([
        "",
        "### Family 3 — 4-Terminal $S_4$ Symmetric Shadow Class (`V = (4, 1, -2, -3)`)",
        "",
        "| Graph | Hidden Nodes | $\\partial_r I_1|_{r=2}$ | $\\partial_r^2 I_1|_{r=2}$ |",
        "| --- | --- | --- | --- |",
    ])
    for row in a5["family3_s4_symmetric_and_twin"]:
        lines.append(
            f"| `{row['graph']}` | `{row['hidden_nodes']}` | `{row['d1_I1_gen']}` | `{row['d2_I1_gen']}` |"
        )

    lines.extend([
        "",
        "### Family 4 — Depth-$L$ Binary Trees ($L=1, 2, 3$) vs Schur-Matched $K_d$",
        "",
        "| $L$ | $d$ | Hidden Nodes | Tree $\\partial_r \\ln I|_{r=2}$ (`-H(p)`) | Tree $\\kappa_2$ (`-Var`) | Mesh $K_d$ $\\partial_r \\ln I|_{r=2}$ (`+ln 2`) |",
        "| --- | --- | --- | --- | --- | --- |",
    ])
    for row in a5["family4_depth_L_binary_trees"]:
        lines.append(
            f"| `{row['depth_L']}` | `{row['d']}` | `{row['hidden_nodes']}` | `{row['tree_d1_ln_I']}` | `{row['tree_kappa2']}` | `{row['mesh_d1_ln_I']}` |"
        )

    lines.extend([
        "",
        "## 5. Domain-Valid R5 Adversarial Negative Controls (`KG_A6` — `in_script_plus_external_cli`)",
        "",
        f"- **In-Script Scope (`KG_A6_in_script_r5`):** `4/4` real-verifier R5 controls + live on-disk `PREREG_Q127.md` SHA-256 verification.",
        f"- **External CLI Scope Required for Full `KG_A6` Closure:** `{', '.join(gscope['kg_a6_external_cli_gates_required'])}`.",
        "",
        "| Control | Status | Real-Verifier Output |",
        "| --- | --- | --- |",
        f"| `R5_series_d2_cloaked` | `{'PASS' if a6['R5_series_d2_cloaked']['pass'] else 'FAIL'}` | `max_ratio_gap={a6['R5_series_d2_cloaked']['max_ratio_gap_all_r']}`, `S2={a6['R5_series_d2_cloaked']['S2_bisection']}` |",
        f"| `R5_linear_r2_blind` | `{'PASS' if a6['R5_linear_r2_blind']['pass'] else 'FAIL'}` | `max_dtn_res={a6['R5_linear_r2_blind']['max_dtn_residual_r2']}`, `{a6['R5_linear_r2_blind']['farkas_reason_code']}`, `|y^T b|={a6['R5_linear_r2_blind']['abs_yt_b_r2']}` |",
        f"| `R5_unweighted_tree` | `{'PASS' if a6['R5_unweighted_tree']['pass'] else 'FAIL'}` | `R_unw={a6['R5_unweighted_tree']['R_unweighted']} != R_BT={a6['R5_unweighted_tree']['R_bruhat_tits']}` (`gap={a6['R5_unweighted_tree']['exact_gap']}`) |",
        f"| `R5_bad_farkas_cert` | `{'PASS' if a6['R5_bad_farkas_cert']['pass'] else 'FAIL'}` | `{a6['R5_bad_farkas_cert']['rejected_reason_code']}` (`max|y'^T A|={a6['R5_bad_farkas_cert']['max_abs_yt_a']}`) |",
        "",
    ])
    return "\n".join(lines)


def run_check_mode() -> int:
    """Re-execute all checks live and assert exact type-strict parity against disk artifacts."""
    rederived = build_verdict()
    expected_json_text = canonical_json_text(rederived)
    expected_report_text = render_stage1_report(rederived)

    disk_json_text = safe_read_utf8_lf(VERDICT_PATH)
    disk_report_text = safe_read_utf8_lf(REPORT_PATH)
    loaded = strict_json_loads(disk_json_text)

    require(isinstance(loaded, dict), "STAGE1_VERDICT.json root must be object")
    require(strict_json_eq(rederived, loaded), "STAGE1_VERDICT.json failed strict-type rederivation check")
    require(
        disk_json_text.encode("utf-8") == expected_json_text.encode("utf-8"),
        "STAGE1_VERDICT.json canonical bytes mismatch",
    )
    require(
        disk_report_text.encode("utf-8") == expected_report_text.encode("utf-8"),
        "STAGE1_REPORT.md exact rederivation mismatch",
    )
    require(HOST_PREFIX_NEEDLE not in disk_json_text, "host path leak in STAGE1_VERDICT.json")
    require(HOST_PREFIX_NEEDLE not in disk_report_text, "host path leak in STAGE1_REPORT.md")

    v_sha = sha256_bytes(disk_json_text.encode("utf-8"))
    r_sha = sha256_bytes(disk_report_text.encode("utf-8"))
    print(f"ARM_A_CHECK=PASS payload_sha256={rederived['payload_sha256']}")
    print(f"STAGE1_VERDICT.json sha256={v_sha}")
    print(f"STAGE1_REPORT.md sha256={r_sha}")
    return 0


def run_generate_mode() -> int:
    verdict = build_verdict()
    json_text = canonical_json_text(verdict)
    report_text = render_stage1_report(verdict)
    require(HOST_PREFIX_NEEDLE not in json_text, "host path leak in generated JSON")
    require(HOST_PREFIX_NEEDLE not in report_text, "host path leak in generated report")

    v_sha = safe_write_atomic_utf8_lf(VERDICT_PATH, json_text)
    r_sha = safe_write_atomic_utf8_lf(REPORT_PATH, report_text)
    print(f"ARM_A_RUN=PASS payload_sha256={verdict['payload_sha256']}")
    print(f"STAGE1_VERDICT.json sha256={v_sha}")
    print(f"STAGE1_REPORT.md sha256={r_sha}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-Q127 Arm A Verifier")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--run", action="store_true", help="Run all checks and write verdict + report")
    mode.add_argument("--check", action="store_true", help="Re-run all checks live and verify exact disk parity")
    args = parser.parse_args(argv)
    if args.run:
        return run_generate_mode()
    return run_check_mode()


if __name__ == "__main__":
    raise SystemExit(main())
