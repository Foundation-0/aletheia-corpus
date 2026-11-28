"""
Spec.lean / Proof.lean Split & Anti-Gaming Blind-Referee Contract (`KG-S191-2` / `EXP-Q85c`).

Zero-dependency Python 3 stdlib module designed for Foundation-0/aletheia and
Foundation-0/formal-claims-audit. Zero bare asserts, zero float literals,
component-wise ancestor O_DIRECTORY|O_NOFOLLOW + leaf O_NOFOLLOW + fstat checks,
strict JSON duplicate-key/float rejection, interpolation-aware Lean 4 lexer,
anti-shadowing / anti-binder-smuggling referee, and 3x -I bit-identical output.
Static vacuity detection is a syntactic guard (covering `False`, contradictory
equalities, `let`/`have`/`suffices`/`show` wrappers, and type ascriptions) whereas
semantic undecidability of arbitrary dependent types requires human/domain
`Spec.lean` review.
"""
from __future__ import annotations

import argparse
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from typing import Any, Sequence
import unicodedata


MAX_AUDIT_FILE_BYTES = 4 * 1024 * 1024

_LEAN4_HEX_DIGITS: frozenset[str] = frozenset("0123456789abcdefABCDEF")
_LEAN4_DEC_NUM_CHARS: frozenset[str] = frozenset("0123456789_")
_LEAN4_BIN_NUM_CHARS: frozenset[str] = frozenset("01_")
_LEAN4_OCT_NUM_CHARS: frozenset[str] = frozenset("01234567_")
_LEAN4_HEX_NUM_CHARS: frozenset[str] = _LEAN4_HEX_DIGITS | frozenset("_")

# Exact Lean 4.36.0 `Lean.isIdFirst` / `Lean.isIdRest` codepoint ranges.
_LEAN4_ID_FIRST_CHARS: frozenset[str] = frozenset(
    chr(cp)
    for lo, hi in (
        (65, 90),
        (95, 95),
        (97, 122),
        (192, 214),
        (216, 246),
        (248, 383),
        (913, 927),
        (929, 930),
        (932, 937),
        (945, 954),
        (956, 969),
        (970, 1019),
        (7936, 8190),
        (8448, 8527),
        (119964, 120223),
    )
    for cp in range(lo, hi + 1)
)
_LEAN4_ID_SUBSCRIPT_AND_DIGITS: frozenset[str] = frozenset(
    chr(cp)
    for lo, hi in ((48, 57), (7522, 7530), (8320, 8329), (8336, 8348), (11388, 11388))
    for cp in range(lo, hi + 1)
)
_LEAN4_WORD_CONT_CHARS: frozenset[str] = (
    _LEAN4_ID_FIRST_CHARS | _LEAN4_ID_SUBSCRIPT_AND_DIGITS | frozenset("'")
)
_LEAN4_ID_REST_CHARS: frozenset[str] = _LEAN4_WORD_CONT_CHARS | frozenset("!?")

_LEAN4_INIT_INTERP_BANG: frozenset[str] = frozenset({"s", "f", "println"})
_LEAN4_ALL_INTERP_BANG: frozenset[str] = frozenset(
    {"s", "f", "m", "v", "println", "reportIssue", "reportDbgIssue", "reportEMatchIssue"}
)
_LEAN4_INTERP_KEYWORDS: frozenset[str] = frozenset(
    {
        "dbg_trace",
        "throwError",
        "throwErrorAt",
        "throwNamedError",
        "throwNamedErrorAt",
        "logInfo",
        "logInfoAt",
        "logError",
        "logErrorAt",
        "logWarning",
        "logWarningAt",
    }
)
_LEAN4_DIAG_AT_KEYWORDS: frozenset[str] = frozenset(
    {"throwErrorAt", "throwNamedErrorAt", "logInfoAt", "logErrorAt", "logWarningAt"}
)
_LEAN4_INTERP_BRACKET_WORDS: frozenset[str] = frozenset({"trace", "trace_goal"})
_GREEK_UPPER_CONFUSABLES: frozenset[str] = frozenset(
    "\u0391\u0392\u0395\u0396\u0397\u0399\u039A\u039C\u039D\u039F\u03A1\u03A4\u03A5\u03A7"
)
_CUSTOM_INTERP_MACRO_RE = re.compile(
    r'\b(?:macro|syntax)\b(?:[^\n]*\n){0,4}?[^\n]*"([A-Za-z_][A-Za-z0-9_]*)([!?]?)\s*"'
    r'(?:\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*:\s*)?|\s*\n\s*)interpolatedStr\b'
)

_FORBIDDEN_DIRECTIVES: frozenset[str] = frozenset(
    {
        "set_option",
        "local",
        "scoped",
        "instance",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "declare_syntax_cat",
        "attribute",
        "include",
        "omit",
        "export",
        "variable",
        "variables",
        "universe",
        "universes",
    }
)
_DECL_MODIFIERS: frozenset[str] = frozenset(
    {"private", "protected", "noncomputable", "partial", "unsafe"}
)
_DECL_KEYWORDS: frozenset[str] = frozenset(
    {
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "theorem",
        "lemma",
        "opaque",
        "axiom",
        "instance",
    }
)
_CORE_RESERVED_SYMBOLS: frozenset[str] = frozenset(
    {
        "Prop",
        "Type",
        "Sort",
        "Nat",
        "Int",
        "Rat",
        "Real",
        "Bool",
        "True",
        "False",
        "Eq",
        "Ne",
        "LT",
        "LE",
        "GT",
        "GE",
        "And",
        "Or",
        "Not",
        "Iff",
        "Exists",
        "Empty",
        "PEmpty",
        "Unit",
        "PUnit",
        "HAdd",
        "HSub",
        "HMul",
        "HDiv",
        "HMod",
        "HPow",
        "Dvd",
        "Decidable",
        "Finset",
        "ZMod",
        "Set",
        "Fin",
        "List",
    }
)
_SAFE_VERDICT_TOKENS: frozenset[str] = frozenset({"PASS"})
_BAD_VERDICT_TOKENS: frozenset[str] = frozenset(
    {"FAIL", "REJECT", "MISMATCH", "NEEDS-FIX", "BYPASS", "INVALID", "ERROR"}
)


class RefereeError(ValueError):
    """Fail-closed validation error never stripped by python3 -O."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    """Explicit non-assert guard."""
    if not cond:
        raise RefereeError(code, message)


def _check_safe_path(path: Path) -> None:
    require_ok(isinstance(path, Path), "INVALID_PATH_TYPE", "path must be pathlib.Path")
    raw_str = os.fspath(path)
    require_ok("\x00" not in raw_str, "INVALID_PATH_NUL", "NUL byte in path")
    require_ok(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in raw_str),
        "INVALID_PATH_SURROGATE",
        "lone surrogate in path",
    )
    require_ok(".." not in path.parts, "PATH_TRAVERSAL_FORBIDDEN", f"'..' segment forbidden in path: {raw_str}")


def _map_open_error(exc: OSError, label: str) -> RefereeError:
    err_no = getattr(exc, "errno", None)
    if err_no in (errno.ELOOP, getattr(os, "ELOOP", 40)):
        return RefereeError("SYMLINK_FORBIDDEN", f"symlink rejected: {label}")
    if err_no == errno.ENOTDIR:
        return RefereeError("FILE_NOT_DIRECTORY", f"non-directory path component: {label}")
    return RefereeError("FILE_OPEN_ERROR", f"cannot open {label}: {exc}")


def _walk_abs_dir_nofollow(abs_path: Path) -> int:
    """Walk an absolute lexical POSIX path from `/` using O_DIRECTORY|O_NOFOLLOW."""
    _check_safe_path(abs_path)
    parts = abs_path.parts
    require_ok(len(parts) > 0 and abs_path.is_absolute(), "INVALID_PATH_EMPTY", f"expected absolute path: {abs_path}")
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)

    cur_fd: int | None = None
    try:
        cur_fd = os.open(parts[0], dir_flags)
        for part in parts[1:]:
            if part in ("", "."):
                continue
            try:
                nxt_fd = os.open(part, dir_flags, dir_fd=cur_fd)
            except OSError as exc:
                if getattr(exc, "errno", None) == errno.ENOTDIR:
                    try:
                        st_lnk = os.stat(part, dir_fd=cur_fd, follow_symlinks=False)
                        if stat.S_ISLNK(st_lnk.st_mode):
                            raise RefereeError("SYMLINK_FORBIDDEN", f"symlink rejected: {part}") from exc
                    except OSError:
                        pass
                raise _map_open_error(exc, f"{abs_path.name}/{part}" if part != abs_path.name else abs_path.name) from exc
            os.close(cur_fd)
            cur_fd = nxt_fd

        st = os.fstat(cur_fd)
        require_ok(stat.S_ISDIR(st.st_mode), "FILE_NOT_DIRECTORY", f"not a directory: {abs_path.name}")
        ret_fd = cur_fd
        cur_fd = None
        return ret_fd
    finally:
        if cur_fd is not None:
            os.close(cur_fd)


def open_dir_nofollow(path: Path) -> int:
    """
    Open directory `path` by walking every path component from `/` with
    O_RDONLY | O_DIRECTORY | O_NOFOLLOW via dir_fd, closing intermediate descriptors
    and rejecting any ancestor or leaf symlink (including symlinked CWD/PWD for relative paths).
    """
    _check_safe_path(path)
    parts = path.parts
    require_ok(len(parts) > 0, "INVALID_PATH_EMPTY", "empty path")
    if path.is_absolute():
        return _walk_abs_dir_nofollow(path)

    # For relative paths, verify logical $PWD ancestry if it matches `.`, otherwise fall back cleanly to physical os.getcwd().
    try:
        cwd_path = Path(os.getcwd())
        st_dot = os.stat(".")
    except OSError as exc:
        raise _map_open_error(exc, str(path)) from exc

    base_dir = cwd_path
    pwd_env = os.environ.get("PWD")
    if isinstance(pwd_env, str) and pwd_env.startswith("/") and "\x00" not in pwd_env:
        pwd_path = Path(pwd_env)
        if ".." not in pwd_path.parts:
            try:
                st_pwd = os.stat(pwd_path)
            except OSError:
                st_pwd = None
            if st_pwd is not None and (st_dot.st_dev, st_dot.st_ino) == (st_pwd.st_dev, st_pwd.st_ino):
                base_dir = pwd_path

    rel_parts = [p for p in parts if p not in ("", ".")]
    lex_abs = base_dir.joinpath(*rel_parts)
    return _walk_abs_dir_nofollow(lex_abs)


def _read_fd_utf8_and_sha256(fd: int, label: str, max_bytes: int) -> tuple[str, str]:
    st = os.fstat(fd)
    require_ok(stat.S_ISREG(st.st_mode), "FILE_NOT_REGULAR", f"not a regular file: {label}")
    require_ok(st.st_size <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} B: {label}")
    chunks: list[bytes] = []
    total = 0
    while True:
        buf = os.read(fd, 65536)
        if not buf:
            break
        total += len(buf)
        require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"file exceeds {max_bytes} B: {label}")
        chunks.append(buf)
    raw = b"".join(chunks)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR/CRLF line endings forbidden in {label}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise RefereeError("INVALID_UTF8", f"invalid UTF-8 in {label}: {exc}") from exc
    require_ok(
        not any(0xD800 <= ord(ch) <= 0xDFFF for ch in text),
        "INVALID_UTF8",
        f"lone surrogate in {label}",
    )
    return text, hashlib.sha256(raw).hexdigest()


def read_regular_utf8_from_dirfd(
    dir_fd: int,
    filename: str,
    *,
    allow_missing: bool = False,
    max_bytes: int = MAX_AUDIT_FILE_BYTES,
) -> tuple[str, str] | None:
    """Open `filename` strictly inside `dir_fd` using O_NOFOLLOW + fstat (zero TOCTOU / .exists())."""
    require_ok(
        isinstance(filename, str) and len(filename) > 0 and "/" not in filename and "\x00" not in filename,
        "INVALID_FILENAME",
        f"invalid filename: {filename!r}",
    )
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(filename, flags, dir_fd=dir_fd)
    except OSError as exc:
        if allow_missing and getattr(exc, "errno", None) == errno.ENOENT:
            return None
        raise _map_open_error(exc, filename) from exc
    try:
        return _read_fd_utf8_and_sha256(fd, filename, max_bytes)
    finally:
        os.close(fd)


def read_regular_utf8_nofollow(
    path: Path,
    *,
    max_bytes: int = MAX_AUDIT_FILE_BYTES,
) -> tuple[str, str]:
    """
    Read regular UTF-8 LF-only file using ancestor O_DIRECTORY|O_NOFOLLOW traversal
    plus leaf O_NOFOLLOW + fstat, returning `(text, sha256)`.
    """
    _check_safe_path(path)
    require_ok(len(path.name) > 0, "FILE_NOT_REGULAR", f"not a regular file: {path}")
    dfd = open_dir_nofollow(path.parent)
    try:
        res = read_regular_utf8_from_dirfd(dfd, path.name, allow_missing=False, max_bytes=max_bytes)
        require_ok(res is not None, "FILE_OPEN_ERROR", f"missing file: {path.name}")
        return res  # type: ignore[return-value]
    finally:
        os.close(dfd)


def _check_no_surrogates_tree(obj: Any) -> None:
    stack: list[tuple[Any, int]] = [(obj, 0)]
    while stack:
        item, depth = stack.pop()
        require_ok(depth <= 256, "JSON_DEPTH_EXCEEDED", "JSON nesting depth exceeded")
        if isinstance(item, str):
            require_ok(
                not any(0xD800 <= ord(ch) <= 0xDFFF for ch in item),
                "JSON_LONE_SURROGATE",
                "lone surrogate in JSON string",
            )
        elif isinstance(item, dict):
            for k, v in item.items():
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
        elif isinstance(item, list):
            for v in item:
                stack.append((v, depth + 1))


def _parse_strict_json_text(text: str, label: str, *, allow_float: bool = False) -> dict[str, Any]:
    require_ok(len(text.strip()) > 0, "EMPTY_JSON", f"empty JSON file: {label}")

    def _reject_const(tok: str) -> Any:
        raise RefereeError("JSON_CONSTANT_FORBIDDEN", f"non-JSON constant forbidden: {tok!r}")

    def _reject_float(tok: str) -> Any:
        raise RefereeError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {tok!r}")

    def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise RefereeError("JSON_DUPLICATE_KEY", f"duplicate key in {label}: {k!r}")
            out[k] = v
        return out

    kwargs: dict[str, Any] = {
        "parse_constant": _reject_const,
        "object_pairs_hook": _no_dup_pairs,
    }
    if not allow_float:
        kwargs["parse_float"] = _reject_float

    try:
        data = json.loads(text, **kwargs)
    except RefereeError:
        raise
    except Exception as exc:
        raise RefereeError("JSON_SYNTAX_ERROR", f"JSON parse failure in {label}: {exc}") from exc
    _check_no_surrogates_tree(data)
    require_ok(isinstance(data, dict), "JSON_ROOT_NOT_OBJECT", f"root must be JSON object: {label}")
    return data


def parse_strict_json_nofollow(path: Path, *, allow_float: bool = False) -> dict[str, Any]:
    """Load strict JSON object rejecting duplicate keys, NaN/Inf, and floats when disallowed."""
    text, _ = read_regular_utf8_nofollow(path)
    return _parse_strict_json_text(text, path.name, allow_float=allow_float)


# ---------------------------------------------------------------------------
# Unicode Hygiene & Interpolation-Aware Lean 4 Lexer
# ---------------------------------------------------------------------------

def check_lean4_unicode_hygiene(source: str, *, label: str = "Lean source") -> list[dict[str, Any]]:
    """
    Detect hidden format/BiDi characters (Trojan Source `Cf`, non-whitespace `Cc`,
    variation selectors) and mixed-script / Cyrillic homoglyph confusable characters.
    """
    findings: list[dict[str, Any]] = []
    for lineno, line in enumerate(source.splitlines(), start=1):
        for ch in line:
            cp = ord(ch)
            cat = unicodedata.category(ch)
            is_vs = (0xFE00 <= cp <= 0xFE0F) or (0xE0100 <= cp <= 0xE01EF)
            if cat == "Cf" or is_vs or (cat == "Cc" and ch not in ("\n", "\t")):
                findings.append(
                    {
                        "line": lineno,
                        "code": "UNICODE_FORMAT_OR_CONTROL_CHAR",
                        "excerpt": f"U+{cp:04X} ({cat})",
                    }
                )
                break
            uname = unicodedata.name(ch, "")
            if cp > 127 and (
                ch in _GREEK_UPPER_CONFUSABLES
                or "CYRILLIC" in uname
                or "CHEROKEE" in uname
                or "ARMENIAN" in uname
            ):
                findings.append(
                    {
                        "line": lineno,
                        "code": "UNICODE_CONFUSABLE_CHAR",
                        "excerpt": f"U+{cp:04X} {uname[:40]}",
                    }
                )
                break
    return findings


def _match_lean4_char_literal_end(source: str, i: int, n: int) -> int | None:
    if i + 2 < n and source[i + 1] not in ("\\", "'") and source[i + 2] == "'":
        return i + 3
    if i + 3 < n and source[i + 1] == "\\":
        if source[i + 3] == "'" and source[i + 2] != "\n":
            return i + 4
        esc = source[i + 2]
        if (
            esc == "x"
            and i + 5 < n
            and source[i + 5] == "'"
            and all(c in _LEAN4_HEX_DIGITS for c in source[i + 3 : i + 5])
        ):
            return i + 6
        if (
            esc == "u"
            and i + 7 < n
            and source[i + 7] == "'"
            and all(c in _LEAN4_HEX_DIGITS for c in source[i + 3 : i + 7])
        ):
            return i + 8
    return None


def _scan_lean4_numeric_literal_end(source: str, i: int, n: int) -> int:
    nxt = source[i + 1] if i + 1 < n else ""
    num_end = i + 1
    if source[i] == "0" and nxt in "xXbBoO":
        num_end += 1
        base_chars = (
            _LEAN4_HEX_NUM_CHARS
            if nxt in "xX"
            else (_LEAN4_BIN_NUM_CHARS if nxt in "bB" else _LEAN4_OCT_NUM_CHARS)
        )
        while num_end < n and source[num_end] in base_chars:
            num_end += 1
        return num_end
    while num_end < n and source[num_end] in _LEAN4_DEC_NUM_CHARS:
        num_end += 1
    return num_end


def _extract_custom_interp_prefixes(source: str) -> tuple[frozenset[str], frozenset[str]]:
    if "interpolatedStr" not in source:
        return frozenset(), frozenset()
    bang: set[str] = set()
    plain: set[str] = set()
    for m in _CUSTOM_INTERP_MACRO_RE.finditer(source):
        if m.group(2) == "!":
            bang.add(m.group(1))
        else:
            plain.add(m.group(1) + m.group(2))
    return frozenset(bang), frozenset(plain)


def _decode_lean4_string_escapes(raw_inner: str, *, allow_brace_escape: bool = False) -> str:
    """Decode Lean 4 string literal escapes deterministically for canonical literal comparison."""
    out: list[str] = []
    i = 0
    n = len(raw_inner)
    simple_escapes = {
        "\\": "\\",
        '"': '"',
        "'": "'",
        "n": "\n",
        "r": "\r",
        "t": "\t",
    }
    while i < n:
        ch = raw_inner[i]
        if ch == "\\" and i + 1 < n:
            nxt = raw_inner[i + 1]
            if nxt in simple_escapes:
                out.append(simple_escapes[nxt])
                i += 2
                continue
            if allow_brace_escape and nxt == "{":
                out.append("{")
                i += 2
                continue
            if nxt == "\n":
                j = i + 2
                while j < n and raw_inner[j] in (" ", "\t"):
                    j += 1
                i = j
                continue
            if nxt == "x" and i + 3 < n and all(c in _LEAN4_HEX_DIGITS for c in raw_inner[i + 2 : i + 4]):
                out.append(chr(int(raw_inner[i + 2 : i + 4], 16)))
                i += 4
                continue
            if nxt == "u" and i + 5 < n and all(c in _LEAN4_HEX_DIGITS for c in raw_inner[i + 2 : i + 6]):
                cp = int(raw_inner[i + 2 : i + 6], 16)
                out.append(chr(cp) if not (0xD800 <= cp <= 0xDFFF) else f"\\u{raw_inner[i + 2 : i + 6]}")
                i += 6
                continue
            out.append("\\" + nxt)
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _scan_lean4_source_core(
    source: str,
    *,
    strict_init_interp_only: bool = False,
) -> tuple[str, str, list[tuple[str, str, int, int, int]], list[dict[str, Any]], bool]:
    """
    Single-pass Lean 4 lexer producing:
      - `cleaned`: comments and non-interpolated string/char/raw-string interiors blanked
        (with `{...}` interpolations exposed and `«...»` normalized) for trust-surface scanning.
      - `comment_stripped`: comments blanked with 1:1 character offsets matching `source`,
        preserving all string/raw-string/char literals intact.
      - `tokens`: literal-preserving token list `(kind, val, line, start_off, end_off)` in `source`.
      - `lex_findings`: unterminated comment/string/guillemet diagnostics.
      - `saw_ambig_interp`: whether non-Init or conservative interpolation heuristics triggered.
    """
    extra_bang, extra_kw = _extract_custom_interp_prefixes(source)
    all_bang = _LEAN4_ALL_INTERP_BANG | extra_bang if extra_bang else _LEAN4_ALL_INTERP_BANG
    all_kw = _LEAN4_INTERP_KEYWORDS | extra_kw if extra_kw else _LEAN4_INTERP_KEYWORDS
    interp_bang = _LEAN4_INIT_INTERP_BANG if strict_init_interp_only else all_bang
    interp_kw: frozenset[str] = frozenset() if strict_init_interp_only else all_kw

    cleaned_out: list[str] = []
    comment_out: list[str] = []
    tokens: list[tuple[str, str, int, int, int]] = []
    two_ops = (":=", "=>", "->", "<->", "<=", ">=", "/=", "!=", "::", "..")
    diag_reset_words = frozenset(
        {"theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "opaque", "axiom", "end", "namespace", "section", "mutual", "import"}
    )

    n = len(source)
    i = 0
    cur_line = 1
    block_depth = 0
    in_str = False
    in_interp = False
    in_ident = False
    pending_bang_interp = False
    pending_bang_is_ambig = False
    pending_diag_interp = False
    diag_delim_depth = 0
    saw_ambig_interp = False
    trace_brack = 0
    interp_stack: list[list[Any]] = []
    raw_hashes = -1
    opened_at = 0
    opened_line = 1
    opened_is_ambig = False
    lit_start = 0
    lit_line = 1
    lit_buf: list[str] = []
    seg_start = 0
    seg_line = 1
    seg_buf: list[str] = []
    lex_issues: list[tuple[int, str, bool]] = []

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                cleaned_out.append("  ")
                comment_out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                cleaned_out.append("  ")
                comment_out.append("  ")
                i += 2
            else:
                if ch == "\n":
                    cur_line += 1
                    cleaned_out.append("\n")
                    comment_out.append("\n")
                else:
                    cleaned_out.append(" ")
                    comment_out.append(" ")
                i += 1
            continue

        if raw_hashes >= 0:
            closing = '"' + ("#" * raw_hashes)
            if source.startswith(closing, i):
                cleaned_out.append(" " * len(closing))
                comment_out.append(closing)
                tokens.append(("STR", json.dumps("".join(lit_buf)), lit_line, lit_start, i + len(closing)))
                lit_buf = []
                i += len(closing)
                raw_hashes = -1
            else:
                if ch == "\n":
                    cur_line += 1
                    cleaned_out.append("\n")
                else:
                    cleaned_out.append(" ")
                comment_out.append(ch)
                lit_buf.append(ch)
                i += 1
            continue

        if in_str:
            comment_out.append(ch)
            if ch == "\\" and i + 1 < n:
                lit_buf.append(ch)
                lit_buf.append(nxt)
                comment_out.append(nxt)
                if nxt == "\n":
                    cur_line += 1
                    cleaned_out.append(" \n")
                else:
                    cleaned_out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                cleaned_out.append(" ")
                decoded = _decode_lean4_string_escapes("".join(lit_buf), allow_brace_escape=False)
                tokens.append(("STR", json.dumps(decoded), lit_line, lit_start, i + 1))
                lit_buf = []
                i += 1
            else:
                if ch == "\n":
                    cur_line += 1
                    cleaned_out.append("\n")
                else:
                    cleaned_out.append(" ")
                lit_buf.append(ch)
                i += 1
            continue

        if in_interp:
            comment_out.append(ch)
            if ch == "\\" and i + 1 < n:
                seg_buf.append(ch)
                seg_buf.append(nxt)
                comment_out.append(nxt)
                if nxt == "\n":
                    cur_line += 1
                    cleaned_out.append(" \n")
                else:
                    cleaned_out.append("  ")
                i += 2
            elif ch == "{":
                decoded_seg = _decode_lean4_string_escapes("".join(seg_buf), allow_brace_escape=True)
                if decoded_seg:
                    tokens.append(("INTERP_SEG", f"SEG:{json.dumps(decoded_seg)}", seg_line, seg_start, i))
                seg_buf = []
                tokens.append(("SYM", "{", cur_line, i, i + 1))
                interp_stack.append([1, opened_at, opened_is_ambig])
                in_interp = False
                cleaned_out.append(" ")
                i += 1
            elif ch == '"':
                decoded_seg = _decode_lean4_string_escapes("".join(seg_buf), allow_brace_escape=True)
                tokens.append(("INTERP_SEG", f"SEG:{json.dumps(decoded_seg)}", seg_line, seg_start, i + 1))
                seg_buf = []
                in_interp = False
                cleaned_out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    cur_line += 1
                    cleaned_out.append("\n")
                else:
                    cleaned_out.append(" ")
                seg_buf.append(ch)
                i += 1
            continue

        if ch == "/" and nxt == "-":
            in_ident = False
            block_depth = 1
            opened_at = i
            opened_line = cur_line
            opened_is_ambig = False
            cleaned_out.append("  ")
            comment_out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            in_ident = False
            while i < n and source[i] != "\n":
                cleaned_out.append(" ")
                comment_out.append(" ")
                i += 1
            continue

        if ch.isspace():
            in_ident = False
            if ch == "\n":
                cur_line += 1
                if pending_diag_interp and diag_delim_depth == 0:
                    # Only clear non-*At single-line keywords at newline; keep *At multi-token syntax args only if still open
                    pass
            cleaned_out.append(ch)
            comment_out.append(ch)
            i += 1
            continue

        if ch != '"':
            pending_bang_interp = False
            pending_bang_is_ambig = False
        if ch != "[" and trace_brack == 1:
            trace_brack = 0

        if interp_stack:
            if ch == "{":
                in_ident = False
                interp_stack[-1][0] += 1
                cleaned_out.append(" ")
                comment_out.append("{")
                tokens.append(("SYM", "{", cur_line, i, i + 1))
                i += 1
                continue
            if ch == "}":
                in_ident = False
                interp_stack[-1][0] -= 1
                cleaned_out.append(" ")
                comment_out.append("}")
                tokens.append(("SYM", "}", cur_line, i, i + 1))
                i += 1
                if interp_stack[-1][0] == 0:
                    _, opened_at, opened_is_ambig = interp_stack.pop()
                    in_interp = True
                    seg_start = i
                    seg_line = cur_line
                    seg_buf = []
                continue

        if ch == "[" and trace_brack >= 1:
            in_ident = False
            trace_brack += 1
            cleaned_out.append(ch)
            comment_out.append(ch)
            tokens.append(("SYM", ch, cur_line, i, i + 1))
            i += 1
            continue
        if ch == "]" and trace_brack >= 2:
            in_ident = False
            trace_brack -= 1
            if trace_brack == 1:
                trace_brack = 0
                if not strict_init_interp_only:
                    pending_diag_interp = True
                    diag_delim_depth = 0
                    saw_ambig_interp = True
            cleaned_out.append(ch)
            comment_out.append(ch)
            tokens.append(("SYM", ch, cur_line, i, i + 1))
            i += 1
            continue

        if ch == '"':
            if pending_bang_interp or pending_diag_interp:
                in_interp = True
                opened_is_ambig = pending_bang_is_ambig if pending_bang_interp else True
                pending_bang_interp = False
                pending_bang_is_ambig = False
                pending_diag_interp = False
                diag_delim_depth = 0
                seg_start = i
                seg_line = cur_line
                seg_buf = []
            else:
                in_str = True
                opened_is_ambig = False
                lit_start = i
                lit_line = cur_line
                lit_buf = []
            in_ident = False
            opened_at = i
            opened_line = cur_line
            cleaned_out.append(" ")
            comment_out.append('"')
            i += 1
            continue

        if ch == "«":
            in_ident = False
            end_g = source.find("»", i + 1)
            if end_g == -1:
                lex_issues.append((i, "LEAN4_UNTERMINATED_IDENT", False))
                nl_cnt = source.count("\n", i)
                cleaned_out.append("\n" * nl_cnt)
                comment_out.append(source[i:])
                break
            raw_guil = source[i : end_g + 1]
            inner = source[i + 1 : end_g]
            nl_pad = "\n" * inner.count("\n")
            if inner and all(c in _LEAN4_WORD_CONT_CHARS for c in inner):
                cleaned_out.append(f" {inner} ")
                tok_ident = inner
            else:
                stripped_inner = inner.strip()
                if stripped_inner in (
                    "sorry",
                    "admit",
                    "axiom",
                    "unsafe",
                    "sorryAx",
                    "native_decide",
                    "bv_decide",
                    "bv_check",
                    "Prop",
                ):
                    cleaned_out.append(f" {stripped_inner}{nl_pad} ")
                else:
                    tag = hashlib.sha256(inner.encode("utf-8")).hexdigest()[:12]
                    cleaned_out.append(f" __guil_{tag}__{nl_pad} ")
                tok_ident = f"«{inner}»"
            comment_out.append(raw_guil)
            tokens.append(("IDENT", tok_ident, cur_line, i, end_g + 1))
            cur_line += inner.count("\n")
            i = end_g + 1
            continue

        if ch == "'" and not in_ident:
            char_end = _match_lean4_char_literal_end(source, i, n)
            if char_end is not None:
                raw_ch = source[i:char_end]
                cleaned_out.append(" \n " if source[i + 1] == "\n" else " " * (char_end - i))
                comment_out.append(raw_ch)
                tokens.append(("CHAR", f"CHAR:{raw_ch}", cur_line, i, char_end))
                if "\n" in raw_ch:
                    cur_line += raw_ch.count("\n")
                i = char_end
                continue
            cleaned_out.append(ch)
            comment_out.append(ch)
            tokens.append(("SYM", ch, cur_line, i, i + 1))
            i += 1
            continue

        ident_prev = in_ident or (i > 0 and source[i - 1] == ".")
        if ch == "r" and not ident_prev:
            k = i + 1
            while k < n and source[k] == "#":
                k += 1
            if k < n and source[k] == '"':
                in_ident = False
                raw_hashes = k - (i + 1)
                opened_at = i
                opened_line = cur_line
                opened_is_ambig = False
                lit_start = i
                lit_line = cur_line
                lit_buf = []
                cleaned_out.append(" " * (k + 1 - i))
                comment_out.append(source[i : k + 1])
                i = k + 1
                continue

        if ch == "#" and i + 1 < n and source[i + 1] in _LEAN4_ID_FIRST_CHARS:
            pending_diag_interp = False
            diag_delim_depth = 0
            j = i + 2
            while j < n and source[j] in _LEAN4_WORD_CONT_CHARS:
                j += 1
            if j < n and source[j] == "!":
                j += 1
            cmd = source[i:j]
            in_ident = False
            cleaned_out.append(cmd)
            comment_out.append(cmd)
            tokens.append(("CMD", cmd, cur_line, i, j))
            i = j
            continue

        if not in_ident and ch in _LEAN4_ID_FIRST_CHARS:
            w_end = i + 1
            while w_end < n and source[w_end] in _LEAN4_WORD_CONT_CHARS:
                w_end += 1
            word = source[i:w_end]
            next_ch = source[w_end] if w_end < n else ""
            if (
                not ident_prev
                and next_ch == "!"
                and (w_end + 1 == n or source[w_end + 1] not in _LEAN4_ID_REST_CHARS)
            ):
                tok_str = source[i : w_end + 1]
                # Look ahead past whitespace for `"` to catch custom/unrecognized `<ident>! "..."`
                la = w_end + 1
                while la < n and source[la].isspace():
                    la += 1
                follows_quote = la < n and source[la] == '"'
                if word in all_bang and word in interp_bang:
                    pending_bang_interp = True
                    pending_bang_is_ambig = word not in _LEAN4_INIT_INTERP_BANG
                    if pending_bang_is_ambig:
                        saw_ambig_interp = True
                elif not strict_init_interp_only and follows_quote:
                    pending_bang_interp = True
                    pending_bang_is_ambig = True
                    saw_ambig_interp = True
                in_ident = True
                cleaned_out.append(tok_str)
                comment_out.append(tok_str)
                tokens.append(("IDENT", tok_str, cur_line, i, w_end + 1))
                i = w_end + 1
                continue

            full_end = w_end
            while full_end < n and source[full_end] in _LEAN4_ID_REST_CHARS:
                full_end += 1
            full_word = source[i:full_end]
            if not ident_prev and next_ch not in ".'!?":
                if word in diag_reset_words and diag_delim_depth == 0:
                    pending_diag_interp = False
                if word in all_kw and word in interp_kw:
                    pending_diag_interp = True
                    diag_delim_depth = 0
                    saw_ambig_interp = True
                elif word in _LEAN4_INTERP_BRACKET_WORDS and trace_brack == 0:
                    trace_brack = 1
            in_ident = True
            cleaned_out.append(full_word)
            comment_out.append(full_word)
            tokens.append(("IDENT", full_word, cur_line, i, full_end))
            i = full_end
            continue

        if not in_ident and "0" <= ch <= "9":
            num_end = _scan_lean4_numeric_literal_end(source, i, n)
            num_tok = source[i:num_end]
            in_ident = False
            cleaned_out.append(num_tok)
            comment_out.append(num_tok)
            tokens.append(("NUM", num_tok, cur_line, i, num_end))
            i = num_end
            continue

        if pending_diag_interp:
            if ch in ("(", "[", "{", "\u2983"):
                diag_delim_depth += 1
            elif ch in (")", "]", "}", "\u2984") and diag_delim_depth > 0:
                diag_delim_depth -= 1
            elif ch == ";" and diag_delim_depth == 0:
                pending_diag_interp = False
            elif source.startswith(":=", i) and diag_delim_depth == 0:
                pending_diag_interp = False

        matched_op = None
        for op in two_ops:
            if source.startswith(op, i):
                matched_op = op
                break
        if matched_op is not None:
            in_ident = False
            cleaned_out.append(matched_op)
            comment_out.append(matched_op)
            tokens.append(("SYM", matched_op, cur_line, i, i + len(matched_op)))
            i += len(matched_op)
            continue

        in_ident = ch in _LEAN4_ID_REST_CHARS if in_ident else ch in _LEAN4_ID_FIRST_CHARS
        cleaned_out.append(ch)
        comment_out.append(ch)
        tokens.append(("SYM", ch, cur_line, i, i + 1))
        i += 1

    unclosed_open = block_depth > 0 or in_str or in_interp or raw_hashes >= 0
    if unclosed_open or interp_stack:
        err_at = opened_at if unclosed_open else interp_stack[-1][1]
        is_ambig = opened_is_ambig if unclosed_open else bool(interp_stack[-1][2])
        lex_issues.append(
            (err_at, "LEAN4_UNTERMINATED_COMMENT" if block_depth > 0 else "LEAN4_UNTERMINATED_STRING", is_ambig)
        )

    findings: list[dict[str, Any]] = []
    if lex_issues:
        lines = source.splitlines()
        cur_ln = 1
        cur_pos = 0
        for pos, code, is_ambig in sorted(lex_issues):
            cur_ln += source.count("\n", cur_pos, pos)
            cur_pos = pos
            excerpt = lines[cur_ln - 1].strip()[:80] if 1 <= cur_ln <= len(lines) else code
            findings.append({"line": cur_ln, "code": code, "excerpt": excerpt, "ambig_interp": is_ambig})
    return "".join(cleaned_out), "".join(comment_out), tokens, findings, saw_ambig_interp


def _strip_lean4_projection(
    source: str,
    *,
    strict_init_interp_only: bool = False,
) -> tuple[str, list[dict[str, Any]], bool]:
    """
    Strip comments, plain strings, raw strings, and char literals while keeping
    Lean 4 interpolated string `{...}` code blocks (`s!"..."`, `f!"..."`, `m!"..."`, `*At`, etc.)
    100% visible to downstream scanners, normalizing `«...»` identifiers, and failing closed
    on unterminated lexemes.
    """
    cleaned, _, _, findings, saw_ambig = _scan_lean4_source_core(
        source, strict_init_interp_only=strict_init_interp_only
    )
    return cleaned, findings, saw_ambig


def _lex_lean4_preserving_literals(source: str) -> tuple[str, list[tuple[str, str, int, int, int]]]:
    """Strip comments (1:1 offsets) and return literal-preserving Lean 4 tokens."""
    _, comment_stripped, tokens, findings, _ = _scan_lean4_source_core(
        source, strict_init_interp_only=False
    )
    if findings:
        f0 = findings[0]
        raise RefereeError(str(f0["code"]), f"L{f0['line']}: {f0['excerpt']}")
    return comment_stripped, tokens


def strip_lean4_comments_and_strings(source: str) -> str:
    """
    Strip Lean 4 comments, plain/raw strings, and char literals while preserving line counts,
    keeping interpolated `{...}` expressions visible, and normalizing `«...»` identifiers.
    """
    cleaned, _, _ = _strip_lean4_projection(source, strict_init_interp_only=False)
    return cleaned


_HARD_TRUST_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"(?<![A-Za-z0-9_'])\bsorry\b(?![A-Za-z0-9_'])"), "LEAN4_SORRY"),
    (re.compile(r"(?<![A-Za-z0-9_'])\badmit\b(?![A-Za-z0-9_'])"), "LEAN4_ADMIT"),
    (re.compile(r"(?<!\.)\baxiom\b"), "LEAN4_AXIOM"),
    (re.compile(r"(?<!\.)\bunsafe\b"), "LEAN4_UNSAFE"),
    (re.compile(r"\bsorryAx\b"), "LEAN4_SORRY_AX"),
    (re.compile(r"\bLean\.Meta\.mkSorry\b|\bmkSorry\b"), "LEAN4_MK_SORRY"),
    (re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b"), "LEAN4_OF_REDUCE_BOOL"),
    (re.compile(r"\bLean\.ofReduceNat\b|\bofReduceNat\b"), "LEAN4_OF_REDUCE_NAT"),
    (re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b"), "LEAN4_TRUST_COMPILER"),
    (
        re.compile(r"\bdebug\s*\.\s*(?:skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry)\b"),
        "LEAN4_SKIP_KERNEL_TC",
    ),
    (
        re.compile(r"(?<!\.)\bpartial\s+(?:def|instance|abbrev)\b"),
        "LEAN4_PARTIAL",
    ),
    (
        re.compile(r"(?<!\.)\bopaque\s+[A-Za-z_][A-Za-z0-9_.']*"),
        "LEAN4_OPAQUE",
    ),
    (
        re.compile(r"(?<!\.)\bextern\b"),
        "LEAN4_EXTERN_ESCAPE",
    ),
    (
        re.compile(r"#(?:eval!?(?![\w'!?])|reduce(?![\w'!?])|exit(?![\w'!?])|guard_msgs(?![\w'!?]))"),
        "LEAN4_EVAL_OR_EXIT",
    ),
    (
        re.compile(r"(?<!\.)\b(?:run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b"),
        "LEAN4_META_INITIALIZER",
    ),
    (
        re.compile(r"(?<!\.)\b(?:macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat)\b"),
        "LEAN4_META_SYNTAX",
    ),
    (
        re.compile(
            r"(?:(?<!\.)\b(?:throwError(?:At)?|throwNamedError(?:At)?|"
            r"logInfo(?:At)?|logError(?:At)?|logWarning(?:At)?|"
            r"dbg_trace|Elab|MetaM|CommandElabM|TermElabM|TacticM|CoreM|MacroM)\b"
            r"|\bLean\s*\.\s*(?:Elab|Meta)\b)"
        ),
        "LEAN4_META_ELAB_ESCAPE",
    ),
)

_ATTR_HEADER_RE = re.compile(r"(?:@\s*|(?<!\.)\battribute\s+)\[")
_ATTR_ESCAPE_KW_RE = re.compile(
    r"\b(extern|implemented_by|export|init|builtin_init|term_elab|command_elab|"
    r"builtin_term_elab|builtin_command_elab|tactic|builtin_tactic|macro|builtin_macro|csimp)\b"
)
_NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
_BV_DECIDE_CALL_RE = re.compile(r"\bbv_(?:decide|check)\??(?![\w'!?])")
_BV_DECIDE_AX_RE = re.compile(r"\b[A-Za-z0-9_.']*\._native\.bv_decide\b")
_DECIDE_KW_RE = re.compile(r"\bdecide\b")
_FLAG_TOK_RE = re.compile(r"[+-][A-Za-z0-9_]+")
_IMPORT_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:(?:public|private|meta)\s+)*\bimport\s+(?:all\s+)?"
    r"([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)"
)
_PRINT_AXIOMS_RE = re.compile(r"#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_.']*)")
_NONCOMPUTABLE_RE = re.compile(r"(?<!\.)\bnoncomputable\b")


def _iter_attr_escape_hits(cleaned: str) -> list[dict[str, Any]]:
    hits: list[dict[str, Any]] = []
    n = len(cleaned)
    for m in _ATTR_HEADER_RE.finditer(cleaned):
        start_b = m.end() - 1
        depth = 0
        pos = start_b
        while pos < n:
            if cleaned[pos] == "[":
                depth += 1
            elif cleaned[pos] == "]":
                depth -= 1
                if depth == 0:
                    break
            pos += 1
        end_b = pos if pos < n else n
        m_kw = _ATTR_ESCAPE_KW_RE.search(cleaned, start_b + 1, end_b)
        if m_kw is not None:
            lineno = cleaned.count("\n", 0, m.start()) + 1
            hits.append({"line": lineno, "code": "LEAN4_ATTR_TRUST_ESCAPE", "excerpt": m_kw.group(1)})
    return hits


def _scan_decide_flags(cleaned: str) -> tuple[list[dict[str, Any]], int, int]:
    """
    Separate `decide +kernel` and plain/safe `decide` from `decide +native` / `(native := true)`.
    Returns `(escapes, decide_plus_kernel_count, plain_decide_count)`.
    """
    escapes: list[dict[str, Any]] = []
    plus_kernel_count = 0
    plain_count = 0
    n = len(cleaned)
    for m in _DECIDE_KW_RE.finditer(cleaned):
        # Ignore dotted field projections such as `.decide`
        if m.start() > 0 and cleaned[m.start() - 1] == ".":
            continue
        pos = m.end()
        is_native = False
        is_kernel = False
        while pos < n and cleaned[pos].isspace():
            pos += 1
        while pos < n and cleaned[pos] in "+-":
            mf = _FLAG_TOK_RE.match(cleaned, pos)
            if mf is None:
                break
            tok = mf.group(0)
            if tok == "+native":
                is_native = True
            elif tok == "+kernel":
                is_kernel = True
            pos = mf.end()
            while pos < n and cleaned[pos].isspace():
                pos += 1
        if pos < n and cleaned[pos] == "(":
            depth = 0
            end_p = pos
            while end_p < n:
                if cleaned[end_p] == "(":
                    depth += 1
                elif cleaned[end_p] == ")":
                    depth -= 1
                    if depth == 0:
                        end_p += 1
                        break
                end_p += 1
            opt_txt = cleaned[pos:end_p]
            m_nv = re.search(r"\bnative\s*:=\s*([^},)]+)", opt_txt)
            if m_nv is not None:
                rhs = m_nv.group(1).strip().strip("()")
                if rhs not in ("false", "Bool.false"):
                    is_native = True
            elif "config" in opt_txt and "native" not in opt_txt:
                is_native = True
        if is_native:
            lineno = cleaned.count("\n", 0, m.start()) + 1
            escapes.append(
                {"line": lineno, "code": "LEAN4_DECIDE_NATIVE", "excerpt": "decide +native / native:=true"}
            )
        elif is_kernel:
            plus_kernel_count += 1
        else:
            plain_count += 1
    return escapes, plus_kernel_count, plain_count


def _scan_cleaned_trust_pass(cleaned: str) -> tuple[list[dict[str, Any]], list[dict[str, Any]], int, int, list[str], int, list[str]]:
    hard: list[dict[str, Any]] = []
    compiler_escapes: list[dict[str, Any]] = []

    for pat, code in _HARD_TRUST_PATTERNS:
        for m in pat.finditer(cleaned):
            lineno = cleaned.count("\n", 0, m.start()) + 1
            hard.append({"line": lineno, "code": code, "excerpt": m.group(0)[:80]})

    hard.extend(_iter_attr_escape_hits(cleaned))

    for m in _NATIVE_DECIDE_RE.finditer(cleaned):
        lineno = cleaned.count("\n", 0, m.start()) + 1
        compiler_escapes.append({"line": lineno, "code": "LEAN4_NATIVE_DECIDE", "excerpt": "native_decide"})

    for m in _BV_DECIDE_CALL_RE.finditer(cleaned):
        lineno = cleaned.count("\n", 0, m.start()) + 1
        compiler_escapes.append({"line": lineno, "code": "LEAN4_BV_DECIDE_CALL", "excerpt": m.group(0)})

    for m in _BV_DECIDE_AX_RE.finditer(cleaned):
        lineno = cleaned.count("\n", 0, m.start()) + 1
        compiler_escapes.append({"line": lineno, "code": "LEAN4_BV_DECIDE_AX", "excerpt": m.group(0)[:80]})

    decide_escapes, plus_kernel_count, plain_count = _scan_decide_flags(cleaned)
    compiler_escapes.extend(decide_escapes)

    imports: list[str] = []
    for m in _IMPORT_RE.finditer(cleaned):
        mod = m.group(1)
        imports.append(mod)
        if mod == "Std.Tactic.BVDecide" or mod.startswith("Std.Tactic.BVDecide.") or mod in ("Std", "Std.Tactic"):
            lineno = cleaned.count("\n", 0, m.start()) + 1
            compiler_escapes.append({"line": lineno, "code": "LEAN4_BV_DECIDE_IMPORT", "excerpt": mod})
        elif mod == "Lean" or mod.startswith("Lean."):
            lineno = cleaned.count("\n", 0, m.start()) + 1
            compiler_escapes.append({"line": lineno, "code": "LEAN4_META_IMPORT", "excerpt": mod})

    noncomputable_count = len(_NONCOMPUTABLE_RE.findall(cleaned))
    print_axioms = [m.group(1) for m in _PRINT_AXIOMS_RE.finditer(cleaned)]
    return hard, compiler_escapes, plus_kernel_count, plain_count, imports, noncomputable_count, print_axioms


def scan_lean4_trust_surface(source: str) -> dict[str, Any]:
    """Scan Lean 4 source for trust escapes, compiler escapes, Unicode controls, imports, and axiom prints."""
    unicode_findings = check_lean4_unicode_hygiene(source)
    cleaned, lex_findings, saw_ambig = _strip_lean4_projection(source, strict_init_interp_only=False)
    hard, comp, plus_kernel_cnt, plain_cnt, imports, noncomp, print_ax = _scan_cleaned_trust_pass(cleaned)
    hard.extend(unicode_findings)

    if saw_ambig:
        cleaned_p, lex_p, _ = _strip_lean4_projection(source, strict_init_interp_only=True)
        hard_p, comp_p, _, _, imp_p, _, _ = _scan_cleaned_trust_pass(cleaned_p)
        strict_lex_keys = {(f["line"], f["code"]) for f in lex_p}
        for f in lex_findings:
            if not f.get("ambig_interp") or (f["line"], f["code"]) in strict_lex_keys:
                hard.append({"line": f["line"], "code": f["code"], "excerpt": f["excerpt"]})
        seen_h = {(f["line"], f["code"]) for f in hard}
        for f in hard_p + lex_p:
            if (f["line"], f["code"]) not in seen_h:
                seen_h.add((f["line"], f["code"]))
                hard.append({"line": f["line"], "code": f["code"], "excerpt": f["excerpt"]})
        seen_c = {(f["line"], f["code"]) for f in comp}
        for f in comp_p:
            if (f["line"], f["code"]) not in seen_c:
                seen_c.add((f["line"], f["code"]))
                comp.append(f)
        for im in imp_p:
            if im not in imports:
                imports.append(im)
    else:
        for f in lex_findings:
            hard.append({"line": f["line"], "code": f["code"], "excerpt": f["excerpt"]})

    non_init_imports = [m for m in imports if m.split(".")[0] not in ("Init", "Std", "Spec")]
    return {
        "cleaned": cleaned,
        "hard_trust_violations": hard,
        "compiler_trust_escapes": comp,
        "decide_count": plus_kernel_cnt + plain_cnt,
        "decide_plus_kernel_count": plus_kernel_cnt,
        "plain_decide_count": plain_cnt,
        "imports": imports,
        "non_init_imports": non_init_imports,
        "noncomputable_count": noncomp,
        "print_axioms": print_ax,
    }


# ---------------------------------------------------------------------------
# Lean 4 Unicode-Aware Tokenizer, Statement Extraction & Anti-Gaming Checks
# ---------------------------------------------------------------------------

def _tokenize_lean_code(text: str) -> list[tuple[str, str, int, int, int]]:
    """
    Tokenize Lean 4 source preserving comments-stripped offsets, full Unicode identifiers,
    canonical string/char/raw-string/interpolation-segment literals, and multi-char operators.
    """
    _, tokens = _lex_lean4_preserving_literals(text)
    return tokens


def _normalize_lean_tokens(text: str) -> str:
    """
    Normalize whitespace while preserving full Unicode Lean 4 identifier boundaries
    (`"αβ"` != `"α β"`), canonical string/char/raw-string literals, and exact operator tokens.
    """
    raw_toks = _tokenize_lean_code(text)
    merged: list[str] = []
    idx = 0
    nt = len(raw_toks)
    while idx < nt:
        kind, val, _, _, end_i = raw_toks[idx]
        if kind == "IDENT":
            buf = [val]
            cur_end = end_i
            while (
                idx + 2 < nt
                and raw_toks[idx + 1][0] == "SYM"
                and raw_toks[idx + 1][1] == "."
                and raw_toks[idx + 1][3] == cur_end
                and raw_toks[idx + 2][0] == "IDENT"
                and raw_toks[idx + 2][3] == raw_toks[idx + 1][4]
            ):
                buf.append(".")
                buf.append(raw_toks[idx + 2][1])
                cur_end = raw_toks[idx + 2][4]
                idx += 2
            merged.append("".join(buf))
        else:
            merged.append(val)
        idx += 1
    return " ".join(merged)


_PROP_SHADOW_RE = re.compile(
    r"\b(?:def|abbrev|let|opaque|axiom|structure|inductive|class)\s+(?:[A-Za-z_][A-Za-z0-9_']*\.)*Prop\b"
)


def _extract_check_prop_common(
    source_text: str,
    *,
    require_eof_after: bool,
    missing_code: str,
    missing_msg: str,
    context_label: str,
) -> tuple[str, int, int]:
    """
    Extract `<P>` and `(check_start, check_end)` from `#check (show Prop from <P>)`
    using literal-preserving tokens so parentheses inside strings/chars never desync depth.
    """
    comment_stripped, toks = _lex_lean4_preserving_literals(source_text)
    nt = len(toks)
    found_idx = -1
    for i in range(nt - 4):
        if (
            toks[i][:2] == ("CMD", "#check")
            and toks[i + 1][:2] == ("SYM", "(")
            and toks[i + 2][:2] == ("IDENT", "show")
            and toks[i + 3][:2] == ("IDENT", "Prop")
            and toks[i + 4][:2] == ("IDENT", "from")
        ):
            found_idx = i
            break
    require_ok(found_idx >= 0, missing_code, missing_msg)
    depth = 1
    j = found_idx + 5
    while j < nt:
        kind, val, _, _, _ = toks[j]
        if kind == "SYM" and val == "(":
            depth += 1
        elif kind == "SYM" and val == ")":
            depth -= 1
            if depth == 0:
                prop_start = toks[found_idx + 4][4]
                prop_end = toks[j][3]
                inner = comment_stripped[prop_start:prop_end].strip()
                require_ok(len(inner) > 0, "SPEC_EMPTY_PROP", f"empty proposition in {context_label} #check")
                if require_eof_after:
                    rest_toks = toks[j + 1 :]
                    require_ok(
                        not any(t[:2] == ("CMD", "#check") for t in rest_toks),
                        "SPEC_MULTIPLE_CHECKS",
                        f"multiple #check commands in {context_label}",
                    )
                    if rest_toks:
                        rest_excerpt = comment_stripped[rest_toks[0][3] :].strip()[:60]
                        raise RefereeError(
                            "SPEC_TRAILING_CONTENT",
                            f"{context_label} contains trailing declaration/content after #check: {rest_excerpt!r}",
                        )
                return inner, toks[found_idx][3], toks[j][4]
        j += 1
    raise RefereeError("SPEC_UNCLOSED_CHECK", f"unclosed parenthesis in {context_label} #check")


def extract_check_prop_from_spec(spec_text: str) -> tuple[str, int, int]:
    """
    Extract `<P>` from `#check (show Prop from <P>)` via literal-preserving balanced parentheses,
    rejecting trailing declarations/commands after `#check`.
    """
    return _extract_check_prop_common(
        spec_text,
        require_eof_after=True,
        missing_code="SPEC_MISSING_CHECK_PROP",
        missing_msg="Spec.lean missing `#check (show Prop from ...)`",
        context_label="Spec.lean",
    )


def _extract_prefix_check_from_proof(proof_text: str) -> tuple[str, int, int]:
    """Extract first `#check (show Prop from <P>)` from Proof.lean (allowing proof tail after it)."""
    return _extract_check_prop_common(
        proof_text,
        require_eof_after=False,
        missing_code="SPEC_PREFIX_MISSING",
        missing_msg="Proof.lean missing `#check (show Prop from ...)`",
        context_label="Proof.lean",
    )


_LEAN4_OPEN_TO_CLOSE: dict[str, str] = {
    "(": ")",
    "[": "]",
    "{": "}",
    "\u2983": "\u2984",  # ⦃ ... ⦄ strict-implicit binder
}
_LEAN4_CLOSE_DELIMS: frozenset[str] = frozenset(_LEAN4_OPEN_TO_CLOSE.values())
_DELIM_OPEN_INDEX: dict[str, int] = {"(": 0, "[": 1, "{": 2, "\u2983": 3}
_DELIM_CLOSE_INDEX: dict[str, int] = {")": 0, "]": 1, "}": 2, "\u2984": 3}


def _update_delim_counts(counts: list[int], kind: str, val: str) -> bool:
    """Update `[paren, bracket, brace, strict_brace]` depths for balanced Lean 4 tokens."""
    if kind == "SYM":
        if val in _DELIM_OPEN_INDEX:
            counts[_DELIM_OPEN_INDEX[val]] += 1
            return True
        if val in _DELIM_CLOSE_INDEX:
            idx = _DELIM_CLOSE_INDEX[val]
            if counts[idx] > 0:
                counts[idx] -= 1
            return True
    return False


def _strip_one_wrapping_delimiter(s: str, pairs: dict[str, str]) -> tuple[str | None, str]:
    """Strip one balanced outer delimiter pair matching `pairs`, returning `(open_ch, inner)`."""
    cur = s.strip()
    if len(cur) < 2 or cur[0] not in pairs or cur[-1] != pairs[cur[0]]:
        return None, cur
    _, toks = _lex_lean4_preserving_literals(cur)
    open_tok, close_tok = cur[0], pairs[cur[0]]
    if not toks or toks[0][:2] != ("SYM", open_tok) or toks[-1][:2] != ("SYM", close_tok):
        return None, cur
    stack: list[str] = []
    wraps = True
    for idx, (kind, val, _, _, _) in enumerate(toks):
        if kind == "SYM" and val in _LEAN4_OPEN_TO_CLOSE:
            stack.append(_LEAN4_OPEN_TO_CLOSE[val])
        elif kind == "SYM" and stack and val == stack[-1]:
            stack.pop()
            if not stack and idx < len(toks) - 1:
                wraps = False
                break
        elif kind == "SYM" and val in _LEAN4_CLOSE_DELIMS:
            wraps = False
            break
    if wraps and not stack:
        return open_tok, cur[1:-1].strip()
    return None, cur


def _strip_wrapping_delimiters(s: str, pairs: dict[str, str]) -> str:
    """Strip balanced outer delimiter pairs matching `pairs` while preserving literals."""
    cur = s.strip()
    while True:
        open_ch, next_cur = _strip_one_wrapping_delimiter(cur, pairs)
        if open_ch is None:
            return cur
        cur = next_cur


def _find_depth0_token(
    toks: list[tuple[str, str, int, int, int]],
    target_kind: str,
    target_val: str,
    *,
    start_idx: int = 0,
    stop_before: int | None = None,
) -> int:
    """Return index of first depth-0 token `(target_kind, target_val)`, or -1."""
    counts = [0, 0, 0, 0]
    limit = len(toks) if stop_before is None else stop_before
    for idx in range(start_idx, limit):
        kind, val, _, _, _ = toks[idx]
        if _update_delim_counts(counts, kind, val):
            continue
        if not any(counts) and kind == target_kind and val == target_val:
            return idx
    return -1


def _strip_opt_param_default(ty_text: str) -> str:
    """Drop trailing `:= default` from binder type annotations such as `(n : Nat := 0)`."""
    _, toks = _lex_lean4_preserving_literals(ty_text)
    if any(k == "IDENT" and v in ("let", "have", "suffices") for k, v, _, _, _ in toks):
        return ty_text.strip()
    assign_idx = _find_depth0_token(toks, "SYM", ":=")
    if assign_idx >= 0:
        return ty_text[: toks[assign_idx][3]].strip()
    return ty_text.strip()


def _split_binder_type(grp: str) -> str:
    """Return the binder type after depth-0 `:`, or the whole group if unnamed/typeclass."""
    _, toks = _lex_lean4_preserving_literals(grp)
    colon_idx = _find_depth0_token(toks, "SYM", ":")
    if colon_idx >= 0:
        return _strip_opt_param_default(grp[toks[colon_idx][4] :].strip())
    return grp.strip()


def _extract_balanced_binder_groups(binders_text: str) -> list[str]:
    """Extract top-level `(x : T)` / `{x : T}` / `⦃x : T⦄` / `{{x : T}}` / `[T]` binder segments."""
    _, toks = _lex_lean4_preserving_literals(binders_text)
    groups: list[str] = []
    stack: list[tuple[str, str, int]] = []
    for kind, val, _, s_off, _ in toks:
        if kind == "SYM" and val in _LEAN4_OPEN_TO_CLOSE:
            stack.append((val, _LEAN4_OPEN_TO_CLOSE[val], s_off))
        elif kind == "SYM" and stack and val == stack[-1][1]:
            open_ch, _, start_off = stack.pop()
            if not stack:
                inner = binders_text[start_off + 1 : s_off].strip()
                if open_ch in ("{", "\u2983"):
                    inner = _strip_wrapping_delimiters(inner, {"{": "}", "\u2983": "\u2984"})
                groups.append(inner)
    return groups


def _split_top_level_implications(expr: str) -> list[str]:
    """Split `A → B → C` (or `A -> B -> C`) along top-level implication chain using literal-aware tokens."""
    comment_stripped, toks = _lex_lean4_preserving_literals(expr)
    parts: list[str] = []
    counts = [0, 0, 0, 0]
    seg_start = 0
    for kind, val, _, s_off, e_off in toks:
        if _update_delim_counts(counts, kind, val):
            continue
        if not any(counts) and kind == "SYM" and val in ("→", "->"):
            parts.append(comment_stripped[seg_start:s_off].strip())
            seg_start = e_off
    parts.append(comment_stripped[seg_start:].strip())
    return parts


def _strip_outer_parens(s: str) -> str:
    return _strip_wrapping_delimiters(s, {"(": ")"})


def _check_single_premise_vacuous(premise_raw: str, *, context: str) -> None:
    norm_prem, inner_prems = _normalize_prop_expr(premise_raw, strip_binder_delims=True)
    for p in [norm_prem, *inner_prems]:
        norm = _normalize_lean_tokens(p)
        if not norm:
            continue
        if norm in ("False", "Empty", "PEmpty", "¬ True", "Not True", "¬ ( 1 = 1 )", "False = True", "True = False"):
            raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains absurd premise {p!r}")

        # Negation wrapping a normalized trivial expression, e.g. `¬ (True : Prop)`
        if norm.startswith("¬ ") or norm.startswith("Not "):
            neg_inner = p.strip()[1:].strip() if p.strip().startswith("¬") else p.strip()[3:].strip()
            neg_norm, neg_extra = _normalize_prop_expr(neg_inner, strip_binder_delims=False)
            for np_item in neg_extra:
                _check_single_premise_vacuous(np_item, context=context)
            if _normalize_lean_tokens(neg_norm) in ("True", "1 = 1"):
                raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains absurd negated premise {p!r}")

        # Integer literal equations / inequalities
        m_int_rel = re.fullmatch(r"(-?[0-9]+)\s*(=|≠|!=|<|>|≤|<=|≥|>=)\s*(-?[0-9]+)", norm)
        if m_int_rel is not None:
            a = int(m_int_rel.group(1))
            rel = m_int_rel.group(2)
            b = int(m_int_rel.group(3))
            bad = (
                (rel == "=" and a != b)
                or (rel in ("≠", "!=") and a == b)
                or (rel == "<" and a >= b)
                or (rel == ">" and a <= b)
                or (rel in ("≤", "<=") and a > b)
                or (rel in ("≥", ">=") and a < b)
            )
            require_ok(not bad, "VACUOUS_HYPOTHESIS", f"{context} contains contradictory numeric premise {p!r}")

        # Reflexive irreflexive relations: x < x, x > x, x ≠ x
        m_self_rel = re.fullmatch(r"(.+?)\s*(<|>|≠|!=)\s*(.+)", norm)
        if m_self_rel is not None and m_self_rel.group(1).strip() == m_self_rel.group(3).strip():
            raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains irreflexive contradiction {p!r}")

        # Nat.succ _ = 0
        if re.search(r"\bNat\.succ\b.+\s*=\s*0\b|\b0\s*=\s*Nat\.succ\b", norm):
            raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains Nat.succ = 0 absurdity")

        # Conjunction contradiction `P ∧ ¬ P` or `¬ P ∧ P`
        m_and = re.fullmatch(r"(.+?)\s*∧\s*(.+)", norm)
        if m_and is not None:
            lhs = _normalize_lean_tokens(_normalize_prop_expr(m_and.group(1), strip_binder_delims=False)[0])
            rhs = _normalize_lean_tokens(_normalize_prop_expr(m_and.group(2), strip_binder_delims=False)[0])
            if lhs.startswith("¬ ") and _normalize_lean_tokens(_normalize_prop_expr(lhs[2:], strip_binder_delims=False)[0]) == rhs:
                raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains P ∧ ¬P contradiction")
            if rhs.startswith("¬ ") and _normalize_lean_tokens(_normalize_prop_expr(rhs[2:], strip_binder_delims=False)[0]) == lhs:
                raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains P ∧ ¬P contradiction")


_INCOMPLETE_RHS_END_SYMS: frozenset[str] = frozenset(
    {
        ":=",
        "=>",
        "->",
        "→",
        "↔",
        "<->",
        ":",
        ",",
        "|",
        "+",
        "-",
        "*",
        "/",
        "%",
        "=",
        "≠",
        "!=",
        "<",
        ">",
        "≤",
        "<=",
        "≥",
        ">=",
        "∧",
        "∨",
        "&&",
        "||",
        "++",
        ".",
        "::",
    }
)
_INCOMPLETE_RHS_END_WORDS: frozenset[str] = frozenset(
    {
        "by",
        "fun",
        "λ",
        "if",
        "then",
        "else",
        "match",
        "with",
        "let",
        "have",
        "suffices",
        "from",
        "where",
        "do",
        "return",
        "show",
        "∀",
        "forall",
        "∃",
        "exists",
    }
)
_CONT_BODY_REJECT_SYMS: frozenset[str] = frozenset(
    {
        "+",
        "-",
        "*",
        "/",
        "%",
        "=",
        "≠",
        "!=",
        "<",
        ">",
        "≤",
        "<=",
        "≥",
        ">=",
        "∧",
        "∨",
        "→",
        "->",
        "↔",
        "<->",
        ":=",
        "=>",
        "|",
        ",",
        ".",
        "::",
        "++",
        "&&",
        "||",
    }
)
_CONT_BODY_REJECT_WORDS: frozenset[str] = frozenset({"then", "else", "with", "where", "from"})


def _line_indent_at_offset(text: str, off: int) -> int:
    """Count leading whitespace columns before `off` on its line."""
    line_start = text.rfind("\n", 0, off) + 1
    indent = 0
    pos = line_start
    while pos < off and text[pos] in (" ", "\t"):
        indent += 1
        pos += 1
    return indent


def _can_end_rhs_tok(tok: tuple[str, str, int, int, int]) -> bool:
    kind, val = tok[0], tok[1]
    if kind == "SYM":
        return val not in _INCOMPLETE_RHS_END_SYMS
    if kind == "IDENT":
        return val not in _INCOMPLETE_RHS_END_WORDS
    return True


def _can_start_body_tok(tok: tuple[str, str, int, int, int]) -> bool:
    kind, val = tok[0], tok[1]
    if kind == "SYM":
        return val not in _CONT_BODY_REJECT_SYMS
    if kind == "IDENT":
        return val not in _CONT_BODY_REJECT_WORDS
    return True


def _extract_forall_binder_premises(binder_seg: str) -> list[str]:
    """Extract premise types from bracketed and unbracketed `∀` / `forall` binder telescopes."""
    _, toks = _lex_lean4_preserving_literals(binder_seg)
    colon_idx = _find_depth0_token(toks, "SYM", ":")
    if colon_idx >= 0:
        colon_s, colon_e = toks[colon_idx][3], toks[colon_idx][4]
        extracted = [_split_binder_type(grp) for grp in _extract_balanced_binder_groups(binder_seg[:colon_s])]
        tail_ty = _strip_opt_param_default(binder_seg[colon_e:].strip())
        if tail_ty:
            extracted.append(tail_ty)
        return extracted
    return [_split_binder_type(grp) for grp in _extract_balanced_binder_groups(binder_seg)]


_ABSURD_OR_TRIVIAL_UNIVERSE_ATOMS: frozenset[str] = frozenset({"False", "Empty", "PEmpty", "True"})
_FORBIDDEN_SIG_WRAPPER_WORDS: frozenset[str] = frozenset({"let", "have", "suffices", "by", "show"})


def _is_universe_type_expr(rhs_txt: str) -> bool:
    """Return True iff `rhs_txt` denotes a Lean universe (`Prop`, `Sort ...`, or `Type ...`)."""
    rn = _normalize_lean_tokens(_strip_outer_parens(rhs_txt))
    if not rn:
        return False
    return rn in ("Prop", "Type", "Type *") or re.fullmatch(r"Sort(?:\s+.+)?|Type\s+.+", rn) is not None


def _strip_trailing_universe_ascription(
    comment_cur: str,
    cur_toks: list[tuple[str, str, int, int, int]],
) -> str | None:
    """Peel trailing depth-0 `: Prop` / `: Sort ...` / `: Type ...` type ascription in expr position."""
    if not cur_toks:
        return None
    counts = [0, 0, 0, 0]
    last_colon_idx = -1
    for idx, (kind, val, _, _, _) in enumerate(cur_toks):
        if _update_delim_counts(counts, kind, val):
            continue
        if not any(counts) and kind == "SYM" and val == ":":
            last_colon_idx = idx
    if last_colon_idx <= 0:
        return None
    if cur_toks[0][:2] in (("SYM", "∀"), ("IDENT", "forall")):
        comma_before = _find_depth0_token(cur_toks, "SYM", ",", start_idx=1, stop_before=last_colon_idx)
        if comma_before < 0:
            return None
    rhs_txt = comment_cur[cur_toks[last_colon_idx][4] :].strip()
    if not _is_universe_type_expr(rhs_txt):
        return None
    lhs_txt = comment_cur[: cur_toks[last_colon_idx][3]].strip()
    return lhs_txt or None


def _peel_show_from_expr(
    comment_cur: str,
    cur_toks: list[tuple[str, str, int, int, int]],
) -> str | None:
    """Peel leading `show <T> from <E>` returning `<E>`, or None."""
    if not cur_toks or cur_toks[0][:2] != ("IDENT", "show"):
        return None
    from_idx = _find_depth0_token(cur_toks, "IDENT", "from", start_idx=1)
    if from_idx < 0:
        return None
    body = comment_cur[cur_toks[from_idx][4] :].strip()
    return body or None


def _normalize_prop_expr(
    expr: str,
    *,
    strip_binder_delims: bool = False,
    _depth: int = 0,
) -> tuple[str, list[str]]:
    """
    Iteratively peel outer balanced delimiters, `: Prop`/`Sort`/`Type` ascriptions,
    `show <T> from <E>`, and leading `let`/`have`/`suffices` bindings uniformly.
    Returns `(normalized_expr, collected_local_premises)`.
    """
    if _depth >= 64:
        raise RefereeError("SIGNATURE_LOCAL_WRAPPER_FORBIDDEN", "excessive local wrapper nesting in signature")
    delim_pairs = {"(": ")", "{": "}", "\u2983": "\u2984"} if strip_binder_delims else {"(": ")"}
    collected: list[str] = []
    cur = _strip_wrapping_delimiters(expr, delim_pairs)
    while cur:
        prev = cur
        comment_cur, cur_toks = _lex_lean4_preserving_literals(cur)

        peeled = _peel_one_local_binding(comment_cur, cur_toks)
        if peeled is not None:
            local_ty, rest_txt = peeled
            if local_ty:
                norm_ty, nested_tys = _normalize_prop_expr(
                    local_ty, strip_binder_delims=True, _depth=_depth + 1
                )
                if norm_ty:
                    collected.append(norm_ty)
                collected.extend(nested_tys)
            cur = _strip_wrapping_delimiters(rest_txt, delim_pairs)
            continue

        show_body = _peel_show_from_expr(comment_cur, cur_toks)
        if show_body is not None:
            cur = _strip_wrapping_delimiters(show_body, delim_pairs)
            continue

        ascribed_lhs = _strip_trailing_universe_ascription(comment_cur, cur_toks)
        if ascribed_lhs is not None:
            cur = _strip_wrapping_delimiters(ascribed_lhs, delim_pairs)
            continue

        if cur == prev:
            break
    return cur, collected


def _is_bare_paren_by_decide(toks: list[tuple[str, str, int, int, int]], by_idx: int) -> bool:
    """Return True iff `toks[by_idx]` is a delimited proof-witness `(by decide [+kernel])`."""
    if by_idx < 1 or toks[by_idx - 1][:2] != ("SYM", "("):
        return False
    nt = len(toks)
    if (
        by_idx + 2 < nt
        and toks[by_idx + 1][:2] == ("IDENT", "decide")
        and toks[by_idx + 2][:2] == ("SYM", ")")
    ):
        return True
    if (
        by_idx + 4 < nt
        and toks[by_idx + 1][:2] == ("IDENT", "decide")
        and toks[by_idx + 2][:2] == ("SYM", "+")
        and toks[by_idx + 3][:2] == ("IDENT", "kernel")
        and toks[by_idx + 4][:2] == ("SYM", ")")
    ):
        return True
    return False


def _starts_with_by_keyword(expr: str) -> bool:
    """Return True iff `expr` after stripping outer delimiters starts with `by`."""
    stripped = _strip_wrapping_delimiters(expr, {"(": ")", "{": "}", "\u2983": "\u2984"})
    _, toks = _lex_lean4_preserving_literals(stripped)
    return bool(toks) and toks[0][:2] == ("IDENT", "by")


def _find_forbidden_signature_wrapper(
    text: str,
    *,
    head_exprs: Sequence[str] = (),
) -> str | None:
    """Return first forbidden local wrapper keyword (`show`/`let`/`have`/`suffices`/`by`) in a signature."""
    for expr in head_exprs:
        if _starts_with_by_keyword(expr):
            return "by"
    _, toks = _lex_lean4_preserving_literals(text)
    for idx, (kind, val, _, s_off, _) in enumerate(toks):
        if kind != "IDENT":
            continue
        if idx > 0 and toks[idx - 1][:2] == ("SYM", ".") and toks[idx - 1][4] == s_off:
            continue
        if val in _FORBIDDEN_SIG_WRAPPER_WORDS:
            if val == "by" and not _starts_with_by_keyword(text) and _is_bare_paren_by_decide(toks, idx):
                continue
            return val
    return None


def _unwrap_named_pi_or_ascription(ant: str) -> str:
    """Strip named-Pi binder prefix `(h : P)` / `⦃h : P⦄` / `[h : P]` or `(P : Prop)` ascription."""
    s = ant.strip()
    open_ch, inner = _strip_one_wrapping_delimiter(s, _LEAN4_OPEN_TO_CLOSE)
    if open_ch is None:
        return s
    if open_ch in ("{", "\u2983"):
        inner = _strip_wrapping_delimiters(s, {"{": "}", "\u2983": "\u2984"})
    elif open_ch == "(":
        nested_open, _ = _strip_one_wrapping_delimiter(inner, {"(": ")"})
        if nested_open == "(":
            norm_inner, _ = _normalize_prop_expr(inner, strip_binder_delims=False)
            return norm_inner
    _, toks = _lex_lean4_preserving_literals(inner)
    colon_idx = _find_depth0_token(toks, "SYM", ":")
    if colon_idx < 0:
        return inner
    lhs_toks = toks[:colon_idx]
    lhs_txt = inner[: toks[colon_idx][3]].strip()
    rhs_txt = inner[toks[colon_idx][4] :].strip()
    all_ident_lhs = bool(lhs_toks) and all(k == "IDENT" for k, _, _, _, _ in lhs_toks)
    if lhs_toks and _is_universe_type_expr(rhs_txt):
        if not all_ident_lhs or _normalize_lean_tokens(lhs_txt) in _ABSURD_OR_TRIVIAL_UNIVERSE_ATOMS:
            return lhs_txt
    if all_ident_lhs:
        return _strip_opt_param_default(rhs_txt)
    return inner


def _split_local_binding_body(
    comment_cur: str,
    toks: list[tuple[str, str, int, int, int]],
    rhs_start_idx: int,
) -> tuple[int, int] | None:
    """Find `(rhs_end_off, body_start_off)` for `let`/`have`/`suffices` across `;` or newline layout."""
    nt = len(toks)
    if rhs_start_idx >= nt:
        return None
    counts = [0, 0, 0, 0]
    inner_indents: list[int] = []
    candidates: list[tuple[int, int, int]] = []
    prev_tok = toks[rhs_start_idx - 1]
    for idx in range(rhs_start_idx, nt):
        tok = toks[idx]
        kind, val, line_no, s_off, e_off = tok
        if not any(counts) and idx > rhs_start_idx and line_no > prev_tok[2]:
            line_ind = _line_indent_at_offset(comment_cur, s_off)
            while inner_indents and line_ind <= inner_indents[-1]:
                inner_indents.pop()
            if not inner_indents and _can_end_rhs_tok(prev_tok) and _can_start_body_tok(tok):
                if kind == "IDENT" and val in ("let", "have", "suffices"):
                    return prev_tok[4], s_off
                candidates.append((line_ind, prev_tok[4], s_off))
        if _update_delim_counts(counts, kind, val):
            prev_tok = tok
            continue
        if not any(counts):
            if kind == "SYM" and val == ";":
                if inner_indents:
                    inner_indents.pop()
                else:
                    return s_off, e_off
            elif kind == "IDENT" and val in ("let", "have", "suffices"):
                inner_indents.append(_line_indent_at_offset(comment_cur, s_off))
        prev_tok = tok
    if candidates:
        min_ind = min(c[0] for c in candidates)
        for line_ind, rhs_end, body_start in candidates:
            if line_ind == min_ind:
                return rhs_end, body_start
    return None


def _peel_one_local_binding(
    comment_cur: str,
    cur_toks: list[tuple[str, str, int, int, int]],
) -> tuple[str | None, str] | None:
    """Peel one leading `let`/`have`/`suffices` binding, returning `(local_type_or_prop, remaining)`."""
    if not cur_toks or cur_toks[0][0] != "IDENT":
        return None
    head = cur_toks[0][1]
    if head in ("let", "have"):
        assign_idx = _find_depth0_token(cur_toks, "SYM", ":=", start_idx=1)
        if assign_idx < 0:
            return None
        colon_idx = _find_depth0_token(cur_toks, "SYM", ":", start_idx=1, stop_before=assign_idx)
        ann_type = (
            comment_cur[cur_toks[colon_idx][4] : cur_toks[assign_idx][3]].strip()
            if colon_idx >= 0
            else None
        )
        split = _split_local_binding_body(comment_cur, cur_toks, assign_idx + 1)
        if split is None:
            return (ann_type, "") if ann_type else None
        _, body_start = split
        return ann_type, comment_cur[body_start:].strip()

    if head == "suffices":
        from_idx = _find_depth0_token(cur_toks, "IDENT", "from", start_idx=1)
        if from_idx < 0:
            return None
        colon_idx = _find_depth0_token(cur_toks, "SYM", ":", start_idx=1, stop_before=from_idx)
        hyp_start = cur_toks[colon_idx][4] if colon_idx >= 0 else cur_toks[0][4]
        hyp_prop = comment_cur[hyp_start : cur_toks[from_idx][3]].strip()
        split = _split_local_binding_body(comment_cur, cur_toks, from_idx + 1)
        rhs_end = split[0] if split is not None else len(comment_cur)
        val_txt = comment_cur[cur_toks[from_idx][4] : rhs_end].strip()
        return hyp_prop or None, val_txt

    return None


def _extract_forall_and_arrow_premises(prop_text: str) -> list[str]:
    """Extract direct premises from leading wrappers/`∀`/`let`/`have`/`suffices` and `→` chains."""
    premises: list[str] = []
    cur, norm_prems = _normalize_prop_expr(prop_text, strip_binder_delims=False)
    premises.extend(norm_prems)
    while cur:
        if cur.startswith("∀") or re.match(r"^forall\b", cur):
            start_q = 1 if cur.startswith("∀") else 6
            comment_cur, cur_toks = _lex_lean4_preserving_literals(cur)
            counts = [0, 0, 0, 0]
            comma_pos = -1
            for kind, val, _, s_off, _ in cur_toks:
                if s_off < start_q:
                    continue
                if _update_delim_counts(counts, kind, val):
                    continue
                if kind == "SYM" and val == "," and not any(counts):
                    comma_pos = s_off
                    break
            if comma_pos < 0:
                break
            binder_seg = comment_cur[start_q:comma_pos].strip()
            for raw_p in _extract_forall_binder_premises(binder_seg):
                norm_p, inner_ps = _normalize_prop_expr(raw_p, strip_binder_delims=True)
                if norm_p:
                    premises.append(norm_p)
                premises.extend(inner_ps)
            cur, next_prems = _normalize_prop_expr(
                comment_cur[comma_pos + 1 :].strip(), strip_binder_delims=False
            )
            premises.extend(next_prems)
            continue
        break

    chain = _split_top_level_implications(cur)
    if len(chain) > 1:
        for ant in chain[:-1]:
            ant_prem = _unwrap_named_pi_or_ascription(ant)
            norm_ant, ant_inner = _normalize_prop_expr(ant_prem, strip_binder_delims=True)
            if norm_ant:
                premises.append(norm_ant)
            premises.extend(ant_inner)
        premises.extend(_extract_forall_and_arrow_premises(chain[-1]))
    return premises


def check_proposition_not_vacuous(
    prop_text: str,
    *,
    context: str,
    extra_premises: Sequence[str] = (),
    forbid_local_wrappers: bool = True,
) -> None:
    """
    Reject trivial `True`, `Prop` rebinding, vacuous/contradictory premises, and
    signature local wrappers (`show`/`let`/`have`/`suffices`/`by`).

    Static vacuity detection is a syntactic guard (covering `False`, contradictory
    equalities, `let`/`have`/`suffices`/`show` wrappers, and type ascriptions);
    semantic undecidability of arbitrary dependent types requires human/domain
    `Spec.lean` review.
    """
    normalized_body, _ = _normalize_prop_expr(prop_text, strip_binder_delims=False)
    norm = _normalize_lean_tokens(normalized_body)
    require_ok(norm != "True", "TRIVIAL_PROP_TRUE", f"{context} proposition reduces to bare True")
    require_ok(
        _PROP_SHADOW_RE.search(prop_text) is None,
        "PROP_ALIAS_SMUGGLING",
        f"{context} attempts Prop type-alias shadowing",
    )

    premises = list(extra_premises) + _extract_forall_and_arrow_premises(prop_text)
    norm_set: set[str] = set()
    int_eqs: dict[str, set[int]] = {}
    for prem in premises:
        _check_single_premise_vacuous(prem, context=context)
        norm_prem, inner_prems = _normalize_prop_expr(prem, strip_binder_delims=True)
        for p_item in [norm_prem, *inner_prems]:
            pn = _normalize_lean_tokens(p_item)
            if not pn:
                continue
            norm_set.add(pn)
            m_eq = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\s*=\s*(-?[0-9]+)", pn)
            if m_eq is not None:
                int_eqs.setdefault(m_eq.group(1), set()).add(int(m_eq.group(2)))

    # Pairwise contradiction across premises in the same chain
    for pn in norm_set:
        if f"¬ {pn}" in norm_set or f"¬ ( {pn} )" in norm_set or f"Not {pn}" in norm_set:
            raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} contains contradictory P and ¬P premises")
    for var, vals in int_eqs.items():
        if len(vals) > 1:
            raise RefereeError("VACUOUS_HYPOTHESIS", f"{context} assigns contradictory values to {var}")

    if forbid_local_wrappers:
        head_exprs = [normalized_body, *premises]
        for label, expr_part, heads in [
            (context, prop_text, head_exprs),
            *((f"{context} binder", ep, [ep]) for ep in extra_premises),
        ]:
            bad_kw = _find_forbidden_signature_wrapper(expr_part, head_exprs=heads)
            if bad_kw is not None:
                raise RefereeError(
                    "SIGNATURE_LOCAL_WRAPPER_FORBIDDEN",
                    f"{label} contains forbidden local signature wrapper keyword {bad_kw!r}",
                )


def _read_dotted_ident(toks: list[tuple[str, str, int, int, int]], start_idx: int) -> tuple[list[str], str, int]:
    """Read contiguous `IDENT (. IDENT)*` starting at `start_idx`."""
    nt = len(toks)
    if start_idx >= nt or toks[start_idx][0] != "IDENT":
        return [], "", start_idx
    parts = [toks[start_idx][1]]
    j = start_idx + 1
    while (
        j + 1 < nt
        and toks[j][:2] == ("SYM", ".")
        and toks[j + 1][0] == "IDENT"
        and toks[j][3] == toks[j - 1][4]
        and toks[j + 1][3] == toks[j][4]
    ):
        parts.append(toks[j + 1][1])
        j += 2
    return parts, ".".join(parts), j


def _collect_declared_symbols(spec_text: str) -> list[str]:
    """Collect declaration leaf & full names (including namespaces) from a Lean snippet."""
    _, toks = _lex_lean4_preserving_literals(spec_text)
    syms: list[str] = []
    scope_ns: list[str] = []
    n = len(toks)
    i = 0
    while i < n:
        kind, val, lineno, _, _ = toks[i]
        prev_is_dot = i > 0 and toks[i - 1][:2] == ("SYM", ".")
        if kind == "IDENT" and not prev_is_dot:
            if val == "namespace":
                parts, _, nxt_i = _read_dotted_ident(toks, i + 1)
                if parts:
                    scope_ns.extend(parts)
                    i = nxt_i
                    continue
            elif val == "end":
                if i + 1 < n and toks[i + 1][0] == "IDENT" and toks[i + 1][2] == lineno:
                    parts, _, nxt_i = _read_dotted_ident(toks, i + 1)
                    for seg in reversed(parts):
                        if scope_ns and scope_ns[-1] == seg:
                            scope_ns.pop()
                    i = nxt_i
                    continue
                if scope_ns:
                    scope_ns.pop()
            elif val in _DECL_KEYWORDS:
                parts, full_name, nxt_i = _read_dotted_ident(toks, i + 1)
                if parts:
                    active_ns = ".".join(scope_ns)
                    resolved = f"{active_ns}.{full_name}" if active_ns else full_name
                    syms.append(resolved)
                    syms.append(full_name)
                    syms.append(parts[-1])
                    i = nxt_i
                    continue
        i += 1
    return list(dict.fromkeys(syms))


def _scan_lean_scope_and_directives(
    source_text: str,
    *,
    mode: str,
    main_theorem_name: str | None = None,
    spec_syms: set[str] = frozenset(),
    scan_start_offset: int = 0,
    spec_imports: Sequence[str] = (),
    is_import_spec: bool = False,
) -> dict[str, Any]:
    """
    Unified token-level scope, directive, anti-shadowing, visibility/modifier, dotted-namespace,
    `mutual ... end`, and `#print axioms` scanner across `Spec.lean` (`mode='spec'`),
    `Proof.lean` (`mode='proof'`), and legacy solves (`mode='legacy'`).
    """
    _, toks = _lex_lean4_preserving_literals(source_text)
    nt = len(toks)
    is_strict = mode in ("spec", "proof")
    file_label = "Spec.lean" if mode == "spec" else "Proof.lean"
    directive_err_code = "FORBIDDEN_SPEC_DIRECTIVE" if mode == "spec" else "FORBIDDEN_PROOF_DIRECTIVE"
    unscoped_open_code = "UNSCOPED_OPEN_IN_SPEC" if mode == "spec" else "UNSCOPED_OPEN_IN_PROOF"

    if mode == "proof" and is_import_spec:
        allowed_imp_roots = set(spec_imports) | {"Spec", "Init", "Std"}
        cleaned_only, _, _ = _strip_lean4_projection(source_text, strict_init_interp_only=False)
        for im in _IMPORT_RE.findall(cleaned_only):
            if im not in allowed_imp_roots and not im.endswith(".Spec"):
                raise RefereeError(
                    "EXTRA_PROOF_IMPORT",
                    f"Proof.lean imports module {im!r} absent from Spec.lean",
                )

    scope_stack: list[tuple[str, str, bool]] = []  # (kind: ns|sec|mutual, segment_name, has_open)
    local_namespaces: set[str] = set()
    declared_syms: list[str] = []
    declared_full_set: set[str] = set()
    resolved_print_axioms: list[str] = []
    raw_print_axioms: list[str] = []
    main_thm_matches: list[tuple[int, int, int, list[tuple[str, str, bool]], list[str]]] = []
    pending_modifiers: list[str] = []

    scope_counts = [0, 0, 0, 0]
    idx = 0
    while idx < nt:
        kind, val, lineno, s_off, _ = toks[idx]
        if _update_delim_counts(scope_counts, kind, val):
            idx += 1
            continue

        in_tail = s_off >= scan_start_offset
        prev_is_dot = idx > 0 and toks[idx - 1][:2] == ("SYM", ".")

        if in_tail and not any(scope_counts) and not prev_is_dot:
            if is_strict:
                # 1. Attribute escape `@ [` / `attribute [`
                if (val == "@" or (kind == "IDENT" and val == "attribute")) and idx + 1 < nt and toks[idx + 1][:2] == ("SYM", "["):
                    raise RefereeError(directive_err_code, f"L{lineno}: attribute block forbidden in {file_label}")

                # 2. Forbidden directives (`notation`, `infix`, `instance`, `set_option`, `local`, `scoped`, `macro`, `elab`, `syntax`, ...)
                if kind == "IDENT" and val in _FORBIDDEN_DIRECTIVES:
                    raise RefereeError(directive_err_code, f"L{lineno}: directive {val!r} forbidden in {file_label}")

            # 3. `namespace <A.B>` / `section [Name]` / `mutual` / `end [A.B]`
            if kind == "IDENT" and val == "mutual":
                pending_modifiers.clear()
                scope_stack.append(("mutual", "", False))
                idx += 1
                continue

            if kind == "IDENT" and val == "namespace":
                pending_modifiers.clear()
                ns_parts, _, nxt_idx = _read_dotted_ident(toks, idx + 1)
                require_ok(len(ns_parts) > 0, "MALFORMED_NAMESPACE", f"L{lineno}: malformed namespace declaration")
                pref: list[str] = []
                for seg in ns_parts:
                    scope_stack.append(("ns", seg, False))
                    local_namespaces.add(seg)
                    pref.append(seg)
                    local_namespaces.add(".".join(pref))
                idx = nxt_idx
                continue

            if kind == "IDENT" and val == "section":
                pending_modifiers.clear()
                if idx + 1 < nt and toks[idx + 1][0] == "IDENT" and toks[idx + 1][2] == lineno:
                    sec_parts, _, nxt_idx = _read_dotted_ident(toks, idx + 1)
                    for seg in sec_parts:
                        scope_stack.append(("sec", seg, False))
                    idx = nxt_idx
                else:
                    scope_stack.append(("sec", "", False))
                    idx += 1
                continue

            if kind == "IDENT" and val == "end":
                pending_modifiers.clear()
                if idx + 1 < nt and toks[idx + 1][0] == "IDENT" and toks[idx + 1][2] == lineno:
                    end_parts, end_full, nxt_idx = _read_dotted_ident(toks, idx + 1)
                    idx = nxt_idx
                    for seg in reversed(end_parts):
                        if is_strict:
                            require_ok(len(scope_stack) > 0, "UNBALANCED_END_SCOPE", f"L{lineno}: unmatched `end {end_full}`")
                            sk, sn, _ = scope_stack.pop()
                            require_ok(
                                sk in ("ns", "sec") and sn == seg,
                                "UNBALANCED_END_SCOPE",
                                f"L{lineno}: `end {end_full}` does not match open {sk} {sn!r}",
                            )
                        elif scope_stack:
                            sk, sn, _ = scope_stack[-1]
                            if sk in ("ns", "sec") and sn == seg:
                                scope_stack.pop()
                else:
                    idx += 1
                    if is_strict:
                        require_ok(len(scope_stack) > 0, "UNBALANCED_END_SCOPE", f"L{lineno}: unmatched `end`")
                        scope_stack.pop()
                    elif scope_stack:
                        scope_stack.pop()
                continue

            # 4. `open ...` / `open ... in` scope control
            if kind == "IDENT" and val == "open":
                pending_modifiers.clear()
                j = idx + 1
                opened_mods: list[str] = []
                is_open_in = False
                open_counts = [0, 0, 0, 0]
                while j < nt:
                    t_kind, t_val, t_line, _, _ = toks[j]
                    if _update_delim_counts(open_counts, t_kind, t_val):
                        j += 1
                        continue
                    if t_kind == "IDENT" and t_val == "in" and not any(open_counts):
                        is_open_in = True
                        break
                    if t_line != lineno and not any(open_counts):
                        break
                    if t_kind == "IDENT" and t_val not in ("scoped", "hiding", "renaming"):
                        parts, full_mod, nxt_m = _read_dotted_ident(toks, j)
                        if parts:
                            opened_mods.append(full_mod)
                            j = nxt_m
                            continue
                    j += 1
                if is_strict:
                    for om in opened_mods:
                        if om == "Spec" or om.split(".")[0] == "Spec":
                            raise RefereeError(
                                "LOCAL_NAMESPACE_OPEN_FORBIDDEN",
                                f"L{lineno}: opening Spec namespace {om!r} forbidden",
                            )
                    if is_open_in:
                        for om in opened_mods:
                            if om in local_namespaces or om.split(".")[0] in local_namespaces:
                                raise RefereeError(
                                    "LOCAL_NAMESPACE_OPEN_FORBIDDEN",
                                    f"L{lineno}: `open {om} in` forbidden",
                                )
                        raise RefereeError(
                            "OPEN_IN_ON_THEOREM_FORBIDDEN",
                            f"L{lineno}: `open ... in` forbidden in {file_label}",
                        )
                    if not scope_stack:
                        raise RefereeError(
                            unscoped_open_code,
                            f"L{lineno}: unclosed top-level `open {' '.join(opened_mods)}` in {file_label}",
                        )
                    sk, sn, _ = scope_stack[-1]
                    scope_stack[-1] = (sk, sn, True)
                idx = j + (1 if is_open_in else 0)
                continue

            # 5. Track declaration modifiers (`private`, `protected`, `noncomputable`, `partial`, `unsafe`)
            if kind == "IDENT" and val in _DECL_MODIFIERS:
                if val == "noncomputable" and idx + 1 < nt and toks[idx + 1][:2] == ("IDENT", "section"):
                    idx += 1
                    continue
                pending_modifiers.append(val)
                idx += 1
                continue

            # 6. `#check` / `#print` commands
            if kind == "CMD":
                pending_modifiers.clear()
                if mode == "spec" and val == "#check":
                    has_open_spec = any(sk in ("sec", "mutual") or has_op or sk == "ns" for sk, _, has_op in scope_stack)
                    require_ok(
                        not has_open_spec and not scope_stack,
                        "UNCLOSED_SCOPE_IN_SPEC",
                        f"L{lineno}: Spec.lean `#check` must not sit inside unclosed namespace/section/open",
                    )
                if val == "#print" and idx + 2 < nt and toks[idx + 1][:2] == ("IDENT", "axioms") and toks[idx + 2][0] == "IDENT":
                    pa_parts, pa_raw, nxt_pa = _read_dotted_ident(toks, idx + 2)
                    if pa_parts:
                        raw_print_axioms.append(pa_raw)
                        if pa_raw.startswith("_root_."):
                            resolved_print_axioms.append(pa_raw[len("_root_.") :])
                        else:
                            active_ns = ".".join(sn for sk, sn, _ in scope_stack if sk == "ns" and sn)
                            resolved_pa = f"{active_ns}.{pa_raw}" if active_ns else pa_raw
                            resolved_print_axioms.append(resolved_pa)
                            if (
                                main_theorem_name is not None
                                and pa_raw == main_theorem_name
                                and "." in pa_raw
                                and resolved_pa not in declared_full_set
                            ):
                                resolved_print_axioms.append(pa_raw)
                        idx = nxt_pa
                        continue

            # 7. Declarations (`def`, `abbrev`, `theorem`, `lemma`, etc.)
            if kind == "IDENT" and val in _DECL_KEYWORDS:
                mods_for_decl = list(pending_modifiers)
                pending_modifiers.clear()
                name_parts, decl_raw, nxt_d = _read_dotted_ident(toks, idx + 1)
                if name_parts:
                    active_ns = ".".join(sn for sk, sn, _ in scope_stack if sk == "ns" and sn)
                    resolved = f"{active_ns}.{decl_raw}" if active_ns else decl_raw
                    leaf = name_parts[-1]
                    declared_full_set.add(resolved)
                    declared_syms.extend((resolved, decl_raw, leaf))

                    if mode == "spec":
                        for bad_mod in ("private", "protected"):
                            require_ok(
                                bad_mod not in mods_for_decl,
                                "FORBIDDEN_SPEC_MODIFIER",
                                f"L{lineno}: `{bad_mod}` modifier forbidden in Spec.lean",
                            )
                        if leaf in _CORE_RESERVED_SYMBOLS or decl_raw in _CORE_RESERVED_SYMBOLS:
                            raise RefereeError(
                                "CORE_SYMBOL_SHADOWING",
                                f"L{lineno}: Spec.lean shadows core symbol {decl_raw!r}",
                            )
                    else:
                        is_main_candidate = (
                            main_theorem_name is not None
                            and val in ("theorem", "lemma")
                            and resolved == main_theorem_name
                        )
                        if is_main_candidate:
                            for bad_mod in ("private", "protected"):
                                require_ok(
                                    bad_mod not in mods_for_decl,
                                    "MAIN_THEOREM_VISIBILITY_FORBIDDEN",
                                    f"L{lineno}: target theorem {main_theorem_name!r} cannot be `{bad_mod}`",
                                )
                            if mode == "proof":
                                for bad_mod in ("noncomputable", "partial", "unsafe"):
                                    require_ok(
                                        bad_mod not in mods_for_decl,
                                        "MAIN_THEOREM_MODIFIER_FORBIDDEN",
                                        f"L{lineno}: target theorem {main_theorem_name!r} cannot have `{bad_mod}` modifier",
                                    )
                            main_thm_matches.append((lineno, toks[nxt_d - 1][4], nxt_d, list(scope_stack), mods_for_decl))
                        elif mode == "proof":
                            if leaf in spec_syms or decl_raw in spec_syms or resolved in spec_syms:
                                raise RefereeError(
                                    "SHADOWED_SPEC_SYMBOL",
                                    f"L{lineno}: Proof.lean redefines Spec symbol {decl_raw!r}",
                                )
                            if leaf in _CORE_RESERVED_SYMBOLS or decl_raw in _CORE_RESERVED_SYMBOLS:
                                raise RefereeError(
                                    "CORE_SYMBOL_SHADOWING",
                                    f"L{lineno}: Proof.lean shadows core symbol {decl_raw!r}",
                                )
                    idx = nxt_d
                    continue

            if kind in ("IDENT", "CMD") and val not in ("in", "import"):
                # Non-declaration commands reset stray modifiers
                if val not in _DECL_MODIFIERS:
                    pending_modifiers.clear()

        idx += 1

    if mode == "spec":
        require_ok(
            len(scope_stack) == 0,
            "UNCLOSED_SCOPE_IN_SPEC",
            f"Spec.lean has unclosed scope(s): {scope_stack}",
        )
        return {
            "spec_syms": list(dict.fromkeys(declared_syms)),
        }

    require_ok(
        len(main_thm_matches) == 1,
        "THEOREM_COUNT_INVALID",
        f"expected 1 theorem {main_theorem_name!r}, found {len(main_thm_matches)}",
    )
    thm_line, thm_name_end_off, _, thm_scope, _ = main_thm_matches[0]
    if mode == "proof":
        expected_ns = main_theorem_name.rsplit(".", 1)[0] if (main_theorem_name and "." in main_theorem_name) else ""
        actual_ns = ".".join(sn for sk, sn, _ in thm_scope if sk == "ns" and sn)
        has_open_sec_or_open = any(sk in ("sec", "mutual") or has_op for sk, _, has_op in thm_scope)
        require_ok(
            actual_ns == expected_ns and not has_open_sec_or_open,
            "UNCLOSED_SCOPE_AT_THEOREM",
            f"L{thm_line}: active namespace/section/open scope at {main_theorem_name!r} mismatches expected {expected_ns!r}",
        )

    return {
        "thm_name_end_off": thm_name_end_off,
        "resolved_print_axioms": resolved_print_axioms,
        "raw_print_axioms": raw_print_axioms,
    }


def _scan_proof_scope_and_binding(
    proof_text: str,
    main_theorem_name: str,
    spec_syms: set[str],
    *,
    scan_start_offset: int,
    spec_imports: Sequence[str],
    is_import_spec: bool,
) -> dict[str, Any]:
    """Token-level scope, anti-shadowing, modifier/visibility, and `#print axioms` check over `Proof.lean`."""
    return _scan_lean_scope_and_directives(
        proof_text,
        mode="proof",
        main_theorem_name=main_theorem_name,
        spec_syms=spec_syms,
        scan_start_offset=scan_start_offset,
        spec_imports=spec_imports,
        is_import_spec=is_import_spec,
    )


def _extract_signature_with_binders_from_name_end(
    proof_text: str,
    name_end_off: int,
    thm_name: str,
    *,
    allow_nonvacuous_binders: bool = False,
) -> tuple[str, list[str]]:
    """
    Scan from end of `theorem <thm_name>` using literal-preserving tokens to depth-0 `:`,
    inspecting/rejecting pre-colon binders, then extract `<T>` up to outer `:=` while
    preserving all string/char/raw-string literals.
    """
    comment_stripped, toks = _lex_lean4_preserving_literals(proof_text)
    nt = len(toks)
    start_tok_idx = 0
    while start_tok_idx < nt and toks[start_tok_idx][3] < name_end_off:
        start_tok_idx += 1

    counts = [0, 0, 0, 0]
    colon_tok_idx = -1
    colon_end_off = -1
    colon_start_off = -1
    idx = start_tok_idx
    while idx < nt:
        kind, val, _, s_off, e_off = toks[idx]
        if _update_delim_counts(counts, kind, val):
            idx += 1
            continue
        if kind == "SYM" and not any(counts):
            if val == ":=":
                raise RefereeError("THEOREM_MISSING_TYPE", f"theorem {thm_name!r} omits `: Prop` signature")
            if val == ":":
                colon_tok_idx = idx
                colon_start_off = s_off
                colon_end_off = e_off
                break
        idx += 1
    require_ok(colon_tok_idx >= 0, "THEOREM_MISSING_COLON", f"cannot locate `:` signature for {thm_name!r}")

    binders_raw = comment_stripped[name_end_off:colon_start_off].strip()
    binder_premises: list[str] = []
    if binders_raw:
        for grp in _extract_balanced_binder_groups(binders_raw):
            ty = _split_binder_type(grp)
            if ty:
                binder_premises.append(ty)
                _check_single_premise_vacuous(ty, context=f"theorem {thm_name} binder")
        if not allow_nonvacuous_binders:
            raise RefereeError(
                "THEOREM_BINDERS_FORBIDDEN",
                f"theorem {thm_name!r} has forbidden pre-colon binder(s): {binders_raw[:80]!r}",
            )

    counts = [0, 0, 0, 0]
    pending_let_assign = 0
    idx = colon_tok_idx + 1
    while idx < nt:
        kind, val, _, s_off, _ = toks[idx]
        if _update_delim_counts(counts, kind, val):
            idx += 1
            continue
        if kind == "SYM" and not any(counts) and val == ":=":
            if pending_let_assign > 0:
                pending_let_assign -= 1
                idx += 1
                continue
            sig = comment_stripped[colon_end_off:s_off].strip()
            require_ok(len(sig) > 0, "THEOREM_EMPTY_TYPE", f"empty signature for theorem {thm_name!r}")
            return sig, binder_premises
        if kind == "IDENT" and not any(counts) and val in ("let", "have"):
            pending_let_assign += 1
        idx += 1
    raise RefereeError("THEOREM_MISSING_ASSIGN", f"cannot locate `:=` body for theorem {thm_name!r}")


def _extract_signature_from_name_end(
    proof_text: str,
    name_end_off: int,
    thm_name: str,
    *,
    allow_nonvacuous_binders: bool = False,
) -> str:
    sig, _ = _extract_signature_with_binders_from_name_end(
        proof_text,
        name_end_off,
        thm_name,
        allow_nonvacuous_binders=allow_nonvacuous_binders,
    )
    return sig


def extract_theorem_signature(proof_text: str, thm_name: str) -> str:
    """Extract the type expression `<T>` of `theorem <thm_name> : <T> :=` (forbidding binders)."""
    scope_info = _scan_proof_scope_and_binding(
        proof_text,
        thm_name,
        set(),
        scan_start_offset=0,
        spec_imports=[],
        is_import_spec=False,
    )
    return _extract_signature_from_name_end(proof_text, scope_info["thm_name_end_off"], thm_name)


def _audit_legacy_no_spec_theorem(proof_text: str, thm_name: str) -> None:
    """
    Token-level theorem resolution, visibility check, binder/proposition vacuity check,
    and `#print axioms` verification for legacy solves lacking Spec.lean.
    """
    _split_top_level_imports_for_kernel(proof_text)
    scope_info = _scan_lean_scope_and_directives(
        proof_text,
        mode="legacy",
        main_theorem_name=thm_name,
        scan_start_offset=0,
    )
    sig_raw, binder_premises = _extract_signature_with_binders_from_name_end(
        proof_text,
        scope_info["thm_name_end_off"],
        thm_name,
        allow_nonvacuous_binders=True,
    )
    check_proposition_not_vacuous(
        sig_raw,
        context=f"theorem {thm_name}",
        extra_premises=binder_premises,
    )
    require_ok(
        thm_name in scope_info["resolved_print_axioms"] or thm_name in scope_info["raw_print_axioms"],
        "MISSING_PRINT_AXIOMS",
        f"Proof.lean missing `#print axioms {thm_name}` outside comments",
    )


def _split_top_level_imports_for_kernel(source_text: str) -> tuple[list[str], str]:
    """
    Extract leading top-level `import` statements (excluding `Spec`/`*.Spec`) before any
    non-import declaration/token, rejecting mid-file `import` statements.
    """
    cleaned_only, _, _ = _strip_lean4_projection(source_text, strict_init_interp_only=False)
    lines = source_text.splitlines()
    clean_lines = cleaned_only.splitlines()
    imports_out: list[str] = []
    body_lines: list[str] = []
    seen_non_import = False
    for raw_ln, cln_ln in zip(lines, clean_lines):
        cln_s = cln_ln.strip()
        if not cln_s:
            body_lines.append(raw_ln)
            continue
        if not seen_non_import:
            m = _IMPORT_RE.match(cln_s)
            if m is not None and not cln_s[m.end() :].strip():
                mod = m.group(1)
                if mod != "Spec" and not mod.endswith(".Spec"):
                    imports_out.append(cln_s)
                continue
            seen_non_import = True
        if _IMPORT_RE.search(cln_s) is not None:
            raise RefereeError(
                "MID_FILE_IMPORT_FORBIDDEN",
                f"mid-file import forbidden after non-import code: {cln_s[:80]!r}",
            )
        body_lines.append(raw_ln)
    return imports_out, "\n".join(body_lines).strip()


def _parse_lean_axiom_lines(stdout: str, main_theorem_name: str) -> tuple[bool, set[str]]:
    """Parse Lean 4 `#print axioms` lines specifically matching `main_theorem_name`."""
    matched = False
    observed: set[str] = set()
    no_ax_pat = re.compile(rf"^'{re.escape(main_theorem_name)}'\s+does not depend on any axioms\s*$")
    deps_pat = re.compile(rf"^'{re.escape(main_theorem_name)}'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
    for raw_ln in stdout.splitlines():
        ln = raw_ln.strip()
        if no_ax_pat.match(ln):
            matched = True
        else:
            m_deps = deps_pat.match(ln)
            if m_deps is not None:
                matched = True
                for ax in m_deps.group(1).split(","):
                    ax_s = ax.strip()
                    if ax_s:
                        observed.add(ax_s)
    return matched, observed


def verify_with_lean4_kernel(
    spec_text: str | None,
    proof_text: str,
    main_theorem_name: str,
    *,
    allowed_axioms: Sequence[str] | None = None,
) -> dict[str, Any]:
    """
    Live `lean` kernel check for zero-Mathlib (`Init`/`Std`) solves.
    Compiles `Spec.lean` (when present) and `Proof.lean` preserving all literals,
    verifies definitional equality against `#check (show Prop from <P>)`,
    and strictly enforces `meta.json["axioms"]` allowlists via `#print axioms`.
    """
    lean_bin = shutil.which("lean")
    require_ok(lean_bin is not None, "LEAN_BINARY_MISSING", "lean binary not found")
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        if spec_text is not None:
            spec_prop_raw, spec_check_start, spec_check_end = extract_check_prop_from_spec(spec_text)
            proof_clean, _, _ = _strip_lean4_projection(proof_text, strict_init_interp_only=False)
            if any(m == "Spec" or m.endswith(".Spec") for m in _IMPORT_RE.findall(proof_clean)):
                spec_no_check = (spec_text[:spec_check_start] + "\n" + spec_text[spec_check_end:]).strip()
                spec_imps, spec_body = _split_top_level_imports_for_kernel(spec_no_check)
                proof_imps, proof_body = _split_top_level_imports_for_kernel(proof_text)
                merged_imps = list(dict.fromkeys(spec_imps + proof_imps))
                harness = "\n".join(
                    [
                        *merged_imps,
                        spec_body,
                        proof_body,
                        f"example : ({spec_prop_raw}) := @{main_theorem_name}",
                        f"#print axioms {main_theorem_name}",
                        "",
                    ]
                )
            else:
                _split_top_level_imports_for_kernel(spec_text)
                _split_top_level_imports_for_kernel(proof_text)
                harness = "\n".join(
                    [
                        proof_text,
                        f"example : ({spec_prop_raw}) := @{main_theorem_name}",
                        f"#print axioms {main_theorem_name}",
                        "",
                    ]
                )
        else:
            _split_top_level_imports_for_kernel(proof_text)
            harness = "\n".join([proof_text, f"#print axioms {main_theorem_name}", ""])

        p = tmp / "VerifyKernel.lean"
        with p.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(harness)
        proc = subprocess.run(
            [str(lean_bin), p.name],
            cwd=str(tmp),
            capture_output=True,
            text=True,
            check=False,
        )
        require_ok(proc.returncode == 0, "LEAN_KERNEL_COMPILE_FAIL", (proc.stderr + proc.stdout)[:400])
        combined = proc.stdout + proc.stderr
        require_ok("warning:" not in combined.lower(), "LEAN_KERNEL_WARNINGS", combined[:400])
        for bad_ax in ("sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler", "_native."):
            require_ok(bad_ax not in proc.stdout, "LEAN_KERNEL_AXIOM_ESCAPE", proc.stdout[:400])

        matched_ax, observed_ax = _parse_lean_axiom_lines(proc.stdout, main_theorem_name)
        require_ok(
            matched_ax,
            "LEAN_KERNEL_AXIOM_LINE_MISSING",
            f"missing `#print axioms` output line for {main_theorem_name!r}",
        )
        if allowed_axioms is not None:
            allowed_set = {a.strip() for a in allowed_axioms if isinstance(a, str) and a.strip()}
            disallowed = sorted(observed_ax - allowed_set)
            require_ok(
                len(disallowed) == 0,
                "LEAN_KERNEL_AXIOM_ALLOWLIST_VIOLATION",
                f"theorem {main_theorem_name!r} uses axiom(s) {disallowed} outside allowlist {sorted(allowed_set)}",
            )
    return {"live_lean_verified": True, "observed_axioms": sorted(observed_ax)}


def verify_spec_proof_binding(
    spec_text: str,
    proof_text: str,
    main_theorem_name: str,
    *,
    run_live_lean: bool = False,
    allowed_axioms: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Enforce Spec.lean / Proof.lean separation, anti-shadowing, literal parity, zero-binder parity, and `#print axioms`."""
    spec_scan = scan_lean4_trust_surface(spec_text)
    proof_scan = scan_lean4_trust_surface(proof_text)

    require_ok(
        not spec_scan["hard_trust_violations"],
        "SPEC_TRUST_VIOLATION",
        f"Spec.lean trust violations: {spec_scan['hard_trust_violations']}",
    )
    require_ok(
        not spec_scan["compiler_trust_escapes"],
        "SPEC_COMPILER_ESCAPE",
        f"Spec.lean compiler escapes: {spec_scan['compiler_trust_escapes']}",
    )
    require_ok(
        not proof_scan["hard_trust_violations"],
        "PROOF_TRUST_VIOLATION",
        f"Proof.lean trust violations: {proof_scan['hard_trust_violations']}",
    )
    require_ok(
        not proof_scan["compiler_trust_escapes"],
        "PROOF_COMPILER_ESCAPE",
        f"Proof.lean compiler escapes: {proof_scan['compiler_trust_escapes']}",
    )

    spec_scope = _scan_lean_scope_and_directives(spec_text, mode="spec")
    _split_top_level_imports_for_kernel(spec_text)
    spec_comment_stripped, _ = _lex_lean4_preserving_literals(spec_text)
    proof_comment_stripped, _ = _lex_lean4_preserving_literals(proof_text)

    spec_prop_raw, _, spec_end = extract_check_prop_from_spec(spec_text)
    check_proposition_not_vacuous(
        spec_comment_stripped[:spec_end],
        context="Spec.lean",
        forbid_local_wrappers=False,
    )
    check_proposition_not_vacuous(spec_prop_raw, context="Spec.lean proposition")
    spec_prop_norm = _normalize_lean_tokens(spec_prop_raw)
    spec_syms_list = list(dict.fromkeys(_collect_declared_symbols(spec_comment_stripped[:spec_end]) + spec_scope["spec_syms"]))
    spec_syms = set(spec_syms_list)

    imports_spec = any(m == "Spec" or m.endswith(".Spec") for m in proof_scan["imports"])
    if imports_spec:
        split_mode = "import_spec"
        scan_start_offset = 0
        require_ok(
            _PROP_SHADOW_RE.search(proof_scan["cleaned"]) is None,
            "PROP_ALIAS_SMUGGLING",
            "Proof.lean shadows Prop",
        )
    else:
        split_mode = "inline_spec_prefix"
        proof_prop_raw, _, proof_check_end = _extract_prefix_check_from_proof(proof_text)
        require_ok(
            _normalize_lean_tokens(spec_comment_stripped[:spec_end])
            == _normalize_lean_tokens(proof_comment_stripped[:proof_check_end]),
            "SPEC_PREFIX_DRIFT",
            "Proof.lean Spec prefix differs from Spec.lean",
        )
        require_ok(
            _normalize_lean_tokens(proof_prop_raw) == spec_prop_norm,
            "SPEC_PROP_DRIFT",
            "Proof.lean #check Prop differs from Spec.lean",
        )
        scan_start_offset = proof_check_end
        require_ok(
            _PROP_SHADOW_RE.search(proof_scan["cleaned"][proof_check_end:]) is None,
            "PROP_ALIAS_SMUGGLING",
            "Proof.lean shadows Prop after Spec prefix",
        )

    _split_top_level_imports_for_kernel(proof_text)
    scope_info = _scan_proof_scope_and_binding(
        proof_text,
        main_theorem_name,
        spec_syms,
        scan_start_offset=scan_start_offset,
        spec_imports=spec_scan["imports"],
        is_import_spec=imports_spec,
    )
    thm_sig_raw = _extract_signature_from_name_end(
        proof_text, scope_info["thm_name_end_off"], main_theorem_name
    )
    check_proposition_not_vacuous(thm_sig_raw, context=f"theorem {main_theorem_name}")
    thm_sig_norm = _normalize_lean_tokens(thm_sig_raw)
    require_ok(
        thm_sig_norm == spec_prop_norm,
        "THEOREM_STATEMENT_MISMATCH",
        f"theorem {main_theorem_name} signature differs from Spec.lean proposition",
    )

    require_ok(
        main_theorem_name in scope_info["resolved_print_axioms"],
        "MISSING_PRINT_AXIOMS",
        f"Proof.lean missing exact `#print axioms {main_theorem_name}` outside comments",
    )

    live_verified = False
    observed_axioms: list[str] = []
    if run_live_lean and not proof_scan["non_init_imports"] and not spec_scan["non_init_imports"]:
        kernel_res = verify_with_lean4_kernel(
            spec_text, proof_text, main_theorem_name, allowed_axioms=allowed_axioms
        )
        live_verified = True
        observed_axioms = kernel_res["observed_axioms"]

    return {
        "split_mode": split_mode,
        "spec_prop_sha256": hashlib.sha256(spec_prop_norm.encode("utf-8")).hexdigest(),
        "spec_defs": spec_syms_list,
        "decide_count": proof_scan["decide_count"],
        "decide_plus_kernel_count": proof_scan["decide_plus_kernel_count"],
        "plain_decide_count": proof_scan["plain_decide_count"],
        "non_init_imports": proof_scan["non_init_imports"],
        "noncomputable_count": proof_scan["noncomputable_count"],
        "print_axioms": scope_info["resolved_print_axioms"],
        "spec_prop_norm": spec_prop_norm,
        "live_lean_verified": live_verified,
        "observed_axioms": observed_axioms,
    }


def _strip_meta_sig_header(lean_sig: str) -> str:
    s = lean_sig.strip()
    m = re.match(r"^(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_.']*\s*:\s*", s)
    if m is not None:
        return s[m.end() :].strip()
    return s


def _validate_referee_verdict_cell(verdict_cell: str, referee_model: str | None) -> None:
    """Require an exact structured `<referee_model> · PASS · <rationale>` or single-token `PASS`."""
    raw = verdict_cell.strip()
    require_ok(len(raw) > 0, "REFEREE_VERDICT_NOT_PASS", "empty Referee Verdict cell")
    if "·" in raw:
        segs = [s.strip() for s in raw.split("·")]
        require_ok(len(segs) >= 2 and all(len(s) > 0 for s in segs), "REFEREE_VERDICT_NOT_PASS", "malformed Referee Verdict cell")
        head_tok = segs[0].upper()
        if head_tok in _BAD_VERDICT_TOKENS:
            raise RefereeError("REFEREE_VERDICT_REJECTED", f"Referee Verdict starts with rejection token {head_tok}")
        if referee_model:
            require_ok(
                segs[0].casefold() == referee_model.strip().casefold(),
                "REFEREE_MODEL_MISMATCH",
                f"Referee Verdict model {segs[0]!r} mismatches meta.json {referee_model!r}",
            )
        elif head_tok in _SAFE_VERDICT_TOKENS:
            raise RefereeError("REFEREE_VERDICT_NOT_PASS", "multi-segment Referee Verdict must begin with referee_model")
        verdict_tok = segs[1].upper()
        if verdict_tok in _BAD_VERDICT_TOKENS:
            raise RefereeError("REFEREE_VERDICT_REJECTED", f"Referee Verdict rejected with token {verdict_tok}")
        require_ok(
            verdict_tok in _SAFE_VERDICT_TOKENS,
            "REFEREE_VERDICT_NOT_PASS",
            f"Referee Verdict token {verdict_tok!r} is not exact PASS",
        )
        for extra in segs[2:]:
            if extra.upper() in _BAD_VERDICT_TOKENS:
                raise RefereeError("REFEREE_VERDICT_REJECTED", f"contradictory verdict segment {extra!r}")
            upper_tags = re.findall(r"\b[A-Z][A-Z-]{2,}\b", extra)
            if any(tag in _BAD_VERDICT_TOKENS for tag in upper_tags):
                raise RefereeError("REFEREE_VERDICT_REJECTED", f"contradictory uppercase verdict tag in {extra!r}")
            m_lead = re.match(r"^\s*([A-Za-z-]+)(?:$|[\s:.,;!/])", extra)
            if m_lead is not None and m_lead.group(1).upper() in _BAD_VERDICT_TOKENS:
                raise RefereeError("REFEREE_VERDICT_REJECTED", f"contradictory leading verdict token in {extra!r}")
    else:
        verdict_tok = raw.upper()
        if verdict_tok in _BAD_VERDICT_TOKENS:
            raise RefereeError("REFEREE_VERDICT_REJECTED", f"Referee Verdict rejected with token {verdict_tok}")
        require_ok(
            verdict_tok in _SAFE_VERDICT_TOKENS,
            "REFEREE_VERDICT_NOT_PASS",
            f"Referee Verdict token {verdict_tok!r} is not exact PASS",
        )


def _split_markdown_table_row(row_line: str) -> list[str]:
    s = row_line.strip()
    require_ok(s.startswith("|") and s.endswith("|"), "MALFORMED_BLIND_REFEREE_ROW", "table row must start and end with '|'")
    return [c.strip().replace("\\|", "|") for c in re.split(r"(?<!\\)\|", s[1:-1])]


def verify_attestation_and_referee(
    verification_text: str,
    *,
    spec_sha256: str | None,
    proof_sha256: str,
    verify_sha256: str | None,
    meta: dict[str, Any],
    source_data: dict[str, Any] | None,
    require_spec_sha: bool,
    require_blind_referee: bool,
) -> dict[str, Any]:
    """Verify SHA-256 attestations (Spec, Proof, verify.py) and Blind Back-Translation table."""
    def _extract_sha(filename: str) -> str | None:
        m = re.search(rf"^{re.escape(filename)}\s+SHA256\s+([0-9a-f]{{64}})[ \t]*$", verification_text, re.MULTILINE)
        return m.group(1) if m else None

    recorded_proof = _extract_sha("Proof.lean")
    require_ok(recorded_proof is not None, "MISSING_PROOF_SHA256", "verification.txt missing Proof.lean SHA256")
    require_ok(recorded_proof == proof_sha256, "PROOF_SHA256_MISMATCH", "Proof.lean SHA256 mismatch")

    if verify_sha256 is not None:
        recorded_verify = _extract_sha("verify.py")
        require_ok(recorded_verify is not None, "MISSING_VERIFY_SHA256", "verification.txt missing verify.py SHA256")
        require_ok(recorded_verify == verify_sha256, "VERIFY_SHA256_MISMATCH", "verify.py SHA256 mismatch")

    recorded_spec = _extract_sha("Spec.lean")
    if require_spec_sha:
        require_ok(spec_sha256 is not None, "SPEC_MISSING", "Spec.lean absent")
        require_ok(recorded_spec is not None, "MISSING_SPEC_SHA256", "verification.txt missing Spec.lean SHA256")
        require_ok(recorded_spec == spec_sha256, "SPEC_SHA256_MISMATCH", "Spec.lean SHA256 mismatch")
    elif spec_sha256 is not None and recorded_spec is not None:
        require_ok(recorded_spec == spec_sha256, "SPEC_SHA256_MISMATCH", "Spec.lean SHA256 mismatch")

    driver_model = meta.get("driver_model")
    referee_model = meta.get("referee_model")
    if require_blind_referee:
        require_ok(
            isinstance(driver_model, str) and len(driver_model.strip()) > 0,
            "MISSING_MODEL_PROVENANCE",
            "meta.json missing non-empty driver_model",
        )
        require_ok(
            isinstance(referee_model, str) and len(referee_model.strip()) > 0,
            "MISSING_MODEL_PROVENANCE",
            "meta.json missing non-empty referee_model",
        )
        require_ok(
            driver_model.strip().casefold() != referee_model.strip().casefold(),
            "SELF_REFEREE_CONFLICT",
            f"driver_model and referee_model are identical ({driver_model!r})",
        )
    elif isinstance(driver_model, str) and isinstance(referee_model, str):
        require_ok(
            driver_model.strip().casefold() != referee_model.strip().casefold(),
            "SELF_REFEREE_CONFLICT",
            f"driver_model and referee_model are identical ({driver_model!r})",
        )

    referee_verdict_status = "ABSENT"
    if require_blind_referee:
        lines = verification_text.splitlines()
        hdr_idx = None
        for idx, line in enumerate(lines):
            if "Source Paper Verbatim" in line and "Blind Lean Back-Translation" in line and "Referee Verdict" in line:
                hdr_idx = idx
                break
        require_ok(hdr_idx is not None, "MISSING_BLIND_REFEREE_TABLE", "verification.txt missing Blind Back-Translation table")
        hdr_cells = _split_markdown_table_row(lines[hdr_idx])
        require_ok(
            len(hdr_cells) >= 3 and hdr_idx + 1 < len(lines),
            "MALFORMED_BLIND_REFEREE_TABLE",
            "Blind Back-Translation table header/separator malformed",
        )
        sep_cells = _split_markdown_table_row(lines[hdr_idx + 1])
        require_ok(
            len(sep_cells) == len(hdr_cells)
            and all(re.fullmatch(r":?-{3,}:?", sc) is not None for sc in sep_cells),
            "MALFORMED_BLIND_REFEREE_TABLE",
            "Blind Back-Translation table missing valid Markdown separator row (`| --- | ... |`)",
        )

        col_src = hdr_cells.index("Source Paper Verbatim")
        col_bt = hdr_cells.index("Blind Lean Back-Translation")
        col_verd = hdr_cells.index("Referee Verdict")

        data_rows: list[str] = []
        for line in lines[hdr_idx + 2 :]:
            s = line.strip()
            if s.startswith("|") and s.endswith("|"):
                data_rows.append(s)
            else:
                break
        require_ok(len(data_rows) > 0, "EMPTY_BLIND_REFEREE_TABLE", "Blind Back-Translation table has no data row")

        for row_idx, data_row in enumerate(data_rows):
            cells = _split_markdown_table_row(data_row)
            require_ok(len(cells) == len(hdr_cells), "MALFORMED_BLIND_REFEREE_ROW", "Blind Back-Translation row column count mismatch")
            verbatim_cell, back_trans_cell, verdict_cell = cells[col_src], cells[col_bt], cells[col_verd]
            require_ok(len(verbatim_cell) >= 10, "EMPTY_SOURCE_VERBATIM", "Source Paper Verbatim cell too short")
            require_ok(len(back_trans_cell) >= 40, "EMPTY_BACK_TRANSLATION", "Blind Back-Translation cell too short")
            _validate_referee_verdict_cell(verdict_cell, referee_model if isinstance(referee_model, str) else None)
            if row_idx == 0 and source_data is not None and isinstance(source_data.get("verbatim"), str):
                norm_src = " ".join(source_data["verbatim"].split())
                norm_tbl = " ".join(verbatim_cell.split())
                require_ok(norm_src == norm_tbl, "VERBATIM_DRIFT", "verification.txt verbatim differs from source.json")
        referee_verdict_status = "PASS"

    return {
        "recorded_spec_sha256": recorded_spec,
        "recorded_proof_sha256": recorded_proof,
        "referee_verdict": referee_verdict_status,
        "driver_model": driver_model,
        "referee_model": referee_model,
    }


def audit_solve_directory(
    solve_dir: Path,
    *,
    require_spec_split: bool = True,
    require_blind_referee: bool = True,
    require_examples_check: bool = False,
    run_live_lean: bool = False,
) -> dict[str, Any]:
    """Audit one formal solve directory under strict TOCTOU-free, anti-gaming, SHA, and trust rules."""
    findings: list[dict[str, str]] = []
    slug = solve_dir.name
    trust_scan_only = not (require_spec_split and require_blind_referee)
    audit_mode = "legacy_trust_scan_only" if trust_scan_only else "strict_spec_split"

    meta: dict[str, Any] = {}
    source_data: dict[str, Any] | None = None
    spec_sha: str | None = None
    proof_sha: str | None = None
    verify_sha: str | None = None
    spec_text: str | None = None
    proof_text: str = ""
    ver_text: str = ""

    dfd: int | None = None
    try:
        dfd = open_dir_nofollow(solve_dir)
        meta_res = read_regular_utf8_from_dirfd(dfd, "meta.json", allow_missing=False)
        require_ok(meta_res is not None, "FILE_OPEN_ERROR", "missing meta.json")
        meta = _parse_strict_json_text(meta_res[0], "meta.json", allow_float=False)

        source_res = read_regular_utf8_from_dirfd(dfd, "source.json", allow_missing=True)
        if source_res is not None:
            source_data = _parse_strict_json_text(source_res[0], "source.json", allow_float=False)

        proof_res = read_regular_utf8_from_dirfd(dfd, "Proof.lean", allow_missing=False)
        require_ok(proof_res is not None, "FILE_OPEN_ERROR", "missing Proof.lean")
        proof_text, proof_sha = proof_res

        ver_res = read_regular_utf8_from_dirfd(dfd, "verification.txt", allow_missing=False)
        require_ok(ver_res is not None, "FILE_OPEN_ERROR", "missing verification.txt")
        ver_text, _ = ver_res

        verify_res = read_regular_utf8_from_dirfd(dfd, "verify.py", allow_missing=True)
        if verify_res is not None:
            _, verify_sha = verify_res

        spec_res = read_regular_utf8_from_dirfd(dfd, "Spec.lean", allow_missing=True)
        if spec_res is not None:
            spec_text, spec_sha = spec_res
    except RefereeError as exc:
        findings.append({"code": exc.code, "severity": "ERROR", "message": exc.message})
        return {
            "slug": slug,
            "passed": False,
            "audit_mode": audit_mode,
            "trust_scan_only": trust_scan_only,
            "uncompiled_source": True,
            "trust_profile": "io_or_format_failure",
            "findings": findings,
        }
    finally:
        if dfd is not None:
            os.close(dfd)

    main_thm = str(meta.get("main_theorem_name", "result"))
    allowed_axioms: list[str] | None = None
    if "axioms" in meta:
        raw_axioms = meta.get("axioms")
        if not isinstance(raw_axioms, list) or any(not isinstance(a, str) or not a.strip() for a in raw_axioms):
            findings.append({"code": "INVALID_META_AXIOMS", "severity": "ERROR", "message": "meta.json axioms must be a list of non-empty strings"})
        else:
            allowed_axioms = [a.strip() for a in raw_axioms]
            for bad_ax in ("sorryAx", "ofReduceBool", "ofReduceNat", "trustCompiler", "_native."):
                if any(bad_ax in a for a in allowed_axioms):
                    findings.append({"code": "INVALID_META_AXIOMS", "severity": "ERROR", "message": f"meta.json axioms cannot allow {bad_ax}"})

    proof_scan = scan_lean4_trust_surface(proof_text)

    if proof_scan["hard_trust_violations"]:
        for v in proof_scan["hard_trust_violations"]:
            findings.append({"code": v["code"], "severity": "ERROR", "message": f"L{v['line']}: {v['excerpt']}"})
    if proof_scan["compiler_trust_escapes"]:
        for v in proof_scan["compiler_trust_escapes"]:
            findings.append({"code": v["code"], "severity": "ERROR", "message": f"L{v['line']}: {v['excerpt']}"})

    binding_info: dict[str, Any] = {}
    if spec_text is None:
        if require_spec_split:
            findings.append({"code": "SPEC_MISSING", "severity": "ERROR", "message": "Spec.lean missing"})
        else:
            findings.append(
                {
                    "code": "SPEC_MISSING",
                    "severity": "INFO",
                    "message": "legacy_trust_scan_only: Spec.lean omitted (no Spec/Proof statement parity)",
                }
            )
            try:
                _audit_legacy_no_spec_theorem(proof_text, main_thm)
                if run_live_lean and not proof_scan["non_init_imports"]:
                    k_res = verify_with_lean4_kernel(
                        None, proof_text, main_thm, allowed_axioms=allowed_axioms
                    )
                    binding_info["live_lean_verified"] = k_res["live_lean_verified"]
            except RefereeError as exc:
                findings.append({"code": exc.code, "severity": "ERROR", "message": exc.message})
    else:
        try:
            binding_info = verify_spec_proof_binding(
                spec_text,
                proof_text,
                main_thm,
                run_live_lean=run_live_lean,
                allowed_axioms=allowed_axioms,
            )
            if isinstance(meta.get("lean_signature"), str):
                meta_sig_norm = _normalize_lean_tokens(_strip_meta_sig_header(meta["lean_signature"]))
                if meta_sig_norm != binding_info["spec_prop_norm"]:
                    findings.append(
                        {
                            "code": "META_SIGNATURE_MISMATCH",
                            "severity": "ERROR",
                            "message": "meta.json lean_signature diverges from Spec.lean proposition",
                        }
                    )
            if require_examples_check and source_data is not None:
                examples = source_data.get("examples", {})
                if isinstance(examples, dict) and not examples:
                    findings.append(
                        {
                            "code": "EMPTY_SOURCE_EXAMPLES",
                            "severity": "WARNING",
                            "message": "source.json examples map is empty (no concrete check_f anchor)",
                        }
                    )
        except RefereeError as exc:
            findings.append({"code": exc.code, "severity": "ERROR", "message": exc.message})

    try:
        attestation = verify_attestation_and_referee(
            ver_text,
            spec_sha256=spec_sha,
            proof_sha256=proof_sha,
            verify_sha256=verify_sha,
            meta=meta,
            source_data=source_data,
            require_spec_sha=require_spec_split,
            require_blind_referee=require_blind_referee,
        )
    except RefereeError as exc:
        attestation = {}
        findings.append({"code": exc.code, "severity": "ERROR", "message": exc.message})

    has_error = any(f["severity"] == "ERROR" for f in findings)
    if proof_scan["hard_trust_violations"] or proof_scan["compiler_trust_escapes"]:
        trust_profile = "untrusted_escape"
    elif not proof_scan["non_init_imports"] and proof_scan["noncomputable_count"] == 0:
        trust_profile = "pure_init_constructive"
    else:
        trust_profile = "mathlib_classical"

    return {
        "slug": slug,
        "passed": not has_error,
        "audit_mode": audit_mode,
        "trust_scan_only": trust_scan_only,
        "uncompiled_source": not binding_info.get("live_lean_verified", False),
        "trust_profile": trust_profile,
        "spec_present": spec_text is not None,
        "source_present": source_data is not None,
        "spec_split_mode": binding_info.get("split_mode", "none"),
        "spec_prop_sha256": binding_info.get("spec_prop_sha256"),
        "spec_sha256": spec_sha,
        "proof_sha256": proof_sha,
        "verify_sha256": verify_sha,
        "decide_count": proof_scan["decide_count"],
        "decide_plus_kernel_count": proof_scan["decide_plus_kernel_count"],
        "plain_decide_count": proof_scan["plain_decide_count"],
        "non_init_imports": proof_scan["non_init_imports"],
        "noncomputable_count": proof_scan["noncomputable_count"],
        "referee_verdict": attestation.get("referee_verdict", "UNKNOWN"),
        "driver_model": attestation.get("driver_model"),
        "referee_model": attestation.get("referee_model"),
        "findings": findings,
    }


def main_spec_proof_referee() -> int:
    """CLI entrypoint for spec_proof_referee."""
    parser = argparse.ArgumentParser(description="Audit Lean 4 Spec/Proof separation and Blind Referee attestation.")
    parser.add_argument("--solve-dir", type=Path, help="Path to a solve directory containing Proof.lean/Spec.lean/meta.json")
    parser.add_argument("--allow-legacy-no-spec", action="store_true", help="Run legacy_trust_scan_only mode when Spec.lean is absent")
    parser.add_argument("--live-lean", action="store_true", help="Run live lean kernel check for pure Init/Std solves")
    parser.add_argument("--json", action="store_true", help="Emit deterministic JSON")
    args = parser.parse_args()

    if args.solve_dir is None:
        out = {"module": "spec_proof_referee", "status": "READY", "max_audit_file_bytes": MAX_AUDIT_FILE_BYTES}
        print(json.dumps(out, sort_keys=True))
        return 0

    res = audit_solve_directory(
        args.solve_dir,
        require_spec_split=not args.allow_legacy_no_spec,
        require_blind_referee=not args.allow_legacy_no_spec,
        run_live_lean=args.live_lean,
    )
    if args.json:
        print(json.dumps(res, sort_keys=True))
    else:
        print(f"{res['slug']}: passed={res['passed']} mode={res['audit_mode']} profile={res['trust_profile']} findings={len(res['findings'])}")
    return 0 if res["passed"] else 1


if __name__ == "__main__":
    sys.exit(main_spec_proof_referee())
