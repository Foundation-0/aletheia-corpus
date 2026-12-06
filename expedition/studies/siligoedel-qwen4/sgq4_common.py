#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Shared fail-closed utilities for EXP-SGQ4-V1 (SiliGoedel-Qwen4 Stage 0).

Provides:
  - Fail-closed requirement helpers (0 bare `assert`s; immune to `python3 -O`)
  - Symlink-safe regular-file I/O (`O_NOFOLLOW`, `O_DIRECTORY|O_NOFOLLOW` walk, `fstat`)
  - Strict canonical JSON parsing & serialization (`allow_nan=False`, dup-key reject,
    finite float overflow/underflow/`-0.0` reject, ASCII digit bounds pre-`int()`)
  - Character-by-character Lean 4 lexer (nested `/- ... -/`, `--`, `"..."`, `r"..."`/`r#"..."#`,
    arbitrary `ident!"{...}"` with `interp_stack`, char literals incl. `'\''`/`'"'`, guillemets)
  - Hidden-Unicode (`Cf`, bidi, invisible fillers) scanner
"""

from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import unicodedata
from typing import Any


class SGQ4Error(RuntimeError):
    """Fail-closed error carrying a machine-checkable semantic error code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise SGQ4Error(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def is_strict_finite_number(val: Any) -> bool:
    if type(val) is bool:
        return False
    if type(val) is int:
        try:
            return math.isfinite(float(val))
        except OverflowError:
            return False
    if type(val) is float:
        return math.isfinite(val)
    return False


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _strict_open_regular_ro(
    path: Path,
    *,
    allow_private_0600: bool = True,
    private_dir_boundary: Path | None = None,
) -> bytes:
    """Open regular non-symlink file via O_DIRECTORY|O_NOFOLLOW ancestor walk + O_NOFOLLOW."""
    if not path.is_absolute():
        path = Path(os.path.abspath(str(path)))
    parts = path.parts
    require_ok(len(parts) >= 2 and parts[0] == "/", "ERR_PATH_INVALID", f"Invalid absolute path: {path}")

    boundary_parts: tuple[str, ...] | None = None
    if private_dir_boundary is not None:
        bp = private_dir_boundary if private_dir_boundary.is_absolute() else Path(os.path.abspath(str(private_dir_boundary)))
        boundary_parts = bp.parts

    o_dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    o_file_flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC

    dir_fd = os.open("/", o_dir_flags)
    walked_parts: list[str] = ["/"]
    try:
        for seg in parts[1:-1]:
            if seg in ("", "."):
                continue
            require_ok(seg != "..", "ERR_PATH_TRAVERSAL", f"Path traversal disallowed: {path}")
            next_fd = os.open(seg, o_dir_flags, dir_fd=dir_fd)
            os.close(dir_fd)
            dir_fd = next_fd
            walked_parts.append(seg)
            if (not allow_private_0600) and boundary_parts is not None:
                if len(walked_parts) >= len(boundary_parts) and tuple(walked_parts[: len(boundary_parts)]) == boundary_parts:
                    dst = os.fstat(dir_fd)
                    if (dst.st_mode & 0o044) == 0:
                        raise SGQ4Error(
                            "ERR_QUARANTINE_PRIVATE_PERM",
                            f"Private 0700 directory permission on {seg!r} under source root",
                        )
        leaf = parts[-1]
        require_ok(leaf not in ("", ".", ".."), "ERR_PATH_LEAF", f"Invalid leaf name: {leaf!r}")
        file_fd = os.open(leaf, o_file_flags, dir_fd=dir_fd)
    except SGQ4Error:
        raise
    except OSError as exc:
        raise SGQ4Error("ERR_SYMLINK_OR_OPEN", f"Refused/failed symlink-safe open on {path.name}: {exc}") from exc
    finally:
        os.close(dir_fd)

    try:
        st_pre = os.fstat(file_fd)
        require_ok(stat.S_ISREG(st_pre.st_mode), "ERR_NOT_REGULAR_FILE", f"Not a regular file: {path.name}")
        if not allow_private_0600 and (st_pre.st_mode & 0o044) == 0:
            raise SGQ4Error(
                "ERR_QUARANTINE_PRIVATE_PERM",
                f"Private 0600-style file permission ({oct(stat.S_IMODE(st_pre.st_mode))}) on {path.name}",
            )
        chunks: list[bytes] = []
        while True:
            buf = os.read(file_fd, 65536)
            if not buf:
                break
            chunks.append(buf)
        st_post = os.fstat(file_fd)
        require_ok(stat.S_ISREG(st_post.st_mode), "ERR_NOT_REGULAR_FILE_POST", f"Post-read non-regular: {path.name}")
        return b"".join(chunks)
    finally:
        os.close(file_fd)


def read_regular_bytes(
    path: Path,
    *,
    allow_private_0600: bool = True,
    private_dir_boundary: Path | None = None,
) -> bytes:
    return _strict_open_regular_ro(
        path,
        allow_private_0600=allow_private_0600,
        private_dir_boundary=private_dir_boundary,
    )


def read_regular_text_lf(
    path: Path,
    *,
    allow_private_0600: bool = True,
    reject_cr: bool = True,
    private_dir_boundary: Path | None = None,
) -> str:
    raw = read_regular_bytes(
        path,
        allow_private_0600=allow_private_0600,
        private_dir_boundary=private_dir_boundary,
    )
    if reject_cr and b"\r" in raw:
        raise SGQ4Error("ERR_CRLF_REJECTED", f"CR byte (0x0d) forbidden in {path.name}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise SGQ4Error("ERR_UTF8_DECODE", f"Invalid UTF-8 in {path.name}: {exc}") from exc


def write_atomic_bytes(path: Path, data: bytes, *, mode: int = 0o644) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    base_pid = os.getpid()
    tmp_path: Path | None = None
    fd = -1
    for attempt in range(64):
        cand = path.parent / f".{path.name}.tmp.{base_pid}.{attempt}"
        try:
            fd = os.open(
                str(cand),
                os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
                mode,
            )
            tmp_path = cand
            break
        except FileExistsError:
            continue
    require_ok(fd >= 0 and tmp_path is not None, "ERR_ATOMIC_TMP_CREATE", f"Could not create temp file for {path.name}")
    try:
        view = memoryview(data)
        written = 0
        while written < len(view):
            n = os.write(fd, view[written:])
            require_ok(n > 0, "ERR_ATOMIC_WRITE_SHORT", f"Short write on {path.name}")
            written += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        if tmp_path is not None:
            try:
                os.unlink(str(tmp_path))
            except OSError:
                pass
        raise
    os.close(fd)
    try:
        os.replace(str(tmp_path), str(path))
    except Exception:
        try:
            os.unlink(str(tmp_path))
        except OSError:
            pass
        raise
    # Best-effort durable parent-directory fsync
    try:
        pdir_fd = os.open(str(path.parent), os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
        try:
            os.fsync(pdir_fd)
        finally:
            os.close(pdir_fd)
    except OSError:
        pass


def write_atomic_text_lf(path: Path, text: str, *, mode: int = 0o644) -> None:
    require_ok("\r" not in text, "ERR_CRLF_WRITE_REJECTED", f"Refusing to write CR byte to {path.name}")
    write_atomic_bytes(path, text.encode("utf-8"), mode=mode)


# ---------------------------------------------------------------------------
# Strict JSON parsing & canonicalization
# ---------------------------------------------------------------------------

_MAX_INT_DIGITS = 4300
_NONZERO_MANTISSA_RE = re.compile(r"[1-9]")


def _strict_object_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise SGQ4Error("ERR_JSON_DUP_KEY", f"Duplicate JSON object key: {k!r}")
        out[k] = v
    return out


def _strict_parse_constant(val: str) -> Any:
    raise SGQ4Error("ERR_JSON_NONFINITE", f"Non-finite JSON constant rejected: {val!r}")


def _strict_parse_int(text: str) -> int:
    body = text[1:] if text.startswith("-") else text
    require_ok(
        body.isascii() and body.isdigit() and 1 <= len(body) <= _MAX_INT_DIGITS,
        "ERR_JSON_INT_BOUNDS",
        f"Invalid or oversized integer literal length={len(body)}",
    )
    return int(text)


def _strict_parse_float(text: str) -> float:
    require_ok(text.isascii() and len(text) <= 512, "ERR_JSON_FLOAT_BOUNDS", f"Oversized float literal: {text[:32]!r}")
    val = float(text)
    if not math.isfinite(val):
        raise SGQ4Error("ERR_JSON_FLOAT_OVERFLOW", f"Float overflow/non-finite rejected: {text!r}")
    mantissa = text.split("e")[0].split("E")[0]
    if val == 0.0:
        if _NONZERO_MANTISSA_RE.search(mantissa):
            raise SGQ4Error("ERR_JSON_FLOAT_UNDERFLOW", f"Float underflow to 0.0 rejected: {text!r}")
        if math.copysign(1.0, val) < 0.0:
            raise SGQ4Error("ERR_JSON_NEG_ZERO", f"Negative zero float rejected: {text!r}")
    return val


def loads_strict_json(raw_text: str) -> Any:
    require_ok("\r" not in raw_text, "ERR_CRLF_REJECTED", "CR byte rejected in JSON text")
    try:
        return json.loads(
            raw_text,
            object_pairs_hook=_strict_object_pairs_hook,
            parse_constant=_strict_parse_constant,
            parse_float=_strict_parse_float,
            parse_int=_strict_parse_int,
        )
    except SGQ4Error:
        raise
    except (ValueError, TypeError) as exc:
        raise SGQ4Error("ERR_JSON_PARSE", f"Strict JSON parse failure: {exc}") from exc


def load_strict_json_file(path: Path) -> Any:
    text = read_regular_text_lf(path, allow_private_0600=True, reject_cr=True)
    return loads_strict_json(text)


def canonical_json_bytes(obj: Any) -> bytes:
    try:
        s = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    except (TypeError, ValueError) as exc:
        raise SGQ4Error("ERR_JSON_CANONICALIZE", f"Failed canonical JSON dump: {exc}") from exc
    return s.encode("utf-8")


def dumps_pretty_json_lf(obj: Any) -> str:
    try:
        s = json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n"
    except (TypeError, ValueError) as exc:
        raise SGQ4Error("ERR_JSON_DUMP", f"Failed JSON dump: {exc}") from exc
    return s


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if a is None or type(a) is bool or type(a) is int or type(a) is str:
        return a == b
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        return len(a) == len(b) and all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    return False


# ---------------------------------------------------------------------------
# Hidden Unicode Hygiene Scanner
# ---------------------------------------------------------------------------

_EXTRA_HIDDEN_CODEPOINTS = frozenset({
    0x00AD,  # SOFT HYPHEN
    0x034F,  # COMBINING GRAPHEME JOINER
    0x061C,  # ARABIC LETTER MARK
    0x115F,  # HANGUL CHOSEONG FILLER
    0x1160,  # HANGUL JUNGSEONG FILLER
    0x17B4,  # KHMER VOWEL INHERENT AQ
    0x17B5,  # KHMER VOWEL INHERENT AA
    0x180E,  # MONGOLIAN VOWEL SEPARATOR
    0x200B,  # ZERO WIDTH SPACE
    0x200C,  # ZERO WIDTH NON-JOINER
    0x200D,  # ZERO WIDTH JOINER
    0x200E,  # LEFT-TO-RIGHT MARK
    0x200F,  # RIGHT-TO-LEFT MARK
    0x202A, 0x202B, 0x202C, 0x202D, 0x202E,  # BIDI EMBED/OVERRIDE
    0x2060, 0x2061, 0x2062, 0x2063, 0x2064,
    0x2066, 0x2067, 0x2068, 0x2069,  # BIDI ISOLATE
    0x2800,  # BRAILLE PATTERN BLANK
    0x3164,  # HANGUL FILLER
    0xFEFF,  # BOM / ZWNBSP
    0xFFA0,  # HALFWIDTH HANGUL FILLER
})


def find_hidden_unicode(text: str) -> list[tuple[int, int, str]]:
    """Return list of (index, codepoint, category) for any hidden/format/control/line-sep/combining chars."""
    hits: list[tuple[int, int, str]] = []
    for idx, ch in enumerate(text):
        cp = ord(ch)
        cat = unicodedata.category(ch)
        if cp in _EXTRA_HIDDEN_CODEPOINTS:
            hits.append((idx, cp, cat))
        elif cat in ("Cf", "Zl", "Zp", "Mn", "Mc", "Me"):
            hits.append((idx, cp, cat))
        elif cat == "Cc" and ch not in ("\n", "\t"):
            hits.append((idx, cp, cat))
    return hits


# ---------------------------------------------------------------------------
# Character-by-character Lean 4 Lexer (nested comments + strings + interp + chars)
# ---------------------------------------------------------------------------


def _is_lean_ident_char(ch: str) -> bool:
    if not ch:
        return False
    if ch.isalnum() or ch in ("_", "'"):
        return True
    cp = ord(ch)
    # Greek / math subscript/superscript identifier chars commonly used in Lean 4
    if 0x2070 <= cp <= 0x209F or 0x0370 <= cp <= 0x03FF:
        return True
    return False


def _match_raw_string_start(src: str, i: int) -> tuple[int, int] | None:
    """If src[i:] starts a Lean 4 raw string `r"..."` or `r#"..."#` (0+ hashes),
    return (hash_count, index_after_opening_quote); else None."""
    n = len(src)
    if i >= n or src[i] != "r":
        return None
    if i > 0 and _is_lean_ident_char(src[i - 1]):
        return None
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j < n and src[j] == '"':
        return (j - (i + 1), j + 1)
    return None


def _match_interp_string_start(src: str, i: int) -> int | None:
    """If src[i:] starts an interpolated string like `s!"..."`, `s! "..."`, `println! "..."`,
    return index_after_opening_quote; else None.
    Note: called when src[i] == '"' and we check preceding `!` (allowing spaces/tabs)
    immediately preceded by an identifier."""
    if i < 2 or src[i] != '"':
        return None
    j = i - 1
    while j >= 0 and src[j] in (" ", "\t"):
        j -= 1
    if j < 1 or src[j] != "!":
        return None
    if _is_lean_ident_char(src[j - 1]):
        return i + 1
    return None


def _match_char_literal(src: str, i: int) -> int | None:
    """If src[i] == '\'' starts a Lean 4 char literal (e.g. 'a', '\\'', '\\n', '\\x41', '\\u0041'),
    return index immediately after the closing quote; else None."""
    n = len(src)
    if i >= n or src[i] != "'":
        return None
    # Cannot start a char literal right after an identifier char (e.g. x', f'')
    if i > 0 and _is_lean_ident_char(src[i - 1]):
        return None
    if i + 2 >= n:
        return None
    nxt = src[i + 1]
    if nxt == "\n" or nxt == "'":
        return None
    if nxt == "\\":
        if i + 3 >= n:
            return None
        esc = src[i + 2]
        if esc in ("\\", "'", '"', "n", "t", "r", "0"):
            if i + 3 < n and src[i + 3] == "'":
                return i + 4
            return None
        if esc == "x" and i + 5 < n and src[i + 5] == "'":
            hex_part = src[i + 3 : i + 5]
            if all(c in "0123456789abcdefABCDEF" for c in hex_part):
                return i + 6
            return None
        if esc == "u" and i + 7 < n and src[i + 7] == "'":
            hex_part = src[i + 3 : i + 7]
            if all(c in "0123456789abcdefABCDEF" for c in hex_part):
                return i + 8
            return None
        return None
    if src[i + 2] == "'":
        return i + 3
    return None


def lex_lean_strip_comments_and_strings(src: str, *, strict_unclosed: bool = True) -> str:
    """Strip Lean 4 comments & string/char literal bodies while preserving exact length & newlines.

    Handles:
      - Nested block comments `/- ... -/` (arbitrary depth)
      - Line comments `-- ...`
      - Normal string literals `"..."` with backslash escapes
      - Raw string literals `r"..."`, `r#"..."#`, `r##"..."##`, ...
      - Interpolated strings `<ident>!"...{expr}..."` with brace-depth `interp_stack`
        (literal text is blanked; `{expr}` code stays LIVE in returned `cleaned_src`!)
      - Character literals `'a'`, `'\\''`, `'\"'`, `'\\x..'`, `'\\u....'`
      - Guillemets `«...»` preserved verbatim as identifiers
    """
    n = len(src)
    out: list[str] = []
    i = 0
    # interp_stack entries: brace_depth inside active interpolated string's `{...}`
    # When we are inside `{...}` of an interpolated string, a closing `}` at brace_depth == 0
    # resumes the enclosing interpolated string!
    interp_brace_stack: list[int] = []
    in_interp_str = False

    def _emit_blank(ch: str) -> None:
        out.append("\n" if ch == "\n" else " ")

    while i < n:
        if in_interp_str:
            ch = src[i]
            if ch == "\\":
                _emit_blank(ch)
                i += 1
                if i < n:
                    _emit_blank(src[i])
                    i += 1
                continue
            if ch == '"':
                _emit_blank(ch)
                i += 1
                in_interp_str = False
                continue
            if ch == "{":
                # Enter live Lean code inside interpolated string!
                out.append("{")
                interp_brace_stack.append(0)
                in_interp_str = False
                i += 1
                continue
            _emit_blank(ch)
            i += 1
            continue

        ch = src[i]

        # If currently inside `{...}` of an interpolated string, track nested braces
        if interp_brace_stack:
            if ch == "{":
                interp_brace_stack[-1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    out.append("}")
                    in_interp_str = True
                    i += 1
                    continue
                interp_brace_stack[-1] -= 1
                out.append("}")
                i += 1
                continue

        # Guillemet escaped identifier `«...»` — keep verbatim
        if ch == "«":
            end_g = src.find("»", i + 1)
            if end_g == -1:
                if strict_unclosed:
                    raise SGQ4Error("ERR_LEAN_UNCLOSED_GUILLEMET", "Unclosed «...» identifier")
                out.append(ch)
                i += 1
                continue
            for k in range(i, end_g + 1):
                out.append(src[k])
            i = end_g + 1
            continue

        # Line comment `--`
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                _emit_blank(src[i])
                i += 1
            continue

        # Nested block comment `/- ... -/`
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            _emit_blank(src[i])
            _emit_blank(src[i + 1])
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    _emit_blank(src[i])
                    _emit_blank(src[i + 1])
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    _emit_blank(src[i])
                    _emit_blank(src[i + 1])
                    i += 2
                else:
                    _emit_blank(src[i])
                    i += 1
            if depth > 0 and strict_unclosed:
                raise SGQ4Error("ERR_LEAN_UNCLOSED_COMMENT", f"Unclosed nested block comment (depth={depth})")
            continue

        # Raw string literal `r"..."` or `r#"..."#`
        raw_match = _match_raw_string_start(src, i)
        if raw_match is not None:
            hashes, body_start = raw_match
            closing = '"' + ("#" * hashes)
            end_pos = src.find(closing, body_start)
            if end_pos == -1:
                if strict_unclosed:
                    raise SGQ4Error("ERR_LEAN_UNCLOSED_RAW_STRING", "Unclosed raw string literal")
                end_pos = n - len(closing)
                span_end = n
            else:
                span_end = end_pos + len(closing)
            for k in range(i, span_end):
                _emit_blank(src[k])
            i = span_end
            continue

        # Interpolated string literal `ident!"..."`
        if ch == '"':
            interp_start = _match_interp_string_start(src, i)
            if interp_start is not None:
                _emit_blank(ch)
                i = interp_start
                in_interp_str = True
                continue
            # Regular string literal `"..."`
            _emit_blank(ch)
            i += 1
            closed = False
            while i < n:
                sc = src[i]
                if sc == "\\":
                    _emit_blank(sc)
                    i += 1
                    if i < n:
                        _emit_blank(src[i])
                        i += 1
                    continue
                if sc == '"':
                    _emit_blank(sc)
                    i += 1
                    closed = True
                    break
                _emit_blank(sc)
                i += 1
            if not closed and strict_unclosed:
                raise SGQ4Error("ERR_LEAN_UNCLOSED_STRING", "Unclosed string literal")
            continue

        # Character literal `'a'`, `'\''`, `'"'`, etc.
        if ch == "'":
            char_end = _match_char_literal(src, i)
            if char_end is not None:
                for k in range(i, char_end):
                    _emit_blank(src[k])
                i = char_end
                continue

        out.append(ch)
        i += 1

    if in_interp_str and strict_unclosed:
        raise SGQ4Error("ERR_LEAN_UNCLOSED_INTERP_STRING", "Unclosed interpolated string literal")
    if interp_brace_stack and strict_unclosed:
        raise SGQ4Error("ERR_LEAN_UNCLOSED_INTERP_BRACE", "Unclosed `{` inside interpolated string")

    cleaned = "".join(out)
    require_ok(len(cleaned) == len(src), "ERR_LEXER_LEN_MISMATCH", "Lexer length invariant broken")
    return cleaned
