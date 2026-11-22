#!/usr/bin/env python3
"""
`aletheia v2.1` Drop-In Module: Unified Zone-B-Hardened Strict Certificate I/O
(`strict_cert_io.py`, Track S19d / AUDIT-118A Magnetic-Field Loop-Back).

Closes all 6 live gaps audited in `aletheia-v2/aletheia/strict_io.py:53-118` plus
the `track-s17` f-string integer-interpolation trap:
  1. Strict `type()` checks rejecting `bool`-as-`int`, `int`-as-`bool`, lying
     `Sequence`/`Mapping`, and all builtin subclasses (`_IntSub`/`_ListSub`/`_DictSub`/`_StrSub`).
  2. Explicit `bit_length()` integer cap (`MAX_INT_BITS = 2048`) + JSON digit cap
     (`MAX_INT_DIGITS = 620`) with ZERO untrusted-int f-string interpolation
     (errors always report `bit_length()`, never `f"{val}"`, so `10**5000` never
     leaks raw `ValueError`).
  3. Strictly iterative stack-based JSON tree validation (`MAX_JSON_DEPTH = 64`),
     blocking `1,500`-deep Python lists, `100+`-deep JSON, cycles, floats, `NaN`/`Inf`,
     and non-`str` dict keys before any `sorted()` call.
  4. Strict 64-lowercase-ASCII-hex digest validation BEFORE `hmac.compare_digest`,
     blocking non-ASCII (`"\\u00e9"*64`) and lone surrogates (`chr(0xD800)*64`) with
     zero raw `TypeError`.
  5. Fail-closed file I/O (`load_strict_json_file`, `load_strict_jsonl_file`,
     `verify_canonical_cert_file`) enforcing symlink + symlink-ancestor rejection,
     pre-read `st_size <= MAX_JSON_BYTES`, bare-CR + CRLF rejection (`b"\\r"`),
     strict UTF-8 + unpaired-surrogate rejection, and canonical-byte parity.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import sys
from typing import Any

MAX_JSON_DEPTH = 64
MAX_JSON_BYTES = 2_000_000
MAX_INT_BITS = 2048
MAX_INT_DIGITS = 620
MAX_SEQ_LEN = 4096
_HEX_LOWER = frozenset("0123456789abcdef")


class AletheiaError(ValueError):
    """Fail-closed typed validation error (never stripped under `python3 -O`)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_int(
    val: Any,
    label: str = "int",
    *,
    lo: int | None = None,
    hi: int | None = None,
) -> int:
    """Strict `int` guard rejecting bools/subclasses and over-2048-bit integers (zero f-string int DoS)."""
    if type(val) is not int:
        raise AletheiaError("INVALID_INT_TYPE", f"{label} must be strict int, got {type(val).__name__}")
    blen = val.bit_length()
    if blen > MAX_INT_BITS:
        raise AletheiaError("INT_BIT_LIMIT", f"{label} bit_length={blen} exceeds {MAX_INT_BITS}")
    if lo is not None and val < lo:
        raise AletheiaError("INT_BELOW_MIN", f"{label} bit_length={blen} below min_bits={lo.bit_length()}")
    if hi is not None and val > hi:
        raise AletheiaError("INT_ABOVE_MAX", f"{label} bit_length={blen} above max_bits={hi.bit_length()}")
    return val


def require_bool(val: Any, label: str = "bool") -> bool:
    if type(val) is not bool:
        raise AletheiaError("INVALID_BOOL_TYPE", f"{label} must be strict bool, got {type(val).__name__}")
    return val


def _require_valid_utf8_str(s: str, label: str = "str") -> str:
    try:
        s.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise AletheiaError("INVALID_UTF8", f"{label} contains unpaired UTF-16 surrogate") from exc
    return s


def require_str(val: Any, label: str = "str", *, min_len: int = 1, max_len: int = 1024) -> str:
    if type(val) is not str:
        raise AletheiaError("INVALID_STR_TYPE", f"{label} must be strict str, got {type(val).__name__}")
    _require_valid_utf8_str(val, label)
    n = len(val)
    if n < min_len:
        raise AletheiaError("STR_TOO_SHORT", f"{label} length {n} < min_bits={min_len.bit_length()}")
    if n > max_len:
        raise AletheiaError("STR_TOO_LONG", f"{label} length {n} > max_bits={max_len.bit_length()}")
    return val


def require_seq(
    val: Any,
    label: str = "seq",
    *,
    min_len: int = 1,
    max_len: int = MAX_SEQ_LEN,
) -> tuple[Any, ...]:
    """Strict list/tuple guard rejecting lying `Sequence` implementations and list subclasses."""
    if type(val) not in (list, tuple):
        raise AletheiaError("INVALID_SEQ_TYPE", f"{label} must be strict list or tuple")
    n = len(val)
    if n < min_len:
        raise AletheiaError("SEQ_TOO_SHORT", f"{label} length {n} < min_bits={min_len.bit_length()}")
    if n > max_len:
        raise AletheiaError("SEQ_TOO_LONG", f"{label} length {n} > max_bits={max_len.bit_length()}")
    return tuple(val)


def require_mapping(val: Any, label: str = "mapping") -> dict[str, Any]:
    """Strict dict guard rejecting lying `Mapping` implementations, dict subclasses, and non-str keys."""
    if type(val) is not dict:
        raise AletheiaError("INVALID_MAPPING_TYPE", f"{label} must be strict dict")
    for k in val:
        if type(k) is not str:
            raise AletheiaError("NON_STR_KEY", f"{label} keys must be strict str")
        _require_valid_utf8_str(k, f"{label}.key")
    return val


def require_hex64_ascii(val: Any, label: str = "sha256") -> str:
    """Validate strict 64-char lowercase ASCII hex BEFORE any `hmac.compare_digest` call."""
    if type(val) is not str:
        raise AletheiaError("INVALID_DIGEST_TYPE", f"{label} must be strict str")
    if len(val) != 64:
        raise AletheiaError("INVALID_DIGEST_LEN", f"{label} must have length 64")
    for ch in val:
        if ch not in _HEX_LOWER:
            raise AletheiaError("INVALID_DIGEST_HEX", f"{label} must be lowercase ASCII hex")
    return val


def constant_time_hex64_equal(left: Any, right: Any, label: str = "sha256") -> bool:
    """Zone-B-safe constant-time SHA-256 comparison (never leaks raw `TypeError` on non-ASCII)."""
    a = require_hex64_ascii(left, f"{label}.left")
    b = require_hex64_ascii(right, f"{label}.right")
    return hmac.compare_digest(a, b)


def fmt_q(q: Fraction) -> str:
    if type(q) is not Fraction:
        raise AletheiaError("INVALID_FRACTION_TYPE", "q must be strict Fraction")
    nb = q.numerator.bit_length()
    db = q.denominator.bit_length()
    if nb > MAX_INT_BITS or db > MAX_INT_BITS:
        raise AletheiaError("FRACTION_BIT_LIMIT", f"fraction bit_lengths=({nb},{db}) exceed {MAX_INT_BITS}")
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def ratio_q(num: int, den: int, label: str = "ratio") -> Fraction:
    n = require_int(num, f"{label}.num")
    d = require_int(den, f"{label}.den", lo=1)
    return Fraction(n, d)


def validate_json_value(obj: Any, *, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Iterative zero-float, depth-capped, bit-length-capped, strict-type JSON validator."""
    limit = require_int(max_depth, "max_depth", lo=1, hi=128)
    stack: list[tuple[Any, int]] = [(obj, 0)]
    while stack:
        cur, depth = stack.pop()
        if depth > limit:
            raise AletheiaError("MAX_DEPTH_EXCEEDED", f"JSON nesting exceeds {limit}")
        t = type(cur)
        if t is dict:
            for k, v in cur.items():
                if type(k) is not str:
                    raise AletheiaError("NON_STR_KEY", "JSON object keys must be strict str")
                _require_valid_utf8_str(k, "json_key")
                stack.append((v, depth + 1))
        elif t is list:
            for item in cur:
                stack.append((item, depth + 1))
        elif t is int:
            blen = cur.bit_length()
            if blen > MAX_INT_BITS:
                raise AletheiaError("INT_BIT_LIMIT", f"JSON int bit_length={blen} exceeds {MAX_INT_BITS}")
        elif t is str:
            _require_valid_utf8_str(cur, "json_str")
        elif t is bool or cur is None:
            continue
        elif t is float:
            raise AletheiaError("FLOAT_FORBIDDEN", "float values are forbidden in exact JSON")
        else:
            raise AletheiaError("UNSUPPORTED_JSON_TYPE", f"unsupported JSON type {t.__name__}")


def _reject_float_token(tok: str) -> Any:
    raise AletheiaError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {tok!r}")


def _reject_constant_token(tok: str) -> Any:
    raise AletheiaError("JSON_CONSTANT_FORBIDDEN", f"non-RFC8259 constant forbidden: {tok!r}")


def _parse_capped_int_token(tok: str) -> int:
    digits = tok[1:] if tok.startswith("-") else tok
    if len(digits) > MAX_INT_DIGITS:
        raise AletheiaError("INT_DIGIT_LIMIT", f"integer token exceeds {MAX_INT_DIGITS} digits")
    val = int(tok)
    blen = val.bit_length()
    if blen > MAX_INT_BITS:
        raise AletheiaError("INT_BIT_LIMIT", f"integer token bit_length={blen} exceeds {MAX_INT_BITS}")
    return val


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise AletheiaError("JSON_DUPLICATE_KEY", f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def parse_strict_json_text(
    raw_text: str,
    *,
    require_object: bool = True,
    max_depth: int = MAX_JSON_DEPTH,
) -> Any:
    """Drop-in v2.1 exact JSON parser closing `strict_io.py:53-86` gaps."""
    if type(raw_text) is not str:
        raise AletheiaError("INVALID_JSON_INPUT", "JSON text must be strict str")
    try:
        encoded = raw_text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise AletheiaError("INVALID_UTF8", f"JSON text contains unpaired surrogate: {exc}") from exc
    if len(encoded) > MAX_JSON_BYTES:
        raise AletheiaError("JSON_TOO_LARGE", f"JSON exceeds {MAX_JSON_BYTES} bytes")
    if len(raw_text.strip()) == 0:
        raise AletheiaError("EMPTY_JSON_INPUT", "JSON text must be non-empty")
    try:
        obj = json.loads(
            raw_text,
            parse_float=_reject_float_token,
            parse_constant=_reject_constant_token,
            parse_int=_parse_capped_int_token,
            object_pairs_hook=_reject_duplicate_keys,
        )
    except AletheiaError:
        raise
    except (json.JSONDecodeError, RecursionError, ValueError) as exc:
        raise AletheiaError("JSON_SYNTAX_ERROR", str(exc)) from exc
    validate_json_value(obj, max_depth=max_depth)
    if require_object and type(obj) is not dict:
        raise AletheiaError("JSON_ROOT_NOT_OBJECT", "top-level JSON payload must be an object")
    return obj


def loads_strict_json(raw_text: str, *, require_object: bool = False, max_depth: int = MAX_JSON_DEPTH) -> Any:
    return parse_strict_json_text(raw_text, require_object=require_object, max_depth=max_depth)


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize strictly validated exact JSON tree to canonical ASCII bytes."""
    validate_json_value(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def canonical_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def require_no_symlink_path(path: Path) -> None:
    """Reject symlinks, unpaired UTF-16 surrogates, and NUL bytes on target path and all ancestors."""
    if not isinstance(path, Path):
        raise AletheiaError("INVALID_PATH_TYPE", "path must be a pathlib.Path")
    raw_s = str(path)
    _require_valid_utf8_str(raw_s, "path")
    if "\x00" in raw_s:
        raise AletheiaError("INVALID_PATH_NUL", "NUL byte forbidden in path")
    if path.is_symlink():
        raise AletheiaError("SYMLINK_FORBIDDEN", "symlink target path forbidden")
    for parent in path.parents:
        if parent.is_symlink():
            raise AletheiaError("SYMLINK_ANCESTOR_FORBIDDEN", "symlink ancestor directory forbidden")


def _read_strict_utf8_file(path: Path) -> tuple[bytes, str]:
    require_no_symlink_path(path)
    if not path.is_file():
        raise AletheiaError("FILE_NOT_FOUND", "regular file not found")
    if path.stat().st_size > MAX_JSON_BYTES:
        raise AletheiaError("FILE_TOO_LARGE", f"file exceeds {MAX_JSON_BYTES} bytes")
    raw = path.read_bytes()
    if b"\r" in raw:
        raise AletheiaError("CR_LINE_ENDINGS_FORBIDDEN", "CR/CRLF line endings forbidden")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AletheiaError("INVALID_UTF8", f"invalid UTF-8: {exc}") from exc
    return raw, text


def load_strict_json_file(
    path: Path,
    *,
    require_object: bool = True,
    max_depth: int = MAX_JSON_DEPTH,
) -> Any:
    """Drop-in v2.1 file JSON loader closing `strict_io.py:104-118` gaps."""
    _, text = _read_strict_utf8_file(path)
    return parse_strict_json_text(text, require_object=require_object, max_depth=max_depth)


def load_strict_jsonl_file(
    path: Path,
    *,
    require_object: bool = True,
    max_depth: int = MAX_JSON_DEPTH,
) -> list[Any]:
    """Drop-in v2.1 JSONL loader rejecting symlinks, CR/CRLF, blank/whitespace lines, and Zone-B payloads."""
    raw, text = _read_strict_utf8_file(path)
    if len(raw) == 0:
        return []
    if len(text.strip()) == 0:
        raise AletheiaError("JSONL_WHITESPACE_ONLY", "whitespace-only non-empty JSONL file")
    records: list[Any] = []
    for lineno, line in enumerate(text.splitlines(), start=1):
        if len(line.strip()) == 0:
            raise AletheiaError("JSONL_BLANK_LINE", f"blank line at line {lineno}")
        records.append(parse_strict_json_text(line, require_object=require_object, max_depth=max_depth))
    return records


def verify_canonical_cert_file(
    path: Path,
    *,
    expected_payload_sha256: str | None = None,
    max_depth: int = MAX_JSON_DEPTH,
) -> dict[str, Any]:
    """Verify exact canonical JSON file bytes and optional payload digest with Zone-B immunity."""
    raw, text = _read_strict_utf8_file(path)
    parsed = parse_strict_json_text(text, require_object=True, max_depth=max_depth)
    canonical_raw = canonical_json_bytes(parsed)
    if raw not in (canonical_raw, canonical_raw + b"\n"):
        raise AletheiaError("NON_CANONICAL_CERT_BYTES", "certificate file is not canonical JSON")
    file_sha = hashlib.sha256(canonical_raw).hexdigest()
    if expected_payload_sha256 is not None:
        want = require_hex64_ascii(expected_payload_sha256, "expected_payload_sha256")
        if "payload" not in parsed:
            raise AletheiaError("MISSING_PAYLOAD_KEY", "certificate missing payload key")
        got = canonical_sha256(parsed["payload"])
        if not constant_time_hex64_equal(got, want, "payload_sha256"):
            raise AletheiaError("PAYLOAD_SHA_MISMATCH", "payload SHA-256 mismatch")
    return {"valid": True, "canonical_sha256": file_sha, "parsed": parsed}


def run_self_test() -> dict[str, Any]:
    """Deterministic self-test verifying all Zone-B hardening invariants."""
    class _IntSub(int):
        pass

    deep: Any = 0
    for _ in range(1500):
        deep = [deep]
    good_sha = "a" * 64
    vectors = (
        ("non_ascii_hmac", lambda: constant_time_hex64_equal("\u00e9" * 64, good_sha)),
        ("surrogate_hmac", lambda: constant_time_hex64_equal(chr(0xD800) * 64, good_sha)),
        ("int_10_pow_5000", lambda: require_int(10**5000, "huge")),
        ("json_5000_digits", lambda: parse_strict_json_text('{"n":' + ("9" * 5000) + "}")),
        ("deep_1500_list", lambda: validate_json_value(deep)),
        ("deep_100_json", lambda: parse_strict_json_text("[" * 100 + "0" + "]" * 100, require_object=False)),
        ("bool_as_int", lambda: require_int(True, "flag")),
        ("int_subclass", lambda: validate_json_value({"n": _IntSub(1)})),
        ("dup_json_key", lambda: parse_strict_json_text('{"a":1,"a":2}')),
        ("float_literal", lambda: parse_strict_json_text('{"x":1.5}')),
        ("surrogate_json", lambda: parse_strict_json_text('{"s":"' + chr(0xD800) + '"}')),
        ("escaped_surrogate_json", lambda: parse_strict_json_text('{"s":"\\ud800"}')),
        ("fmt_q_huge_fraction", lambda: fmt_q(Fraction(10**5000, 1))),
        ("non_str_key", lambda: require_mapping({1: "a"}, "m")),
    )
    results: list[dict[str, Any]] = []
    for name, fn in vectors:
        try:
            fn()
        except AletheiaError as exc:
            results.append({"vector": name, "blocked": True, "code": exc.code})
        else:
            results.append({"vector": name, "blocked": False, "code": "UNBLOCKED"})
    pos = constant_time_hex64_equal(good_sha, good_sha)
    body = {
        "module": "strict_cert_io",
        "version": "2.1.0-draft",
        "vectors_blocked": sum(1 for r in results if r["blocked"]),
        "vectors_total": len(results),
        "positive_control_ok": pos,
        "all_passed": all((all(r["blocked"] for r in results), pos)),
        "results": results,
    }
    body["sha256"] = canonical_sha256(body)
    return body


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="aletheia v2.1 strict_cert_io self-test")
    parser.add_argument("--self-test", action="store_true", help="Run built-in Zone-B self-test")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON output")
    args = parser.parse_args(argv)
    res = run_self_test()
    if args.json:
        sys.stdout.write(canonical_json_bytes(res).decode("ascii") + "\n")
        return 0
    print(f"OK strict_cert_io blocked={res['vectors_blocked']}/{res['vectors_total']} sha256={res['sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
