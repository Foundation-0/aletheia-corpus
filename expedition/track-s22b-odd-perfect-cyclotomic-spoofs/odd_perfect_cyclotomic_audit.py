"""Zone-B hardened standalone CLI & certificate verifier for Track S22b.

Zero external dependencies, zero IEEE-754 floats, zero bare asserts, zero RNG.
Immune to S21F-BUG-01..03 / S21C-BUG-01..03 / S21B-R3-BUG-01..03:
  - Concrete pathlib.Path check (rejects Path subclasses)
  - Raw unnormalized path-component symlink walk (catches sym/../real/cert.json)
    + relative-path PWD symlink walk
  - O_RDONLY | O_NOFOLLOW | O_NONBLOCK + fstat S_ISREG + capped os.read(MAX_JSON_BYTES + 1)
    (rejects /proc/kallsyms st_size==0 pseudofiles, FIFOs, dirs, symlinks, chmod 000)
  - Non-blocking O_NOFOLLOW | O_NONBLOCK --write refusal on FIFOs/dirs/symlinks
  - Strict exact-str argv validation and canonical LF-free compact JSON hmac.compare_digest
"""
from __future__ import annotations

import hashlib
import hmac
import json
import os
from pathlib import Path
import stat
import sys
from typing import Any

_ROOT_DIR = str(Path(__file__).resolve().parent)
if _ROOT_DIR not in sys.path:
    sys.path.insert(0, _ROOT_DIR)

import odd_perfect_cyclotomic_oracle as oracle

MAX_JSON_BYTES = 1_048_576
MAX_JSON_DEPTH = 64
_EXACT_PATH_TYPES = (Path, type(Path()))
DEFAULT_CERT_NAME = "odd_perfect_cyclotomic_certificate.json"


def _require_concrete_path(path: Any, label: str) -> Path:
    oracle.require_ok(
        type(path) in _EXACT_PATH_TYPES,
        "INVALID_PATH_TYPE",
        f"{label}: concrete pathlib.Path required",
    )
    oracle.require_ok("\x00" not in str(path), "NUL_BYTE_FORBIDDEN", f"{label}: NUL byte forbidden")
    return path


def _walk_no_symlinks(base: Path, parts: tuple[str, ...], code: str, label: str) -> None:
    cur = base
    for part in parts:
        cur = cur / part
        oracle.require_ok(
            not os.path.islink(cur),
            code,
            f"{label}: symlink component forbidden",
        )


def _require_no_symlink_path(path: Path, label: str) -> None:
    if not path.is_absolute():
        pwd = os.environ.get("PWD")
        if pwd and os.path.isabs(pwd):
            pwd_path = Path(pwd)
            _walk_no_symlinks(Path(pwd_path.anchor), pwd_path.parts[1:], "SYMLINK_ANCESTOR_FORBIDDEN", label)
    if path.is_absolute():
        _walk_no_symlinks(Path(path.anchor), path.parts[1:], "SYMLINK_FORBIDDEN", label)
    else:
        _walk_no_symlinks(Path(os.getcwd()), path.parts, "SYMLINK_FORBIDDEN", label)


def read_regular_bytes_capped(path: Path, label: str, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read regular file bytes under strict cap using O_NOFOLLOW|O_NONBLOCK + fstat S_ISREG."""
    target = _require_concrete_path(path, label)
    oracle.require_exact_int(max_bytes, "max_bytes", lo=1)
    _require_no_symlink_path(target, label)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(target, flags)
    except OSError as exc:
        raise oracle.OddPerfectError("FILE_READ_ERROR", f"{label}: cannot open ({exc})") from exc
    chunks: list[bytes] = []
    total = 0
    try:
        st_f = os.fstat(fd)
        oracle.require_ok(stat.S_ISREG(st_f.st_mode), "NOT_A_REGULAR_FILE", f"{label}: not a regular file")
        while total <= max_bytes:
            chunk = os.read(fd, max_bytes + 1 - total)
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
    except oracle.OddPerfectError:
        raise
    except OSError as exc:
        raise oracle.OddPerfectError("FILE_READ_ERROR", f"{label}: read failed ({exc})") from exc
    finally:
        os.close(fd)
    oracle.require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{label}: exceeds {max_bytes} bytes")
    return b"".join(chunks)


def write_regular_bytes_safe(path: Path, payload: bytes, label: str) -> None:
    """Write bytes to regular file path without following symlinks or blocking on FIFOs."""
    target = _require_concrete_path(path, label)
    _require_no_symlink_path(target, label)
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
        if os.path.lexists(target):
            st = os.lstat(target)
            oracle.require_ok(stat.S_ISREG(st.st_mode), "NOT_A_REGULAR_FILE", f"{label}: refusing non-regular target")
            oracle.require_ok(st.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: refusing hardlinked target")
        flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
        fd = os.open(target, flags, 0o644)
        with os.fdopen(fd, "wb") as handle:
            handle.write(payload)
    except oracle.OddPerfectError:
        raise
    except OSError as exc:
        raise oracle.OddPerfectError("FILE_WRITE_ERROR", f"{label}: write failed ({exc})") from exc


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        oracle.require_ok(k not in out, "DUPLICATE_JSON_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(token: str) -> Any:
    raise oracle.OddPerfectError("NONFINITE_JSON", f"non-finite JSON constant {token!r}")


def _reject_float(token: str) -> Any:
    raise oracle.OddPerfectError("FLOAT_FORBIDDEN", f"JSON float token forbidden: {token!r}")


def _validate_json_tree(root: Any, label: str) -> None:
    stack: list[tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        oracle.require_ok(depth <= MAX_JSON_DEPTH, "MAX_DEPTH_EXCEEDED", f"{label}: depth > {MAX_JSON_DEPTH}")
        t = type(node)
        if t is str:
            try:
                node.encode("utf-8")
            except UnicodeEncodeError as exc:
                raise oracle.OddPerfectError("INVALID_UTF8", f"{label}: lone UTF-16 surrogate") from exc
        elif t is dict:
            for k, v in node.items():
                oracle.require_ok(type(k) is str, "INVALID_JSON_KEY", f"{label}: dict keys must be exact str")
                stack.append((k, depth + 1))
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t is int:
            oracle.require_ok(
                node.bit_length() <= oracle.MAX_RATIONAL_BITS,
                "INT_TOO_LARGE",
                f"{label}: integer exceeds {oracle.MAX_RATIONAL_BITS} bits",
            )
        elif t is bool or node is None:
            pass
        else:
            raise oracle.OddPerfectError("INVALID_JSON_VALUE", f"{label}: unsupported type {t.__name__}")


def parse_strict_json_text(text: str, label: str, *, require_object: bool = True) -> Any:
    oracle.require_ok(type(text) is str, "INVALID_JSON_TEXT", f"{label}: text must be exact str")
    oracle.require_exact_bool(require_object, "require_object")
    oracle.require_ok("\x00" not in text, "NUL_BYTE_FORBIDDEN", f"{label}: NUL byte forbidden")
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite,
            parse_float=_reject_float,
        )
    except oracle.OddPerfectError:
        raise
    except (ValueError, RecursionError) as exc:
        raise oracle.OddPerfectError("INVALID_JSON", f"{label}: {exc}") from exc
    if require_object:
        oracle.require_ok(type(parsed) is dict, "JSON_ROOT_NOT_OBJECT", f"{label}: JSON root must be dict")
    _validate_json_tree(parsed, label)
    return parsed


def canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def build_certificate() -> dict[str, Any]:
    payload = oracle.compute_s22b_payload()
    payload_bytes = canonical_json_bytes(payload)
    payload_sha = hashlib.sha256(payload_bytes).hexdigest()
    envelope = {
        "schema_version": "1.0.0",
        "payload_sha256": payload_sha,
        "payload": payload,
    }
    cert_sha = hashlib.sha256(canonical_json_bytes(envelope)).hexdigest()
    return {
        "schema_version": "1.0.0",
        "payload_sha256": payload_sha,
        "certificate_sha256": cert_sha,
        "payload": payload,
    }


def verify_certificate_dict(cert: Any) -> dict[str, Any]:
    """Fail-closed in-memory certificate verifier (rejects tampered/forged/typed-confused dicts)."""
    oracle.require_ok(type(cert) is dict, "INVALID_CERT_TYPE", "certificate must be exact dict")
    expected_keys = {"schema_version", "payload_sha256", "certificate_sha256", "payload"}
    oracle.require_ok(set(cert.keys()) == expected_keys, "INVALID_CERT_KEYS", "unexpected or missing cert keys")
    _validate_json_tree(cert, "cert")
    expected = build_certificate()
    got_bytes = canonical_json_bytes(cert)
    exp_bytes = canonical_json_bytes(expected)
    oracle.require_ok(
        hmac.compare_digest(got_bytes, exp_bytes),
        "CERTIFICATE_MISMATCH",
        "certificate does not match freshly computed exact oracle output",
    )
    return {
        "valid": True,
        "payload_sha256": expected["payload_sha256"],
        "certificate_sha256": expected["certificate_sha256"],
    }


def verify_certificate_file(cert_path: Path) -> dict[str, Any]:
    raw = read_regular_bytes_capped(cert_path, "certificate")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise oracle.OddPerfectError("INVALID_UTF8", f"certificate: invalid UTF-8 ({exc})") from exc
    oracle.require_ok("\r" not in text, "CRLF_FORBIDDEN", "certificate: CRLF line endings forbidden")
    parse_strict_json_text(text, "certificate", require_object=True)
    expected = build_certificate()
    exp_bytes = canonical_json_bytes(expected)
    oracle.require_ok(
        hmac.compare_digest(raw, exp_bytes),
        "CERTIFICATE_BYTE_MISMATCH",
        "certificate bytes do not match canonical oracle output",
    )
    return {
        "valid": True,
        "payload_sha256": expected["payload_sha256"],
        "certificate_sha256": expected["certificate_sha256"],
    }


def _validate_cli_argv(argv: Any) -> list[str]:
    oracle.require_ok(type(argv) is list, "INVALID_ARGV", "argv must be exact list")
    for item in argv:
        oracle.require_ok(type(item) is str, "INVALID_ARGV", "argv entries must be exact str")
        oracle.require_ok("\x00" not in item, "NUL_BYTE_FORBIDDEN", "NUL byte forbidden in argv")
        try:
            item.encode("utf-8")
        except UnicodeEncodeError as exc:
            raise oracle.OddPerfectError("INVALID_UTF8", "lone UTF-16 surrogate in argv") from exc
    return argv


def main(argv: list[str] | None = None) -> int:
    try:
        args = _validate_cli_argv(list(sys.argv[1:]) if argv is None else argv)
        if args in ([], ["--standalone", "--json"]):
            cert = build_certificate()
            sys.stdout.buffer.write(canonical_json_bytes(cert))
            sys.stdout.buffer.flush()
            return 0
        if len(args) == 2 and args[0] == "--write":
            oracle.require_ok(len(args[1]) > 0, "INVALID_PATH", "--write path must be non-empty")
            cert = build_certificate()
            write_regular_bytes_safe(Path(args[1]), canonical_json_bytes(cert), "certificate")
            return 0
        if len(args) == 2 and args[0] == "--check":
            oracle.require_ok(len(args[1]) > 0, "INVALID_PATH", "--check path must be non-empty")
            res = verify_certificate_file(Path(args[1]))
            sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":")) + "\n")
            return 0
        raise oracle.OddPerfectError(
            "INVALID_CLI_ARGS",
            "usage: odd_perfect_cyclotomic_audit.py (--standalone --json | --write <path> | --check <path>)",
        )
    except oracle.OddPerfectError as exc:
        sys.stderr.write(f"[FAIL] {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
