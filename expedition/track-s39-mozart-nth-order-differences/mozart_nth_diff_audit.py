#!/usr/bin/env python3
"""Zone-B R2-grade hardened standalone CLI & certificate verifier for Track S39 (Portal 37).

100% pure Python 3 stdlib, zero IEEE-754 floats, zero bare asserts, zero scientific RNG.
Uniform Zone-B Gold Standard (R2-grade built in from R1):
  - Concrete pathlib.Path check + NUL-byte and lone UTF-16 surrogate path refusal
  - Deleted-CWD OSError wrapping -> CWD_UNAVAILABLE (rc=2)
  - Relative-path atomic dir_fd PWD walk + atomic per-component dir_fd openat
    (O_RDONLY | O_DIRECTORY | O_NOFOLLOW, ELOOP/ENOTDIR handling)
  - Leaf dir_fd O_RDONLY | O_NOFOLLOW | O_NONBLOCK + fstat S_ISREG + streaming
    64 KiB capped os.read (strict cap max_bytes <= 64 MiB)
  - Atomic write: type(payload) is bytes BEFORE dir/temp open -> dir_fd lstat
    (SYMLINK_FORBIDDEN, NOT_A_REGULAR_FILE, HARDLINK_FORBIDDEN on st_nlink > 1)
    -> thread-locked CSPRNG O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW|O_NONBLOCK (0o600)
    temp file in same dfd -> os.fsync(tmp_fd) -> pre-replace os.fstat(tmp_fd).st_nlink == 1
    -> atomic os.replace(tmp, leaf, src_dir_fd=dfd, dst_dir_fd=dfd) -> os.fsync(dfd)
  - Strict ASCII-only 0-9 integer (no -0, no leading zeros) and canonical exact
    rational parsers (zero .isdigit(), zero bare ValueError)
  - Strict canonical_json_bytes tree validation (int bit cap, depth cap, no floats/cycles)
  - Strict exact-str argv validation, space- & equals-syntax flag-like/empty CLI
    path refusal (--write --json, --write=--json, --check=--json -> rc=2, 0 files)
  - Strict 64-char lowercase ASCII hex check BEFORE hmac.compare_digest +
    self-consistent SHA-256 + schema-safe fail-closed exact-int secondary_audit_payload
    (even with full_replay=False) + default full pure-Q deterministic replay
"""
from __future__ import annotations

import errno
from fractions import Fraction
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import secrets
import stat
import sys
import threading
from typing import Any

_ROOT_DIR = str(Path(__file__).resolve().parent)
if _ROOT_DIR not in sys.path:
    sys.path.insert(0, _ROOT_DIR)

import mozart_nth_diff_oracle as oracle  # noqa: E402

MAX_JSON_BYTES = 1_048_576
MAX_ALLOWED_CAP_BYTES = 64 * 1024 * 1024
_READ_CHUNK_BYTES = 65_536
MAX_JSON_DEPTH = 64
MAX_JSON_INT_DIGITS = 1_235
_EXACT_PATH_TYPES = (Path, type(Path()))
_HEX_LOWER = frozenset("0123456789abcdef")
_ASCII_DIGITS = frozenset("0123456789")
_CERT_KEYS = frozenset({"schema_version", "track_id", "payload_sha256", "certificate_sha256", "payload"})
_PRISM_NAMES = frozenset({"Scale", "K.550", "K.331", "K.525", "K.545_Mel", "K.545_Alberti"})
_TEMP_NAME_LOCK = threading.Lock()
DEFAULT_CERT_NAME = "mozart_nth_diff_certificate.json"


def _require_utf8_no_surrogate(text: str, label: str) -> None:
    try:
        text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise oracle.MozartNthDiffError("INVALID_UTF8_SURROGATE", f"{label}: lone UTF-16 surrogate forbidden") from exc


def _require_concrete_path(path: Any, label: str) -> Path:
    oracle.require_ok(
        type(path) in _EXACT_PATH_TYPES,
        "INVALID_PATH_TYPE",
        f"{label}: concrete pathlib.Path required",
    )
    raw_s = str(path)
    oracle.require_ok("\x00" not in raw_s, "NUL_BYTE_FORBIDDEN", f"{label}: NUL byte forbidden")
    _require_utf8_no_surrogate(raw_s, label)
    return path


def _safe_cwd(label: str) -> Path:
    try:
        return Path.cwd()
    except OSError as exc:
        raise oracle.MozartNthDiffError("CWD_UNAVAILABLE", f"{label}: CWD unavailable ({exc})") from exc


def _check_pwd_no_symlinks(label: str) -> None:
    pwd = os.environ.get("PWD")
    if pwd and os.path.isabs(pwd):
        _require_utf8_no_surrogate(pwd, f"{label} PWD")
        pwd_path = Path(pwd)
        dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
        try:
            dfd = os.open("/", dir_flags)
        except OSError as exc:
            raise oracle.MozartNthDiffError("CWD_UNAVAILABLE", f"{label}: cannot open root for PWD ({exc})") from exc
        try:
            for part in pwd_path.parts[1:]:
                try:
                    next_fd = os.open(part, dir_flags, dir_fd=dfd)
                except OSError as exc:
                    if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                        raise oracle.MozartNthDiffError(
                            "SYMLINK_ANCESTOR_FORBIDDEN",
                            f"{label}: symlink PWD ancestor forbidden",
                        ) from exc
                    raise oracle.MozartNthDiffError(
                        "CWD_UNAVAILABLE",
                        f"{label}: PWD ancestor unavailable ({exc})",
                    ) from exc
                os.close(dfd)
                dfd = next_fd
        finally:
            os.close(dfd)


def _open_dir_chain(target: Path, label: str, *, create_parents: bool) -> tuple[int, str]:
    """Open ancestor directory chain atomically via dir_fd + O_DIRECTORY | O_NOFOLLOW."""
    if target.is_absolute():
        parts = target.parts[1:]
    else:
        cwd = _safe_cwd(label)
        _check_pwd_no_symlinks(label)
        parts = cwd.parts[1:] + target.parts
    oracle.require_ok(
        len(parts) >= 1 and parts[-1] not in ("", ".", ".."),
        "NOT_A_REGULAR_FILE",
        f"{label}: path does not name a regular file leaf",
    )
    parent_parts = parts[:-1]
    leaf = parts[-1]
    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    err_code = "FILE_WRITE_ERROR" if create_parents else "FILE_READ_ERROR"
    try:
        dfd = os.open("/", dir_flags)
    except OSError as exc:
        raise oracle.MozartNthDiffError(err_code, f"{label}: cannot open root ({exc})") from exc
    try:
        for part in parent_parts:
            if part == ".":
                continue
            try:
                next_fd = os.open(part, dir_flags, dir_fd=dfd)
            except OSError as exc:
                if create_parents and exc.errno == errno.ENOENT:
                    try:
                        os.mkdir(part, 0o755, dir_fd=dfd)
                    except FileExistsError:
                        pass
                    except OSError as mk_exc:
                        raise oracle.MozartNthDiffError("FILE_WRITE_ERROR", f"{label}: mkdir failed ({mk_exc})") from mk_exc
                    try:
                        next_fd = os.open(part, dir_flags, dir_fd=dfd)
                    except OSError as reopen_exc:
                        raise oracle.MozartNthDiffError(
                            "FILE_WRITE_ERROR", f"{label}: cannot open created dir ({reopen_exc})"
                        ) from reopen_exc
                elif exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    try:
                        is_lnk = stat.S_ISLNK(os.lstat(part, dir_fd=dfd).st_mode)
                    except OSError:
                        is_lnk = exc.errno == errno.ELOOP
                    if is_lnk:
                        raise oracle.MozartNthDiffError("SYMLINK_FORBIDDEN", f"{label}: symlink component forbidden") from exc
                    raise oracle.MozartNthDiffError(err_code, f"{label}: non-directory ancestor ({exc})") from exc
                else:
                    raise oracle.MozartNthDiffError(err_code, f"{label}: cannot open ancestor ({exc})") from exc
            os.close(dfd)
            dfd = next_fd
        return dfd, leaf
    except BaseException:
        os.close(dfd)
        raise


def read_regular_bytes_capped(path: Path, label: str, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read regular file bytes under strict cap using atomic dir_fd openat O_NOFOLLOW|O_NONBLOCK + fstat S_ISREG."""
    target = _require_concrete_path(path, label)
    oracle.require_exact_int(max_bytes, "max_bytes", lo=1, hi=MAX_ALLOWED_CAP_BYTES)
    dfd, leaf = _open_dir_chain(target, label, create_parents=False)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise oracle.MozartNthDiffError("SYMLINK_FORBIDDEN", f"{label}: symlink leaf forbidden") from exc
            raise oracle.MozartNthDiffError("FILE_READ_ERROR", f"{label}: cannot open ({exc})") from exc
    finally:
        os.close(dfd)
    chunks: list[bytes] = []
    total = 0
    try:
        st_f = os.fstat(fd)
        oracle.require_ok(stat.S_ISREG(st_f.st_mode), "NOT_A_REGULAR_FILE", f"{label}: not a regular file")
        while total <= max_bytes:
            chunk = os.read(fd, min(_READ_CHUNK_BYTES, max_bytes + 1 - total))
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
    except oracle.MozartNthDiffError:
        raise
    except OSError as exc:
        raise oracle.MozartNthDiffError("FILE_READ_ERROR", f"{label}: read failed ({exc})") from exc
    finally:
        os.close(fd)
    oracle.require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{label}: exceeds {max_bytes} bytes")
    return b"".join(chunks)


def write_regular_bytes_safe(path: Path, payload: bytes, label: str) -> None:
    """Write bytes atomically via dir_fd O_CREAT|O_EXCL|O_NOFOLLOW (0o600) + pre-replace nlink check + os.replace + dir fsync."""
    oracle.require_ok(type(payload) is bytes, "INVALID_PAYLOAD_BYTES", f"{label}: payload must be exact bytes")
    target = _require_concrete_path(path, label)
    dfd, leaf = _open_dir_chain(target, label, create_parents=True)
    tmp_name: str | None = None
    try:
        try:
            st_existing = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_existing = None
        except OSError as exc:
            raise oracle.MozartNthDiffError("FILE_WRITE_ERROR", f"{label}: stat failed ({exc})") from exc
        if st_existing is not None:
            oracle.require_ok(not stat.S_ISLNK(st_existing.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink leaf forbidden")
            oracle.require_ok(stat.S_ISREG(st_existing.st_mode), "NOT_A_REGULAR_FILE", f"{label}: non-regular target")
            oracle.require_ok(st_existing.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlinked target forbidden")
        pid = os.getpid()
        for _ in range(64):
            with _TEMP_NAME_LOCK:
                cand = f".s39.{pid}.{secrets.token_hex(8)}.tmp"
            try:
                fd = os.open(
                    cand,
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_NONBLOCK,
                    0o600,
                    dir_fd=dfd,
                )
                tmp_name = cand
                break
            except FileExistsError:
                continue
            except OSError as exc:
                raise oracle.MozartNthDiffError("FILE_WRITE_ERROR", f"{label}: create temp failed ({exc})") from exc
        else:
            raise oracle.MozartNthDiffError("FILE_WRITE_ERROR", f"{label}: exhausted temp file slots")
        try:
            view = memoryview(payload)
            written = 0
            while written < len(view):
                written += os.write(fd, view[written:])
            os.fsync(fd)
            st_tmp = os.fstat(fd)
            oracle.require_ok(st_tmp.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: temp file link count altered")
        except OSError as exc:
            raise oracle.MozartNthDiffError("FILE_WRITE_ERROR", f"{label}: write failed ({exc})") from exc
        finally:
            os.close(fd)
        try:
            os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
            tmp_name = None
            os.fsync(dfd)
        except OSError as exc:
            raise oracle.MozartNthDiffError("FILE_WRITE_ERROR", f"{label}: atomic replace failed ({exc})") from exc
    finally:
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def require_hex64_lower_ascii(val: Any, label: str) -> str:
    oracle.require_ok(
        type(val) is str and len(val) == 64,
        "INVALID_HEX64",
        f"{label}: expected 64-char lowercase ASCII hex",
    )
    for ch in val:
        oracle.require_ok(ch in _HEX_LOWER, "INVALID_HEX64", f"{label}: non-hex-lowercase character")
    return val


def _parse_bounded_int(token: str) -> int:
    """Strict ASCII-only 0-9 signed integer parser (zero .isdigit(), zero -0/leading zeros)."""
    oracle.require_ok(type(token) is str, "INVALID_JSON_INT", "JSON int token must be exact str")
    oracle.require_ok(token != "-0", "INVALID_JSON_INT", "negative zero forbidden")
    digits = token[1:] if token.startswith("-") else token
    oracle.require_ok(len(digits) >= 1, "INVALID_JSON_INT", "JSON int token has no digits")
    oracle.require_ok(len(digits) <= MAX_JSON_INT_DIGITS, "INT_DIGIT_LIMIT", "JSON int exceeds digit cap")
    oracle.require_ok(digits == "0" or not digits.startswith("0"), "INVALID_JSON_INT", "leading zero forbidden")
    for ch in digits:
        oracle.require_ok(ch in _ASCII_DIGITS, "INVALID_JSON_INT", "JSON int token must contain ASCII digits 0-9 only")
    return int(token)


def parse_exact_rational(token: Any, label: str = "rational") -> Fraction:
    """Strict ASCII-only canonical exact rational parser for 'n' or reduced 'n/d' (d >= 2)."""
    oracle.require_ok(type(token) is str, "INVALID_RATIONAL", f"{label}: rational token must be exact str")
    parts = token.split("/")
    oracle.require_ok(len(parts) in (1, 2), "INVALID_RATIONAL", f"{label}: expected 'n' or 'n/d'")
    num_s = parts[0]
    oracle.require_ok(num_s != "-0", "INVALID_RATIONAL", f"{label}: negative zero forbidden")
    num_digits = num_s[1:] if num_s.startswith("-") else num_s
    oracle.require_ok(len(num_digits) >= 1, "INVALID_RATIONAL", f"{label}: empty numerator")
    oracle.require_ok(len(num_digits) <= MAX_JSON_INT_DIGITS, "INVALID_RATIONAL", f"{label}: numerator too long")
    oracle.require_ok(num_digits == "0" or not num_digits.startswith("0"), "INVALID_RATIONAL", f"{label}: leading zero")
    for ch in num_digits:
        oracle.require_ok(ch in _ASCII_DIGITS, "INVALID_RATIONAL", f"{label}: non-ASCII digit in numerator")
    num = int(num_s)
    if len(parts) == 1:
        return Fraction(num, 1)
    den_s = parts[1]
    oracle.require_ok(len(den_s) >= 1, "INVALID_RATIONAL", f"{label}: empty denominator")
    oracle.require_ok(len(den_s) <= MAX_JSON_INT_DIGITS, "INVALID_RATIONAL", f"{label}: denominator too long")
    oracle.require_ok(not den_s.startswith("0"), "INVALID_RATIONAL", f"{label}: leading zero in denominator")
    for ch in den_s:
        oracle.require_ok(ch in _ASCII_DIGITS, "INVALID_RATIONAL", f"{label}: non-ASCII digit in denominator")
    den = int(den_s)
    oracle.require_ok(den >= 2, "INVALID_RATIONAL", f"{label}: denominator must be >= 2")
    oracle.require_ok(math.gcd(num, den) == 1, "INVALID_RATIONAL", f"{label}: non-reduced rational forbidden")
    return Fraction(num, den)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        oracle.require_ok(k not in out, "DUPLICATE_JSON_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(token: str) -> Any:
    raise oracle.MozartNthDiffError("NONFINITE_JSON", f"non-finite JSON constant {token!r}")


def _reject_float(token: str) -> Any:
    raise oracle.MozartNthDiffError("FLOAT_FORBIDDEN", f"JSON float token forbidden: {token!r}")


def _validate_json_tree(root: Any, label: str) -> None:
    stack: list[tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        oracle.require_ok(depth <= MAX_JSON_DEPTH, "MAX_DEPTH_EXCEEDED", f"{label}: depth > {MAX_JSON_DEPTH}")
        t = type(node)
        if t is str:
            oracle.require_ok("\x00" not in node, "NUL_BYTE_FORBIDDEN", f"{label}: NUL byte in string")
            _require_utf8_no_surrogate(node, label)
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
                node.bit_length() <= oracle.MAX_JSON_INT_BITS,
                "INT_BIT_LIMIT",
                f"{label}: integer exceeds {oracle.MAX_JSON_INT_BITS} bits",
            )
        elif t is bool or node is None:
            pass
        else:
            raise oracle.MozartNthDiffError("INVALID_JSON_VALUE", f"{label}: unsupported type {t.__name__}")


def parse_strict_json_text(text: str, label: str, *, require_object: bool = True) -> Any:
    oracle.require_ok(type(text) is str, "INVALID_JSON_TEXT", f"{label}: text must be exact str")
    oracle.require_exact_bool(require_object, "require_object")
    oracle.require_ok(not text.startswith("\ufeff"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    oracle.require_ok("\x00" not in text, "NUL_BYTE_FORBIDDEN", f"{label}: NUL byte forbidden")
    _require_utf8_no_surrogate(text, label)
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_int=_parse_bounded_int,
            parse_constant=_reject_nonfinite,
            parse_float=_reject_float,
        )
    except oracle.MozartNthDiffError:
        raise
    except (ValueError, RecursionError) as exc:
        raise oracle.MozartNthDiffError("INVALID_JSON", f"{label}: {exc}") from exc
    if require_object:
        oracle.require_ok(type(parsed) is dict, "JSON_ROOT_NOT_OBJECT", f"{label}: JSON root must be dict")
    _validate_json_tree(parsed, label)
    return parsed


def canonical_json_bytes(obj: Any) -> bytes:
    _validate_json_tree(obj, "canonical_json")
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def build_certificate() -> dict[str, Any]:
    payload = oracle.compute_s39_payload()
    payload_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    envelope = {
        "schema_version": oracle.SCHEMA_VERSION,
        "track_id": oracle.TRACK_ID,
        "payload_sha256": payload_sha,
        "payload": payload,
    }
    cert_sha = hashlib.sha256(canonical_json_bytes(envelope)).hexdigest()
    return {
        "schema_version": oracle.SCHEMA_VERSION,
        "track_id": oracle.TRACK_ID,
        "payload_sha256": payload_sha,
        "certificate_sha256": cert_sha,
        "payload": payload,
    }


def _req_dict(obj: Any, label: str) -> dict[str, Any]:
    oracle.require_ok(type(obj) is dict, "SECONDARY_AUDIT_SCHEMA_ERROR", f"{label}: expected exact dict")
    return obj


def _req_list(obj: Any, label: str) -> list[Any]:
    oracle.require_ok(type(obj) is list, "SECONDARY_AUDIT_SCHEMA_ERROR", f"{label}: expected exact list")
    return obj


def _req_key(d: dict[str, Any], key: str, label: str) -> Any:
    oracle.require_ok(key in d, "SECONDARY_AUDIT_SCHEMA_ERROR", f"{label}: missing key {key!r}")
    return d[key]


def _req_int(val: Any, label: str) -> int:
    return oracle.require_exact_int(val, label)


def _req_int_fields(d: dict[str, Any], keys: tuple[str, ...], label: str) -> None:
    for k in keys:
        _req_int(_req_key(d, k, label), f"{label}.{k}")


def _req_int_list(obj: Any, label: str) -> list[int]:
    items = _req_list(obj, label)
    return [_req_int(v, f"{label}[{i}]") for i, v in enumerate(items)]


def secondary_audit_payload(payload: Any) -> dict[str, Any]:
    """Schema-safe fail-closed exact-int secondary algebraic cross-check on ANY crafted payload."""
    pl = _req_dict(payload, "payload")
    p1 = _req_dict(_req_key(pl, "pillar1_frobenius_z12", "payload"), "p1")
    p2 = _req_dict(_req_key(pl, "pillar2_spectral_prism", "payload"), "p2")
    p3 = _req_dict(_req_key(pl, "pillar3_ducci_nilpotence", "payload"), "p3")
    p4 = _req_dict(_req_key(pl, "pillar4_combinatorial_invariance_cs13", "payload"), "p4")

    # Pillar 1 exact-int & algebraic checks
    fp_checks = _req_list(_req_key(p1, "frobenius_prime_checks", "p1"), "p1.frobenius_prime_checks")
    fpp_checks = _req_list(_req_key(p1, "frobenius_prime_power_checks", "p1"), "p1.frobenius_prime_power_checks")
    frob_all_true = True
    for blk_key, blk_list in (("frobenius_prime_checks", fp_checks), ("frobenius_prime_power_checks", fpp_checks)):
        for idx, item in enumerate(blk_list):
            it = _req_dict(item, f"p1.{blk_key}[{idx}]")
            _req_int_fields(it, ("prime_p", "exponent_r", "order_q"), f"p1.{blk_key}[{idx}]")
            if _req_key(it, "verified", f"p1.{blk_key}[{idx}]") is not True:
                frob_all_true = False
    k550 = _req_dict(_req_key(p1, "k550_period3_annihilation", "p1"), "p1.k550")
    _req_int_list(_req_key(k550, "opening_midi", "p1.k550"), "p1.k550.opening_midi")
    k550_d2 = _req_int_list(_req_key(k550, "delta2_mod3", "p1.k550"), "p1.k550.delta2_mod3")
    _req_int_list(_req_key(k550, "delta3_raw", "p1.k550"), "p1.k550.delta3_raw")
    k550_d3 = _req_int_list(_req_key(k550, "delta3_mod3", "p1.k550"), "p1.k550.delta3_mod3")
    _req_int_list(_req_key(k550, "s3_minus_I_mod3", "p1.k550"), "p1.k550.s3_minus_I_mod3")
    k550_leap = _req_int(_req_key(k550, "leap_semitones", "p1.k550"), "p1.k550.leap_semitones")

    k545 = _req_dict(_req_key(p1, "k545_alberti_period4_annihilation", "p1"), "p1.k545")
    _req_int_list(_req_key(k545, "alberti_midi", "p1.k545"), "p1.k545.alberti_midi")
    k545_d4 = _req_int_list(_req_key(k545, "delta4_mod2", "p1.k545"), "p1.k545.delta4_mod2")
    k545_s4 = _req_int_list(_req_key(k545, "s4_minus_I_exact_Z", "p1.k545"), "p1.k545.s4_minus_I_exact_Z")
    k545_energies = _req_int_list(_req_key(k545, "integer_energies_E1_to_E5", "p1.k545"), "p1.k545.energies")

    crt = _req_dict(_req_key(p1, "crt_z12_decomposition", "p1"), "p1.crt")
    crt_table = [
        _req_int_list(row, f"p1.crt.table[{idx}]")
        for idx, row in enumerate(_req_list(_req_key(crt, "bijection_table_x_r3_r4", "p1.crt"), "p1.crt.table"))
    ]
    crt_aug = [
        _req_int_list(tri, f"p1.crt.aug[{idx}]")
        for idx, tri in enumerate(_req_list(_req_key(crt, "augmented_triads_by_r4", "p1.crt"), "p1.crt.aug"))
    ]
    crt_dim = [
        _req_int_list(ch, f"p1.crt.dim[{idx}]")
        for idx, ch in enumerate(_req_list(_req_key(crt, "diminished_7ths_by_r3", "p1.crt"), "p1.crt.dim"))
    ]
    crt_rows_ok = all(
        len(r) == 3
        for r in crt_table
    )
    if crt_rows_ok:
        crt_rows_ok = all(
            (r[0] % 3, r[0] % 4, (4 * r[1] + 9 * r[2]) % 12) == (r[1], r[2], r[0])
            for r in crt_table
        )

    # Pillar 2 exact-int & algebraic checks
    wn_vars = _req_int_list(_req_key(p2, "white_noise_variances_n1_to_n5", "p2"), "p2.wn_vars")
    _req_int_fields(p2, ("unity_cutoff_lambda", "nyquist_ceiling"), "p2")
    sin_rows = _req_list(_req_key(p2, "sinusoidal_gain_table", "p2"), "p2.sin")
    sin_gains: list[int] = []
    sin_energy_ok = True
    for idx, row in enumerate(sin_rows):
        rd = _req_dict(row, f"p2.sin[{idx}]")
        parse_exact_rational(_req_key(rd, "cos_omega_q", f"p2.sin[{idx}]"), f"p2.sin[{idx}].cos")
        _req_int_fields(rd, ("gain_exact", "eigenwave_energy", "eigenwave_diff_energy"), f"p2.sin[{idx}]")
        sin_gains.append(rd["gain_exact"])
        if rd["eigenwave_energy"] <= 0:
            sin_energy_ok = False
        elif rd["eigenwave_diff_energy"] != rd["gain_exact"] * rd["eigenwave_energy"]:
            sin_energy_ok = False
    prism_rows = _req_list(_req_key(p2, "mozart_corpus_prism", "p2"), "p2.prism")
    r2_vals: dict[str, Fraction] = {}
    prism_ratios_ok = True
    for idx, row in enumerate(prism_rows):
        rd = _req_dict(row, f"p2.prism[{idx}]")
        _req_int(_req_key(rd, "length", f"p2.prism[{idx}]"), f"p2.prism[{idx}].length")
        energies = _req_int_list(_req_key(rd, "energies_E1_to_E5", f"p2.prism[{idx}]"), f"p2.prism[{idx}].E")
        oracle.require_ok(len(energies) == 5, "SECONDARY_AUDIT_SCHEMA_ERROR", f"p2.prism[{idx}].E: expected 5 energies")
        r_list = _req_list(_req_key(rd, "ratios_R2_to_R5_q", f"p2.prism[{idx}]"), f"p2.prism[{idx}].R")
        oracle.require_ok(len(r_list) == 4, "SECONDARY_AUDIT_SCHEMA_ERROR", f"p2.prism[{idx}].R: expected 4 ratios")
        r_parsed = [parse_exact_rational(r, f"p2.prism[{idx}].R[{j}]") for j, r in enumerate(r_list)]
        for j in range(4):
            if energies[j] <= 0:
                prism_ratios_ok = False
            elif Fraction(energies[j + 1], energies[j]) != r_parsed[j]:
                prism_ratios_ok = False
        nm = _req_key(rd, "name", f"p2.prism[{idx}]")
        oracle.require_ok(type(nm) is str, "SECONDARY_AUDIT_SCHEMA_ERROR", f"p2.prism[{idx}].name: expected str")
        r2_vals[nm] = r_parsed[0]

    # Pillar 3 exact-int & algebraic checks
    moz_ducci = _req_list(_req_key(p3, "mozart_ducci_orbits", "p3"), "p3.mozart")
    for idx, row in enumerate(moz_ducci):
        rd = _req_dict(row, f"p3.mozart[{idx}]")
        _req_int_fields(rd, ("length", "steps_to_zero", "cycle_entry_step", "cycle_period"), f"p3.mozart[{idx}]")
        _req_int_list(_req_key(rd, "input_midi", f"p3.mozart[{idx}]"), f"p3.mozart[{idx}].in")
        _req_int_list(_req_key(rd, "terminal_state", f"p3.mozart[{idx}]"), f"p3.mozart[{idx}].term")
    f2_rows = _req_list(_req_key(p3, "f2_impulse_characterization_L2_to_L12", "p3"), "p3.f2")
    for idx, row in enumerate(f2_rows):
        rd = _req_dict(row, f"p3.f2[{idx}]")
        _req_int_fields(rd, ("L", "steps_to_zero", "cycle_entry_step", "cycle_period"), f"p3.f2[{idx}]")

    # Pillar 4 exact-int & algebraic checks
    s5 = _req_dict(_req_key(p4, "k551_s5_quintuple_counterpoint", "p4"), "p4.s5")
    _req_int_list(_req_key(s5, "cantus_firmus_v0_pc", "p4.s5"), "p4.s5.cf")
    s5_val = _req_dict(_req_key(s5, "valid_model", "p4.s5"), "p4.s5.valid")
    s5_p5 = _req_dict(_req_key(s5, "parallel_5th_counter_model", "p4.s5"), "p4.s5.p5")
    s5_p8 = _req_dict(_req_key(s5, "parallel_8ve_counter_model", "p4.s5"), "p4.s5.p8")
    for m_lbl, md in (("s5.valid", s5_val), ("s5.p5", s5_p5), ("s5.p8", s5_p8)):
        _req_int_fields(md, ("total_permutations", "clean_permutations", "violating_permutations"), m_lbl)
        fv = _req_key(md, "first_violation", m_lbl)
        if fv is not None:
            fvd = _req_dict(fv, f"{m_lbl}.fv")
            _req_int_list(_req_key(fvd, "perm", f"{m_lbl}.fv"), f"{m_lbl}.fv.perm")
            _req_int_fields(fvd, ("upper_voice", "lower_voice", "step_t", "interval_mod12"), f"{m_lbl}.fv")

    k516f = _req_dict(_req_key(p4, "k516f_dice_game_invariance", "p4"), "p4.k516f")
    _req_int_fields(
        k516f,
        (
            "minuets_fixed_bar8",
            "minuets_two_bar8_endings",
            "seam_compatibility_11x11_sum",
            "matrix_product_14bar_paths",
            "broken_chromatic_seam_sum",
        ),
        "p4.k516f",
    )

    putz = _req_dict(_req_key(p4, "putz_1995_cs13_anti_numerology", "p4"), "p4.putz")
    _req_int_fields(
        putz,
        ("sonatas_checked", "nonzero_exact_defect_count", "negative_defect_count", "positive_defect_count", "fail_2pct_ab_count"),
        "p4.putz",
    )
    comp_fac = parse_exact_rational(_req_key(putz, "range_compression_factor_q", "p4.putz"), "p4.putz.comp")
    putz_splits = _req_list(_req_key(putz, "sonata_splits", "p4.putz"), "p4.putz.splits")
    putz_rows_ok = True
    for idx, row in enumerate(putz_splits):
        rd = _req_dict(row, f"p4.putz.splits[{idx}]")
        _req_int_fields(
            rd,
            ("a_exposition_bars", "b_dev_recap_bars", "total_bars", "exact_golden_defect_Z"),
            f"p4.putz.splits[{idx}]",
        )
        ab_q = parse_exact_rational(_req_key(rd, "a_over_b_q", f"p4.putz.splits[{idx}]"), f"p4.putz.splits[{idx}].ab")
        if rd["b_dev_recap_bars"] <= 0:
            putz_rows_ok = False
        elif rd["a_exposition_bars"] + rd["b_dev_recap_bars"] != rd["total_bars"]:
            putz_rows_ok = False
        elif Fraction(rd["a_exposition_bars"], rd["b_dev_recap_bars"]) != ab_q:
            putz_rows_ok = False

    oracle.require_ok(set(r2_vals.keys()) == _PRISM_NAMES, "SECONDARY_AUDIT_SCHEMA_ERROR", "p2.prism: missing or unexpected names")
    prism_order_ok = (
        r2_vals["Scale"]
        < 1
        < r2_vals["K.550"]
        < 2
        < r2_vals["K.331"]
        < r2_vals["K.545_Mel"]
        < r2_vals["K.525"]
        < r2_vals["K.545_Alberti"]
        < 4
    )
    ok_all = all(
        (
            _req_key(pl, "all_pillars_verified", "payload") is True,
            _req_key(p1, "all_verified", "p1") is True,
            _req_key(p2, "all_verified", "p2") is True,
            _req_key(p3, "all_verified", "p3") is True,
            _req_key(p4, "all_verified", "p4") is True,
            len(fp_checks) == 4,
            len(fpp_checks) == 3,
            frob_all_true,
            k550_d2 == [1, 1, 1, 1, 1, 1, 1, 2],
            k550_d3 == [0, 0, 0, 0, 0, 0, 1],
            k550_leap == 8,
            k545_d4 == [0] * 12,
            k545_s4 == [0] * 12,
            k545_energies == [415, 1432, 5248, 19584, 72384],
            len(crt_table) == 12,
            crt_rows_ok,
            len(crt_aug) == 4,
            len(crt_dim) == 3,
            wn_vars == [2, 6, 20, 70, 252],
            p2["unity_cutoff_lambda"] == 6,
            p2["nyquist_ceiling"] == 4,
            len(sin_rows) == 5,
            sin_gains == [0, 1, 2, 3, 4],
            sin_energy_ok,
            len(prism_rows) == 6,
            prism_ratios_ok,
            prism_order_ok,
            len(moz_ducci) == 6,
            len(f2_rows) == 11,
            _req_key(p3, "nilpotent_iff_power_of_2_L2_to_L12", "p3") is True,
            s5_val["total_permutations"] == 120,
            s5_val["clean_permutations"] == 120,
            s5_val["violating_permutations"] == 0,
            s5_p5["total_permutations"] == 120,
            s5_p5["clean_permutations"] == 60,
            s5_p5["violating_permutations"] == 60,
            s5_p8["total_permutations"] == 120,
            s5_p8["clean_permutations"] == 0,
            s5_p8["violating_permutations"] == 120,
            k516f["minuets_fixed_bar8"] == 11**14,
            k516f["minuets_two_bar8_endings"] == 2 * (11**14),
            k516f["seam_compatibility_11x11_sum"] == 121,
            k516f["matrix_product_14bar_paths"] == 11**14,
            k516f["broken_chromatic_seam_sum"] == 110,
            putz["sonatas_checked"] == 15,
            len(putz_splits) == 15,
            putz_rows_ok,
            putz["nonzero_exact_defect_count"] == 15,
            putz["negative_defect_count"] == 8,
            putz["positive_defect_count"] == 7,
            putz["fail_2pct_ab_count"] == 9,
            comp_fac == Fraction(400, 143),
        )
    )
    oracle.require_ok(ok_all, "SECONDARY_AUDIT_FAILED", "secondary algebraic cross-check failed")
    return {"secondary_audit_passed": True}


def verify_certificate_dict(
    cert: Any,
    *,
    expected: dict[str, Any] | None = None,
    full_replay: bool = True,
) -> dict[str, Any]:
    """Fail-closed in-memory certificate verifier (schema + self-consistent SHA-256 + secondary audit + optional full pure-Q replay)."""
    oracle.require_exact_bool(full_replay, "full_replay")
    oracle.require_ok(type(cert) is dict, "INVALID_CERT_TYPE", "certificate must be exact dict")
    oracle.require_ok(set(cert.keys()) == _CERT_KEYS, "INVALID_CERT_KEYS", "unexpected or missing cert keys")
    _validate_json_tree(cert, "cert")
    oracle.require_ok(cert["schema_version"] == oracle.SCHEMA_VERSION, "INVALID_SCHEMA_VERSION", "schema_version mismatch")
    oracle.require_ok(cert["track_id"] == oracle.TRACK_ID, "INVALID_TRACK_ID", "track_id mismatch")
    got_psha = require_hex64_lower_ascii(cert["payload_sha256"], "payload_sha256")
    got_csha = require_hex64_lower_ascii(cert["certificate_sha256"], "certificate_sha256")
    calc_psha = hashlib.sha256(canonical_json_bytes(cert["payload"])).hexdigest()
    oracle.require_ok(
        hmac.compare_digest(got_psha, calc_psha),
        "PAYLOAD_SHA_MISMATCH",
        "payload_sha256 does not match payload",
    )
    envelope = {
        "schema_version": cert["schema_version"],
        "track_id": cert["track_id"],
        "payload_sha256": got_psha,
        "payload": cert["payload"],
    }
    calc_csha = hashlib.sha256(canonical_json_bytes(envelope)).hexdigest()
    oracle.require_ok(
        hmac.compare_digest(got_csha, calc_csha),
        "CERTIFICATE_SHA_MISMATCH",
        "certificate_sha256 does not match envelope",
    )
    secondary_audit_payload(cert["payload"])
    if full_replay:
        exp = build_certificate() if expected is None else expected
        oracle.require_ok(
            hmac.compare_digest(canonical_json_bytes(cert), canonical_json_bytes(exp)),
            "CERTIFICATE_MISMATCH",
            "certificate does not match freshly computed exact oracle output",
        )
    return {
        "valid": True,
        "payload_sha256": got_psha,
        "certificate_sha256": got_csha,
    }


def verify_certificate_file(cert_path: Path) -> dict[str, Any]:
    """Fail-closed file certificate verifier (atomic dir_fd read + LF-only canonical bytes + replay)."""
    raw = read_regular_bytes_capped(cert_path, "certificate")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise oracle.MozartNthDiffError("INVALID_UTF8", f"certificate: invalid UTF-8 ({exc})") from exc
    oracle.require_ok("\r" not in text, "CRLF_FORBIDDEN", "certificate: CRLF line endings forbidden")
    parsed = parse_strict_json_text(text, "certificate", require_object=True)
    expected = build_certificate()
    res = verify_certificate_dict(parsed, expected=expected)
    oracle.require_ok(
        hmac.compare_digest(raw, canonical_json_bytes(expected)),
        "CERTIFICATE_BYTE_MISMATCH",
        "certificate bytes are non-canonical",
    )
    return res


def _validate_cli_argv(argv: Any) -> list[str]:
    oracle.require_ok(type(argv) is list, "INVALID_ARGV", "argv must be exact list")
    for item in argv:
        oracle.require_ok(type(item) is str, "INVALID_ARGV", "argv entries must be exact str")
        oracle.require_ok("\x00" not in item, "NUL_BYTE_FORBIDDEN", "NUL byte forbidden in argv")
        _require_utf8_no_surrogate(item, "argv")
    return argv


def _validate_cli_path_arg(arg: str, flag: str) -> Path:
    oracle.require_ok(
        len(arg) > 0 and not arg.startswith("-"),
        "INVALID_PATH_ARG",
        f"{flag}: path argument must be non-empty and must not start with '-'",
    )
    return Path(arg)


def main(argv: list[str] | None = None) -> int:
    try:
        args = _validate_cli_argv(list(sys.argv[1:]) if argv is None else argv)
        if args in ([], ["--standalone", "--json"]):
            cert = build_certificate()
            sys.stdout.write(canonical_json_bytes(cert).decode("ascii"))
            return 0
        if len(args) == 2 and args[0] == "--write":
            out_path = _validate_cli_path_arg(args[1], "--write")
            cert = build_certificate()
            raw = canonical_json_bytes(cert)
            write_regular_bytes_safe(out_path, raw, "--write")
            summary = {
                "written": True,
                "file_sha256": hashlib.sha256(raw).hexdigest(),
                "payload_sha256": cert["payload_sha256"],
                "certificate_sha256": cert["certificate_sha256"],
            }
            sys.stdout.write(canonical_json_bytes(summary).decode("ascii"))
            return 0
        if len(args) == 2 and args[0] == "--check":
            cert_path = _validate_cli_path_arg(args[1], "--check")
            res = verify_certificate_file(cert_path)
            sys.stdout.write(canonical_json_bytes(res).decode("ascii"))
            return 0
        raise oracle.MozartNthDiffError(
            "INVALID_CLI_ARGS",
            "usage: mozart_nth_diff_audit.py [--standalone --json | --write <path> | --check <path>]",
        )
    except oracle.MozartNthDiffError as exc:
        err_obj = {"valid": False, "error_code": exc.code, "detail": exc.detail}
        sys.stderr.write(canonical_json_bytes(err_obj).decode("ascii"))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
