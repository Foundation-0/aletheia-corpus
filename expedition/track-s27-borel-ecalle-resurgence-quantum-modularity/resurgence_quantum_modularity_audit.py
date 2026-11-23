#!/usr/bin/env python3
"""R2-grade Zone-B hardened standalone CLI & certificate verifier for Track S27.

100% pure Python 3 stdlib, zero IEEE-754 floats, zero bare asserts, zero
mathematical RNG (CSPRNG secrets.token_hex used exclusively for temp filenames).
Uniform R2-Grade Zone-B Gold Standard built in from R1:
  - Concrete pathlib.Path check + NUL-byte and lone UTF-16 surrogate path refusal
  - Deleted-CWD OSError wrapping -> CWD_UNAVAILABLE (rc=2)
  - Atomic dir_fd PWD symlink ancestor verification (O_DIRECTORY | O_NOFOLLOW)
  - Atomic per-component dir_fd openat (O_RDONLY | O_DIRECTORY | O_NOFOLLOW, ELOOP & ENOTDIR)
  - Leaf dir_fd O_RDONLY | O_NOFOLLOW | O_NONBLOCK + fstat S_ISREG + 64 KiB streaming
    reads under strict cap (1 <= max_bytes <= 64 MiB)
  - Thread-safe durable atomic writer: type(payload) is bytes before dir_fd open,
    target lstat (SYMLINK_FORBIDDEN, NOT_A_REGULAR_FILE, st_nlink <= 1 HARDLINK_FORBIDDEN),
    threading.Lock + counter + secrets.token_hex(8) + EEXIST retry, 0o600 temp mode,
    os.fsync(fd), pre-replace fstat(fd).st_nlink == 1, atomic os.replace(..., dir_fd),
    and os.fsync(dfd)
  - Strict RFC 8259 ASCII-only JSON int parser (rejects Unicode digits, leading zeros, -0)
    + canonical_json_bytes full tree & bit-cap validation
  - Strict 64-char lowercase ASCII hex check BEFORE hmac.compare_digest + schema-safe
    exact-int secondary_audit_payload (S19c 59/59 across CLI, full_replay=True, full_replay=False)
"""
from __future__ import annotations

import errno
import hashlib
import hmac
import json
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

import resurgence_quantum_modularity_oracle as oracle  # noqa: E402

MAX_JSON_BYTES = 1_048_576
MAX_READ_CAP_BYTES = 64 * 1024 * 1024
READ_CHUNK_BYTES = 65_536
MAX_JSON_DEPTH = 64
MAX_JSON_INT_DIGITS = 1_001
_EXACT_PATH_TYPES = (Path, type(Path()))
_HEX_LOWER = frozenset("0123456789abcdef")
_ASCII_DIGITS = frozenset("0123456789")
_CERT_KEYS = frozenset({"schema_version", "track_id", "payload_sha256", "certificate_sha256", "payload"})
DEFAULT_CERT_NAME = "resurgence_quantum_modularity_certificate.json"

_TMP_LOCK = threading.Lock()
_TMP_SEQ = 0


def _next_tmp_tag() -> str:
    global _TMP_SEQ
    with _TMP_LOCK:
        _TMP_SEQ += 1
        seq = _TMP_SEQ
    return f"{os.getpid()}_{seq}_{secrets.token_hex(8)}"


def _require_utf8_no_surrogate(text: str, label: str) -> None:
    try:
        text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise oracle.ResurgenceError("INVALID_UTF8_SURROGATE", f"{label}: lone UTF-16 surrogate forbidden") from exc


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
        raise oracle.ResurgenceError("CWD_UNAVAILABLE", f"{label}: CWD unavailable ({exc})") from exc


def _check_pwd_no_symlinks(label: str) -> None:
    """Atomically verify PWD ancestor components contain no symlinks via dir_fd O_DIRECTORY|O_NOFOLLOW."""
    pwd = os.environ.get("PWD")
    if pwd and os.path.isabs(pwd):
        _require_utf8_no_surrogate(pwd, f"{label} PWD")
        pwd_parts = Path(pwd).parts[1:]
        dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
        try:
            dfd = os.open("/", dir_flags)
        except OSError as exc:
            raise oracle.ResurgenceError("FILE_READ_ERROR", f"{label}: cannot open root for PWD ({exc})") from exc
        try:
            for part in pwd_parts:
                if part == ".":
                    continue
                try:
                    nfd = os.open(part, dir_flags, dir_fd=dfd)
                except OSError as exc:
                    if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                        try:
                            is_lnk = stat.S_ISLNK(os.lstat(part, dir_fd=dfd).st_mode)
                        except OSError:
                            is_lnk = exc.errno == errno.ELOOP
                        if is_lnk:
                            raise oracle.ResurgenceError(
                                "SYMLINK_ANCESTOR_FORBIDDEN", f"{label}: symlink PWD ancestor forbidden"
                            ) from exc
                    break
                os.close(dfd)
                dfd = nfd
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
        raise oracle.ResurgenceError(err_code, f"{label}: cannot open root ({exc})") from exc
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
                        raise oracle.ResurgenceError("FILE_WRITE_ERROR", f"{label}: mkdir failed ({mk_exc})") from mk_exc
                    try:
                        next_fd = os.open(part, dir_flags, dir_fd=dfd)
                    except OSError as reopen_exc:
                        raise oracle.ResurgenceError(
                            "FILE_WRITE_ERROR", f"{label}: cannot open created dir ({reopen_exc})"
                        ) from reopen_exc
                elif exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    try:
                        is_lnk = stat.S_ISLNK(os.lstat(part, dir_fd=dfd).st_mode)
                    except OSError:
                        is_lnk = exc.errno == errno.ELOOP
                    if is_lnk:
                        raise oracle.ResurgenceError("SYMLINK_FORBIDDEN", f"{label}: symlink component forbidden") from exc
                    raise oracle.ResurgenceError(err_code, f"{label}: non-directory ancestor ({exc})") from exc
                else:
                    raise oracle.ResurgenceError(err_code, f"{label}: cannot open ancestor ({exc})") from exc
            os.close(dfd)
            dfd = next_fd
        return dfd, leaf
    except BaseException:
        os.close(dfd)
        raise


def read_regular_bytes_capped(path: Path, label: str, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Read regular file bytes under strict cap using atomic dir_fd openat + 64 KiB streaming reads."""
    target = _require_concrete_path(path, label)
    oracle.require_exact_int(max_bytes, "max_bytes", lo=1, hi=MAX_READ_CAP_BYTES)
    dfd, leaf = _open_dir_chain(target, label, create_parents=False)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise oracle.ResurgenceError("SYMLINK_FORBIDDEN", f"{label}: symlink leaf forbidden") from exc
            raise oracle.ResurgenceError("FILE_READ_ERROR", f"{label}: cannot open ({exc})") from exc
    finally:
        os.close(dfd)
    chunks: list[bytes] = []
    total = 0
    try:
        st_f = os.fstat(fd)
        oracle.require_ok(stat.S_ISREG(st_f.st_mode), "NOT_A_REGULAR_FILE", f"{label}: not a regular file")
        while total <= max_bytes:
            chunk = os.read(fd, min(READ_CHUNK_BYTES, max_bytes + 1 - total))
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
    except oracle.ResurgenceError:
        raise
    except OSError as exc:
        raise oracle.ResurgenceError("FILE_READ_ERROR", f"{label}: read failed ({exc})") from exc
    finally:
        os.close(fd)
    oracle.require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{label}: exceeds {max_bytes} bytes")
    return b"".join(chunks)


def write_regular_bytes_safe(path: Path, payload: bytes, label: str) -> None:
    """Thread-safe durable atomic write via 0o600 O_EXCL temp + fsync + pre-replace st_nlink==1 + os.replace + dir fsync."""
    target = _require_concrete_path(path, label)
    oracle.require_ok(type(payload) is bytes, "INVALID_PAYLOAD_TYPE", f"{label}: payload must be exact bytes")
    dfd, leaf = _open_dir_chain(target, label, create_parents=True)
    tmp_name: str | None = None
    try:
        try:
            st_existing = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_existing = None
        except OSError as exc:
            raise oracle.ResurgenceError("FILE_WRITE_ERROR", f"{label}: stat failed ({exc})") from exc
        if st_existing is not None:
            oracle.require_ok(not stat.S_ISLNK(st_existing.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink leaf forbidden")
            oracle.require_ok(stat.S_ISREG(st_existing.st_mode), "NOT_A_REGULAR_FILE", f"{label}: non-regular target")
            oracle.require_ok(st_existing.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlinked target forbidden")
        for _ in range(32):
            cand = f".{leaf}.s27_tmp_{_next_tmp_tag()}"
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
                raise oracle.ResurgenceError("FILE_WRITE_ERROR", f"{label}: create temp failed ({exc})") from exc
        else:
            raise oracle.ResurgenceError("FILE_WRITE_ERROR", f"{label}: exhausted temp file slots")
        try:
            view = memoryview(payload)
            written = 0
            while written < len(view):
                written += os.write(fd, view[written:])
            os.fsync(fd)
            st_tmp = os.fstat(fd)
            oracle.require_ok(st_tmp.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: temp file hardlinked before replace")
        except oracle.ResurgenceError:
            raise
        except OSError as exc:
            raise oracle.ResurgenceError("FILE_WRITE_ERROR", f"{label}: write/fsync failed ({exc})") from exc
        finally:
            os.close(fd)
        try:
            os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
            tmp_name = None
            os.fsync(dfd)
        except OSError as exc:
            raise oracle.ResurgenceError("FILE_WRITE_ERROR", f"{label}: atomic replace failed ({exc})") from exc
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


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        oracle.require_ok(k not in out, "DUPLICATE_JSON_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def _parse_bounded_int(token: str) -> int:
    oracle.require_ok(type(token) is str, "INVALID_JSON_INT", "JSON int token must be exact str")
    neg = token.startswith("-")
    digits = token[1:] if neg else token
    oracle.require_ok(
        len(digits) >= 1 and all(ch in _ASCII_DIGITS for ch in digits),
        "INVALID_JSON_INT",
        "JSON int token must contain ASCII digits only",
    )
    oracle.require_ok(not (len(digits) > 1 and digits[0] == "0"), "INVALID_JSON_INT", "leading zero forbidden")
    oracle.require_ok(not (neg and digits == "0"), "INVALID_JSON_INT", "negative zero forbidden")
    oracle.require_ok(len(digits) <= MAX_JSON_INT_DIGITS, "INT_DIGIT_LIMIT", "JSON int exceeds digit cap")
    val = int(token)
    oracle.require_ok(val.bit_length() <= oracle.MAX_INT_BITS, "INT_BIT_LIMIT", "JSON int exceeds bit cap")
    return val


def _reject_nonfinite(token: str) -> Any:
    raise oracle.ResurgenceError("NONFINITE_JSON", f"non-finite JSON constant {token!r}")


def _reject_float(token: str) -> Any:
    raise oracle.ResurgenceError("FLOAT_FORBIDDEN", f"JSON float token forbidden: {token!r}")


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
                node.bit_length() <= oracle.MAX_INT_BITS,
                "INT_BIT_LIMIT",
                f"{label}: integer exceeds {oracle.MAX_INT_BITS} bits",
            )
        elif t is bool or node is None:
            pass
        else:
            raise oracle.ResurgenceError("INVALID_JSON_VALUE", f"{label}: unsupported type {t.__name__}")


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
    except oracle.ResurgenceError:
        raise
    except (ValueError, RecursionError) as exc:
        raise oracle.ResurgenceError("INVALID_JSON", f"{label}: {exc}") from exc
    if require_object:
        oracle.require_ok(type(parsed) is dict, "JSON_ROOT_NOT_OBJECT", f"{label}: JSON root must be dict")
    _validate_json_tree(parsed, label)
    return parsed


def canonical_json_bytes(obj: Any) -> bytes:
    _validate_json_tree(obj, "canonical_json")
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def build_certificate() -> dict[str, Any]:
    payload = oracle.compute_s27_payload()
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


def _req_dict(parent: Any, key: str) -> dict[str, Any]:
    oracle.require_ok(type(parent) is dict, "ALGEBRAIC_CROSSCHECK_FAILED", f"expected dict before {key!r}")
    val = parent.get(key)
    oracle.require_ok(type(val) is dict, "ALGEBRAIC_CROSSCHECK_FAILED", f"missing or non-dict section {key!r}")
    return val


def _is_exact_int_eq(val: Any, target: int) -> bool:
    return type(val) is int and val == target


def secondary_audit_payload(payload: Any) -> None:
    """Schema-safe fail-closed secondary algebraic cross-check (exact-int checked, bool-proof)."""
    p1 = _req_dict(payload, "pillar1_borel_euler")
    p2 = _req_dict(payload, "pillar2_alien_bridge_stokes")
    p3 = _req_dict(payload, "pillar3_bernoulli_stirling_eisenstein")
    p4 = _req_dict(payload, "pillar4_zagier_quantum_modularity")
    p1_tr = _req_dict(p1, "superasymptotic_truncation_z_1_10")
    p2_ric = _req_dict(p2, "riccati_c_half")
    p3_b = _req_dict(p3, "bernoulli_even_B2_to_B24")
    p3_e = _req_dict(p3, "eisenstein_bridge_s22a")
    p4_r = _req_dict(p4, "kontsevich_roots_of_unity")
    p4_t = _req_dict(p4, "trefoil_habiro_s23b_bridge")

    fish = p4.get("fishburn_A022493_0_to_10")
    zag_c = p4.get("zagier_strange_identity_C0_to_C9")
    f_i = p4_r.get("F_i_in_Z_i")
    f_w = p4_r.get("F_omega_in_Z_omega")

    fish_ok = type(fish) is list and len(fish) == 11 and _is_exact_int_eq(fish[0], 1) and _is_exact_int_eq(fish[8], 5335)
    zag_ok = type(zag_c) is list and len(zag_c) == 10 and _is_exact_int_eq(zag_c[1], 23) and _is_exact_int_eq(zag_c[2], 1681)
    fi_ok = type(f_i) is list and len(f_i) == 2 and _is_exact_int_eq(f_i[0], 8) and _is_exact_int_eq(f_i[1], -3)
    fw_ok = type(f_w) is list and len(f_w) == 2 and _is_exact_int_eq(f_w[0], 5) and _is_exact_int_eq(f_w[1], -1)

    ok_all = all(
        (
            payload.get("track_id") == oracle.TRACK_ID,
            payload.get("novelty_class") == "N1",
            payload.get("oracle_class") == "exact",
            p1.get("all_verified") is True,
            p2.get("all_verified") is True,
            p3.get("all_verified") is True,
            p4.get("all_verified") is True,
            _is_exact_int_eq(p1.get("euler_order_N"), 20),
            _is_exact_int_eq(p1_tr.get("n_star"), 10),
            p1_tr.get("term_10_mag") == "567/15625000",
            _is_exact_int_eq(p2_ric.get("order_N"), 30),
            p2_ric.get("all_3_sector_ode_residuals_zero") is True,
            p3_b.get("B_24") == "-236364091/2730",
            p3_e.get("E4_squared_equals_E8_mod_q13") is True,
            fish_ok,
            zag_ok,
            fi_ok,
            fw_ok,
            p4.get("zagier_strange_identity_L_match_all_10") is True,
            p4_t.get("J2_matches_S23b_V31") is True,
            _is_exact_int_eq(p4_t.get("s23b_k4_norm_sq"), 3),
        )
    )
    oracle.require_ok(ok_all, "ALGEBRAIC_CROSSCHECK_FAILED", "secondary algebraic cross-check failed")


def verify_certificate_dict(
    cert: Any,
    *,
    expected: dict[str, Any] | None = None,
    full_replay: bool = True,
) -> dict[str, Any]:
    """Fail-closed in-memory certificate verifier (works under both full_replay=True and full_replay=False)."""
    oracle.require_exact_bool(full_replay, "full_replay")
    oracle.require_ok(type(cert) is dict, "INVALID_CERT_TYPE", "certificate must be exact dict")
    oracle.require_ok(set(cert.keys()) == _CERT_KEYS, "INVALID_CERT_KEYS", "unexpected or missing cert keys")
    _validate_json_tree(cert, "cert")
    oracle.require_ok(cert["schema_version"] == oracle.SCHEMA_VERSION, "INVALID_SCHEMA", "schema_version mismatch")
    oracle.require_ok(cert["track_id"] == oracle.TRACK_ID, "INVALID_TRACK_ID", "track_id mismatch")
    got_psha = require_hex64_lower_ascii(cert["payload_sha256"], "payload_sha256")
    got_csha = require_hex64_lower_ascii(cert["certificate_sha256"], "certificate_sha256")

    # Always verify self-consistent payload & envelope digests + secondary algebraic cross-check
    calc_psha = hashlib.sha256(canonical_json_bytes(cert["payload"])).hexdigest()
    oracle.require_ok(
        hmac.compare_digest(got_psha, calc_psha),
        "PAYLOAD_SHA_MISMATCH",
        "payload_sha256 does not match payload bytes",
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
        "certificate_sha256 does not match envelope bytes",
    )
    secondary_audit_payload(cert["payload"])

    if full_replay:
        exp = build_certificate() if expected is None else expected
        oracle.require_ok(
            hmac.compare_digest(got_psha, exp["payload_sha256"]),
            "PAYLOAD_SHA_MISMATCH",
            "payload_sha256 mismatch against oracle replay",
        )
        oracle.require_ok(
            hmac.compare_digest(got_csha, exp["certificate_sha256"]),
            "CERTIFICATE_SHA_MISMATCH",
            "certificate_sha256 mismatch against oracle replay",
        )
        oracle.require_ok(
            hmac.compare_digest(canonical_json_bytes(cert), canonical_json_bytes(exp)),
            "CERTIFICATE_MISMATCH",
            "certificate does not match freshly computed exact oracle output",
        )
    return {
        "valid": True,
        "full_replay": full_replay,
        "payload_sha256": got_psha,
        "certificate_sha256": got_csha,
    }


def verify_certificate_file(cert_path: Path, *, full_replay: bool = True) -> dict[str, Any]:
    """Fail-closed file certificate verifier (atomic dir_fd read + LF-only canonical bytes + replay)."""
    oracle.require_exact_bool(full_replay, "full_replay")
    raw = read_regular_bytes_capped(cert_path, "certificate")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise oracle.ResurgenceError("INVALID_UTF8", f"certificate: invalid UTF-8 ({exc})") from exc
    oracle.require_ok("\r" not in text, "CRLF_FORBIDDEN", "certificate: CRLF line endings forbidden")
    parsed = parse_strict_json_text(text, "certificate", require_object=True)
    res = verify_certificate_dict(parsed, full_replay=full_replay)
    oracle.require_ok(
        hmac.compare_digest(raw, canonical_json_bytes(parsed)),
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
            sys.stdout.buffer.write(canonical_json_bytes(cert))
            sys.stdout.buffer.flush()
            return 0
        if len(args) == 2 and args[0] == "--write":
            out_path = _validate_cli_path_arg(args[1], "--write")
            cert = build_certificate()
            write_regular_bytes_safe(out_path, canonical_json_bytes(cert), "certificate")
            return 0
        if len(args) == 2 and args[0] == "--check":
            chk_path = _validate_cli_path_arg(args[1], "--check")
            res = verify_certificate_file(chk_path)
            sys.stdout.write(json.dumps(res, sort_keys=True, separators=(",", ":")) + "\n")
            return 0
        raise oracle.ResurgenceError(
            "INVALID_CLI_ARGS",
            "usage: resurgence_quantum_modularity_audit.py (--standalone --json | --write <path> | --check <path>)",
        )
    except oracle.ResurgenceError as exc:
        sys.stderr.write(f"[FAIL] {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
