#!/usr/bin/env python3
"""Zone-B Hardened Standalone CLI, Live Lean 4.36.0 & Secondary Auditor for Track S91.

100% pure Python 3 stdlib, zero IEEE-754 floats, zero bare asserts, zero .isdigit(),
zero mathematical RNG (secrets.token_hex used strictly for atomic temp filenames).
Full R10+ Lean 4 static & live private-temp-copy hardening from day 1.
"""
from __future__ import annotations

import errno
from fractions import Fraction
import hmac
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
from typing import Any, Sequence

_THIS_DIR = str(Path(__file__).resolve().parent)
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import s91_transhistorical_k26_oracle as oracle  # noqa: E402

MAX_JSON_BYTES = 4 * 1024 * 1024
MAX_ALLOWED_CAP_BYTES = 64 * 1024 * 1024
_READ_CHUNK_BYTES = 65_536
_EXACT_PATH_TYPES = (Path, type(Path()))
_DIR_OPEN_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
_DARWIN_SYSTEM_ROOT_ALIASES: tuple[tuple[str, str], ...] = (
    ("/var", "/private/var"),
    ("/tmp", "/private/tmp"),
    ("/etc", "/private/etc"),
)
_TEMP_NAME_LOCK = threading.Lock()
_TEMP_SEQ = 0
_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})

_CERT_KEYS = frozenset({"schema_version", "track_id", "payload_sha256", "certificate_sha256", "payload"})
_PAYLOAD_KEYS = frozenset({
    "schema_version",
    "track_id",
    "oracle_class",
    "novelty_classification",
    "pinned_artifacts",
    "k26_nodes",
    "pillar1_tusi_circularep_cure",
    "pillar2_kashi_cubic_vs_newton",
    "pillar3_banu_musa_and_ibn_al_nafis",
    "pillar4_k26_transhistorical_mesh",
})
_PINNED_KEYS = frozenset({
    "heritage_corpus_commit_sha",
    "anchor_file",
    "anchor_sha256",
    "lean_source",
    "lean_source_sha256",
    "lean_toolchain",
    "lean_toolchain_sha256",
    "lakefile_sha256",
    "lean_theorem_count",
    "lean_theorem_names",
})
_NODE_KEYS = frozenset({"id", "era", "label", "source_rel", "source_sha256"})

# Full R10+ Lean 4 static trust-escape rules (pure-Init file: no quotes, guillemets, macros, imports, +native)
_LEAN4_BANNED_RE = re.compile(
    r"(?<!\.)\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|ofReduceNat|"
    r"trustCompiler|mkSorry|run_cmd|run_meta|initialize|builtin_initialize|"
    r"macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|interpolatedStr|dbg_trace|throwError|"
    r"notation|prefix|infix|infixl|infixr|postfix|csimp|opaque)\b"
    r"|\bdebug\s*\.\s*(?:skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry)\b"
    r"|(?:@|(?<!\.)\battribute\s*)\[[^\]]*\b(?:extern|implemented_by)\b"
    r"|\bpartial\s+(?:def|instance|abbrev)\b"
    r"|(?<!\w)\+\s*native\b|\bnative\s*:=(?!\s*false\s*(?:[),}]|\n|\Z))|\bDecide(?:Config|\.Config)\b|\bdecide\s*\(\s*config\b"
    r"|#(?:eval!?(?![\w'!?])|reduce(?![\w'!?])|exit(?![\w'!?])|print(?![\w'!?])(?!\s+axioms[ \t]+[A-Za-z_]))"
    r"|(?:^|\n)[ \t]*(?:(?:public|private|meta)\s+)*import\s+"
    r'|["«»]',
    flags=re.DOTALL,
)
_LEAN4_AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
_LEAN4_AXIOM_DEP_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")


# ---------------------------------------------------------------------------
# Zone-B Path, Darwin Prefix, CWD/$PWD, Atomic dir_fd & Atomic Write
# ---------------------------------------------------------------------------

def _require_concrete_path(path: Any, label: str) -> Path:
    oracle.require_ok(type(path) in _EXACT_PATH_TYPES, "INVALID_PATH_TYPE", f"{label}: concrete Path required")
    raw_s = oracle.require_exact_str(str(path), label)
    oracle.require_ok("\x00" not in raw_s, "NUL_BYTE_FORBIDDEN", f"{label}: NUL byte forbidden")
    return path


def _normalize_darwin_system_prefix(path: Path, *, allow_exact: bool = False) -> Path:
    if sys.platform != "darwin" or not path.is_absolute():
        return path
    parts = path.parts
    min_parts = 2 if allow_exact else 3
    if len(parts) < min_parts or ".." in parts:
        return path
    top = "/" + parts[1]
    for alias, canonical in _DARWIN_SYSTEM_ROOT_ALIASES:
        if top != alias:
            continue
        try:
            st = os.lstat(alias)
            if not stat.S_ISLNK(st.st_mode) or st.st_uid != 0:
                return path
            target = os.readlink(alias)
            if target not in (canonical, canonical.lstrip("/")):
                return path
        except OSError:
            return path
        return Path(canonical, *parts[2:])
    return path


def _safe_cwd(label: str) -> Path:
    try:
        cwd = Path.cwd()
    except OSError as exc:
        raise oracle.S91Error("CWD_UNAVAILABLE", f"{label}: CWD unavailable") from exc
    oracle.require_exact_str(str(cwd), f"{label} CWD")
    return cwd


def _check_pwd_no_symlinks(label: str) -> None:
    pwd = os.environ.get("PWD", "")
    if not pwd.startswith("/"):
        return
    oracle.require_exact_str(pwd, f"{label} PWD")
    oracle.require_ok("\x00" not in pwd, "NUL_BYTE_FORBIDDEN", f"{label} PWD: NUL byte forbidden")
    pwd_path = _normalize_darwin_system_prefix(Path(pwd), allow_exact=True)
    try:
        pwd_st = os.stat(pwd_path)
        cwd_st = os.stat(".")
    except OSError:
        return
    if (pwd_st.st_dev, pwd_st.st_ino) != (cwd_st.st_dev, cwd_st.st_ino):
        return
    try:
        dfd = os.open("/", _DIR_OPEN_FLAGS)
    except OSError as exc:
        raise oracle.S91Error("CWD_UNAVAILABLE", f"{label}: cannot open root for PWD") from exc
    try:
        for part in pwd_path.parts[1:]:
            try:
                next_fd = os.open(part, _DIR_OPEN_FLAGS, dir_fd=dfd)
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise oracle.S91Error("SYMLINK_ANCESTOR_FORBIDDEN", f"{label}: symlink PWD ancestor") from exc
                raise oracle.S91Error("CWD_UNAVAILABLE", f"{label}: PWD ancestor unavailable") from exc
            os.close(dfd)
            dfd = next_fd
    finally:
        os.close(dfd)


def _open_dir_chain(target: Path, label: str, *, create_parents: bool) -> tuple[int, str]:
    if target.is_absolute():
        parts = _normalize_darwin_system_prefix(target).parts[1:]
    else:
        cwd = _normalize_darwin_system_prefix(_safe_cwd(label), allow_exact=True)
        _check_pwd_no_symlinks(label)
        parts = cwd.parts[1:] + target.parts
    oracle.require_ok(
        len(parts) >= 1 and parts[-1] != "..",
        "NOT_A_REGULAR_FILE",
        f"{label}: path does not name a regular file leaf",
    )
    parent_parts, leaf = parts[:-1], parts[-1]
    err_code = "FILE_WRITE_ERROR" if create_parents else "FILE_READ_ERROR"
    try:
        dfd = os.open("/", _DIR_OPEN_FLAGS)
    except OSError as exc:
        raise oracle.S91Error(err_code, f"{label}: cannot open root") from exc
    try:
        for part in parent_parts:
            try:
                next_fd = os.open(part, _DIR_OPEN_FLAGS, dir_fd=dfd)
            except OSError as exc:
                if create_parents and exc.errno == errno.ENOENT:
                    try:
                        os.mkdir(part, 0o755, dir_fd=dfd)
                    except FileExistsError:
                        pass
                    except OSError as mk_exc:
                        raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: mkdir failed") from mk_exc
                    try:
                        next_fd = os.open(part, _DIR_OPEN_FLAGS, dir_fd=dfd)
                    except OSError as re_exc:
                        raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: open created dir failed") from re_exc
                elif exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise oracle.S91Error("SYMLINK_FORBIDDEN", f"{label}: symlink ancestor forbidden") from exc
                else:
                    raise oracle.S91Error(err_code, f"{label}: ancestor unavailable") from exc
            os.close(dfd)
            dfd = next_fd
        return dfd, leaf
    except BaseException:
        os.close(dfd)
        raise


def read_regular_bytes_capped(path: Path, label: str = "file", max_bytes: int = MAX_JSON_BYTES) -> bytes:
    target = _require_concrete_path(path, label)
    oracle.require_exact_int(max_bytes, "max_bytes", lo=1, hi=MAX_ALLOWED_CAP_BYTES)
    dfd, leaf = _open_dir_chain(target, label, create_parents=False)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise oracle.S91Error("SYMLINK_FORBIDDEN", f"{label}: symlink leaf forbidden") from exc
            raise oracle.S91Error("FILE_READ_ERROR", f"{label}: open failed") from exc
    finally:
        os.close(dfd)

    chunks: list[bytes] = []
    total = 0
    try:
        st_f = os.fstat(fd)
        oracle.require_ok(stat.S_ISREG(st_f.st_mode), "NOT_A_REGULAR_FILE", f"{label}: not a regular file")
        oracle.require_ok(st_f.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink forbidden")
        oracle.require_ok(st_f.st_size <= max_bytes, "FILE_TOO_LARGE", f"{label}: size exceeds cap")
        while total <= max_bytes:
            chunk = os.read(fd, min(_READ_CHUNK_BYTES, max_bytes + 1 - total))
            if not chunk:
                break
            chunks.append(chunk)
            total += len(chunk)
    except oracle.S91Error:
        raise
    except OSError as exc:
        raise oracle.S91Error("FILE_READ_ERROR", f"{label}: read failed") from exc
    finally:
        os.close(fd)
    oracle.require_ok(total <= max_bytes, "FILE_TOO_LARGE", f"{label}: stream exceeds cap")
    return b"".join(chunks)


def write_regular_bytes_safe(path: Path, payload: bytes, label: str = "output") -> None:
    global _TEMP_SEQ
    oracle.require_ok(type(payload) is bytes, "INVALID_PAYLOAD_BYTES", f"{label}: exact bytes required")
    target = _require_concrete_path(path, label)
    dfd, leaf = _open_dir_chain(target, label, create_parents=True)
    tmp_name: str | None = None
    try:
        try:
            st_existing = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st_existing = None
        except OSError as exc:
            raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: lstat failed") from exc
        if st_existing is not None:
            oracle.require_ok(not stat.S_ISLNK(st_existing.st_mode), "SYMLINK_FORBIDDEN", f"{label}: symlink leaf")
            oracle.require_ok(stat.S_ISREG(st_existing.st_mode), "NOT_A_REGULAR_FILE", f"{label}: non-regular target")
            oracle.require_ok(st_existing.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlinked target")

        pid = os.getpid()
        for _ in range(64):
            with _TEMP_NAME_LOCK:
                _TEMP_SEQ += 1
                seq_num = _TEMP_SEQ
                cand = f".s91.{pid}.{seq_num}.{secrets.token_hex(8)}.tmp"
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
                raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: temp open failed") from exc
        else:
            raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: temp slots exhausted")

        try:
            os.fchmod(fd, 0o600)
            view = memoryview(payload)
            written = 0
            while written < len(view):
                n_written = os.write(fd, view[written:])
                oracle.require_ok(n_written > 0, "FILE_WRITE_ERROR", f"{label}: short write 0")
                written += n_written
            os.fsync(fd)
            st_tmp = os.fstat(fd)
            oracle.require_ok(st_tmp.st_nlink == 1, "HARDLINK_FORBIDDEN", f"{label}: temp nlink altered")
        except oracle.S91Error:
            raise
        except OSError as exc:
            raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: write/fsync failed") from exc
        finally:
            os.close(fd)

        try:
            os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
            tmp_name = None
            os.fsync(dfd)
        except OSError as exc:
            raise oracle.S91Error("FILE_WRITE_ERROR", f"{label}: atomic replace failed") from exc
    finally:
        if tmp_name is not None:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


# ---------------------------------------------------------------------------
# Strict Zero-Float Canonical JSON & Canonical Rational Parsers
# ---------------------------------------------------------------------------

def _parse_bounded_int(token: str) -> int:
    s = oracle.require_exact_str(token, "json_int")
    neg = s.startswith("-")
    body = s[1:] if neg else s
    oracle.require_ok(oracle.is_ascii_digits(body), "INVALID_INT_TOKEN", "non-ASCII digits")
    oracle.require_ok(len(body) <= oracle.MAX_INT_DIGITS, "INT_TOO_LARGE", "int digits cap")
    oracle.require_ok(not (len(body) > 1 and body[0] == "0"), "NONCANONICAL_INT", "leading zero")
    oracle.require_ok(not (neg and body == "0"), "NONCANONICAL_INT", "negative zero")
    val = int(s)
    oracle.require_ok(val.bit_length() <= oracle.MAX_INT_BITS, "INT_TOO_LARGE", "int bits cap")
    return val


def _reject_float(token: str) -> Any:
    raise oracle.S91Error("FLOAT_FORBIDDEN", f"IEEE-754 float forbidden: {token!r}")


def _reject_const(token: str) -> Any:
    raise oracle.S91Error("NONFINITE_JSON_CONSTANT", f"JSON constant forbidden: {token!r}")


def _no_dup_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        oracle.require_ok(k not in out, "DUPLICATE_JSON_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def parse_strict_json_bytes(raw: bytes, label: str = "json", *, require_canonical: bool = True) -> dict[str, Any]:
    oracle.require_ok(type(raw) is bytes, "INVALID_BYTES", f"{label}: exact bytes required")
    oracle.require_ok(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: UTF-8 BOM forbidden")
    oracle.require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CR forbidden")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise oracle.S91Error("INVALID_UTF8", f"{label}: invalid UTF-8") from exc
    try:
        obj = json.loads(
            text,
            parse_float=_reject_float,
            parse_int=_parse_bounded_int,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_pairs,
        )
    except oracle.S91Error:
        raise
    except (ValueError, RecursionError) as exc:
        raise oracle.S91Error("INVALID_JSON", f"{label}: malformed JSON") from exc
    oracle.require_ok(type(obj) is dict, "INVALID_ROOT_TYPE", f"{label}: root must be dict")
    oracle.validate_strict_json_tree(obj, label)
    if require_canonical:
        oracle.require_ok(
            hmac.compare_digest(raw, oracle.canonical_json_bytes(obj)),
            "NONCANONICAL_JSON",
            f"{label}: not canonical ASCII LF JSON",
        )
    return obj


def parse_canonical_rational_str(val: Any, label: str) -> Fraction:
    s = oracle.require_exact_str(val, label)
    oracle.require_ok(len(s) > 0, "INVALID_RATIONAL", f"{label}: empty")
    if "/" in s:
        parts = s.split("/")
        oracle.require_ok(len(parts) == 2, "INVALID_RATIONAL", f"{label}: multiple slashes")
        num_s, den_s = parts[0], parts[1]
        num = _parse_bounded_int(num_s)
        oracle.require_ok(not den_s.startswith("-"), "INVALID_RATIONAL", f"{label}: negative den")
        den = _parse_bounded_int(den_s)
        oracle.require_ok(den > 1, "NONCANONICAL_RATIONAL", f"{label}: den must be > 1")
        q = Fraction(num, den)
        oracle.require_ok(q.denominator == den, "NONCANONICAL_RATIONAL", f"{label}: not reduced")
        return q
    return Fraction(_parse_bounded_int(s), 1)


def _require_exact_dict(obj: Any, keys: frozenset[str], label: str) -> dict[str, Any]:
    oracle.require_ok(type(obj) is dict, "INVALID_SCHEMA_DICT", f"{label}: exact dict required")
    oracle.require_ok(frozenset(obj.keys()) == keys, "INVALID_SCHEMA_KEYS", f"{label}: keyset mismatch")
    return obj


# ---------------------------------------------------------------------------
# Live Lean 4.36.0 (Zero-TOCTOU Private Temp Copy) & R10+ Static Lean Gate
# ---------------------------------------------------------------------------

def _strip_lean4_for_static_gate(source: str) -> str:
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            out.append("  ")
            i += 2
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    oracle.require_ok(depth == 0, "LEAN4_UNTERMINATED_LEX", "unterminated Lean block comment")
    return "".join(out)


def static_gate_lean4_source(source: str) -> None:
    s = oracle.require_exact_str(source, "lean_source")
    oracle.require_ok("\r" not in s and "\x00" not in s, "LEAN4_BAD_CHARS", "CR/NUL in Lean source")
    cleaned = _strip_lean4_for_static_gate(s)
    m = _LEAN4_BANNED_RE.search(cleaned)
    oracle.require_ok(m is None, "LEAN4_TRUST_ESCAPE", f"banned Lean construct: {m.group(0)!r}" if m else "")
    for thm in oracle.LEAN_THEOREM_NAMES:
        short = thm.split(".")[-1]
        oracle.require_ok(f"theorem {short}" in cleaned, "LEAN4_MISSING_THEOREM", f"missing {short}")
        oracle.require_ok(f"#print axioms {thm}" in cleaned, "LEAN4_MISSING_PRINT_AXIOMS", f"missing #print axioms {thm}")


def resolve_lean_binary() -> str:
    env_bin = os.environ.get("ALETHEIA_LEAN_BIN")
    if env_bin is not None:
        oracle.require_exact_str(env_bin, "ALETHEIA_LEAN_BIN")
        p = Path(env_bin)
        oracle.require_ok(p.is_file() and os.access(str(p), os.X_OK), "LEAN_BINARY_UNAVAILABLE", "ALETHEIA_LEAN_BIN unusable")
        return str(p)
    found = shutil.which("lean")
    if found is not None and os.access(found, os.X_OK):
        return found
    home_env = os.environ.get("HOME")
    if home_env:
        home_path = Path(home_env)
        for rel in ((".local", "bin", "lean"), (".elan", "bin", "lean")):
            cand = home_path.joinpath(*rel)
            if cand.is_file() and os.access(str(cand), os.X_OK):
                return str(cand)
    raise oracle.S91Error("LEAN_BINARY_UNAVAILABLE", "lean executable not found")


def verify_lean4_file_live(lean_path: Path) -> dict[str, Any]:
    raw = read_regular_bytes_capped(lean_path, "lean_source", max_bytes=1024 * 1024)
    try:
        src = raw.decode("utf-8", "strict")
    except UnicodeDecodeError as exc:
        raise oracle.S91Error("INVALID_UTF8", "Lean source not UTF-8") from exc
    static_gate_lean4_source(src)
    lean_bin = resolve_lean_binary()
    try:
        v_proc = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, timeout=30, check=False)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise oracle.S91Error("LEAN_EXEC_ERROR", "lean --version failed") from exc
    oracle.require_ok(v_proc.returncode == 0 and "4.36.0" in v_proc.stdout, "LEAN_VERSION_MISMATCH", "Lean 4.36.0 required")

    # Zero-TOCTOU: elaborate exact audited bytes from a private 0o700 temp dir
    with tempfile.TemporaryDirectory(prefix="s91_lean_") as tmp_dir:
        os.chmod(tmp_dir, 0o700)
        tmp_lean = Path(tmp_dir) / "TranshistoricalK26AndTusiCure.lean"
        write_regular_bytes_safe(tmp_lean, raw, "tmp_lean")
        try:
            proc = subprocess.run([lean_bin, str(tmp_lean)], capture_output=True, text=True, timeout=120, check=False)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise oracle.S91Error("LEAN_EXEC_ERROR", "lean elaboration failed") from exc

    oracle.require_ok(proc.returncode == 0, "LEAN_COMPILE_FAIL", f"lean rc={proc.returncode}")
    oracle.require_ok(proc.stderr.strip() == "", "LEAN_STDERR_NONEMPTY", "lean stderr must be empty")
    oracle.require_ok("warning:" not in proc.stdout.lower(), "LEAN_WARNING_FORBIDDEN", "lean warning forbidden")

    joined_lines: list[str] = []
    pending = ""
    for raw_line in proc.stdout.splitlines():
        s_line = raw_line.strip()
        if not s_line:
            continue
        if pending:
            pending = f"{pending} {s_line}"
            if "]" in s_line:
                joined_lines.append(pending)
                pending = ""
        elif "[" in s_line and "]" not in s_line:
            pending = s_line
        else:
            joined_lines.append(s_line)
    oracle.require_ok(pending == "", "LEAN_UNEXPECTED_STDOUT", "unterminated axiom list")

    seen: dict[str, list[str]] = {}
    for s_line in joined_lines:
        m_none = _LEAN4_AXIOM_NONE_RE.match(s_line)
        if m_none is not None:
            thm_name = m_none.group(1)
            oracle.require_ok(thm_name not in seen, "LEAN_DUPLICATE_THEOREM", f"duplicate axiom line: {thm_name}")
            seen[thm_name] = []
            continue
        m_dep = _LEAN4_AXIOM_DEP_RE.match(s_line)
        oracle.require_ok(m_dep is not None, "LEAN_UNEXPECTED_STDOUT", f"unexpected lean line: {s_line[:80]}")
        thm_name = m_dep.group(1)
        oracle.require_ok(thm_name not in seen, "LEAN_DUPLICATE_THEOREM", f"duplicate axiom line: {thm_name}")
        axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
        for ax in axs:
            oracle.require_ok(ax in _ALLOWED_LEAN_AXIOMS, "LEAN_FORBIDDEN_AXIOM", f"forbidden axiom {ax}")
        seen[thm_name] = axs
    oracle.require_ok(frozenset(seen.keys()) == frozenset(oracle.LEAN_THEOREM_NAMES), "LEAN_THEOREM_SET_MISMATCH", "axioms set mismatch")
    return {
        "lean_version": v_proc.stdout.strip().splitlines()[0],
        "theorems_verified": len(seen),
        "lean_source_sha256": oracle.sha256_hex(raw),
    }


# ---------------------------------------------------------------------------
# Fail-Closed Secondary Audit (FR0 / SEC) & Full Replay (FR1)
# ---------------------------------------------------------------------------

def _require_inertia(val: Any, expected: list[int], label: str) -> None:
    oracle.require_ok(type(val) is list and len(val) == 3, "INVALID_INERTIA", label)
    for elem in val:
        oracle.require_exact_int(elem, label, lo=0, hi=26)
    oracle.require_ok(val == expected, "INERTIA_MISMATCH", f"{label}: expected {expected}")


def secondary_audit_payload(payload: Any) -> dict[str, Any]:
    """Fail-closed semantic & algebraic auditor enforced under BOTH full_replay=True and False."""
    oracle.require_ok(type(payload) is dict, "INVALID_PAYLOAD_TYPE", "payload must be exact dict")
    oracle.validate_strict_json_tree(payload, "payload")
    _require_exact_dict(payload, _PAYLOAD_KEYS, "payload")
    oracle.require_ok(payload["schema_version"] == oracle.SCHEMA_VERSION, "SCHEMA_MISMATCH", "schema_version")
    oracle.require_ok(payload["track_id"] == oracle.TRACK_ID, "SCHEMA_MISMATCH", "track_id")
    oracle.require_ok(payload["oracle_class"] == "exact+anchor", "SCHEMA_MISMATCH", "oracle_class")
    oracle.require_ok(payload["novelty_classification"] == "N1", "SCHEMA_MISMATCH", "novelty")

    pa = _require_exact_dict(payload["pinned_artifacts"], _PINNED_KEYS, "pinned_artifacts")
    oracle.require_ok(pa["heritage_corpus_commit_sha"] == oracle.HERITAGE_CORPUS_SHA, "SCHEMA_MISMATCH", "heritage_sha")
    oracle.require_ok(pa["anchor_file"] == "s91_tusi_circularep_live_anchor.json", "SCHEMA_MISMATCH", "anchor_file")
    oracle.require_hex64(pa["anchor_sha256"], "anchor_sha256")
    oracle.require_ok(pa["lean_source"] == "TranshistoricalK26AndTusiCure.lean", "SCHEMA_MISMATCH", "lean_source")
    oracle.require_hex64(pa["lean_source_sha256"], "lean_source_sha256")
    oracle.require_ok(pa["lean_toolchain"] == oracle.EXPECTED_LEAN_TOOLCHAIN, "SCHEMA_MISMATCH", "lean_toolchain")
    oracle.require_hex64(pa["lean_toolchain_sha256"], "lean_toolchain_sha256")
    oracle.require_hex64(pa["lakefile_sha256"], "lakefile_sha256")
    thm_n = oracle.require_exact_int(
        pa["lean_theorem_count"], "lean_theorem_count", lo=len(oracle.LEAN_THEOREM_NAMES), hi=len(oracle.LEAN_THEOREM_NAMES)
    )
    thms = pa["lean_theorem_names"]
    oracle.require_ok(type(thms) is list and tuple(thms) == oracle.LEAN_THEOREM_NAMES, "THEOREM_LIST_MISMATCH", "lean_theorem_names")

    # 26 Nodes
    nodes = payload["k26_nodes"]
    oracle.require_ok(type(nodes) is list and len(nodes) == 26, "INVALID_NODES", "26 nodes required")
    for idx, nd in enumerate(nodes):
        row = _require_exact_dict(nd, _NODE_KEYS, f"node[{idx}]")
        exp_id = f"m{idx:02d}" if idx < 16 else f"h{idx - 16:02d}"
        exp_era = "modern" if idx < 16 else "classical"
        oracle.require_ok(row["id"] == exp_id and row["era"] == exp_era, "INVALID_NODE_ID", f"node[{idx}]")
        oracle.require_hex64(row["source_sha256"], f"node[{idx}].sha")

    # Pillar 1: Al-Tusi Counter-Rotating Dual-Loop Cure + Law-5 Trade-off
    p1 = _require_exact_dict(
        payload["pillar1_tusi_circularep_cure"],
        frozenset({"anchor_sha256", "upstream_commit_sha", "upstream_best_json_sha256", "exact_q_witnesses", "live_300_puzzle_summary"}),
        "pillar1",
    )
    oracle.require_ok(p1["anchor_sha256"] == pa["anchor_sha256"], "PILLAR1_ANCHOR_SHA", "anchor sha mismatch")
    oracle.require_ok(p1["upstream_commit_sha"] == oracle.CIRCULAREP_COMMIT_SHA, "PILLAR1_COMMIT", "commit mismatch")
    oracle.require_ok(p1["upstream_best_json_sha256"] == oracle.CIRCULAREP_BEST_SHA, "PILLAR1_BEST", "best sha mismatch")
    w1 = _require_exact_dict(
        p1["exact_q_witnesses"],
        frozenset({"planar_tusi_couple", "s76_elliptic_curl", "law5_nonnormal_destabilization"}),
        "p1.witnesses",
    )
    for wname in ("planar_tusi_couple", "s76_elliptic_curl", "law5_nonnormal_destabilization"):
        ww = w1[wname]
        oracle.require_ok(type(ww) is dict, "PILLAR1_WITNESS", wname)
        disc = parse_canonical_rational_str(ww["discriminant_t_q"], f"{wname}.disc")
        mf = parse_canonical_rational_str(ww["m_fro_sq_q"], f"{wname}.mf")
        tf = parse_canonical_rational_str(ww["t_fro_sq_q"], f"{wname}.tf")
        kf = parse_canonical_rational_str(ww["k_fro_sq_q"], f"{wname}.kf")
        oracle.require_ok(disc >= 0, "PILLAR1_DISC", wname)
        oracle.require_ok(mf == tf + kf, "PILLAR1_PYTH", wname)
        oracle.require_ok(oracle.require_bool(ww["pythagorean_exact"], f"{wname}.pyth") is True, "PILLAR1_PYTH_FLAG", wname)
    oracle.require_ok(parse_canonical_rational_str(w1["planar_tusi_couple"]["t12_q"], "planar.t12") == 0, "PILLAR1_PLANAR", "planar curl != 0")
    oracle.require_ok(parse_canonical_rational_str(w1["law5_nonnormal_destabilization"]["t_rho_q"], "nn.trho") > 1, "PILLAR1_LAW5", "destab rho <= 1")
    oracle.require_ok(parse_canonical_rational_str(w1["law5_nonnormal_destabilization"]["raw_rho_q"], "nn.rrho") < 1, "PILLAR1_LAW5", "raw rho >= 1")

    l300 = p1["live_300_puzzle_summary"]
    oracle.require_ok(type(l300) is dict, "PILLAR1_L300", "live_300_puzzle_summary dict")
    oracle.require_exact_int(l300["n_puzzles"], "l300.n", lo=300, hi=300)
    oracle.require_exact_int(l300["raw_complex_dominant_count"], "l300.raw_cx", lo=39, hi=39)
    oracle.require_exact_int(l300["tusi_complex_dominant_count"], "l300.tusi_cx", lo=0, hi=0)
    oracle.require_exact_int(l300["tusi_cx_improved_count"], "l300.imp", lo=39, hi=39)
    oracle.require_exact_int(l300["bendixson_bound_verified_count"], "l300.bend", lo=300, hi=300)
    oracle.require_exact_int(l300["law5_norm2_tusi_lt_norm2_raw_count"], "l300.n2lt", lo=300, hi=300)
    oracle.require_exact_int(l300["law5_rho_tusi_gt_rho_raw_count"], "l300.rhogt", lo=300, hi=300)
    oracle.require_exact_int(l300["law5_tusi_contractive_count"], "l300.contr", lo=300, hi=300)
    oracle.require_exact_int(l300["law5_cs21_jvp_cost_multiplier"], "l300.jvp", lo=2, hi=2)
    red_q = oracle.parse_decimal_or_sci_to_q(l300["cx_median_error_reduction_sci"], "l300.red")
    oracle.require_ok(red_q > Fraction(1_000_000, 1), "PILLAR1_REDUCTION", "expected >1e6x error reduction")
    im_q = oracle.parse_decimal_or_sci_to_q(l300["tusi_max_abs_imag_sci"], "l300.im")
    oracle.require_ok(im_q == 0, "PILLAR1_IMAG", "Tusi max |Im| must be 0")

    # Pillar 2: Al-Kashi Contractive Cubic vs Newton
    p2 = _require_exact_dict(
        payload["pillar2_kashi_cubic_vs_newton"],
        frozenset({"narrow_range_p45_witness", "sin_1deg_unscaled_witness", "law5_near_cliff_newton_wins", "law5_post_cliff_kashi_diverges"}),
        "pillar2",
    )
    nr = p2["narrow_range_p45_witness"]
    oracle.require_ok(type(nr) is dict, "PILLAR2_NR", "nr dict")
    lip_a = parse_canonical_rational_str(nr["lipschitz_q"], "nr.lip")
    oracle.require_ok(Fraction(0) < lip_a < Fraction(1, 100), "PILLAR2_LIP", "narrow-range Lipschitz bound")
    oracle.require_ok(oracle.require_bool(nr["kashi_2step_beats_deg3_poly"], "nr.beats") is True, "PILLAR2_BEATS", "kashi beats poly")
    oracle.require_exact_int(nr["kashi_3step_fdivs"], "nr.kfdiv", lo=0, hi=0)
    oracle.require_exact_int(nr["newton_3step_fdivs"], "nr.nfdiv", lo=3, hi=3)
    nc = p2["law5_near_cliff_newton_wins"]
    oracle.require_ok(type(nc) is dict, "PILLAR2_NC", "nc dict")
    oracle.require_ok(oracle.require_bool(nc["newton_beats_kashi_by_1000x"], "nc.nwins") is True, "PILLAR2_NWINS", "newton wins near cliff")
    pc = p2["law5_post_cliff_kashi_diverges"]
    oracle.require_ok(type(pc) is dict, "PILLAR2_PC", "pc dict")
    oracle.require_ok(parse_canonical_rational_str(pc["slope_at_root_q"], "pc.slope") > 1, "PILLAR2_SLOPE", "post-cliff slope <= 1")
    oracle.require_ok(oracle.require_bool(pc["kashi_strictly_diverges"], "pc.div") is True, "PILLAR2_DIV", "kashi must diverge")
    oracle.require_ok(oracle.require_bool(pc["newton_strictly_converges"], "pc.conv") is True, "PILLAR2_CONV", "newton must converge")

    # Pillar 3: Banu Musa & Ibn al-Nafis
    p3 = _require_exact_dict(
        payload["pillar3_banu_musa_and_ibn_al_nafis"],
        frozenset({"banu_musa_aletheion_thermal", "ibn_al_nafis_septal_firewall"}),
        "pillar3",
    )
    bm = p3["banu_musa_aletheion_thermal"]
    oracle.require_ok(type(bm) is dict, "PILLAR3_BM", "bm dict")
    oracle.require_ok(bm["aletheion_guard_sha256"] == oracle.ALETHEION_GUARD_SHA, "PILLAR3_GSHA", "guard sha")
    oracle.require_ok(bm["aletheion_thermal_receipt_sha256"] == oracle.ALETHEION_THERM_RECEIPT_SHA, "PILLAR3_RSHA", "receipt sha")
    c_lo = oracle.require_exact_int(bm["cpu_restore_c"], "bm.clo", lo=76, hi=76)
    c_hi = oracle.require_exact_int(bm["cpu_shed_c"], "bm.chi", lo=88, hi=88)
    oracle.require_exact_int(bm["cpu_deadband_c"], "bm.cdb", lo=c_hi - c_lo, hi=c_hi - c_lo)
    oracle.require_exact_int(bm["zero_deadband_chatter_switches"], "bm.zsw", lo=1, hi=100)
    oracle.require_exact_int(bm["hysteretic_deadband_switches"], "bm.hsw", lo=0, hi=0)
    oracle.require_ok(parse_canonical_rational_str(bm["live_cpu_rosen_discriminant_q"], "bm.cpud") < 0, "PILLAR3_CPUD", "cpu disc >= 0")
    oracle.require_ok(parse_canonical_rational_str(bm["live_gpu_rosen_discriminant_q"], "bm.gpud") > 0, "PILLAR3_GPUD", "gpu disc <= 0")

    nf = p3["ibn_al_nafis_septal_firewall"]
    oracle.require_ok(type(nf) is dict, "PILLAR3_NF", "nf dict")
    _require_inertia(nf["galen_inertia"], [3, 0, 1], "nf.gi")
    _require_inertia(nf["nafis_inertia"], [3, 0, 1], "nf.ni")
    g_gal = parse_canonical_rational_str(nf["galen_g_eff_rv_lv_q"], "nf.ggal")
    g_naf = parse_canonical_rational_str(nf["nafis_g_eff_rv_lv_q"], "nf.gnaf")
    oracle.require_ok(g_gal > g_naf and g_naf > 0, "PILLAR3_RAYLEIGH", "Rayleigh conductance drop")
    oracle.require_ok(parse_canonical_rational_str(nf["nafis_shunt_bypass_frac_q"], "nf.shunt") == 0, "PILLAR3_SHUNT", "shunt != 0")
    oracle.require_ok(parse_canonical_rational_str(nf["nafis_pulmonary_frac_q"], "nf.pulm") == 1, "PILLAR3_PULM", "pulm != 1")

    # Pillar 4: K_26 Transhistorical Mesh
    p4 = payload["pillar4_k26_transhistorical_mesh"]
    oracle.require_ok(type(p4) is dict, "PILLAR4_DICT", "pillar4 dict")
    oracle.require_exact_int(p4["n_nodes"], "p4.n", lo=26, hi=26)
    oracle.require_exact_int(p4["n_edges"], "p4.e", lo=325, hi=325)
    _require_inertia(p4["laplacian_inertia"], [25, 0, 1], "p4.inertia")
    oracle.require_ok(parse_canonical_rational_str(p4["foster_sum_q"], "p4.foster") == Fraction(25, 1), "PILLAR4_FOSTER", "Foster != 25")
    oracle.require_ok(oracle.require_bool(p4["all_325_pairs_strictly_compounded"], "p4.comp") is True, "PILLAR4_COMP", "all 325 compounded")

    xm = p4["cross_millennium_schur_compounding"]
    oracle.require_ok(type(xm) is dict, "PILLAR4_XM", "xm dict")
    _require_inertia(xm["isolated_k16_inertia"], [15, 0, 1], "xm.in16")
    _require_inertia(xm["isolated_k10_inertia"], [9, 0, 1], "xm.in10")
    oracle.require_ok(oracle.require_bool(xm["all_120_modern_pairs_boosted_by_classical"], "xm.m120") is True, "PILLAR4_XM_M", "modern boost")
    oracle.require_ok(oracle.require_bool(xm["all_45_classical_pairs_boosted_by_modern"], "xm.c45") is True, "PILLAR4_XM_C", "classical boost")

    ho = p4["higher_order_simplices"]
    oracle.require_ok(type(ho) is dict, "PILLAR4_HO", "ho dict")
    oracle.require_exact_int(ho["order2_triangles_total"], "ho.t", lo=2600, hi=2600)
    oracle.require_exact_int(ho["order3_tetrahedra_total"], "ho.tet", lo=14950, hi=14950)
    oracle.require_ok(oracle.require_bool(ho["order3_bianchi_coboundary_zero_all"], "ho.bi") is True, "PILLAR4_BIANCHI", "Bianchi != 0")
    oracle.require_exact_int(ho["order4_5cells_total"], "ho.c5", lo=65780, hi=65780)
    hist = ho["order4_5cells_obstruction_hist"]
    oracle.require_ok(type(hist) is list and len(hist) == 11 and sum(hist) == 65780, "PILLAR4_HIST", "5-cell hist sum != 65780")

    sc = p4["silo_cut_destruction"]
    oracle.require_ok(type(sc) is dict, "PILLAR4_SC", "silo cut dict")
    b13 = sc["balanced_13_13"]
    oracle.require_exact_int(b13["order1_edges"]["destroyed"], "b13.e", lo=169, hi=169)
    oracle.require_exact_int(b13["order2_triangles"]["destroyed"], "b13.t", lo=2028, hi=2028)
    oracle.require_exact_int(b13["order3_tetrahedra"]["destroyed"], "b13.tet", lo=13520, hi=13520)
    oracle.require_exact_int(b13["order4_5cells"]["destroyed"], "b13.c5", lo=63206, hi=63206)
    e16 = sc["era_silo_16_10"]
    oracle.require_exact_int(e16["order4_5cells"]["destroyed"], "e16.c5", lo=61160, hi=61160)

    t3 = p4["t3_cross_millennium_blowup"]
    oracle.require_ok(type(t3) is dict, "PILLAR4_T3", "t3 dict")
    oracle.require_exact_int(t3["cross_obstructions_ranked"], "t3.cnt", lo=12, hi=12)
    oracle.require_ok(oracle.require_bool(t3["sherman_morrison_matches_direct_inversion_on_top1"], "t3.sm") is True, "PILLAR4_T3_SM", "SM check")
    ranked = t3["ranked_edges"]
    oracle.require_ok(type(ranked) is list and len(ranked) == 12, "PILLAR4_T3_LEN", "12 ranked edges")
    for row in ranked:
        oracle.require_exact_int(row["incident_triangles_flipped"], "t3.flip", lo=24, hi=24)
        dk = parse_canonical_rational_str(row["delta_kirchhoff_q"], "t3.dk")
        oracle.require_ok(dk > 0, "PILLAR4_T3_DK", "delta Kirchhoff <= 0")

    return {
        "secondary_audit_passed": True,
        "lean_theorem_count": thm_n,
        "k26_edges": 325,
        "k26_5cells": 65780,
        "t3_top1_pair": ranked[0]["pair"],
    }


def _load_track_artifacts(track_dir: Path) -> tuple[dict[str, Any], str, str, str, str, dict[str, Any]]:
    anchor_raw = read_regular_bytes_capped(track_dir / "s91_tusi_circularep_live_anchor.json", "live_anchor")
    anchor_obj = parse_strict_json_bytes(anchor_raw, "live_anchor", require_canonical=True)
    tc_raw = read_regular_bytes_capped(track_dir / "lean-toolchain", "lean-toolchain", max_bytes=256)
    try:
        tc_text = tc_raw.decode("utf-8", "strict").strip()
    except UnicodeDecodeError as exc:
        raise oracle.S91Error("INVALID_UTF8", "lean-toolchain invalid UTF-8") from exc
    oracle.require_ok(tc_text == oracle.EXPECTED_LEAN_TOOLCHAIN, "TOOLCHAIN_MISMATCH", "unexpected lean-toolchain")
    lake_raw = read_regular_bytes_capped(track_dir / "lakefile.toml", "lakefile.toml", max_bytes=4096)
    lean_res = verify_lean4_file_live(track_dir / "TranshistoricalK26AndTusiCure.lean")
    return (
        anchor_obj,
        oracle.sha256_hex(anchor_raw),
        lean_res["lean_source_sha256"],
        oracle.sha256_hex(tc_raw),
        oracle.sha256_hex(lake_raw),
        lean_res,
    )


def verify_certificate_dict(
    cert: Any,
    *,
    full_replay: bool = True,
    track_dir: Path | None = None,
) -> dict[str, Any]:
    oracle.require_bool(full_replay, "full_replay")
    oracle.require_ok(type(cert) is dict, "INVALID_CERT_TYPE", "certificate must be exact dict")
    oracle.validate_strict_json_tree(cert, "certificate")
    _require_exact_dict(cert, _CERT_KEYS, "certificate")
    oracle.require_ok(cert["schema_version"] == oracle.SCHEMA_VERSION, "SCHEMA_MISMATCH", "cert schema_version")
    oracle.require_ok(cert["track_id"] == oracle.TRACK_ID, "SCHEMA_MISMATCH", "cert track_id")

    p_sha = oracle.require_hex64(cert["payload_sha256"], "payload_sha256")
    c_sha = oracle.require_hex64(cert["certificate_sha256"], "certificate_sha256")
    payload = cert["payload"]
    sec_res = secondary_audit_payload(payload)

    recomputed_p = oracle.sha256_hex(oracle.canonical_json_bytes(payload))
    oracle.require_ok(hmac.compare_digest(p_sha, recomputed_p), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")
    env = {
        "schema_version": cert["schema_version"],
        "track_id": cert["track_id"],
        "payload_sha256": p_sha,
        "payload": payload,
    }
    recomputed_c = oracle.sha256_hex(oracle.canonical_json_bytes(env))
    oracle.require_ok(hmac.compare_digest(c_sha, recomputed_c), "CERT_SHA_MISMATCH", "certificate_sha256 mismatch")

    replayed = False
    lean_live: dict[str, Any] | None = None
    if full_replay:
        root = Path(_THIS_DIR) if track_dir is None else _require_concrete_path(track_dir, "track_dir")
        anchor_obj, a_sha, l_sha, tc_sha, lk_sha, lean_live = _load_track_artifacts(root)
        expected = oracle.build_certificate(
            anchor=anchor_obj,
            anchor_sha256=a_sha,
            lean_source_sha256=l_sha,
            toolchain_sha256=tc_sha,
            lakefile_sha256=lk_sha,
        )
        oracle.require_ok(
            hmac.compare_digest(oracle.canonical_json_bytes(cert), oracle.canonical_json_bytes(expected)),
            "FULL_REPLAY_MISMATCH",
            "certificate does not match pure-Z/Q + Lean 4.36.0 replay",
        )
        replayed = True

    out: dict[str, Any] = {
        "valid": True,
        "full_replay": replayed,
        "payload_sha256": p_sha,
        "certificate_sha256": c_sha,
        "secondary_audit": sec_res,
    }
    if lean_live is not None:
        out["lean_live"] = lean_live
    return out


def write_certificate_file(path: Path, *, track_dir: Path | None = None) -> dict[str, Any]:
    root = Path(_THIS_DIR) if track_dir is None else _require_concrete_path(track_dir, "track_dir")
    anchor_obj, a_sha, l_sha, tc_sha, lk_sha, _ = _load_track_artifacts(root)
    cert = oracle.build_certificate(
        anchor=anchor_obj,
        anchor_sha256=a_sha,
        lean_source_sha256=l_sha,
        toolchain_sha256=tc_sha,
        lakefile_sha256=lk_sha,
    )
    raw = oracle.canonical_json_bytes(cert)
    write_regular_bytes_safe(path, raw, "certificate")
    return {
        "written": True,
        "bytes": len(raw),
        "file_sha256": oracle.sha256_hex(raw),
        "certificate_sha256": cert["certificate_sha256"],
    }


def check_certificate_file(path: Path, *, full_replay: bool = True, track_dir: Path | None = None) -> dict[str, Any]:
    raw = read_regular_bytes_capped(path, "certificate")
    cert = parse_strict_json_bytes(raw, "certificate", require_canonical=True)
    res = verify_certificate_dict(cert, full_replay=full_replay, track_dir=track_dir)
    res["file_sha256"] = oracle.sha256_hex(raw)
    return res


def _parse_cli_args(argv: Any) -> dict[str, Any]:
    oracle.require_ok(type(argv) is list, "INVALID_ARGV", "argv must be exact list")
    mode: str | None = None
    target_path: str | None = None
    want_json = False
    i = 0
    n = len(argv)
    while i < n:
        arg = oracle.require_exact_str(argv[i], "argv")
        oracle.require_ok("\x00" not in arg, "NUL_BYTE_FORBIDDEN", "NUL byte in argv")
        if arg == "--json":
            oracle.require_ok(not want_json, "DUPLICATE_FLAG", "--json repeated")
            want_json = True
            i += 1
        elif arg == "--standalone":
            oracle.require_ok(mode is None, "CONFLICTING_MODE", "conflicting mode flags")
            mode = "standalone"
            i += 1
        elif arg in ("--check", "--write"):
            oracle.require_ok(mode is None, "CONFLICTING_MODE", "conflicting mode flags")
            oracle.require_ok(i + 1 < n, "MISSING_PATH_ARG", f"{arg} requires a path")
            val = oracle.require_exact_str(argv[i + 1], f"{arg} path")
            oracle.require_ok("\x00" not in val, "NUL_BYTE_FORBIDDEN", f"NUL byte in {arg} path")
            oracle.require_ok(len(val) > 0 and not val.startswith("-"), "INVALID_PATH_ARG", f"invalid path {val!r}")
            mode = arg[2:]
            target_path = val
            i += 2
        elif arg.startswith("--check=") or arg.startswith("--write="):
            oracle.require_ok(mode is None, "CONFLICTING_MODE", "conflicting mode flags")
            flag_name, val = arg.split("=", 1)
            oracle.require_ok(len(val) > 0 and not val.startswith("-"), "INVALID_PATH_ARG", f"invalid path {val!r}")
            mode = flag_name[2:]
            target_path = val
            i += 1
        else:
            raise oracle.S91Error("UNKNOWN_FLAG", f"unsupported flag: {arg!r}")
    return {"mode": mode or "default", "target": target_path, "json": want_json}


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv: Any = list(sys.argv[1:]) if argv is None else argv
    try:
        opts = _parse_cli_args(raw_argv)
        mode = opts["mode"]
        if mode == "standalone":
            root = Path(_THIS_DIR)
            anchor_obj, a_sha, l_sha, tc_sha, lk_sha, _ = _load_track_artifacts(root)
            cert = oracle.build_certificate(
                anchor=anchor_obj,
                anchor_sha256=a_sha,
                lean_source_sha256=l_sha,
                toolchain_sha256=tc_sha,
                lakefile_sha256=lk_sha,
            )
            sys.stdout.write(oracle.canonical_json_bytes(cert).decode("ascii"))
            return 0
        if mode == "write":
            res = write_certificate_file(Path(opts["target"]))
            if opts["json"]:
                sys.stdout.write(oracle.canonical_json_bytes(res).decode("ascii"))
            else:
                sys.stdout.write(f"WROTE {res['file_sha256']}\n")
            return 0
        if mode == "check":
            res = check_certificate_file(Path(opts["target"]), full_replay=True)
            if opts["json"]:
                sys.stdout.write(oracle.canonical_json_bytes(res).decode("ascii"))
            else:
                sys.stdout.write(f"OK {res['certificate_sha256']}\n")
            return 0
        res = check_certificate_file(Path(_THIS_DIR) / "s91_transhistorical_k26_certificate.json", full_replay=True)
        if opts["json"]:
            sys.stdout.write(oracle.canonical_json_bytes(res).decode("ascii"))
        else:
            sys.stdout.write(f"OK {res['certificate_sha256']}\n")
        return 0
    except oracle.S91Error as exc:
        err_obj = {"error": True, "code": exc.code, "detail": exc.detail}
        sys.stderr.write(json.dumps(err_obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
