#!/usr/bin/env python3
"""Track S38 (Portal 36): Zone-B Hardened CLI, Deterministic Replay & Secondary Algebraic Auditor.

Zero external dependencies, zero AST floats, zero float() calls, zero bare
asserts, zero .isdigit(), zero mathematical RNG (secrets.token_hex(8) used
solely for collision-free atomic temp file naming under concurrent writers).

Provides full pure-Q deterministic replay and secondary algebraic cross-checking
with atomic per-component dir_fd (openat + O_NOFOLLOW | O_DIRECTORY) traversal,
dir_fd PWD symlink check, 65536-byte streaming capped reads, locked + random +
bounded EEXIST retry 0o600 atomic writes with os.fsync(tmp_fd), pre-replace
fstat(tmp_fd).st_nlink == 1 guard, target st_nlink <= 1 check, os.replace(...,
dir_fd), directory os.fsync(dfd), deleted-CWD CWD_UNAVAILABLE handling, lone
UTF-16 surrogate rejection, and strict zero-abbreviation CLI parsing.
"""
from __future__ import annotations

import errno
from fractions import Fraction
import hashlib
import os
from pathlib import Path
import secrets
import stat
import sys
import threading
from typing import Any, Sequence

_THIS_DIR = str(Path(__file__).resolve().parent)
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from silq_boundary_calculus_oracle import (
    HARD_MAX_BYTES_CAP,
    MAX_JSON_BYTES,
    SCHEMA_VERSION,
    SilqBoundaryError,
    TRACK_ID,
    build_standalone_certificate,
    canonical_json_bytes,
    parse_exact_rational,
    parse_strict_json_text,
    require_int,
    validate_certificate_payload,
)

_EXACT_PATH_TYPE = type(Path("."))
_READ_CHUNK_BYTES = 65536
_TMP_LOCK = threading.Lock()
_TMP_COUNTER = 0
_TMP_MAX_ATTEMPTS = 32


# ---------------------------------------------------------------------------
# Zone-B Hardened Atomic dir_fd File I/O (TOCTOU, PWD, Hardlinks, Surrogates)
# ---------------------------------------------------------------------------

def _require_utf8_str(raw: str, label: str) -> str:
    try:
        raw.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise SilqBoundaryError("INVALID_UTF8_SURROGATE", f"{label} contains lone UTF-16 surrogate") from exc
    return raw


def _step_dir_fd_chain(start_fd: int, components: Sequence[str], label: str) -> int:
    """Atomically traverse directory components via openat(O_RDONLY|O_DIRECTORY|O_NOFOLLOW)."""
    dfd = start_fd
    for comp in components:
        try:
            nxt = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dfd)
        except OSError as exc:
            if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                try:
                    is_sym = stat.S_ISLNK(os.lstat(comp, dir_fd=dfd).st_mode)
                except OSError:
                    is_sym = True
                os.close(dfd)
                if is_sym:
                    raise SilqBoundaryError("SYMLINK_FORBIDDEN", f"symlink forbidden at {label}") from exc
                raise SilqBoundaryError("PATH_STAT_ERROR", f"non-directory ancestor at {label}") from exc
            os.close(dfd)
            raise SilqBoundaryError("FILE_IO_ERROR", f"cannot traverse {label}: {type(exc).__name__}") from exc
        os.close(dfd)
        dfd = nxt
    return dfd


def _check_pwd_no_symlinks() -> None:
    pwd_env = os.environ.get("PWD")
    if not pwd_env or not pwd_env.startswith("/"):
        return
    _require_utf8_str(pwd_env, "PWD")
    pwd_parts = [p for p in Path(pwd_env).parts[1:] if p not in ("", ".")]
    try:
        root_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY)
    except OSError as exc:
        raise SilqBoundaryError("CWD_UNAVAILABLE", f"cannot open root: {type(exc).__name__}") from exc
    end_fd = _step_dir_fd_chain(root_fd, pwd_parts, "pwd_ancestor")
    os.close(end_fd)


def _open_parent_dir_fd(path: Any) -> tuple[int, str]:
    """Validate exact Path and atomically pin parent dir_fd against TOCTOU swaps."""
    if type(path) is not _EXACT_PATH_TYPE:
        raise SilqBoundaryError("INVALID_PATH_TYPE", "path must be exact pathlib.Path")
    raw_str = str(path)
    if "\x00" in raw_str:
        raise SilqBoundaryError("INVALID_PATH", "path contains NUL byte")
    _require_utf8_str(raw_str, "path")

    if path.is_absolute():
        raw_parts = [p for p in path.parts[1:] if p not in ("", ".")]
        try:
            start_fd = os.open(path.anchor, os.O_RDONLY | os.O_DIRECTORY)
        except OSError as exc:
            raise SilqBoundaryError("FILE_IO_ERROR", f"cannot open root anchor: {type(exc).__name__}") from exc
    else:
        try:
            os.getcwd()
            start_fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
        except OSError as exc:
            raise SilqBoundaryError("CWD_UNAVAILABLE", f"current working directory unavailable: {type(exc).__name__}") from exc
        try:
            _check_pwd_no_symlinks()
        except SilqBoundaryError:
            os.close(start_fd)
            raise
        raw_parts = [p for p in path.parts if p not in ("", ".")]

    if not raw_parts or raw_parts[-1] == "..":
        os.close(start_fd)
        raise SilqBoundaryError("NON_REGULAR_FILE", "target path names a directory")

    dfd = _step_dir_fd_chain(start_fd, raw_parts[:-1], "path_component")
    return dfd, raw_parts[-1]


def require_safe_path(path: Any) -> Path:
    """Verify exact Path type, CWD/PWD safety, ancestor traversal, and non-symlink leaf."""
    dfd, leaf = _open_parent_dir_fd(path)
    try:
        try:
            st = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            return path
        except OSError as exc:
            raise SilqBoundaryError("PATH_STAT_ERROR", f"cannot lstat target: {type(exc).__name__}") from exc
        if stat.S_ISLNK(st.st_mode):
            raise SilqBoundaryError("SYMLINK_FORBIDDEN", "symlink forbidden at leaf")
        return path
    finally:
        os.close(dfd)


def read_regular_bytes_capped(path: Path, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    """Stream regular file in bounded 65536-byte chunks via dir_fd + O_NOFOLLOW."""
    cap = require_int(max_bytes, "max_bytes", lo=1, hi=HARD_MAX_BYTES_CAP)
    dfd, leaf = _open_parent_dir_fd(path)
    fd = -1
    try:
        try:
            fd = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise SilqBoundaryError("SYMLINK_FORBIDDEN", "symlink forbidden at leaf") from exc
            raise SilqBoundaryError("FILE_READ_ERROR", f"cannot open file: {type(exc).__name__}") from exc
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SilqBoundaryError("NON_REGULAR_FILE", "target is not a regular file")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, _READ_CHUNK_BYTES)
            if not chunk:
                break
            total += len(chunk)
            if total > cap:
                raise SilqBoundaryError("FILE_TOO_LARGE", f"file exceeds {cap} bytes")
            chunks.append(chunk)
        return b"".join(chunks)
    except SilqBoundaryError:
        raise
    except OSError as exc:
        raise SilqBoundaryError("FILE_READ_ERROR", f"failed reading file: {type(exc).__name__}") from exc
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def write_regular_file_bytes(path: Path, payload: bytes) -> None:
    """Thread-safe atomic 0o600 dir_fd write with EEXIST retry, fsync, and st_nlink guards."""
    global _TMP_COUNTER
    if type(payload) is not bytes:
        raise SilqBoundaryError("INVALID_WRITE_DATA", "payload must be exact bytes")
    dfd, leaf = _open_parent_dir_fd(path)
    tmp_fd = -1
    created_tmp = False
    tmp_name = ""
    try:
        try:
            st = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st = None
        except OSError as exc:
            raise SilqBoundaryError("FILE_WRITE_ERROR", f"cannot stat target: {type(exc).__name__}") from exc
        if st is not None:
            if stat.S_ISLNK(st.st_mode):
                raise SilqBoundaryError("SYMLINK_FORBIDDEN", "cannot write to symlink target")
            if not stat.S_ISREG(st.st_mode):
                raise SilqBoundaryError("NON_REGULAR_FILE", "cannot write to non-regular file")
            if st.st_nlink > 1:
                raise SilqBoundaryError("HARDLINK_FORBIDDEN", "cannot write through hardlinked file")

        try:
            for _ in range(_TMP_MAX_ATTEMPTS):
                with _TMP_LOCK:
                    _TMP_COUNTER += 1
                    seq = _TMP_COUNTER
                cand = f".s38_silq_tmp_{os.getpid()}_{seq}_{secrets.token_hex(8)}"
                try:
                    tmp_fd = os.open(
                        cand,
                        os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_NONBLOCK,
                        0o600,
                        dir_fd=dfd,
                    )
                    tmp_name = cand
                    created_tmp = True
                    break
                except FileExistsError:
                    continue
            if not created_tmp:
                raise SilqBoundaryError("TEMP_RETRY_EXHAUSTED", "exhausted atomic temp file retries")
            view = memoryview(payload)
            written = 0
            while written < len(payload):
                written += os.write(tmp_fd, view[written:])
            os.fsync(tmp_fd)
            if os.fstat(tmp_fd).st_nlink != 1:
                raise SilqBoundaryError("HARDLINK_FORBIDDEN", "temp file hardlinked before replace")
            os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
            created_tmp = False
            os.close(tmp_fd)
            tmp_fd = -1
            os.fsync(dfd)
        except SilqBoundaryError:
            raise
        except OSError as exc:
            raise SilqBoundaryError("FILE_WRITE_ERROR", f"failed atomic write: {type(exc).__name__}") from exc
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if created_tmp:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


# ---------------------------------------------------------------------------
# Secondary Algebraic Cross-Check Over All 4 Mathematical Pillars
# ---------------------------------------------------------------------------

def secondary_audit_payload(payload: Any) -> dict[str, Any]:
    """Schema-safe secondary algebraic cross-check across all 4 Portal 36 pillars."""
    if type(payload) is not dict:
        raise SilqBoundaryError("AUDIT_PAYLOAD_TYPE", "payload must be strict dict")
    if payload.get("all_verified") is not True:
        raise SilqBoundaryError("AUDIT_ALL_VERIFIED_FALSE", "payload.all_verified must be True")

    try:
        # Pillar 1: Dyadic cyclotomic Clifford+T engine
        p1 = payload["pillar1_cyclotomic_clifford_t"]
        gcerts = p1["gate_certifications"]
        if [g["gate"] for g in gcerts] != ["X", "Y", "Z", "H", "S", "T", "CNOT", "CZ", "CCX"]:
            raise SilqBoundaryError("AUDIT_P1_GATES", "all 9 canonical Clifford+T gates required")
        if [require_int(g["dim"], "gate.dim") for g in gcerts] != [2, 2, 2, 2, 2, 2, 4, 4, 8]:
            raise SilqBoundaryError("AUDIT_P1_GATE_DIMS", "canonical gate dimensions mismatch")
        if not all((g["is_unitary"], g["is_dyadic"]) == (True, True) for g in gcerts):
            raise SilqBoundaryError("AUDIT_P1_UNITARY", "all 9 gates must be unitary and dyadic")
        rels = p1["group_relations_verified"]
        if len(rels) != 14 or not all(v is True for v in rels.values()):
            raise SilqBoundaryError("AUDIT_P1_RELATIONS", "all 14 Clifford+T group relations must hold")
        wits = p1["born_witnesses"]
        if len(wits) != 4 or not all(
            (
                parse_exact_rational(w["sum_q"]),
                parse_exact_rational(w["sum_sqrt2"]),
                w["all_born_nonneg"],
                w["all_dyadic"],
            ) == (Fraction(1, 1), Fraction(0, 1), True, True)
            for w in wits.values()
        ):
            raise SilqBoundaryError("AUDIT_P1_BORN", "all 4 Born witnesses must sum to exact (1, 0)")
        if p1["must_fail_non_unitary_rejected"] is not True:
            raise SilqBoundaryError("AUDIT_P1_NONUNITARY", "non-unitary negative control must be rejected")

        # Pillar 2: Executable Silq static type-checker
        p2 = payload["pillar2_silq_static_typechecker"]
        vprogs = p2["valid_programs"]
        fprogs = p2["must_fail_programs"]
        if (require_int(p2["valid_program_count"], "valid_program_count"), len(vprogs)) != (6, 6):
            raise SilqBoundaryError("AUDIT_P2_VALID_COUNT", "must certify all 6 valid Silq programs")
        if len({r["name"] for r in vprogs}) != 6 or not all(r["well_typed"] is True for r in vprogs):
            raise SilqBoundaryError("AUDIT_P2_VALID_TYPED", "all 6 distinct valid Silq programs must typecheck")
        if (require_int(p2["must_fail_program_count"], "must_fail_program_count"), len(fprogs)) != (7, 7):
            raise SilqBoundaryError("AUDIT_P2_FAIL_COUNT", "must certify all 7 must-fail Silq programs")
        if len({r["name"] for r in fprogs}) != 7 or not all(
            (r["well_typed"], r["type_error_code"]) == (False, r["expected_error_code"]) for r in fprogs
        ):
            raise SilqBoundaryError("AUDIT_P2_FAIL_REJECTED", "all 7 distinct must-fail programs must reject cleanly")
        if vprogs[2]["synthesized_uncomputations"] != ["CCX(a,b,tmp)"]:
            raise SilqBoundaryError("AUDIT_P2_UNCOMP", "Toffoli lifted automatic uncomputation missing")

        # Pillar 3: Exact uncomputation vs dropped-garbage partial trace
        p3 = payload["pillar3_uncomputation_partial_trace"]
        dj_c = p3["deutsch_jozsa_uncomputed_clean"]
        dj_g = p3["deutsch_jozsa_dropped_garbage"]
        gr_c = p3["toffoli_grover_uncomputed_clean"]
        gr_g = p3["toffoli_grover_dropped_garbage"]
        if (
            require_int(dj_c["dim"], "dj_c.dim"),
            parse_exact_rational(dj_c["purity_Tr_rho_sq"]),
            parse_exact_rational(dj_c["linear_entropy_S_L"]),
            dj_c["diagonal_probabilities"],
        ) != (2, Fraction(1, 1), Fraction(0, 1), ["0", "1"]):
            raise SilqBoundaryError("AUDIT_P3_DJ_CLEAN", "DJ uncomputed witness must have purity 1 and P(|1>)=1")
        if (
            require_int(dj_g["dim"], "dj_g.dim"),
            parse_exact_rational(dj_g["purity_Tr_rho_sq"]),
            parse_exact_rational(dj_g["linear_entropy_S_L"]),
            dj_g["diagonal_probabilities"],
        ) != (2, Fraction(1, 2), Fraction(1, 2), ["1/2", "1/2"]):
            raise SilqBoundaryError("AUDIT_P3_DJ_GARBAGE", "DJ garbage witness must have purity 1/2 and P=[1/2,1/2]")
        if (
            require_int(gr_c["dim"], "gr_c.dim"),
            parse_exact_rational(gr_c["purity_Tr_rho_sq"]),
            parse_exact_rational(gr_c["linear_entropy_S_L"]),
            gr_c["diagonal_probabilities"],
        ) != (4, Fraction(1, 1), Fraction(0, 1), ["0", "0", "0", "1"]):
            raise SilqBoundaryError("AUDIT_P3_GROVER_CLEAN", "Toffoli-Grover uncomputed witness must have purity 1 and P(|11>)=1")
        if (
            require_int(gr_g["dim"], "gr_g.dim"),
            parse_exact_rational(gr_g["purity_Tr_rho_sq"]),
            parse_exact_rational(gr_g["linear_entropy_S_L"]),
            gr_g["diagonal_probabilities"],
        ) != (4, Fraction(5, 8), Fraction(3, 8), ["1/8", "1/8", "1/8", "5/8"]):
            raise SilqBoundaryError("AUDIT_P3_GROVER_GARBAGE", "Toffoli-Grover garbage witness must have purity 5/8 and S_L=3/8")

        # Pillar 4: Landauer erasure vs reversible Toffoli & nested-simulation table
        p4 = payload["pillar4_landauer_nested_simulation"]
        and_s = p4["irreversible_and_2_to_1"]
        if (
            and_s["is_bijection"],
            require_int(and_s["two_pow_N_H_X_given_Y"], "and.pow"),
            and_s["erasure_bracket_verified"],
        ) != (False, 27, True):
            raise SilqBoundaryError("AUDIT_P4_LANDAUER_AND", "AND Landauer erasure witness mismatch")
        ccx_s = p4["reversible_toffoli_3_to_3"]
        if (
            ccx_s["is_bijection"],
            ccx_s["involution_verified"],
            require_int(ccx_s["two_pow_N_H_X_given_Y"], "ccx.pow"),
        ) != (True, True, 1):
            raise SilqBoundaryError("AUDIT_P4_TOFFOLI", "Toffoli reversible bijection witness mismatch")
        tbl = p4["nested_simulation_table_n1_to_n20"]
        if [require_int(r["n_qubits"], "n_qubits") for r in tbl] != list(range(1, 21)):
            raise SilqBoundaryError("AUDIT_P4_SIM_N", "nested simulation table must cover exact n=1..20")
        if not all(
            (
                require_int(r["hilbert_dim_2n"], "dim"),
                require_int(r["cyclotomic_q_components_4x2n"], "qcomps"),
                require_int(r["density_matrix_entries_4n"], "rho"),
            ) == (1 << r["n_qubits"], 4 * (1 << r["n_qubits"]), 1 << (2 * r["n_qubits"]))
            for r in tbl
        ):
            raise SilqBoundaryError("AUDIT_P4_SIM_SCALING", "nested simulation scaling mismatch")
        if p4["algebraic_group_isomorphic_l0_l2"] is not True:
            raise SilqBoundaryError("AUDIT_P4_ISO", "Level-0/Level-2 unitary group isomorphism missing")
    except SilqBoundaryError:
        raise
    except (KeyError, TypeError, AttributeError) as exc:
        raise SilqBoundaryError("AUDIT_SCHEMA_ERROR", f"malformed payload structure: {type(exc).__name__}") from exc

    return {
        "secondary_audit_passed": True,
        "pillars_checked": 4,
        "gates_checked": len(gcerts),
        "valid_silq_programs_checked": len(vprogs),
        "must_fail_silq_programs_checked": len(fprogs),
        "nested_simulation_rows_checked": len(tbl),
    }


def check_certificate_file(path: Path) -> dict[str, Any]:
    raw = read_regular_bytes_capped(path)
    if b"\r" in raw:
        raise SilqBoundaryError("CRLF_FORBIDDEN", "CRLF line endings forbidden in certificate")
    if not raw.endswith(b"\n"):
        raise SilqBoundaryError("MISSING_TRAILING_LF", "certificate must end with a single LF")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise SilqBoundaryError("INVALID_UTF8", "certificate is not valid UTF-8") from exc
    cert = parse_strict_json_text(text, require_object=True)
    canonical_raw = canonical_json_bytes(cert)
    if raw != canonical_raw + b"\n":
        raise SilqBoundaryError("NON_CANONICAL_BYTES", "certificate bytes are not canonical ASCII JSON + LF")
    res = validate_certificate_payload(cert, full_replay=True)
    sec = secondary_audit_payload(cert["payload"])
    res["canonical_sha256"] = hashlib.sha256(canonical_raw).hexdigest()
    res["file_sha256"] = hashlib.sha256(raw).hexdigest()
    res["secondary_audit"] = sec
    return res


def write_certificate_file(path: Path) -> dict[str, Any]:
    cert = build_standalone_certificate()
    canonical_raw = canonical_json_bytes(cert)
    raw = canonical_raw + b"\n"
    write_regular_file_bytes(path, raw)
    return {
        "written": True,
        "schema": SCHEMA_VERSION,
        "track_id": TRACK_ID,
        "payload_sha256": cert["payload_sha256"],
        "certificate_sha256": cert["certificate_sha256"],
        "file_sha256": hashlib.sha256(raw).hexdigest(),
    }


# ---------------------------------------------------------------------------
# Strict Zero-Abbreviation Fail-Closed CLI Parsing
# ---------------------------------------------------------------------------

def _validate_cli_path_value(flag: str, val: str) -> Path:
    _require_utf8_str(val, f"{flag}.path")
    if not val or val.startswith("-"):
        raise SilqBoundaryError("INVALID_PATH_ARG", f"{flag} path cannot be empty or flag-like")
    return Path(val)


def _parse_cli_argv(argv: Sequence[str]) -> tuple[str, Path | None, bool]:
    if type(argv) not in (list, tuple) or any(type(item) is not str for item in argv):
        raise SilqBoundaryError("INVALID_ARGV", "argv must be exact list/tuple of strict str")

    mode: str | None = None
    target: Path | None = None
    as_json = False
    i = 0
    n = len(argv)
    while i < n:
        tok = _require_utf8_str(argv[i], "argv")
        if tok == "--json":
            if as_json:
                raise SilqBoundaryError("DUPLICATE_FLAG", "duplicate --json flag")
            as_json = True
            i += 1
        elif tok == "--standalone":
            if mode is not None:
                raise SilqBoundaryError("CONFLICTING_MODE", "multiple mode flags forbidden")
            mode = "standalone"
            i += 1
        elif tok in ("--check", "--write"):
            if mode is not None:
                raise SilqBoundaryError("CONFLICTING_MODE", "multiple mode flags forbidden")
            if i + 1 >= n:
                raise SilqBoundaryError("MISSING_PATH_ARG", f"{tok} requires a path argument")
            mode = "check" if tok == "--check" else "write"
            target = _validate_cli_path_value(tok, argv[i + 1])
            i += 2
        elif tok.startswith("--check=") or tok.startswith("--write="):
            if mode is not None:
                raise SilqBoundaryError("CONFLICTING_MODE", "multiple mode flags forbidden")
            flag_name, raw_val = tok.split("=", 1)
            mode = "check" if flag_name == "--check" else "write"
            target = _validate_cli_path_value(flag_name, raw_val)
            i += 1
        else:
            raise SilqBoundaryError("UNKNOWN_FLAG", f"unrecognized CLI argument: {tok}")

    if mode is None:
        mode = "standalone"
    return mode, target, as_json


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv: Any = sys.argv[1:] if argv is None else argv
    try:
        mode, target, as_json = _parse_cli_argv(raw_argv)
        if mode == "standalone":
            out: dict[str, Any] = build_standalone_certificate()
        elif mode == "write":
            out = write_certificate_file(target)  # type: ignore[arg-type]
        else:
            out = check_certificate_file(target)  # type: ignore[arg-type]
    except SilqBoundaryError as exc:
        err = {"valid": False, "error_code": exc.code, "error_message": exc.message}
        sys.stderr.write(canonical_json_bytes(err).decode("ascii") + "\n")
        return 2

    if as_json:
        sys.stdout.write(canonical_json_bytes(out).decode("ascii") + "\n")
    else:
        sys.stdout.write(
            f"OK {SCHEMA_VERSION} payload_sha256={out['payload_sha256']} "
            f"certificate_sha256={out['certificate_sha256']}\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
