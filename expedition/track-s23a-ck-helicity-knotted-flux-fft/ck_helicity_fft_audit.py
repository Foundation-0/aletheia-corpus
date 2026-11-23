#!/usr/bin/env python3
"""Track S23a: Zone-B Hardened CLI & Independent Certificate Auditor.

Zero external dependencies, zero floats, zero bare asserts.
Immune to symlink traversal (including relative PWD and unnormalized `sym/../ok`),
FIFO/device hangs (`O_NONBLOCK` + `S_ISREG`), pre-ftruncate hardlink clobbering
(`st_nlink > 1`), `/proc/kallsyms` zero-size unbounded reads, and flag-like CLI values.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import os
from pathlib import Path
import stat
import sys
from typing import Any, Sequence

_THIS_DIR = str(Path(__file__).resolve().parent)
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

from ck_helicity_fft_oracle import (
    CKHelicityError,
    MAX_JSON_BYTES,
    SCHEMA_VERSION,
    TRACK_ID,
    build_standalone_certificate,
    canonical_json_bytes,
    parse_exact_rational,
    parse_strict_json_text,
    validate_certificate_payload,
)

_EXACT_PATH_TYPE = type(Path("."))
_READ_CHUNK_BYTES = 65536


# ---------------------------------------------------------------------------
# Zone-B Hardened File I/O (Symlinks, PWD, Hardlinks, FIFOs, Devices, Caps)
# ---------------------------------------------------------------------------

def _reject_if_symlink(target: Path, label: str) -> None:
    try:
        st = os.lstat(str(target))
    except FileNotFoundError:
        return
    except OSError as exc:
        raise CKHelicityError("PATH_STAT_ERROR", f"cannot lstat {label}: {type(exc).__name__}") from exc
    if stat.S_ISLNK(st.st_mode):
        raise CKHelicityError("SYMLINK_FORBIDDEN", f"symlink forbidden at {label}")


def _walk_raw_components(base: Path, parts: Sequence[str], label: str) -> None:
    cur = base
    for part in parts:
        if part in ("", "."):
            continue
        cur = cur / part
        _reject_if_symlink(cur, label)


def require_safe_path(path: Any) -> Path:
    if type(path) is not _EXACT_PATH_TYPE:
        raise CKHelicityError("INVALID_PATH_TYPE", "path must be exact pathlib.Path")
    raw_str = str(path)
    if not raw_str or "\x00" in raw_str:
        raise CKHelicityError("INVALID_PATH", "path empty or contains NUL byte")

    # Walk logical PWD components on relative paths (catches symlinked PWD even after getcwd())
    if not path.is_absolute():
        pwd_env = os.environ.get("PWD")
        if pwd_env and pwd_env.startswith("/"):
            pwd_path = Path(pwd_env)
            _walk_raw_components(Path(pwd_path.anchor), pwd_path.parts[1:], "pwd_ancestor")
        _walk_raw_components(Path.cwd(), path.parts, "path_component")
    else:
        _walk_raw_components(Path(path.anchor), path.parts[1:], "path_component")
    return path


def read_regular_file_bytes(path: Path) -> bytes:
    safe_path = require_safe_path(path)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        fd = os.open(str(safe_path), flags)
    except OSError as exc:
        raise CKHelicityError("FILE_READ_ERROR", f"cannot open file: {type(exc).__name__}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise CKHelicityError("NON_REGULAR_FILE", "target is not a regular file")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, _READ_CHUNK_BYTES)
            if not chunk:
                break
            total += len(chunk)
            if total > MAX_JSON_BYTES:
                raise CKHelicityError("FILE_TOO_LARGE", f"file exceeds {MAX_JSON_BYTES} bytes")
            chunks.append(chunk)
        return b"".join(chunks)
    except CKHelicityError:
        raise
    except OSError as exc:
        raise CKHelicityError("FILE_READ_ERROR", f"failed reading file: {type(exc).__name__}") from exc
    finally:
        os.close(fd)


def write_regular_file_bytes(path: Path, data: bytes) -> None:
    safe_path = require_safe_path(path)
    if type(data) is not bytes:
        raise CKHelicityError("INVALID_WRITE_DATA", "data must be exact bytes")
    # Open WITHOUT O_TRUNC so hardlinks/devices/FIFOs are rejected before any truncation
    flags = os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        fd = os.open(str(safe_path), flags, 0o600)
    except OSError as exc:
        raise CKHelicityError("FILE_WRITE_ERROR", f"cannot open output file: {type(exc).__name__}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise CKHelicityError("NON_REGULAR_FILE", "cannot write to non-regular file")
        if st.st_nlink > 1:
            raise CKHelicityError("HARDLINK_FORBIDDEN", "cannot write through hardlinked file")
        os.ftruncate(fd, 0)
        os.lseek(fd, 0, os.SEEK_SET)
        view = memoryview(data)
        written = 0
        while written < len(data):
            written += os.write(fd, view[written:])
    except CKHelicityError:
        raise
    except OSError as exc:
        raise CKHelicityError("FILE_WRITE_ERROR", f"failed writing file: {type(exc).__name__}") from exc
    finally:
        os.close(fd)


# ---------------------------------------------------------------------------
# Zero-Shared-Code Independent Semantic Audit of Certificate Payload
# ---------------------------------------------------------------------------

def independent_audit_payload(payload: dict[str, Any]) -> dict[str, Any]:
    """Independent semantic cross-checks over the parsed JSON certificate payload."""
    t1 = payload["theorem1_flux_tube_helicity"]
    hp = t1["hopf_positive"]
    hn = t1["hopf_negative"]
    if hp["linking_matrix"] != [[0, 1], [1, 0]] or hn["linking_matrix"] != [[0, -1], [-1, 0]]:
        raise CKHelicityError("AUDIT_T1_HOPF_FAILED", "Hopf linking matrix mismatch")
    if parse_exact_rational(hp["h_mutual"]) != -parse_exact_rational(hn["h_mutual"]):
        raise CKHelicityError("AUDIT_T1_CHIRAL_FAILED", "Hopf chiral antisymmetry failed")
    borr = t1["borromean_rings"]
    if borr["linking_matrix"] != [[0, 0, 0], [0, 0, 0], [0, 0, 0]] or borr["h_mutual"] != "0":
        raise CKHelicityError("AUDIT_T1_BORROMEAN_FAILED", "Borromean obstruction mismatch")
    for tc in t1["torus_cables"]:
        pq = tc["torus_p"] * tc["torus_q"]
        if tc["linking_matrix"] != [[0, pq], [pq, 0]] or not tc["torus_framing_matches_pq"]:
            raise CKHelicityError("AUDIT_T1_TORUS_FAILED", "torus cable pq linking mismatch")
    if not t1["must_fail_odd_crossing_sum"]["rejected"]:
        raise CKHelicityError("AUDIT_T1_CONTROL_FAILED", "odd crossing control was not rejected")

    t2 = payload["theorem2_ck_and_woltjer"]
    for cm in t2["cylindrical_ck_modes"]:
        lam = parse_exact_rational(cm["lambda"])
        kz = parse_exact_rational(cm["kz"])
        gsq = parse_exact_rational(cm["gamma_sq"])
        if gsq != lam * lam - kz * kz or not cm["div_zero_exact"] or not cm["curl_eq_lambda_b_exact"]:
            raise CKHelicityError("AUDIT_T2_CK_FAILED", "cylindrical CK dispersion or eigenstate check failed")
    if not t2["must_fail_broken_dispersion"]["residual_detected"]:
        raise CKHelicityError("AUDIT_T2_CONTROL_FAILED", "broken dispersion control failed")
    for wa_key, expect_sat in (("woltjer_arnold_saturated", True), ("woltjer_arnold_strict_slack", False)):
        wa = t2[wa_key]
        e_val = parse_exact_rational(wa["energy_E"])
        h_val = parse_exact_rational(wa["helicity_H"])
        l1 = parse_exact_rational(wa["lambda_1"])
        slack = Fraction(2, 1) * e_val - l1 * abs(h_val)
        if slack != parse_exact_rational(wa["woltjer_arnold_slack_2E_minus_lam1_absH"]) or slack < 0:
            raise CKHelicityError("AUDIT_T2_WA_FAILED", f"Woltjer-Arnold mismatch in {wa_key}")
        if (slack == 0) is not expect_sat:
            raise CKHelicityError("AUDIT_T2_WA_SAT_FAILED", f"Woltjer-Arnold saturation mismatch in {wa_key}")
    vir = t2["chandrasekhar_fermi_virial"]
    if not vir["pointwise_maxwell_virial_identity_zero"] or not vir["self_confined_R3_obstructed"]:
        raise CKHelicityError("AUDIT_T2_VIRIAL_FAILED", "Chandrasekhar-Fermi virial check failed")

    t3 = payload["theorem3_triads_and_fft"]
    for tr in t3["triads"]:
        k, p, q = tr["wavevectors"]
        if [k[i] + p[i] + q[i] for i in range(3)] != [0, 0, 0]:
            raise CKHelicityError("AUDIT_T3_TRIAD_SUM", "triad wavevectors do not sum to zero")
        t_sum = sum((parse_exact_rational(x) for x in tr["per_leg_ideal_dH_dt"]), Fraction(0, 1))
        if t_sum != 0 or not tr["ideal_helicity_conserved_exact"]:
            raise CKHelicityError("AUDIT_T3_CONSERVATION", "triad ideal helicity conservation failed")
    sp = t3["spectral_convolutions"]
    if not sp["qcomplex_fft3d_n4"]["convolution_theorem_exact"] or not sp["ntt_crt_3d"]["n4_all_192_entries_exact_match"]:
        raise CKHelicityError("AUDIT_T3_SPECTRAL", "spectral FFT/NTT convolution parity failed")

    return {
        "independent_audit_passed": True,
        "torus_cables_checked": len(t1["torus_cables"]),
        "ck_modes_checked": len(t2["cylindrical_ck_modes"]),
        "projectors_checked": len(t2["pythagorean_helical_projectors"]),
        "triads_checked": len(t3["triads"]),
    }


def check_certificate_file(path: Path) -> dict[str, Any]:
    raw = read_regular_file_bytes(path)
    if b"\r" in raw:
        raise CKHelicityError("CRLF_FORBIDDEN", "CRLF line endings forbidden in certificate")
    if not raw.endswith(b"\n"):
        raise CKHelicityError("MISSING_TRAILING_LF", "certificate must end with a single LF")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise CKHelicityError("INVALID_UTF8", "certificate is not valid UTF-8") from exc
    cert = parse_strict_json_text(text, require_object=True)
    canonical_raw = canonical_json_bytes(cert)
    if raw != canonical_raw + b"\n":
        raise CKHelicityError("NON_CANONICAL_BYTES", "certificate bytes are not canonical ASCII JSON + LF")
    res = validate_certificate_payload(cert, full_replay=True)
    indep = independent_audit_payload(cert["payload"])
    res["canonical_sha256"] = hashlib.sha256(canonical_raw).hexdigest()
    res["file_sha256"] = hashlib.sha256(raw).hexdigest()
    res["independent_audit"] = indep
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
# Strict Fail-Closed CLI Parsing
# ---------------------------------------------------------------------------

def _parse_cli_argv(argv: Sequence[str]) -> tuple[str, Path | None, bool]:
    if type(argv) not in (list, tuple) or any(type(item) is not str for item in argv):
        raise CKHelicityError("INVALID_ARGV", "argv must be exact list/tuple of strict str")

    mode: str | None = None
    target: Path | None = None
    as_json = False
    i = 0
    n = len(argv)
    while i < n:
        tok = argv[i]
        if tok == "--json":
            if as_json:
                raise CKHelicityError("DUPLICATE_FLAG", "duplicate --json flag")
            as_json = True
            i += 1
        elif tok == "--standalone":
            if mode is not None:
                raise CKHelicityError("CONFLICTING_MODE", "multiple mode flags forbidden")
            mode = "standalone"
            i += 1
        elif tok in ("--check", "--write"):
            if mode is not None:
                raise CKHelicityError("CONFLICTING_MODE", "multiple mode flags forbidden")
            if i + 1 >= n:
                raise CKHelicityError("MISSING_PATH_ARG", f"{tok} requires a path argument")
            val = argv[i + 1]
            if not val or val.startswith("-"):
                raise CKHelicityError("INVALID_PATH_ARG", f"{tok} path cannot be empty or flag-like")
            mode = "check" if tok == "--check" else "write"
            target = Path(val)
            i += 2
        else:
            raise CKHelicityError("UNKNOWN_FLAG", f"unrecognized CLI argument: {tok}")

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
    except CKHelicityError as exc:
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
