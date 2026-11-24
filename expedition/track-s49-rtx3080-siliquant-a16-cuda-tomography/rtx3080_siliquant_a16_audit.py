"""Zone-B Fail-Closed Verifier & CLI for Track S49 RTX 3080 Siliquant A_16.

Supports:
  --standalone --json       Emit canonical Track S49 certificate to stdout
  --check <cert_path>       Zone-B hardened fail-closed verification of a cert file
  --write <cert_path>       Atomic 0o600 Zone-B write with dual fsync
  --verify-receipts <dir>   Zone-B read & pure-Q verification of live GPU JSON + mlos receipt

Zero floats, zero float() calls, zero bare asserts, zero .isdigit(), zero islink.
"""

from __future__ import annotations

import errno
import hashlib
import json
import math
import os
import secrets as _rand_tokens
import stat
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

_HERE_DIR = str(Path(__file__).resolve().parent)
if _HERE_DIR not in sys.path:
    sys.path.insert(0, _HERE_DIR)

import rtx3080_siliquant_a16_oracle as oracle

MAX_CERT_BYTES = 65536
MAX_RECEIPT_BYTES = 524288
MAX_JSON_DEPTH = 16
MAX_INT_DIGITS = 2000
HEX_LOWER_CHARS = frozenset("0123456789abcdef")

TOP_LEVEL_KEYS = frozenset(
    {
        "schema_version",
        "oracle_module",
        "epistemic_taxonomy",
        "pillar_1_exact_hamming",
        "pillar_2_exact_wire_and_accumulator",
        "pillar_3_sampled_rtx3080_and_anchors",
        "verdict",
        "certificate_sha256",
    }
)
TAXONOMY_KEYS = frozenset({"exact_pillar", "gpu_empirical_pillar", "reference_baselines"})
VERDICT_KEYS = frozenset({"exact_invariants_pass", "sampled_gates_pass", "all_passed"})
HAMMING_KEYS = frozenset(
    {
        "a16_codeword_count",
        "a16_min_distance",
        "a16_all_even_weight",
        "a16_weight_enumerator",
        "a16_kissing_number",
        "a16_single_flip_bijection",
        "a8_codeword_count",
        "a8_min_distance",
        "a8_kissing_number",
        "a8_single_flip_bijection",
    }
)
WIRE_KEYS = frozenset(
    {
        "int8_input_peak",
        "block_h2_unscaled_peak",
        "block_h2_int8_safe",
        "wht4_unscaled_peak",
        "wht8_unscaled_peak",
        "wht16_unscaled_peak",
        "wht8_overflows_int8",
        "wht16_overflows_int8",
        "f64_exact_integer_limit",
        "linf_w64_exact_safe",
        "linf_w65_exceeds_f64",
        "hampack_18b_bound",
        "hampack_18b_max_coord",
        "hampack_18b_max_l1",
        "hampack_18b_f64_safe",
        "hampack_18b_f64_margin",
        "hampack_18b_count_bit_length",
        "hampack_18b_count_fits_136b",
        "hammingindex_72b_bound",
        "hammingindex_72b_max_coord",
        "hammingindex_72b_max_coord_gt_64",
        "hammingindex_72b_max_coord_fits_int8",
        "hammingindex_72b_max_l1",
        "hammingindex_72b_l2_ball_f64_safe",
        "hammingindex_72b_f64_margin",
        "hammingindex_72b_count_bit_length",
        "hammingindex_72b_count_fits_560b",
        "bpw_18b_exact",
        "bpw_72b_exact",
        "bpw_exact_match",
        "weight_bytes_4096x4096",
        "weight_bytes_4096x14336",
        "rtx3080_theoretical_peak_bw_gb_s",
        "rtx3080_peak_4_5_bpw_gweights_s",
        "rtx3080_l2_cache_bytes",
        "hampack_18b_table_bytes",
        "hampack_18b_table_to_l2_ratio",
        "hammingindex_72b_compressed_table_bytes",
        "hammingindex_72b_table_to_l2_ratio",
    }
)
SAMPLED_KEYS = frozenset(
    {
        "oracle_class",
        "measured_live_model_weights",
        "provenance_digests",
        "ac_vs_battery_bf16_gain_ratio",
        "zero_spill_standalone_a16_gain_ratio",
        "gemv_4096x14336_preenc_pct_triad",
        "gemv_4096x14336_block_h2_dp4a_pct_triad",
        "preenc_over_a16_h16_speedup",
        "preenc_over_e8_wht8_speedup",
        "preenc_over_hampack_18b_gemv_speedup",
        "preenc_over_hammingindex_72b_gemv_speedup",
        "hampack_18b_gpu_over_cpu_1core_speedup",
        "hammingindex_72b_gpu_over_cpu_1core_speedup",
        "preenc_gemv_over_cpu_1core_speedup",
        "regime1_a16_h16_over_axis_kl_ratio",
        "regime1_e8_h8_over_axis_kl_ratio",
        "regime2_a16_h16_over_axis_kl_ratio",
        "regime2_e8_h8_over_axis_kl_ratio",
        "calib3b_real_over_plain_kl_ratio",
        "calib3b_colproxy_over_plain_kl_ratio",
        "calib3b_p5_rand_retention_a16",
        "calib3b_colproxy_retention_a16",
        "calib3b_spearman_real",
        "calib3b_spearman_colproxy",
        "sampled_gates",
    }
)
DIGEST_KEYS = frozenset(
    {
        "cuda_source_sha256",
        "empirical_json_sha256",
        "mlos_file_sha256",
        "mlos_receipt_sha256",
    }
)
SAMPLED_GATE_KEYS = frozenset(
    {
        "ac_bf16_exceeds_battery",
        "zero_spill_beats_spill",
        "preenc_exceeds_95pct_triad",
        "block_h2_dp4a_exceeds_95pct_triad",
        "preenc_over_100x_hampack_18b",
        "preenc_over_1000x_hammingindex_72b",
        "regime1_coherent_axis_beats_hadamard",
        "regime2_spikes_hadamard_beats_axis",
        "calib3b_strict_order_real_rand_plain_proxy",
        "calib3b_p5_below_70pct",
        "calib3b_colproxy_negative_retention",
        "calib3b_spearman_sign_flip",
    }
)

WIRE_FRAC_KEYS = frozenset(
    {
        "hampack_18b_f64_margin",
        "hammingindex_72b_f64_margin",
        "bpw_18b_exact",
        "bpw_72b_exact",
        "rtx3080_theoretical_peak_bw_gb_s",
        "rtx3080_peak_4_5_bpw_gweights_s",
        "hampack_18b_table_to_l2_ratio",
        "hammingindex_72b_table_to_l2_ratio",
    }
)
SAMPLED_FRAC_KEYS = frozenset(
    {
        "ac_vs_battery_bf16_gain_ratio",
        "zero_spill_standalone_a16_gain_ratio",
        "gemv_4096x14336_preenc_pct_triad",
        "gemv_4096x14336_block_h2_dp4a_pct_triad",
        "preenc_over_a16_h16_speedup",
        "preenc_over_e8_wht8_speedup",
        "preenc_over_hampack_18b_gemv_speedup",
        "preenc_over_hammingindex_72b_gemv_speedup",
        "hampack_18b_gpu_over_cpu_1core_speedup",
        "hammingindex_72b_gpu_over_cpu_1core_speedup",
        "preenc_gemv_over_cpu_1core_speedup",
        "regime1_a16_h16_over_axis_kl_ratio",
        "regime1_e8_h8_over_axis_kl_ratio",
        "regime2_a16_h16_over_axis_kl_ratio",
        "regime2_e8_h8_over_axis_kl_ratio",
        "calib3b_real_over_plain_kl_ratio",
        "calib3b_colproxy_over_plain_kl_ratio",
        "calib3b_p5_rand_retention_a16",
        "calib3b_colproxy_retention_a16",
        "calib3b_spearman_real",
        "calib3b_spearman_colproxy",
    }
)


class AuditError(ValueError):
    """Fail-closed Zone-B audit error carrying a structured error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _is_plain_int(val: Any) -> bool:
    return type(val) is int


def _is_plain_bool(val: Any) -> bool:
    return type(val) is bool


def _is_hex64(val: Any) -> bool:
    return type(val) is str and len(val) == 64 and all(ch in HEX_LOWER_CHARS for ch in val)


def _walk_dir_nofollow(parts: tuple[str, ...], is_abs: bool) -> int:
    """Open a directory path by walking every component with O_DIRECTORY | O_NOFOLLOW."""
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    if is_abs:
        cur_fd = os.open("/", flags)
        walk_parts = parts[1:]
    else:
        cur_fd = os.open(".", flags)
        walk_parts = parts

    try:
        for comp in walk_parts:
            if comp == ".":
                continue
            try:
                nxt_fd = os.open(comp, flags, dir_fd=cur_fd)
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    raise AuditError("SYMLINK_FORBIDDEN", f"symlink ancestor component: {comp}") from None
                if exc.errno == errno.ENOTDIR:
                    try:
                        if stat.S_ISLNK(os.lstat(comp, dir_fd=cur_fd).st_mode):
                            raise AuditError("SYMLINK_FORBIDDEN", f"symlink ancestor component: {comp}") from None
                    except OSError:
                        pass
                raise AuditError("DIR_OPEN_FAILED", f"cannot open directory component {comp}: {exc.strerror}") from None
            os.close(cur_fd)
            cur_fd = nxt_fd
    except Exception:
        os.close(cur_fd)
        raise
    return cur_fd


def _open_parent_dir_nofollow(path: Path) -> tuple[int, str]:
    """Walk parent components with O_DIRECTORY | O_NOFOLLOW from root or cwd."""
    if not path.parts:
        raise AuditError("EMPTY_PATH", "empty file path")
    name = path.name
    if not name or name in (".", ".."):
        raise AuditError("INVALID_BASENAME", "path must reference a regular file basename")
    return _walk_dir_nofollow(path.parent.parts, path.is_absolute()), name


def _open_dir_nofollow(dir_path: Path) -> int:
    """Open an existing directory with O_DIRECTORY | O_NOFOLLOW across all ancestors."""
    return _walk_dir_nofollow(dir_path.parts, dir_path.is_absolute())


def _read_regular_bytes_in_dir(dir_fd: int, name: str, max_bytes: int) -> bytes:
    """Fail-closed Zone-B regular-file read anchored on dir_fd with streaming size cap."""
    open_flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    try:
        fd = os.open(name, open_flags, dir_fd=dir_fd)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise AuditError("SYMLINK_FORBIDDEN", f"symlink target rejected: {name}") from None
        raise AuditError("FILE_OPEN_FAILED", f"cannot open {name}: {exc.strerror}") from None

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise AuditError("NON_REGULAR_FILE", f"target is not a regular file: {name}")
        if st.st_nlink != 1:
            raise AuditError("HARDLINK_FORBIDDEN", f"hardlinked target rejected (nlink={st.st_nlink})")
        if st.st_size > max_bytes:
            raise AuditError("FILE_TOO_LARGE", f"file exceeds {max_bytes} byte cap")

        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 8192)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise AuditError("FILE_TOO_LARGE", f"stream exceeded {max_bytes} byte cap")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def read_regular_file_bytes(path: Path, max_bytes: int = MAX_CERT_BYTES) -> bytes:
    """Read a regular file safely under Zone-B dir_fd NOFOLLOW guards."""
    dir_fd, name = _open_parent_dir_nofollow(path)
    try:
        return _read_regular_bytes_in_dir(dir_fd, name, max_bytes)
    finally:
        os.close(dir_fd)


def write_certificate_atomic(path: Path, payload: dict[str, Any]) -> str:
    """Write canonical JSON certificate atomically at mode 0o600 with dual fsync."""
    raw = oracle.canonical_json_bytes(payload)
    dir_fd, name = _open_parent_dir_nofollow(path)
    tmp_name = f".{name}.tmp.{_rand_tokens.token_hex(8)}"
    tmp_created = False
    try:
        try:
            existing = os.lstat(name, dir_fd=dir_fd)
        except FileNotFoundError:
            existing = None
        if existing is not None:
            if stat.S_ISLNK(existing.st_mode):
                raise AuditError("SYMLINK_FORBIDDEN", f"refusing to overwrite symlink: {name}")
            if not stat.S_ISREG(existing.st_mode):
                raise AuditError("NON_REGULAR_FILE", f"refusing to overwrite non-regular target: {name}")
            if existing.st_nlink != 1:
                raise AuditError("HARDLINK_FORBIDDEN", f"refusing to overwrite hardlinked file: {name}")

        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o600,
            dir_fd=dir_fd,
        )
        tmp_created = True
        try:
            os.fchmod(fd, 0o600)
            view = memoryview(raw)
            written = 0
            while written < len(view):
                n = os.write(fd, view[written:])
                if n <= 0:
                    raise AuditError("SHORT_WRITE", "os.write returned non-positive count")
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)

        os.replace(tmp_name, name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_created = False
        os.fsync(dir_fd)
        return hashlib.sha256(raw).hexdigest()
    except AuditError:
        if tmp_created:
            os.unlink(tmp_name, dir_fd=dir_fd)
        raise
    except OSError as exc:
        if tmp_created:
            os.unlink(tmp_name, dir_fd=dir_fd)
        raise AuditError("ATOMIC_WRITE_FAILED", f"write failed: {exc.strerror}") from None
    finally:
        os.close(dir_fd)


def _reject_float(_token: str) -> Any:
    raise AuditError("FLOAT_FORBIDDEN", "floating-point JSON token rejected in certificate")


def _reject_constant(token: str) -> Any:
    raise AuditError("CONSTANT_FORBIDDEN", f"non-standard JSON constant rejected: {token}")


def _unique_object_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise AuditError("DUPLICATE_KEY", f"duplicate JSON key rejected: {key}")
        out[key] = val
    return out


def parse_strict_certificate_bytes(raw: bytes) -> dict[str, Any]:
    """Parse raw UTF-8 certificate bytes rejecting floats, duplicates, and non-ASCII/CRLF."""
    if not raw.endswith(b"\n") or b"\r" in raw:
        raise AuditError("NON_CANONICAL_FORMAT", "certificate must be LF-terminated without CR")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise AuditError("INVALID_UTF8", "certificate is not valid UTF-8") from None
    try:
        parsed = json.loads(
            text,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_unique_object_pairs,
        )
    except AuditError:
        raise
    except (json.JSONDecodeError, ValueError) as exc:
        raise AuditError("JSON_PARSE_ERROR", str(exc)) from None
    if type(parsed) is not dict:
        raise AuditError("INVALID_ROOT", "certificate root must be a JSON object")
    if oracle.canonical_json_bytes(parsed) != raw:
        raise AuditError("NON_CANONICAL_BYTES", "certificate bytes are not canonical JSON")
    return parsed


def _validate_json_tree(node: Any, depth: int = 0) -> None:
    """Strictly validate exact JSON types (no subclasses, no floats, bounded depth/digits)."""
    if depth > MAX_JSON_DEPTH:
        raise AuditError("DEPTH_EXCEEDED", "JSON nesting depth exceeded")
    t = type(node)
    if t is dict:
        for k, v in node.items():
            if type(k) is not str:
                raise AuditError("INVALID_KEY_TYPE", "dict keys must be exact str")
            _validate_json_tree(v, depth + 1)
    elif t is list:
        for item in node:
            _validate_json_tree(item, depth + 1)
    elif t is int:
        if node.bit_length() > MAX_INT_DIGITS * 4:
            raise AuditError("INT_TOO_LARGE", "integer magnitude exceeded bound")
    elif t is bool or t is str:
        return
    else:
        raise AuditError("INVALID_VALUE_TYPE", f"forbidden value type: {t.__name__}")


def _parse_frac_pair(pair: Any, field: str) -> Fraction:
    if type(pair) is not list or len(pair) != 2:
        raise AuditError("INVALID_FRACTION_PAIR", f"{field} must be a 2-element [num, den] list")
    num, den = pair
    if not _is_plain_int(num) or not _is_plain_int(den) or den <= 0:
        raise AuditError("INVALID_FRACTION_PAIR", f"{field} requires plain ints with den > 0")
    if math.gcd(abs(num), den) != 1:
        raise AuditError("UNREDUCED_FRACTION", f"{field} fraction is not reduced")
    return Fraction(num, den)


def secondary_audit_payload(payload: dict[str, Any]) -> None:
    """Schema-safe independent structural + algebraic audit without full replay."""
    _validate_json_tree(payload)
    if frozenset(payload.keys()) != TOP_LEVEL_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "top-level certificate keyset mismatch")
    if payload["schema_version"] != oracle.SCHEMA_VERSION:
        raise AuditError("SCHEMA_VERSION_MISMATCH", "unexpected schema_version")
    if payload["oracle_module"] != oracle.ORACLE_MODULE_NAME:
        raise AuditError("ORACLE_MODULE_MISMATCH", "unexpected oracle_module")

    cert_sha = payload["certificate_sha256"]
    if not _is_hex64(cert_sha):
        raise AuditError("INVALID_DIGEST", "certificate_sha256 must be 64 lowercase hex chars")
    body = {k: v for k, v in payload.items() if k != "certificate_sha256"}
    recomputed = hashlib.sha256(oracle.canonical_json_bytes(body)).hexdigest()
    if recomputed != cert_sha:
        raise AuditError("DIGEST_MISMATCH", "certificate_sha256 does not match payload")

    tax = payload["epistemic_taxonomy"]
    if type(tax) is not dict or frozenset(tax.keys()) != TAXONOMY_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "epistemic_taxonomy keyset mismatch")
    if (
        tax["exact_pillar"] != "exact"
        or tax["gpu_empirical_pillar"] != "sampled"
        or tax["reference_baselines"] != "anchor"
    ):
        raise AuditError("TAXONOMY_TAMPER", "epistemic_taxonomy values tampered")

    ham = payload["pillar_1_exact_hamming"]
    if type(ham) is not dict or frozenset(ham.keys()) != HAMMING_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "pillar_1_exact_hamming keyset mismatch")
    if (
        ham["a16_codeword_count"] != 2048
        or ham["a16_min_distance"] != 4
        or ham["a16_all_even_weight"] is not True
        or ham["a16_kissing_number"] != 2272
        or ham["a16_single_flip_bijection"] is not True
        or ham["a8_codeword_count"] != 16
        or ham["a8_min_distance"] != 4
        or ham["a8_kissing_number"] != 240
        or ham["a8_single_flip_bijection"] is not True
    ):
        raise AuditError("HAMMING_INVARIANT_FAIL", "extended Hamming invariant failed")
    we = ham["a16_weight_enumerator"]
    expected_we = {"0": 1, "4": 140, "6": 448, "8": 870, "10": 448, "12": 140, "16": 1}
    if we != expected_we:
        raise AuditError("HAMMING_ENUMERATOR_FAIL", "A_16 weight enumerator mismatch")

    wire = payload["pillar_2_exact_wire_and_accumulator"]
    if type(wire) is not dict or frozenset(wire.keys()) != WIRE_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "pillar_2_exact_wire_and_accumulator keyset mismatch")
    wire_fracs = {k: _parse_frac_pair(wire[k], k) for k in WIRE_FRAC_KEYS}
    if (
        wire["int8_input_peak"] != 39
        or wire["block_h2_unscaled_peak"] != 78
        or wire["block_h2_int8_safe"] is not True
        or wire["wht4_unscaled_peak"] != 156
        or wire["wht8_unscaled_peak"] != 312
        or wire["wht16_unscaled_peak"] != 624
        or wire["wht8_overflows_int8"] is not True
        or wire["wht16_overflows_int8"] is not True
        or wire["f64_exact_integer_limit"] != (1 << 53)
        or wire["linf_w64_exact_safe"] is not True
        or wire["linf_w65_exceeds_f64"] is not True
        or wire["hampack_18b_bound"] != oracle.EXPECTED_HAMPACK_18B_BOUND
        or wire["hampack_18b_max_coord"] != 34
        or wire["hampack_18b_max_l1"] != 196
        or wire["hampack_18b_f64_safe"] is not True
        or wire["hampack_18b_count_bit_length"] != 136
        or wire["hampack_18b_count_fits_136b"] is not True
        or wire["hammingindex_72b_bound"] != oracle.EXPECTED_HAMMINGINDEX_72B_BOUND
        or wire["hammingindex_72b_max_coord"] != 72
        or wire["hammingindex_72b_max_coord_gt_64"] is not True
        or wire["hammingindex_72b_max_coord_fits_int8"] is not True
        or wire["hammingindex_72b_max_l1"] != 816
        or wire["hammingindex_72b_l2_ball_f64_safe"] is not True
        or wire["hammingindex_72b_count_bit_length"] != 560
        or wire["hammingindex_72b_count_fits_560b"] is not True
        or wire["bpw_exact_match"] is not True
        or wire["weight_bytes_4096x4096"] != 9437184
        or wire["weight_bytes_4096x14336"] != 33030144
        or wire["rtx3080_l2_cache_bytes"] != 4194304
        or wire["hampack_18b_table_bytes"] != 30615552
        or wire["hammingindex_72b_compressed_table_bytes"] != 24380664
        or wire_fracs["bpw_18b_exact"] != Fraction(9, 2)
        or wire_fracs["bpw_72b_exact"] != Fraction(9, 2)
        or wire_fracs["rtx3080_theoretical_peak_bw_gb_s"] != Fraction(48008, 125)
        or wire_fracs["rtx3080_peak_4_5_bpw_gweights_s"] != Fraction(768128, 1125)
        or wire_fracs["hampack_18b_f64_margin"] <= 40
        or wire_fracs["hammingindex_72b_f64_margin"] <= 10
        or wire_fracs["hampack_18b_table_to_l2_ratio"] <= 7
        or wire_fracs["hammingindex_72b_table_to_l2_ratio"] <= 5
    ):
        raise AuditError("WIRE_ACCUMULATOR_INVARIANT_FAIL", "wire/accumulator invariant failed")

    samp = payload["pillar_3_sampled_rtx3080_and_anchors"]
    if type(samp) is not dict or frozenset(samp.keys()) != SAMPLED_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "pillar_3_sampled_rtx3080_and_anchors keyset mismatch")
    if samp["oracle_class"] != "sampled" or samp["measured_live_model_weights"] is not False:
        raise AuditError("SAMPLED_TAG_FAIL", "sampled epistemic honesty tag mismatch")

    digs = samp["provenance_digests"]
    if type(digs) is not dict or frozenset(digs.keys()) != DIGEST_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "provenance_digests keyset mismatch")
    if (
        digs["cuda_source_sha256"] != oracle.EXPECTED_CUDA_SOURCE_SHA256
        or digs["empirical_json_sha256"] != oracle.EXPECTED_EMPIRICAL_JSON_SHA256
        or digs["mlos_file_sha256"] != oracle.EXPECTED_MLOS_FILE_SHA256
        or digs["mlos_receipt_sha256"] != oracle.EXPECTED_MLOS_RECEIPT_SHA256
    ):
        raise AuditError("PROVENANCE_DIGEST_FAIL", "provenance digest mismatch")

    gates = samp["sampled_gates"]
    if type(gates) is not dict or frozenset(gates.keys()) != SAMPLED_GATE_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "sampled_gates keyset mismatch")
    if not all(gates[k] is True for k in SAMPLED_GATE_KEYS):
        raise AuditError("SAMPLED_GATE_FAIL", "one or more sampled gates did not pass")

    samp_fracs = {k: _parse_frac_pair(samp[k], k) for k in SAMPLED_FRAC_KEYS}
    if (
        samp_fracs["ac_vs_battery_bf16_gain_ratio"] <= 1
        or samp_fracs["zero_spill_standalone_a16_gain_ratio"] <= 1
        or samp_fracs["gemv_4096x14336_preenc_pct_triad"] <= 95
        or samp_fracs["gemv_4096x14336_block_h2_dp4a_pct_triad"] <= 95
        or samp_fracs["preenc_over_a16_h16_speedup"] <= 2
        or samp_fracs["preenc_over_e8_wht8_speedup"] <= 2
        or samp_fracs["preenc_over_hampack_18b_gemv_speedup"] <= 100
        or samp_fracs["preenc_over_hammingindex_72b_gemv_speedup"] <= 1000
        or samp_fracs["hampack_18b_gpu_over_cpu_1core_speedup"] <= 100
        or samp_fracs["hammingindex_72b_gpu_over_cpu_1core_speedup"] <= 20
        or samp_fracs["preenc_gemv_over_cpu_1core_speedup"] <= 50000
        or samp_fracs["regime1_a16_h16_over_axis_kl_ratio"] <= 1
        or samp_fracs["regime1_e8_h8_over_axis_kl_ratio"] <= 1
        or samp_fracs["regime2_a16_h16_over_axis_kl_ratio"] >= 1
        or samp_fracs["regime2_e8_h8_over_axis_kl_ratio"] >= 1
        or samp_fracs["calib3b_real_over_plain_kl_ratio"] >= 1
        or samp_fracs["calib3b_colproxy_over_plain_kl_ratio"] <= 1
        or samp_fracs["calib3b_p5_rand_retention_a16"] >= Fraction(7, 10)
        or samp_fracs["calib3b_colproxy_retention_a16"] >= 0
        or samp_fracs["calib3b_spearman_real"] <= 0
        or samp_fracs["calib3b_spearman_colproxy"] >= 0
    ):
        raise AuditError("SAMPLED_RATIO_FAIL", "sampled empirical ratio invariant failed")

    verd = payload["verdict"]
    if type(verd) is not dict or frozenset(verd.keys()) != VERDICT_KEYS:
        raise AuditError("SCHEMA_KEY_MISMATCH", "verdict keyset mismatch")
    if (
        verd["exact_invariants_pass"] is not True
        or verd["sampled_gates_pass"] is not True
        or verd["all_passed"] is not True
    ):
        raise AuditError("VERDICT_FAIL", "certificate verdict is not all_passed=True")


def verify_certificate_payload(payload: dict[str, Any], full_replay: bool = True) -> dict[str, Any]:
    """Verify certificate structurally (secondary_audit_payload) and optionally via full replay."""
    secondary_audit_payload(payload)
    if full_replay:
        expected = oracle.build_certificate()
        if payload != expected:
            raise AuditError("REPLAY_MISMATCH", "payload diverges from deterministic oracle replay")
    return {
        "valid": True,
        "full_replay": full_replay,
        "certificate_sha256": payload["certificate_sha256"],
    }


def verify_certificate_file(path: Path, full_replay: bool = True) -> dict[str, Any]:
    """Read and verify a Zone-B certificate file."""
    raw = read_regular_file_bytes(path, max_bytes=MAX_CERT_BYTES)
    payload = parse_strict_certificate_bytes(raw)
    result = verify_certificate_payload(payload, full_replay=full_replay)
    result["file_sha256"] = hashlib.sha256(raw).hexdigest()
    return result


def verify_receipts_directory(dir_path: Path) -> dict[str, Any]:
    """Read live empirical JSON, mlos receipt, and CUDA source via Zone-B dir_fd and verify in Q."""
    dir_fd = _open_dir_nofollow(dir_path)
    try:
        emp_raw = _read_regular_bytes_in_dir(
            dir_fd, "rtx3080_siliquant_a16_empirical_results.json", MAX_RECEIPT_BYTES
        )
        mlos_raw = _read_regular_bytes_in_dir(
            dir_fd, "mlos_zone_b_receipt.json", MAX_CERT_BYTES
        )
        cu_raw = _read_regular_bytes_in_dir(
            dir_fd, "rtx3080_siliquant_a16_kernels.cu", MAX_RECEIPT_BYTES
        )
    finally:
        os.close(dir_fd)

    try:
        emp_obj = json.loads(
            emp_raw.decode("utf-8"),
            parse_float=Fraction,
            parse_constant=_reject_constant,
            object_pairs_hook=_unique_object_pairs,
        )
        mlos_obj = json.loads(
            mlos_raw.decode("utf-8"),
            parse_float=Fraction,
            parse_constant=_reject_constant,
            object_pairs_hook=_unique_object_pairs,
        )
    except AuditError:
        raise
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        raise AuditError("RECEIPT_PARSE_ERROR", str(exc)) from None

    if type(emp_obj) is not dict or type(mlos_obj) is not dict:
        raise AuditError("RECEIPT_ROOT_INVALID", "receipt JSON roots must be objects")

    res = oracle.verify_live_receipts(
        emp_obj,
        mlos_obj,
        hashlib.sha256(emp_raw).hexdigest(),
        hashlib.sha256(mlos_raw).hexdigest(),
        hashlib.sha256(cu_raw).hexdigest(),
    )
    if not res["all_verified"]:
        raise AuditError("RECEIPT_VERIFICATION_FAILED", json.dumps(res["checks"], sort_keys=True))
    return res


def _validate_path_arg(raw_arg: str) -> Path:
    if not raw_arg or raw_arg.startswith("-"):
        raise AuditError("INVALID_CLI_PATH", f"path argument must not be empty or flag-like: {raw_arg}")
    return Path(raw_arg)


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    try:
        if args == [] or args == ["--standalone", "--json"]:
            cert = oracle.build_certificate()
            sys.stdout.buffer.write(oracle.canonical_json_bytes(cert))
            return 0
        if len(args) == 2 and args[0] == "--check":
            res = verify_certificate_file(_validate_path_arg(args[1]), full_replay=True)
            sys.stdout.buffer.write(oracle.canonical_json_bytes(res))
            return 0
        if len(args) == 2 and args[0] == "--write":
            cert = oracle.build_certificate()
            file_sha = write_certificate_atomic(_validate_path_arg(args[1]), cert)
            out = {"written": True, "file_sha256": file_sha, "certificate_sha256": cert["certificate_sha256"]}
            sys.stdout.buffer.write(oracle.canonical_json_bytes(out))
            return 0
        if len(args) == 2 and args[0] == "--verify-receipts":
            res = verify_receipts_directory(_validate_path_arg(args[1]))
            sys.stdout.buffer.write(oracle.canonical_json_bytes(res))
            return 0
        raise AuditError(
            "USAGE_ERROR",
            "expected [--standalone --json] | [--check PATH] | [--write PATH] | [--verify-receipts DIR]",
        )
    except AuditError as exc:
        err = {"valid": False, "error_code": exc.code, "error": exc.message}
        sys.stderr.buffer.write(oracle.canonical_json_bytes(err))
        return 2


if __name__ == "__main__":
    sys.exit(main())
