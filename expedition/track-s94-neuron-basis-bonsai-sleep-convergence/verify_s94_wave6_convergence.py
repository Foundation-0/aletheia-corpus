#!/usr/bin/env python3
"""
Track S94 Hardened Zone-B Verifier, Read-Only Pin Auditor & R10+ Lean 4.36.0 Gate.

Supports:
  --standalone --json       Compute canonical certificate and print to stdout
  --write <cert.json>       Atomically write canonical 0o600 certificate JSON via dir_fd + fsync
  --check <cert.json>       Fail-closed Zone-B verification of certificate JSON on disk
  --verify-lean <file>      R10+ static Lean 4 audit + live Lean 4.36.0 --stdin kernel check
  --verify-pins             Verify all 10 upstream certs (--expedition-root) and/or 12 Wave-6
                            snapshots (--wave6-root) strictly read-only on disk

Zero floats, zero bare asserts, zero external dependencies, zero RNG.
"""
from __future__ import annotations

import argparse
import errno
from fractions import Fraction
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
from typing import Any

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from s94_wave6_convergence_oracle import (
    EXPECTED_LEAN_SHA256,
    EXPECTED_LEAN_THEOREMS,
    LEAN_FILE_NAME,
    LEAN_TOOLCHAIN,
    NOVELTY_TIER,
    ORACLE_CLASS,
    SCHEMA_VERSION,
    TRACK_ID,
    UPSTREAM_CERT_PINS,
    WAVE6_SNAPSHOT_PINS,
    build_certificate_envelope,
    canonical_json_bytes,
    dec_str,
    q_str,
    require_ok,
)

MAX_JSON_BYTES = 1_048_576
MAX_JSON_DEPTH = 48
MAX_INT_BITS = 2048
MAX_INT_DIGITS = 617
_READ_CHUNK = 65_536
_EXACT_PATH_TYPES = (Path, type(Path()))

REQUIRED_CERT_KEYS = frozenset({"schema_version", "track_id", "payload_sha256", "certificate_sha256", "payload"})
REQUIRED_PAYLOAD_KEYS = frozenset(
    {
        "track_id",
        "oracle_class",
        "novelty_tier",
        "all_pillars_verified",
        "pillar_1_privileged_neuron_basis",
        "pillar_2_bonsai_magnitude_roofline",
        "pillar_3_sleep_trilogy_consolidation",
        "pillar_4_provenance_and_lean4",
    }
)
_PAYLOAD_BOOL_KEYS = frozenset(
    {
        "all_diagonals_flattened",
        "all_five_ablations_rejected",
        "all_five_gates_pass",
        "all_off_diagonals_uniform_abs",
        "all_pillars_verified",
        "all_theorems_universally_quantified",
        "all_verified",
        "anchored_to_outcomes",
        "bonsai_below_residency_cliff",
        "calibrated_strictly_better_in_expectation",
        "cross_session_persistence",
        "fits_in_gpu_hot_cache",
        "fully_gpu_resident",
        "gate1_sleep_loop_contractive",
        "gate2_forgetting_budgeted",
        "gate3_outcome_anchored",
        "gate4_anti_goodhart_clean",
        "gate5_memory_residency_ok",
        "k1_is_idempotent",
        "k2_is_involution",
        "k2_is_isometry",
        "n0_prior_art_anchored",
        "n1_exact_synthesis_verified",
        "overconfident_wins_on_y1",
        "relp_rs_adjoint_exact",
        "zero_dataset_copies_in_expedition",
    }
)
HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z")
_CANON_INT_RE = re.compile(r"\A(?:0|-?[1-9][0-9]*)\Z")
_CANON_POS_INT_RE = re.compile(r"\A[1-9][0-9]*\Z")

# R10+ Strict Static Lean 4 Scanner (Comment-Only Strip + Quote/Guillemet Ban + End-Anchored decide)
_LEAN_QUOTE_OR_GUILLEMET_RE = re.compile(r'["\'«»]')
_LEAN_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|"
    r"ofReduceBool|ofReduceNat|trustCompiler|mkSorry|"
    r"elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|"
    r"notation|prefix|infix|infixl|infixr|postfix|"
    r"initialize|builtin_initialize|opaque|dbg_trace|throwError|"
    r"run_cmd|run_meta|interpolatedStr)\b"
)
_LEAN_PARTIAL_RE = re.compile(r"(?<!\.)\bpartial\s+(?:def|instance|abbrev|theorem)\b")
_LEAN_DECIDE_NATIVE_RE = re.compile(
    r"(?<!\w)\+\s*native\b|\bnative\s*:=(?!\s*(?:Bool\.)?false\s*(?:[),}]|\Z))|"
    r"\bDecide(?:Config|\.Config)\b|\bdecide\s*\(\s*(?:config|revert)\b"
)
_LEAN_SKIP_TC_RE = re.compile(
    r"\bdebug\s*\.\s*(?:skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry)\b"
)
_LEAN_EVAL_SPOOF_RE = re.compile(
    r"#(?:eval!?|reduce|exit)\b|"
    r"#print\s+(?!axioms\s+(?!example\b|def\b|theorem\b|lemma\b)[A-Za-z0-9_.]+\s*(?:\n|\Z))"
)
_LEAN_ATTR_ESCAPE_RE = re.compile(
    r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:extern|implemented_by|export|csimp)\b"
)
_LEAN_IMPORT_RE = re.compile(
    r"(?:^|\n)\s*(?:(?:public|private|meta)\s+)*import\s+([A-Za-z0-9_.]+)"
)
_ZERO_AXIOM_LINE_RE = re.compile(r"\A'([A-Za-z0-9_.]+)' does not depend on any axioms\Z")
_DEPENDS_AXIOM_LINE_RE = re.compile(r"\A'([A-Za-z0-9_.]+)' depends on axioms: \[([A-Za-z0-9_., ]+)\]\Z")
_ALLOWED_LEAN_AXIOMS = frozenset({"propext"})


# ---------------------------------------------------------------------------
# Strict Zone-B Zero-Float JSON, Rational & Digest Primitives
# ---------------------------------------------------------------------------

def _is_sha256_hex(val: Any) -> bool:
    return type(val) is str and bool(HEX64_RE.match(val))


def parse_canonical_q(val: Any, code: str) -> Fraction:
    """Parse strict canonical reduced rational string ('0', '-3', '71/8'); rejects '-0', '01', '2/4', '3/1'."""
    require_ok(type(val) is str, code)
    if "/" not in val:
        require_ok(bool(_CANON_INT_RE.match(val)), code)
        return Fraction(int(val), 1)
    parts = val.split("/")
    require_ok(len(parts) == 2, code)
    n_s, d_s = parts
    require_ok(bool(_CANON_INT_RE.match(n_s)) and bool(_CANON_POS_INT_RE.match(d_s)), code)
    num, den = int(n_s), int(d_s)
    require_ok(den >= 2 and math.gcd(abs(num), den) == 1, code)
    return Fraction(num, den)


def _check_json_tree(root: Any) -> None:
    """Iterative exact-type JSON tree validator (blocks subclasses, huge ints, surrogates, cycles, DoS)."""
    active: set[int] = set()
    frames: list[tuple[Any, int, bool]] = [(root, 0, False)]
    while frames:
        obj, depth, is_exit = frames.pop()
        if is_exit:
            active.discard(obj)
            continue
        require_ok(depth <= MAX_JSON_DEPTH, "JSON_MAX_DEPTH_EXCEEDED")
        t = type(obj)
        if obj is None or t is bool:
            continue
        if t is int:
            require_ok(obj.bit_length() <= MAX_INT_BITS, "JSON_INT_TOO_LARGE")
            continue
        if t is str:
            require_ok("\x00" not in obj, "JSON_NUL_IN_STRING")
            for ch in obj:
                c = ord(ch)
                require_ok(not (0xD800 <= c <= 0xDFFF), "JSON_LONE_SURROGATE")
            continue
        if t is list:
            oid = id(obj)
            require_ok(oid not in active, "JSON_CYCLE")
            active.add(oid)
            frames.append((oid, depth, True))
            for item in obj:
                frames.append((item, depth + 1, False))
            continue
        if t is dict:
            oid = id(obj)
            require_ok(oid not in active, "JSON_CYCLE")
            active.add(oid)
            frames.append((oid, depth, True))
            for k, v in obj.items():
                require_ok(type(k) is str, "JSON_NON_STRING_KEY")
                frames.append((k, depth + 1, False))
                frames.append((v, depth + 1, False))
            continue
        raise ValueError(f"JSON_DISALLOWED_TYPE:{t.__name__}")


def _no_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, f"JSON_DUPLICATE_KEY:{k}")
        out[k] = v
    return out


def _parse_capped_int(token: str) -> int:
    digits = token[1:] if token.startswith("-") else token
    require_ok(len(digits) <= MAX_INT_DIGITS, "JSON_INT_TOO_LARGE")
    val = int(token)
    require_ok(val.bit_length() <= MAX_INT_BITS, "JSON_INT_TOO_LARGE")
    return val


def _forbid_float(token: str) -> Any:
    raise ValueError(f"JSON_FLOAT_FORBIDDEN:{token}")


def _forbid_constant(token: str) -> Any:
    raise ValueError(f"JSON_CONSTANT_FORBIDDEN:{token}")


def parse_strict_json_bytes(raw: bytes) -> dict[str, Any]:
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN")
    require_ok(b"\x00" not in raw, "NUL_BYTE_IN_JSON")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError("INVALID_UTF8") from exc
    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_no_dup_keys,
            parse_int=_parse_capped_int,
            parse_float=_forbid_float,
            parse_constant=_forbid_constant,
        )
    except ValueError:
        raise
    except RecursionError as exc:
        raise ValueError("JSON_MAX_DEPTH_EXCEEDED") from exc
    require_ok(type(parsed) is dict, "JSON_ROOT_NOT_OBJECT")
    _check_json_tree(parsed)
    require_ok(raw == canonical_json_bytes(parsed), "NON_CANONICAL_JSON_BYTES")
    return parsed


def exact_typed_equal(lhs: Any, rhs: Any) -> bool:
    stack: list[tuple[Any, Any]] = [(lhs, rhs)]
    while stack:
        a, b = stack.pop()
        if type(a) is not type(b):
            return False
        if type(a) is dict:
            if len(a) != len(b):
                return False
            for k, va in a.items():
                if k not in b:
                    return False
                stack.append((va, b[k]))
        elif type(a) is list:
            if len(a) != len(b):
                return False
            for va, vb in zip(a, b):
                stack.append((va, vb))
        elif a != b:
            return False
    return True


# ---------------------------------------------------------------------------
# Hardened dir_fd File I/O (PWD Symlink, FIFO, Hardlink, 0o600 Atomic Write)
# ---------------------------------------------------------------------------

def _validate_path(path: Any) -> None:
    require_ok(type(path) in _EXACT_PATH_TYPES, "INVALID_PATH_TYPE")
    raw = str(path)
    require_ok("\x00" not in raw, "INVALID_PATH")
    for ch in raw:
        require_ok(not (0xD800 <= ord(ch) <= 0xDFFF), "INVALID_PATH_SURROGATE")


def _check_pwd_no_symlinks() -> None:
    pwd = os.environ.get("PWD")
    if pwd is None or not os.path.isabs(pwd):
        return
    for ch in pwd:
        require_ok(not (0xD800 <= ord(ch) <= 0xDFFF), "INVALID_PWD_SURROGATE")
    cur_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY)
    try:
        for comp in Path(pwd).parts[1:]:
            try:
                nxt = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=cur_fd)
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise ValueError(f"SYMLINK_IN_PATH:{comp}") from exc
                return
            os.close(cur_fd)
            cur_fd = nxt
    finally:
        os.close(cur_fd)


def _open_parent_dir_fd(path: Path) -> tuple[int, str]:
    _validate_path(path)
    is_abs = path.is_absolute()
    if not is_abs:
        _check_pwd_no_symlinks()
    parts = path.parts[1:] if is_abs else path.parts
    require_ok(len(parts) >= 1 and parts[-1] not in ("", ".", ".."), "INVALID_PATH")
    ancestors, leaf = parts[:-1], parts[-1]
    cur_fd = os.open("/" if is_abs else ".", os.O_RDONLY | os.O_DIRECTORY)
    try:
        for comp in ancestors:
            try:
                nxt = os.open(comp, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=cur_fd)
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise ValueError(f"SYMLINK_IN_PATH:{comp}") from exc
                raise ValueError(f"INVALID_PARENT_DIR:{comp}") from exc
            os.close(cur_fd)
            cur_fd = nxt
        return cur_fd, leaf
    except BaseException:
        os.close(cur_fd)
        raise


def read_regular_file_bytes(path: Path, *, max_bytes: int = MAX_JSON_BYTES) -> bytes:
    dir_fd, leaf = _open_parent_dir_fd(path)
    fd = -1
    try:
        try:
            fd = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise ValueError(f"SYMLINK_IN_PATH:{leaf}") from exc
            raise ValueError(f"FILE_OPEN_ERROR:{leaf}") from exc
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE")
        require_ok(st.st_nlink == 1, "HARDLINK_FORBIDDEN")
        require_ok(st.st_size <= max_bytes, "FILE_TOO_LARGE")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, _READ_CHUNK)
            if not chunk:
                break
            total += len(chunk)
            require_ok(total <= max_bytes, "FILE_TOO_LARGE")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dir_fd)


def atomic_write_0600(path: Path, data: bytes) -> None:
    dir_fd, leaf = _open_parent_dir_fd(path)
    tmp_name = ""
    fd = -1
    try:
        try:
            st_ex = os.lstat(leaf, dir_fd=dir_fd)
            require_ok(not stat.S_ISLNK(st_ex.st_mode), "SYMLINK_IN_PATH")
            require_ok(stat.S_ISREG(st_ex.st_mode), "TARGET_NOT_REGULAR")
            require_ok(st_ex.st_nlink == 1, "HARDLINK_FORBIDDEN")
        except FileNotFoundError:
            pass
        tmp_name = f".{leaf}.{secrets.token_hex(8)}.tmp"
        fd = os.open(tmp_name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600, dir_fd=dir_fd)
        os.fchmod(fd, 0o600)
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            if n <= 0:
                raise OSError("SHORT_WRITE")
            written += n
        os.fsync(fd)
        st_tmp = os.fstat(fd)
        require_ok(st_tmp.st_nlink == 1, "TMP_HARDLINK_DETECTED")
        os.close(fd)
        fd = -1
        try:
            st_re = os.lstat(leaf, dir_fd=dir_fd)
            require_ok(not stat.S_ISLNK(st_re.st_mode), "SYMLINK_IN_PATH")
        except FileNotFoundError:
            pass
        os.replace(tmp_name, leaf, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_name = ""
        os.fsync(dir_fd)
    finally:
        if fd >= 0:
            os.close(fd)
        if tmp_name:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        os.close(dir_fd)


# ---------------------------------------------------------------------------
# Genuine Non-Hollow Independent Semantic Auditor (SEC & FR0)
# ---------------------------------------------------------------------------

def _req_dict(val: Any, code: str) -> dict[str, Any]:
    require_ok(type(val) is dict, code)
    return val


def _req_list(val: Any, code: str) -> list[Any]:
    require_ok(type(val) is list, code)
    return val


def _req_int(val: Any, code: str) -> int:
    require_ok(type(val) is int, code)
    return val


def _audit_pillar_1_semantics(p1: dict[str, Any]) -> None:
    require_ok(p1.get("all_verified") is True, "P1_NOT_VERIFIED")
    h8 = _req_dict(p1.get("hadamard_h8_skewed_d8"), "P1_H8_NOT_DICT")
    require_ok(h8.get("order") == 8, "P1_H8_ORDER")
    require_ok(parse_canonical_q(h8.get("spike_alpha_q"), "P1_H8_ALPHA") == Fraction(8, 1), "P1_H8_ALPHA_VAL")
    require_ok(h8.get("commutator_nonzero_entries") == 14 and h8.get("commutator_total_entries") == 64, "P1_H8_COMM")
    require_ok(h8.get("all_diagonals_flattened") is True and h8.get("all_off_diagonals_uniform_abs") is True, "P1_H8_FLAT")
    require_ok(parse_canonical_q(h8.get("smeared_diagonal_q"), "P1_H8_DIAG") == Fraction(15, 8), "P1_H8_DIAG_VAL")
    require_ok(parse_canonical_q(h8.get("off_diagonal_abs_q"), "P1_H8_OFF") == Fraction(7, 8), "P1_H8_OFF_VAL")
    require_ok(parse_canonical_q(h8.get("unweighted_mse_q"), "P1_H8_UNW") == Fraction(1, 1), "P1_H8_UNW_VAL")
    require_ok(parse_canonical_q(h8.get("true_importance_mse_q"), "P1_H8_IMP") == Fraction(71, 8), "P1_H8_IMP_VAL")

    iso = _req_dict(p1.get("hadamard_h8_isotropic_control"), "P1_ISO_NOT_DICT")
    require_ok(iso.get("commutator_nonzero_entries") == 0, "P1_ISO_COMM")
    require_ok(parse_canonical_q(iso.get("true_importance_mse_q"), "P1_ISO_IMP") == Fraction(1, 1), "P1_ISO_IMP_VAL")

    ladder = _req_list(p1.get("hadamard_o_k_smearing_ladder"), "P1_LADDER_NOT_LIST")
    require_ok(len(ladder) == 4, "P1_LADDER_LEN")
    for row, exp_k in zip(ladder, (2, 4, 8, 16)):
        rd = _req_dict(row, "P1_LADDER_ROW")
        require_ok(rd.get("order") == exp_k, "P1_LADDER_ORDER")
        require_ok(rd.get("commutator_nonzero_entries") == 2 * (exp_k - 1), "P1_LADDER_COMM")
        exp_imp = Fraction(exp_k * exp_k + exp_k - 1, exp_k)
        require_ok(parse_canonical_q(rd.get("true_importance_mse_q"), "P1_LADDER_IMP") == exp_imp, "P1_LADDER_IMP_VAL")

    perm = _req_dict(p1.get("axis_aligned_perm_control"), "P1_PERM_NOT_DICT")
    require_ok(perm.get("off_diagonal_leakage") == 0 and perm.get("s70_swiglu_perm_max_abs_diff") == 0, "P1_PERM_LEAK")
    require_ok(perm.get("s59_a16_rho_axis") == 1 and perm.get("s59_a16_rho_h16") == 4, "P1_S59_RHO")
    require_ok(parse_canonical_q(perm.get("importance_mse_ratio_q"), "P1_PERM_MSE") == Fraction(1, 1), "P1_PERM_MSE_VAL")

    hh = _req_dict(p1.get("householder_reflection_dpi_witness"), "P1_HH_NOT_DICT")
    d_list = _req_list(hh.get("axis_d_q"), "P1_HH_AXIS")
    require_ok(len(d_list) == 4, "P1_HH_AXIS_LEN")
    d_vals = [parse_canonical_q(x, "P1_HH_AXIS_Q") for x in d_list]
    require_ok(sum((x * x for x in d_vals), Fraction(0)) == Fraction(1, 1), "P1_HH_UNIT")
    require_ok(hh.get("k2_is_involution") is True and hh.get("k2_is_isometry") is True, "P1_HH_K2")
    require_ok(hh.get("k1_is_idempotent") is True, "P1_HH_K1")
    fb = parse_canonical_q(hh.get("frob_norm_sq_before_q"), "P1_HH_FB")
    fa = parse_canonical_q(hh.get("frob_norm_sq_after_q"), "P1_HH_FA")
    fd = parse_canonical_q(hh.get("global_frob_delta_q"), "P1_HH_FD")
    require_ok(fb > 0 and fa == fb and fd == 0, "P1_HH_ZERO_FROB_DELTA")
    require_ok(parse_canonical_q(hh.get("diff_matrix_frob_sq_q"), "P1_HH_DF") > 0, "P1_HH_DIFF_NONZERO")
    require_ok(hh.get("diff_matrix_exact_rank") == 1, "P1_HH_RANK1")
    require_ok(parse_canonical_q(hh.get("dpi_spectral_concentration_q"), "P1_HH_DPI") == Fraction(1, 1), "P1_HH_DPI_VAL")
    qn = _req_int(hh.get("qwen3_8b_total_neurons"), "P1_QWEN_N")
    require_ok(qn == 442368 and hh.get("qwen3_8b_poles") == 2 * qn, "P1_QWEN_COUNTS")
    require_ok(parse_canonical_q(hh.get("qwen3_8b_100neuron_dpi_conc_q"), "P1_QWEN_CONC") == Fraction(qn, 100), "P1_QWEN_CONC_VAL")
    require_ok(hh.get("relp_rs_adjoint_exact") is True, "P1_RELP_ADJOINT")
    require_ok(
        parse_canonical_q(hh.get("relp_rs_adjoint_lhs_q"), "P1_RELP_LHS")
        == parse_canonical_q(hh.get("relp_rs_adjoint_rhs_q"), "P1_RELP_RHS"),
        "P1_RELP_EQ",
    )


def _audit_pillar_2_semantics(p2: dict[str, Any]) -> None:
    require_ok(p2.get("all_verified") is True, "P2_NOT_VERIFIED")
    ba = _req_dict(p2.get("bonsai25_primary_anchors"), "P2_BA_NOT_DICT")
    n_b = parse_canonical_q(ba.get("params_total_b_q"), "P2_NB")
    fp16_gb = parse_canonical_q(ba.get("fp16_size_gb_q"), "P2_FP16")
    ptq_gb = parse_canonical_q(ba.get("ptq10_size_gb_q"), "P2_PTQ")
    ptq_bpw = parse_canonical_q(ba.get("ptq10_bpw_q"), "P2_BPW")
    require_ok(parse_canonical_q(ba.get("compression_ratio_q"), "P2_COMP") == fp16_gb / ptq_gb, "P2_COMP_VAL")
    require_ok(parse_canonical_q(ba.get("tool_calling_retention_q"), "P2_TOOL") == Fraction(772, 777), "P2_TOOL_VAL")
    require_ok(parse_canonical_q(ba.get("agentic_coding_retention_q"), "P2_CODE") == Fraction(542, 605), "P2_CODE_VAL")

    hw = _req_dict(p2.get("hardware_three_tier_specs"), "P2_HW_NOT_DICT")
    c_gpu = parse_canonical_q(hw.get("c_gpu_weight_budget_gb_q"), "P2_CGPU")
    c_ram = parse_canonical_q(hw.get("c_ram_gb_q"), "P2_CRAM")
    b_gpu = parse_canonical_q(hw.get("b_gpu_gbs_q"), "P2_BGPU")
    b_ram = parse_canonical_q(hw.get("b_ram_gbs_q"), "P2_BRAM")
    b_ssd = parse_canonical_q(hw.get("b_ssd_gbs_q"), "P2_BSSD")
    require_ok(b_ssd < b_ram and b_ram < b_gpu, "P2_BW_ORDER")
    b_crit = (Fraction(8, 1) * c_gpu) / n_b
    require_ok(parse_canonical_q(hw.get("dense_27b_residency_cliff_bpw_q"), "P2_BCRIT") == b_crit, "P2_BCRIT_VAL")
    require_ok(hw.get("bonsai_below_residency_cliff") is True and ptq_bpw < b_crit, "P2_BELOW_CLIFF")

    regs = _req_dict(p2.get("dense_27b_regimes"), "P2_REGS_NOT_DICT")
    exp_sizes = {
        "bonsai25_ptq10_1p76bpw": ptq_gb,
        "a16_quadsnake_3p0bpw": (n_b * Fraction(3, 1)) / Fraction(8, 1),
        "quant_4p5bpw": (n_b * Fraction(9, 2)) / Fraction(8, 1),
        "fp16_16p0bpw": fp16_gb,
    }
    require_ok(frozenset(regs.keys()) == frozenset(exp_sizes.keys()), "P2_REGS_KEYS")
    for name, exp_m in exp_sizes.items():
        r = _req_dict(regs[name], "P2_REG_ROW")
        m_val = parse_canonical_q(r.get("model_gb_q"), "P2_REG_M")
        require_ok(m_val == exp_m, "P2_REG_M_VAL")
        mg = m_val if m_val <= c_gpu else c_gpu
        mr = (m_val - mg) if (m_val - mg) <= c_ram else c_ram
        ms = m_val - mg - mr
        require_ok(parse_canonical_q(r.get("f_gpu_q"), "P2_FG") == mg / m_val, "P2_FG_VAL")
        require_ok(parse_canonical_q(r.get("f_ram_q"), "P2_FR") == mr / m_val, "P2_FR_VAL")
        require_ok(parse_canonical_q(r.get("f_ssd_q"), "P2_FS") == ms / m_val, "P2_FS_VAL")
        t_tok = mg / b_gpu + mr / b_ram + ms / b_ssd
        exp_slow = t_tok / (m_val / b_gpu)
        require_ok(parse_canonical_q(r.get("spill_slowdown_q"), "P2_SLOW") == exp_slow, "P2_SLOW_VAL")
        require_ok(parse_canonical_q(r.get("roofline_tps_q"), "P2_TPS") == Fraction(1, 1) / t_tok, "P2_TPS_VAL")
        require_ok(r.get("fully_gpu_resident") is (mg == m_val), "P2_RESIDENT_FLAG")

    moe = _req_dict(p2.get("magnitude_sparse_moe_contrast"), "P2_MOE_NOT_DICT")
    act_frac = parse_canonical_q(moe.get("active_expert_fraction_q"), "P2_MOE_FRAC")
    act_gb = parse_canonical_q(moe.get("active_bytes_per_token_gb_q"), "P2_MOE_GB")
    require_ok(act_frac == Fraction(1, 20) and act_gb == fp16_gb * act_frac, "P2_MOE_GB_VAL")
    require_ok(moe.get("fits_in_gpu_hot_cache") is True and act_gb <= c_gpu, "P2_MOE_FITS")
    require_ok(parse_canonical_q(moe.get("hit100_tps_q"), "P2_MOE_H100") == b_gpu / act_gb, "P2_MOE_H100_VAL")


def _audit_pillar_3_semantics(p3: dict[str, Any]) -> None:
    require_ok(p3.get("all_verified") is True, "P3_NOT_VERIFIED")
    a1 = _req_dict(p3.get("axis1_zero_dw_kv_sleep"), "P3_A1_NOT_DICT")
    require_ok(parse_canonical_q(a1.get("sleep_n2_token_efficiency_q"), "P3_N2") == Fraction(21, 10), "P3_N2_VAL")
    require_ok(parse_canonical_q(a1.get("sleep_n4_token_efficiency_q"), "P3_N4") == Fraction(239, 100), "P3_N4_VAL")
    require_ok(a1.get("wake_latency_overhead") == 0 and a1.get("kv_cache_size_growth") == 0, "P3_ZERO_OVERHEAD")
    require_ok(parse_canonical_q(a1.get("weight_forgetting_ratio_q"), "P3_ZERO_F") == Fraction(0, 1), "P3_ZERO_F_VAL")
    require_ok(a1.get("cross_session_persistence") is False, "P3_A1_PERSIST")
    rho = parse_canonical_q(a1.get("s76_contractive_rho_q"), "P3_RHO")
    require_ok(rho < 1 and parse_canonical_q(a1.get("s76_loop4_err_q"), "P3_E4") == rho ** 4, "P3_RHO_E4")
    kvr = _req_dict(a1.get("s79_last_loop_kv_ratios"), "P3_KVR_NOT_DICT")
    for kname, l_len in (("r4_w64_l2048_q", 2048), ("r4_w64_l8192_q", 8192), ("r4_w64_l32768_q", 32768)):
        require_ok(parse_canonical_q(kvr.get(kname), "P3_KVR_Q") == Fraction(4 * l_len, l_len + 192), "P3_KVR_VAL")

    a2 = _req_dict(p3.get("axis2_weight_modifying_consolidation"), "P3_A2_NOT_DICT")
    require_ok(a2.get("cross_session_persistence") is True, "P3_A2_PERSIST")
    require_ok(parse_canonical_q(a2.get("s78_forgetting_over_learning_q"), "P3_S78_F") == Fraction(1, 1), "P3_S78_F_VAL")
    fwer1 = parse_canonical_q(a2.get("s80_songe_1night_fwer_q"), "P3_S80_1N")
    require_ok(fwer1 == Fraction(39, 400), "P3_S80_1N_VAL")
    fwer20 = Fraction(1, 1) - (Fraction(1, 1) - fwer1) ** 20
    require_ok(a2.get("s80_songe_20night_fwer_dec4") == dec_str(fwer20, 4), "P3_S80_20N_DEC")
    require_ok(a2.get("s80_ratchet_goodhart_accepts") == 0, "P3_S80_RATCHET")

    bp = _req_dict(a2.get("brier_overconfidence_paradox"), "P3_BP_NOT_DICT")
    qt = parse_canonical_q(bp.get("q_true_q"), "P3_BP_Q")
    pf = parse_canonical_q(bp.get("p_fcst_q"), "P3_BP_P")
    bs_t = parse_canonical_q(bp.get("expected_bs_true_q"), "P3_BP_BST")
    bs_f = parse_canonical_q(bp.get("expected_bs_fcst_q"), "P3_BP_BSF")
    require_ok(bs_t == qt * (1 - qt) and bs_f == bs_t + (pf - qt) ** 2, "P3_BP_DECOMP")
    require_ok(bp.get("overconfident_wins_on_y1") is True and bp.get("calibrated_strictly_better_in_expectation") is True, "P3_BP_FLAGS")

    mh = _req_dict(a2.get("reference_mixture_half"), "P3_MH_NOT_DICT")
    mq = parse_canonical_q(mh.get("q_true_q"), "P3_MH_Q")
    mr = parse_canonical_q(mh.get("r_ref_q"), "P3_MH_R")
    ml = parse_canonical_q(mh.get("lambda_q"), "P3_MH_L")
    mp = parse_canonical_q(mh.get("p_star_q"), "P3_MH_P")
    require_ok(mp == ml * mq + (1 - ml) * mr, "P3_MH_PSTAR")
    require_ok(parse_canonical_q(mh.get("excess_true_brier_q"), "P3_MH_EX") == (mp - mq) ** 2, "P3_MH_EX_VAL")

    fp = _req_dict(p3.get("five_gate_consolidation_fixed_point"), "P3_FP_NOT_DICT")
    require_ok(fp.get("all_five_gates_pass") is True, "P3_FP_PASS")
    abls = _req_dict(p3.get("borromean_five_gate_ablations"), "P3_ABLS_NOT_DICT")
    require_ok(p3.get("all_five_ablations_rejected") is True, "P3_ABLS_FLAG")
    expected_fail = {
        "ablate_g1_divergent_sleep_loop": "gate1_sleep_loop_contractive",
        "ablate_g2_unbudgeted_forgetting": "gate2_forgetting_budgeted",
        "ablate_g3_unanchored_reference_only": "gate3_outcome_anchored",
        "ablate_g4_unguarded_songe_goodhart": "gate4_anti_goodhart_clean",
        "ablate_g5_vram_spill_violation": "gate5_memory_residency_ok",
    }
    require_ok(frozenset(abls.keys()) == frozenset(expected_fail.keys()), "P3_ABLS_KEYS")
    for ab_name, fail_key in expected_fail.items():
        ab = _req_dict(abls[ab_name], "P3_ABL_ROW")
        require_ok(ab.get("all_five_gates_pass") is False, "P3_ABL_NOT_REJECTED")
        for g_key in expected_fail.values():
            require_ok(ab.get(g_key) is (g_key != fail_key), "P3_ABL_GATE_PATTERN")


def _audit_pillar_4_semantics(p4: dict[str, Any]) -> None:
    require_ok(p4.get("zero_dataset_copies_in_expedition") is True, "P4_NO_COPIES")
    w6 = _req_list(p4.get("wave6_snapshot_pins"), "P4_W6_LIST")
    require_ok(p4.get("wave6_snapshot_count") == len(WAVE6_SNAPSHOT_PINS) and len(w6) == len(WAVE6_SNAPSHOT_PINS), "P4_W6_LEN")
    for item in w6:
        d = _req_dict(item, "P4_W6_ITEM")
        require_ok(type(d.get("filename")) is str and len(d["filename"]) >= 1, "P4_W6_NAME")
        require_ok(_req_int(d.get("bytes"), "P4_W6_BYTES") > 0, "P4_W6_BYTES_POS")
        require_ok(_is_sha256_hex(d.get("sha256")), "P4_W6_SHA")

    up = _req_list(p4.get("upstream_cert_pins"), "P4_UP_LIST")
    require_ok(p4.get("upstream_cert_count") == len(UPSTREAM_CERT_PINS) and len(up) == len(UPSTREAM_CERT_PINS), "P4_UP_LEN")
    for item in up:
        d = _req_dict(item, "P4_UP_ITEM")
        require_ok(type(d.get("track_id")) is str and type(d.get("relative_ref")) is str, "P4_UP_FIELDS")
        require_ok(_req_int(d.get("bytes"), "P4_UP_BYTES") > 0, "P4_UP_BYTES_POS")
        require_ok(_is_sha256_hex(d.get("sha256")), "P4_UP_SHA")

    lc = _req_dict(p4.get("lean4_companion"), "P4_LEAN_DICT")
    require_ok(lc.get("file") == LEAN_FILE_NAME and lc.get("toolchain") == LEAN_TOOLCHAIN, "P4_LEAN_META")
    require_ok(_is_sha256_hex(lc.get("sha256")) and hmac.compare_digest(lc["sha256"], EXPECTED_LEAN_SHA256), "P4_LEAN_SHA")
    require_ok(lc.get("theorem_count") == len(EXPECTED_LEAN_THEOREMS), "P4_LEAN_COUNT")
    require_ok(lc.get("all_theorems_universally_quantified") is True, "P4_LEAN_UNIV")
    require_ok(lc.get("theorems") == list(EXPECTED_LEAN_THEOREMS), "P4_LEAN_THMS")
    require_ok(lc.get("allowed_axioms") == ["propext"], "P4_LEAN_AXIOMS")

    nov = _req_dict(p4.get("novelty_honesty_law4"), "P4_NOV_DICT")
    require_ok(nov.get("novelty_tier") == NOVELTY_TIER, "P4_NOV_TIER")
    require_ok(nov.get("n0_prior_art_anchored") is True and nov.get("n1_exact_synthesis_verified") is True, "P4_NOV_FLAGS")
    require_ok(_req_int(nov.get("n2_claims"), "P4_NOV_N2") == 0, "P4_NOV_N2")


def audit_payload_semantics(payload: Any) -> dict[str, Any]:
    """Fail-closed in-memory Zone-B secondary semantic auditor for the payload dict."""
    _check_json_tree(payload)
    p = _req_dict(payload, "PAYLOAD_NOT_DICT")
    require_ok(frozenset(p.keys()) == REQUIRED_PAYLOAD_KEYS, "PAYLOAD_KEYS_MISMATCH")
    stack: list[Any] = [p]
    while stack:
        cur = stack.pop()
        if type(cur) is dict:
            for k, v in cur.items():
                if type(v) is bool:
                    require_ok(k in _PAYLOAD_BOOL_KEYS, f"UNEXPECTED_BOOL_FIELD:{k}")
                elif type(v) in (dict, list):
                    stack.append(v)
        else:
            for item in cur:
                require_ok(type(item) is not bool, "UNEXPECTED_BOOL_ITEM")
                if type(item) in (dict, list):
                    stack.append(item)
    require_ok(p["track_id"] == TRACK_ID, "PAYLOAD_TRACK_MISMATCH")
    require_ok(p["oracle_class"] == ORACLE_CLASS, "ORACLE_CLASS_MISMATCH")
    require_ok(p["novelty_tier"] == NOVELTY_TIER, "NOVELTY_TIER_MISMATCH")
    require_ok(p["all_pillars_verified"] is True, "PILLARS_NOT_VERIFIED")
    _audit_pillar_1_semantics(_req_dict(p["pillar_1_privileged_neuron_basis"], "P1_NOT_DICT"))
    _audit_pillar_2_semantics(_req_dict(p["pillar_2_bonsai_magnitude_roofline"], "P2_NOT_DICT"))
    _audit_pillar_3_semantics(_req_dict(p["pillar_3_sleep_trilogy_consolidation"], "P3_NOT_DICT"))
    _audit_pillar_4_semantics(_req_dict(p["pillar_4_provenance_and_lean4"], "P4_NOT_DICT"))
    return p


def secondary_audit_payload(payload: Any) -> dict[str, Any]:
    """Direct SEC entrypoint for v2.1 Zone-B fuzzer and library callers."""
    return audit_payload_semantics(payload)


def verify_certificate_dict(cert: Any, *, full_replay: bool = True) -> dict[str, Any]:
    """Fail-closed Zone-B certificate verifier supporting FR1 (full_replay=True) and FR0 (full_replay=False)."""
    require_ok(type(full_replay) is bool, "INVALID_FULL_REPLAY_FLAG")
    _check_json_tree(cert)
    c = _req_dict(cert, "CERT_NOT_DICT")
    require_ok(frozenset(c.keys()) == REQUIRED_CERT_KEYS, "CERT_KEYS_MISMATCH")
    require_ok(c["schema_version"] == SCHEMA_VERSION, "SCHEMA_VERSION_MISMATCH")
    require_ok(c["track_id"] == TRACK_ID, "TRACK_ID_MISMATCH")
    require_ok(_is_sha256_hex(c["payload_sha256"]), "INVALID_PAYLOAD_SHA256")
    require_ok(_is_sha256_hex(c["certificate_sha256"]), "INVALID_CERT_SHA256")
    payload = _req_dict(c["payload"], "PAYLOAD_NOT_DICT")

    calc_p = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    require_ok(hmac.compare_digest(c["payload_sha256"], calc_p), "PAYLOAD_SHA256_TAMPERED")
    body = {
        "schema_version": c["schema_version"],
        "track_id": c["track_id"],
        "payload_sha256": c["payload_sha256"],
        "payload": payload,
    }
    calc_c = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    require_ok(hmac.compare_digest(c["certificate_sha256"], calc_c), "CERTIFICATE_SHA256_TAMPERED")

    audit_payload_semantics(payload)

    if full_replay:
        expected = build_certificate_envelope()
        require_ok(exact_typed_equal(payload, expected["payload"]), "ORACLE_PAYLOAD_DRIFT")
        require_ok(hmac.compare_digest(c["certificate_sha256"], expected["certificate_sha256"]), "ORACLE_CERT_DRIFT")
    return {
        "status": "PASS",
        "track_id": TRACK_ID,
        "full_replay": full_replay,
        "secondary_audit_passed": True,
        "payload_sha256": c["payload_sha256"],
        "certificate_sha256": c["certificate_sha256"],
    }


def check_certificate_file(path: Path, *, full_replay: bool = True) -> dict[str, Any]:
    raw = read_regular_file_bytes(path, max_bytes=MAX_JSON_BYTES)
    parsed = parse_strict_json_bytes(raw)
    return verify_certificate_dict(parsed, full_replay=full_replay)


# ---------------------------------------------------------------------------
# Read-Only On-Disk Pin Verification (10 Upstream Certs + 12 Wave-6 Snapshots)
# ---------------------------------------------------------------------------

def verify_pins_on_disk(
    *,
    expedition_root: Path | None = None,
    wave6_root: Path | None = None,
) -> dict[str, Any]:
    require_ok(expedition_root is not None or wave6_root is not None, "NO_PIN_ROOT_SPECIFIED")
    result: dict[str, Any] = {"status": "PINS_VERIFIED"}
    if expedition_root is not None:
        _validate_path(expedition_root)
        require_ok(expedition_root.is_dir(), "EXPEDITION_ROOT_INVALID")
        for pin in UPSTREAM_CERT_PINS:
            raw = read_regular_file_bytes(expedition_root / pin["relative_ref"], max_bytes=MAX_JSON_BYTES)
            require_ok(len(raw) == pin["bytes"], f"UPSTREAM_BYTES_MISMATCH:{pin['track_id']}")
            got_sha = hashlib.sha256(raw).hexdigest()
            require_ok(hmac.compare_digest(got_sha, pin["sha256"]), f"UPSTREAM_SHA_MISMATCH:{pin['track_id']}")
        result["upstream_certs_verified"] = len(UPSTREAM_CERT_PINS)
    if wave6_root is not None:
        _validate_path(wave6_root)
        require_ok(wave6_root.is_dir(), "WAVE6_ROOT_INVALID")
        for pin in WAVE6_SNAPSHOT_PINS:
            raw = read_regular_file_bytes(wave6_root / pin["filename"], max_bytes=MAX_JSON_BYTES)
            require_ok(len(raw) == pin["bytes"], f"WAVE6_BYTES_MISMATCH:{pin['filename']}")
            got_sha = hashlib.sha256(raw).hexdigest()
            require_ok(hmac.compare_digest(got_sha, pin["sha256"]), f"WAVE6_SHA_MISMATCH:{pin['filename']}")
        result["wave6_snapshots_verified"] = len(WAVE6_SNAPSHOT_PINS)
    return result


# ---------------------------------------------------------------------------
# R10+ Static & Live Lean 4.36.0 Verification (Zero-TOCTOU --stdin + $HOME CI)
# ---------------------------------------------------------------------------

def strip_lean_comments_only(source: str) -> tuple[str, list[str]]:
    """Strip Lean line (--) and nested block (/- ... -/) comments only; never swallows quotes."""
    out: list[str] = []
    errors: list[str] = []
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
            continue
        if ch == "-" and nxt == "-":
            i += 2
            out.append("  ")
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        out.append(ch)
        i += 1
    if depth > 0:
        errors.append("LEAN_UNTERMINATED_BLOCK_COMMENT")
    return "".join(out), errors


def audit_lean_source_static(source: str) -> dict[str, Any]:
    """R10+ fail-closed static Lean 4 scanner (end-anchored decide native + quote/guillemet ban)."""
    require_ok(type(source) is str, "LEAN_SOURCE_NOT_STR")
    cleaned, findings = strip_lean_comments_only(source)
    if _LEAN_QUOTE_OR_GUILLEMET_RE.search(cleaned) is not None:
        findings.append("LEAN_QUOTE_OR_GUILLEMET_FORBIDDEN")
    norm = cleaned.replace("«", "").replace("»", "")
    m_forb = _LEAN_FORBIDDEN_RE.search(norm)
    if m_forb is not None:
        findings.append(f"LEAN_FORBIDDEN_KEYWORD:{m_forb.group(0)}")
    if _LEAN_PARTIAL_RE.search(norm) is not None:
        findings.append("LEAN_PARTIAL_DECL")
    if _LEAN_DECIDE_NATIVE_RE.search(norm) is not None:
        findings.append("LEAN_DECIDE_NATIVE")
    if _LEAN_SKIP_TC_RE.search(norm) is not None:
        findings.append("LEAN_SKIP_KERNEL_TC")
    if _LEAN_EVAL_SPOOF_RE.search(norm) is not None:
        findings.append("LEAN_EVAL_OR_PRINT_SPOOF")
    if _LEAN_ATTR_ESCAPE_RE.search(norm) is not None:
        findings.append("LEAN_ATTR_TRUST_ESCAPE")
    imports = [m.group(1) for m in _LEAN_IMPORT_RE.finditer(norm)]
    if imports:
        findings.append(f"LEAN_NON_ZERO_IMPORTS:{','.join(imports)}")
    return {"clean": len(findings) == 0, "findings": findings, "imports": imports}


def resolve_lean_binary() -> str:
    """Resolve lean binary via ALETHEIA_LEAN_BIN, PATH, or $HOME env (never /etc/passwd)."""
    env_bin = os.environ.get("ALETHEIA_LEAN_BIN")
    if env_bin:
        p = Path(env_bin)
        require_ok(p.is_file() and os.access(p, os.X_OK), "LEAN_BINARY_UNAVAILABLE")
        return str(p)
    found = shutil.which("lean")
    if found is not None:
        return found
    home_env = os.environ.get("HOME")
    if home_env:
        for rel in (".local/bin/lean", ".elan/bin/lean"):
            cand = Path(home_env) / rel
            if cand.is_file() and os.access(cand, os.X_OK):
                return str(cand)
    raise ValueError("LEAN_BINARY_UNAVAILABLE")


def verify_lean_proof(path: Path, *, enforce_sha256: bool = True) -> dict[str, Any]:
    """Run R10+ static scan + zero-TOCTOU live `lean --stdin` kernel axiom verification."""
    require_ok(type(enforce_sha256) is bool, "INVALID_ENFORCE_SHA256_FLAG")
    raw = read_regular_file_bytes(path, max_bytes=MAX_JSON_BYTES)
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN")
    try:
        source = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError("LEAN_INVALID_UTF8") from exc
    sha = hashlib.sha256(raw).hexdigest()
    if enforce_sha256:
        require_ok(hmac.compare_digest(sha, EXPECTED_LEAN_SHA256), "LEAN_SHA256_MISMATCH")
    static_res = audit_lean_source_static(source)
    require_ok(static_res["clean"], f"LEAN_STATIC_AUDIT_FAILED:{static_res['findings']}")

    lean_bin = resolve_lean_binary()
    proc = subprocess.run(
        [lean_bin, "--stdin"],
        input=source,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    require_ok(proc.returncode == 0, f"LEAN_COMPILE_FAILED:{proc.stderr.strip()}")
    require_ok(proc.stderr == "", f"LEAN_NONEMPTY_STDERR:{proc.stderr.strip()}")

    coalesced: list[str] = []
    for raw_ln in proc.stdout.splitlines():
        if raw_ln.startswith("  ") and coalesced:
            coalesced[-1] = coalesced[-1] + " " + raw_ln.strip()
        else:
            coalesced.append(raw_ln.strip())

    seen: dict[str, list[str]] = {}
    zero_ax_count = 0
    axioms_used: set[str] = set()
    for line in coalesced:
        m0 = _ZERO_AXIOM_LINE_RE.match(line)
        if m0 is not None:
            thm = m0.group(1)
            require_ok(thm not in seen, f"LEAN_DUPLICATE_THEOREM:{thm}")
            seen[thm] = []
            zero_ax_count += 1
            continue
        m1 = _DEPENDS_AXIOM_LINE_RE.match(line)
        require_ok(m1 is not None, f"LEAN_UNEXPECTED_STDOUT_LINE:{line}")
        thm = m1.group(1)
        require_ok(thm not in seen, f"LEAN_DUPLICATE_THEOREM:{thm}")
        ax_list = [a.strip() for a in m1.group(2).split(",")]
        for ax in ax_list:
            require_ok(ax in _ALLOWED_LEAN_AXIOMS, f"LEAN_FORBIDDEN_AXIOM:{ax}")
            axioms_used.add(ax)
        seen[thm] = ax_list

    require_ok(len(seen) >= 1, "LEAN_NO_THEOREMS_VERIFIED")
    if enforce_sha256:
        require_ok(tuple(seen.keys()) == EXPECTED_LEAN_THEOREMS, "LEAN_THEOREM_LIST_MISMATCH")
    return {
        "lean_file": path.name,
        "lean_sha256": sha,
        "sha256_pinned": enforce_sha256,
        "static_clean": True,
        "theorems_verified": len(seen),
        "zero_axiom_theorems": zero_ax_count,
        "axioms_used": sorted(axioms_used),
        "imports": [],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S94 Wave-6 Convergence Hardened Verifier")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--standalone", action="store_true", help="Emit canonical certificate JSON")
    mode.add_argument("--write", type=Path, help="Atomically write canonical 0o600 certificate JSON")
    mode.add_argument("--check", type=Path, help="Fail-closed Zone-B verification of certificate JSON")
    mode.add_argument("--verify-lean", type=Path, help="R10+ static + live Lean 4.36.0 verification")
    mode.add_argument("--verify-pins", action="store_true", help="Verify pinned upstream certs / Wave-6 snapshots")
    parser.add_argument("--expedition-root", type=Path, default=None, help="Read-only expedition parent root")
    parser.add_argument("--wave6-root", type=Path, default=None, help="Read-only Wave-6 snapshot directory")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args(argv)

    try:
        if args.write is not None:
            cert = build_certificate_envelope()
            verify_certificate_dict(cert, full_replay=True)
            atomic_write_0600(args.write, canonical_json_bytes(cert))
            if args.json:
                sys.stdout.buffer.write(
                    canonical_json_bytes({"status": "WRITTEN", "certificate_sha256": cert["certificate_sha256"]})
                )
            return 0
        if args.check is not None:
            res = check_certificate_file(args.check, full_replay=True)
            if args.json:
                sys.stdout.buffer.write(canonical_json_bytes(res))
            return 0
        if args.verify_lean is not None:
            res = verify_lean_proof(args.verify_lean, enforce_sha256=True)
            if args.json:
                sys.stdout.buffer.write(canonical_json_bytes(res))
            return 0
        if args.verify_pins:
            res = verify_pins_on_disk(expedition_root=args.expedition_root, wave6_root=args.wave6_root)
            if args.json:
                sys.stdout.buffer.write(canonical_json_bytes(res))
            return 0
        cert = build_certificate_envelope()
        verify_certificate_dict(cert, full_replay=True)
        sys.stdout.buffer.write(canonical_json_bytes(cert))
        return 0
    except (ValueError, OSError) as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
